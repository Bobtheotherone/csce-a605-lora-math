/-!
# A term model for  x = ((y*((x*x)*((z*w)*(w*z))))*y)*y  (4 rules)

Written by p8/leanmodel9.py from the exact completion (p8/kb9.py) of the law.  Carrier: all binary trees;
product: the first rule whose left side the pair matches, else the node.  Core Lean 4, no imports.
-/

namespace MDLab.TermModel.A571a611e62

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

theorem law (v0 v1 v2 v3 : Tr) : v0 = (op (op (op v1 (op (op v0 v0) (op (op v2 v3) (op v3 v2)))) v1) v1) := by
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
  show v0 = (op (op (op v1 (op (node v0 v0) (op (op v2 v3) (op v3 v2)))) v1) v1)
  by_cases hm5 : c1 v2 v3
  · obtain ⟨p1013, p1014, ea5, eb5⟩ := c1_elim hm5
    have e5_0 : (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) = v2 := by grind
    subst e5_0
    have e5_1 : (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) = v3 := by grind
    subst e5_1
    rw [op_c1 hm5]
    show v0 = (op (op (op v1 (op (node v0 v0) (op (node (node p1013 p1013) p1014) (op (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))))))) v1) v1)
    have hn6 : ¬ c1 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) := by
      intro h
      obtain ⟨p1017, p1018, ea, eb⟩ := c1_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    have hn7 : ¬ c2 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) := by
      intro h
      obtain ⟨p1019, p1020, p1021, p1022, ea, eb⟩ := c2_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    have hn8 : ¬ c3 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) := by
      intro h
      obtain ⟨p1023, p1024, p1025, p1026, ea, eb⟩ := c3_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    have hn9 : ¬ c4 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) := by
      intro h
      obtain ⟨p1027, p1028, p1029, ea, eb⟩ := c4_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    rw [op_free hn6 hn7 hn8 hn9]
    show v0 = (op (op (op v1 (op (node v0 v0) (op (node (node p1013 p1013) p1014) (node (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))))))) v1) v1)
    have hn10 : ¬ c1 (node (node p1013 p1013) p1014) (node (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))) := by
      intro h
      obtain ⟨p1030, p1031, ea, eb⟩ := c1_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    have hn11 : ¬ c2 (node (node p1013 p1013) p1014) (node (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))) := by
      intro h
      obtain ⟨p1032, p1033, p1034, p1035, ea, eb⟩ := c2_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    have hn12 : ¬ c3 (node (node p1013 p1013) p1014) (node (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))) := by
      intro h
      obtain ⟨p1036, p1037, p1038, p1039, ea, eb⟩ := c3_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    have hn13 : ¬ c4 (node (node p1013 p1013) p1014) (node (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))) := by
      intro h
      obtain ⟨p1040, p1041, p1042, ea, eb⟩ := c4_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    rw [op_free hn10 hn11 hn12 hn13]
    show v0 = (op (op (op v1 (op (node v0 v0) (node (node (node p1013 p1013) p1014) (node (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))))))) v1) v1)
    have hn14 : ¬ c1 (node v0 v0) (node (node (node p1013 p1013) p1014) (node (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))))) := by
      intro h
      obtain ⟨p1043, p1044, ea, eb⟩ := c1_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    have hn15 : ¬ c2 (node v0 v0) (node (node (node p1013 p1013) p1014) (node (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))))) := by
      intro h
      obtain ⟨p1045, p1046, p1047, p1048, ea, eb⟩ := c2_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    have hn16 : ¬ c3 (node v0 v0) (node (node (node p1013 p1013) p1014) (node (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))))) := by
      intro h
      obtain ⟨p1049, p1050, p1051, p1052, ea, eb⟩ := c3_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    have hn17 : ¬ c4 (node v0 v0) (node (node (node p1013 p1013) p1014) (node (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))))) := by
      intro h
      obtain ⟨p1053, p1054, p1055, ea, eb⟩ := c4_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    rw [op_free hn14 hn15 hn16 hn17]
    show v0 = (op (op (op v1 (node (node v0 v0) (node (node (node p1013 p1013) p1014) (node (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))))))) v1) v1)
    have hn18 : ¬ c1 v1 (node (node v0 v0) (node (node (node p1013 p1013) p1014) (node (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))))) := by
      intro h
      obtain ⟨p1056, p1057, ea, eb⟩ := c1_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    by_cases hm19 : c2 v1 (node (node v0 v0) (node (node (node p1013 p1013) p1014) (node (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))))))
    · obtain ⟨p1058, p1059, p1060, p1061, ea19, eb19⟩ := c2_elim hm19
      have e19_0 : (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1013 (node (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1013 p1013) (node p1013 p1013))) (node (node p1013 p1013) (node p1013 p1013)))) (node p1013 (node p1013 (node (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1013 p1013) (node p1013 p1013))) (node (node p1013 p1013) (node p1013 p1013))))))) = v0 := by grind
      subst e19_0
      have e19_1 : (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1013 (node (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1013 p1013) (node p1013 p1013))) (node (node p1013 p1013) (node p1013 p1013)))) (node p1013 (node p1013 (node (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1013 p1013) (node p1013 p1013))) (node (node p1013 p1013) (node p1013 p1013))))))) (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1013 (node (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1013 p1013) (node p1013 p1013))) (node (node p1013 p1013) (node p1013 p1013)))) (node p1013 (node p1013 (node (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1013 p1013) (node p1013 p1013))) (node (node p1013 p1013) (node p1013 p1013)))))))) (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1013 (node (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1013 p1013) (node p1013 p1013))) (node (node p1013 p1013) (node p1013 p1013)))) (node p1013 (node p1013 (node (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1013 p1013) (node p1013 p1013))) (node (node p1013 p1013) (node p1013 p1013))))))))) = v1 := by grind
      subst e19_1
      have e19_2 : (node p1013 p1013) = p1014 := by grind
      subst e19_2
      have e19_3 : (node p1013 p1013) = p1058 := by grind
      subst e19_3
      have e19_4 : (node p1013 p1013) = p1059 := by grind
      subst e19_4
      have e19_5 : (node (node p1013 (node (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1013 p1013) (node p1013 p1013))) (node (node p1013 p1013) (node p1013 p1013)))) (node p1013 (node p1013 (node (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1013 p1013) (node p1013 p1013))) (node (node p1013 p1013) (node p1013 p1013)))))) = p1060 := by grind
      subst e19_5
      have e19_6 : (node (node p1013 (node (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1013 p1013) (node p1013 p1013))) (node (node p1013 p1013) (node p1013 p1013)))) (node p1013 (node p1013 (node (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1013 p1013) (node p1013 p1013))) (node (node p1013 p1013) (node p1013 p1013)))))) = p1061 := by grind
      subst e19_6
      rw [op_c2 hn18 hm19]
      show (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1013 (node (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1013 p1013) (node p1013 p1013))) (node (node p1013 p1013) (node p1013 p1013)))) (node p1013 (node p1013 (node (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1013 p1013) (node p1013 p1013))) (node (node p1013 p1013) (node p1013 p1013))))))) = (op (op (node p1013 p1013) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1013 (node (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1013 p1013) (node p1013 p1013))) (node (node p1013 p1013) (node p1013 p1013)))) (node p1013 (node p1013 (node (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1013 p1013) (node p1013 p1013))) (node (node p1013 p1013) (node p1013 p1013))))))) (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1013 (node (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1013 p1013) (node p1013 p1013))) (node (node p1013 p1013) (node p1013 p1013)))) (node p1013 (node p1013 (node (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1013 p1013) (node p1013 p1013))) (node (node p1013 p1013) (node p1013 p1013)))))))) (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1013 (node (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1013 p1013) (node p1013 p1013))) (node (node p1013 p1013) (node p1013 p1013)))) (node p1013 (node p1013 (node (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1013 p1013) (node p1013 p1013))) (node (node p1013 p1013) (node p1013 p1013)))))))))) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1013 (node (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1013 p1013) (node p1013 p1013))) (node (node p1013 p1013) (node p1013 p1013)))) (node p1013 (node p1013 (node (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1013 p1013) (node p1013 p1013))) (node (node p1013 p1013) (node p1013 p1013))))))) (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1013 (node (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1013 p1013) (node p1013 p1013))) (node (node p1013 p1013) (node p1013 p1013)))) (node p1013 (node p1013 (node (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1013 p1013) (node p1013 p1013))) (node (node p1013 p1013) (node p1013 p1013)))))))) (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1013 (node (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1013 p1013) (node p1013 p1013))) (node (node p1013 p1013) (node p1013 p1013)))) (node p1013 (node p1013 (node (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1013 p1013) (node p1013 p1013))) (node (node p1013 p1013) (node p1013 p1013))))))))))
      have hn20 : ¬ c1 (node p1013 p1013) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1013 (node (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1013 p1013) (node p1013 p1013))) (node (node p1013 p1013) (node p1013 p1013)))) (node p1013 (node p1013 (node (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1013 p1013) (node p1013 p1013))) (node (node p1013 p1013) (node p1013 p1013))))))) (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1013 (node (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1013 p1013) (node p1013 p1013))) (node (node p1013 p1013) (node p1013 p1013)))) (node p1013 (node p1013 (node (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1013 p1013) (node p1013 p1013))) (node (node p1013 p1013) (node p1013 p1013)))))))) (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1013 (node (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1013 p1013) (node p1013 p1013))) (node (node p1013 p1013) (node p1013 p1013)))) (node p1013 (node p1013 (node (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1013 p1013) (node p1013 p1013))) (node (node p1013 p1013) (node p1013 p1013))))))))) := by
        intro h
        obtain ⟨p1066, p1067, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn21 : ¬ c2 (node p1013 p1013) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1013 (node (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1013 p1013) (node p1013 p1013))) (node (node p1013 p1013) (node p1013 p1013)))) (node p1013 (node p1013 (node (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1013 p1013) (node p1013 p1013))) (node (node p1013 p1013) (node p1013 p1013))))))) (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1013 (node (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1013 p1013) (node p1013 p1013))) (node (node p1013 p1013) (node p1013 p1013)))) (node p1013 (node p1013 (node (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1013 p1013) (node p1013 p1013))) (node (node p1013 p1013) (node p1013 p1013)))))))) (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1013 (node (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1013 p1013) (node p1013 p1013))) (node (node p1013 p1013) (node p1013 p1013)))) (node p1013 (node p1013 (node (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1013 p1013) (node p1013 p1013))) (node (node p1013 p1013) (node p1013 p1013))))))))) := by
        intro h
        obtain ⟨p1068, p1069, p1070, p1071, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn22 : ¬ c3 (node p1013 p1013) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1013 (node (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1013 p1013) (node p1013 p1013))) (node (node p1013 p1013) (node p1013 p1013)))) (node p1013 (node p1013 (node (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1013 p1013) (node p1013 p1013))) (node (node p1013 p1013) (node p1013 p1013))))))) (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1013 (node (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1013 p1013) (node p1013 p1013))) (node (node p1013 p1013) (node p1013 p1013)))) (node p1013 (node p1013 (node (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1013 p1013) (node p1013 p1013))) (node (node p1013 p1013) (node p1013 p1013)))))))) (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1013 (node (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1013 p1013) (node p1013 p1013))) (node (node p1013 p1013) (node p1013 p1013)))) (node p1013 (node p1013 (node (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1013 p1013) (node p1013 p1013))) (node (node p1013 p1013) (node p1013 p1013))))))))) := by
        intro h
        obtain ⟨p1072, p1073, p1074, p1075, ea, eb⟩ := c3_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn23 : ¬ c4 (node p1013 p1013) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1013 (node (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1013 p1013) (node p1013 p1013))) (node (node p1013 p1013) (node p1013 p1013)))) (node p1013 (node p1013 (node (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1013 p1013) (node p1013 p1013))) (node (node p1013 p1013) (node p1013 p1013))))))) (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1013 (node (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1013 p1013) (node p1013 p1013))) (node (node p1013 p1013) (node p1013 p1013)))) (node p1013 (node p1013 (node (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1013 p1013) (node p1013 p1013))) (node (node p1013 p1013) (node p1013 p1013)))))))) (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1013 (node (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1013 p1013) (node p1013 p1013))) (node (node p1013 p1013) (node p1013 p1013)))) (node p1013 (node p1013 (node (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1013 p1013) (node p1013 p1013))) (node (node p1013 p1013) (node p1013 p1013))))))))) := by
        intro h
        obtain ⟨p1076, p1077, p1078, ea, eb⟩ := c4_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      rw [op_free hn20 hn21 hn22 hn23]
      show (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1013 (node (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1013 p1013) (node p1013 p1013))) (node (node p1013 p1013) (node p1013 p1013)))) (node p1013 (node p1013 (node (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1013 p1013) (node p1013 p1013))) (node (node p1013 p1013) (node p1013 p1013))))))) = (op (node (node p1013 p1013) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1013 (node (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1013 p1013) (node p1013 p1013))) (node (node p1013 p1013) (node p1013 p1013)))) (node p1013 (node p1013 (node (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1013 p1013) (node p1013 p1013))) (node (node p1013 p1013) (node p1013 p1013))))))) (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1013 (node (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1013 p1013) (node p1013 p1013))) (node (node p1013 p1013) (node p1013 p1013)))) (node p1013 (node p1013 (node (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1013 p1013) (node p1013 p1013))) (node (node p1013 p1013) (node p1013 p1013)))))))) (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1013 (node (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1013 p1013) (node p1013 p1013))) (node (node p1013 p1013) (node p1013 p1013)))) (node p1013 (node p1013 (node (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1013 p1013) (node p1013 p1013))) (node (node p1013 p1013) (node p1013 p1013)))))))))) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1013 (node (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1013 p1013) (node p1013 p1013))) (node (node p1013 p1013) (node p1013 p1013)))) (node p1013 (node p1013 (node (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1013 p1013) (node p1013 p1013))) (node (node p1013 p1013) (node p1013 p1013))))))) (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1013 (node (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1013 p1013) (node p1013 p1013))) (node (node p1013 p1013) (node p1013 p1013)))) (node p1013 (node p1013 (node (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1013 p1013) (node p1013 p1013))) (node (node p1013 p1013) (node p1013 p1013)))))))) (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1013 (node (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1013 p1013) (node p1013 p1013))) (node (node p1013 p1013) (node p1013 p1013)))) (node p1013 (node p1013 (node (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1013 p1013) (node p1013 p1013))) (node (node p1013 p1013) (node p1013 p1013))))))))))
      have hy24 : c1 (node (node p1013 p1013) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1013 (node (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1013 p1013) (node p1013 p1013))) (node (node p1013 p1013) (node p1013 p1013)))) (node p1013 (node p1013 (node (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1013 p1013) (node p1013 p1013))) (node (node p1013 p1013) (node p1013 p1013))))))) (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1013 (node (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1013 p1013) (node p1013 p1013))) (node (node p1013 p1013) (node p1013 p1013)))) (node p1013 (node p1013 (node (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1013 p1013) (node p1013 p1013))) (node (node p1013 p1013) (node p1013 p1013)))))))) (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1013 (node (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1013 p1013) (node p1013 p1013))) (node (node p1013 p1013) (node p1013 p1013)))) (node p1013 (node p1013 (node (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1013 p1013) (node p1013 p1013))) (node (node p1013 p1013) (node p1013 p1013)))))))))) (node (node p1013 p1013) (node (node (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1013 (node (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1013 p1013) (node p1013 p1013))) (node (node p1013 p1013) (node p1013 p1013)))) (node p1013 (node p1013 (node (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1013 p1013) (node p1013 p1013))) (node (node p1013 p1013) (node p1013 p1013))))))) (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1013 (node (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1013 p1013) (node p1013 p1013))) (node (node p1013 p1013) (node p1013 p1013)))) (node p1013 (node p1013 (node (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1013 p1013) (node p1013 p1013))) (node (node p1013 p1013) (node p1013 p1013)))))))) (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1013 (node (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1013 p1013) (node p1013 p1013))) (node (node p1013 p1013) (node p1013 p1013)))) (node p1013 (node p1013 (node (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1013 p1013) (node p1013 p1013))) (node (node p1013 p1013) (node p1013 p1013))))))))) := c1_intro (node p1013 p1013) (node (node p1013 (node (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1013 p1013) (node p1013 p1013))) (node (node p1013 p1013) (node p1013 p1013)))) (node p1013 (node p1013 (node (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1013 p1013) (node p1013 p1013))) (node (node p1013 p1013) (node p1013 p1013))))))
      rw [op_c1 hy24]
      show (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1013 (node (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1013 p1013) (node p1013 p1013))) (node (node p1013 p1013) (node p1013 p1013)))) (node p1013 (node p1013 (node (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1013 p1013) (node p1013 p1013))) (node (node p1013 p1013) (node p1013 p1013))))))) = (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1013 (node (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1013 p1013) (node p1013 p1013))) (node (node p1013 p1013) (node p1013 p1013)))) (node p1013 (node p1013 (node (node (node (node p1013 p1013) (node p1013 p1013)) (node (node p1013 p1013) (node p1013 p1013))) (node (node p1013 p1013) (node p1013 p1013)))))))
      rfl
    · have hn25 : ¬ c3 v1 (node (node v0 v0) (node (node (node p1013 p1013) p1014) (node (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))))) := by
        intro h
        obtain ⟨p1081, p1082, p1083, p1084, ea, eb⟩ := c3_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      by_cases hm26 : c4 v1 (node (node v0 v0) (node (node (node p1013 p1013) p1014) (node (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))))))
      · obtain ⟨p1085, p1086, p1087, ea26, eb26⟩ := c4_elim hm26
        have e26_0 : (node (node (node (node v0 v0) (node (node (node p1013 p1013) p1014) (node (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))))) (node (node p1086 p1086) p1087)) (node (node v0 v0) (node (node (node p1013 p1013) p1014) (node (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))))))) = v1 := by grind
        subst e26_0
        have e26_1 : (node (node v0 v0) (node (node (node p1013 p1013) p1014) (node (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))))) = p1085 := by grind
        subst e26_1
        rw [op_c4 hn18 hm19 hn25 hm26]
        show v0 = (op (op p1086 (node (node (node (node v0 v0) (node (node (node p1013 p1013) p1014) (node (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))))) (node (node p1086 p1086) p1087)) (node (node v0 v0) (node (node (node p1013 p1013) p1014) (node (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))))))) (node (node (node (node v0 v0) (node (node (node p1013 p1013) p1014) (node (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))))) (node (node p1086 p1086) p1087)) (node (node v0 v0) (node (node (node p1013 p1013) p1014) (node (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))))))))
        have hn27 : ¬ c1 p1086 (node (node (node (node v0 v0) (node (node (node p1013 p1013) p1014) (node (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))))) (node (node p1086 p1086) p1087)) (node (node v0 v0) (node (node (node p1013 p1013) p1014) (node (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))))))) := by
          intro h
          obtain ⟨p1095, p1096, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn28 : ¬ c2 p1086 (node (node (node (node v0 v0) (node (node (node p1013 p1013) p1014) (node (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))))) (node (node p1086 p1086) p1087)) (node (node v0 v0) (node (node (node p1013 p1013) p1014) (node (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))))))) := by
          intro h
          obtain ⟨p1097, p1098, p1099, p1100, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn29 : ¬ c3 p1086 (node (node (node (node v0 v0) (node (node (node p1013 p1013) p1014) (node (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))))) (node (node p1086 p1086) p1087)) (node (node v0 v0) (node (node (node p1013 p1013) p1014) (node (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))))))) := by
          intro h
          obtain ⟨p1101, p1102, p1103, p1104, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn30 : ¬ c4 p1086 (node (node (node (node v0 v0) (node (node (node p1013 p1013) p1014) (node (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))))) (node (node p1086 p1086) p1087)) (node (node v0 v0) (node (node (node p1013 p1013) p1014) (node (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))))))) := by
          intro h
          obtain ⟨p1105, p1106, p1107, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn27 hn28 hn29 hn30]
        show v0 = (op (node p1086 (node (node (node (node v0 v0) (node (node (node p1013 p1013) p1014) (node (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))))) (node (node p1086 p1086) p1087)) (node (node v0 v0) (node (node (node p1013 p1013) p1014) (node (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))))))) (node (node (node (node v0 v0) (node (node (node p1013 p1013) p1014) (node (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))))) (node (node p1086 p1086) p1087)) (node (node v0 v0) (node (node (node p1013 p1013) p1014) (node (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))))))))
        have hn31 : ¬ c1 (node p1086 (node (node (node (node v0 v0) (node (node (node p1013 p1013) p1014) (node (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))))) (node (node p1086 p1086) p1087)) (node (node v0 v0) (node (node (node p1013 p1013) p1014) (node (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))))))) (node (node (node (node v0 v0) (node (node (node p1013 p1013) p1014) (node (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))))) (node (node p1086 p1086) p1087)) (node (node v0 v0) (node (node (node p1013 p1013) p1014) (node (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))))))) := by
          intro h
          obtain ⟨p1108, p1109, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hy32 : c2 (node p1086 (node (node (node (node v0 v0) (node (node (node p1013 p1013) p1014) (node (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))))) (node (node p1086 p1086) p1087)) (node (node v0 v0) (node (node (node p1013 p1013) p1014) (node (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))))))) (node (node (node (node v0 v0) (node (node (node p1013 p1013) p1014) (node (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))))) (node (node p1086 p1086) p1087)) (node (node v0 v0) (node (node (node p1013 p1013) p1014) (node (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))))))) := c2_intro p1086 v0 (node (node (node p1013 p1013) p1014) (node (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))))) p1087
        rw [op_c2 hn31 hy32]
        show v0 = v0
        rfl
      · rw [op_free hn18 hm19 hn25 hm26]
        show v0 = (op (op (node v1 (node (node v0 v0) (node (node (node p1013 p1013) p1014) (node (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))))))) v1) v1)
        have hn33 : ¬ c1 (node v1 (node (node v0 v0) (node (node (node p1013 p1013) p1014) (node (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))))))) v1 := by
          intro h
          obtain ⟨p1114, p1115, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn34 : ¬ c2 (node v1 (node (node v0 v0) (node (node (node p1013 p1013) p1014) (node (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))))))) v1 := by
          intro h
          obtain ⟨p1116, p1117, p1118, p1119, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn35 : ¬ c3 (node v1 (node (node v0 v0) (node (node (node p1013 p1013) p1014) (node (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))))))) v1 := by
          intro h
          obtain ⟨p1120, p1121, p1122, p1123, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn36 : ¬ c4 (node v1 (node (node v0 v0) (node (node (node p1013 p1013) p1014) (node (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))))))) v1 := by
          intro h
          obtain ⟨p1124, p1125, p1126, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn33 hn34 hn35 hn36]
        show v0 = (op (node (node v1 (node (node v0 v0) (node (node (node p1013 p1013) p1014) (node (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))))))) v1) v1)
        have hn37 : ¬ c1 (node (node v1 (node (node v0 v0) (node (node (node p1013 p1013) p1014) (node (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))))))) v1) v1 := by
          intro h
          obtain ⟨p1127, p1128, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn38 : ¬ c2 (node (node v1 (node (node v0 v0) (node (node (node p1013 p1013) p1014) (node (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))))))) v1) v1 := by
          intro h
          obtain ⟨p1129, p1130, p1131, p1132, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn39 : ¬ c3 (node (node v1 (node (node v0 v0) (node (node (node p1013 p1013) p1014) (node (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))))))) v1) v1 := by
          intro h
          obtain ⟨p1133, p1134, p1135, p1136, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hy40 : c4 (node (node v1 (node (node v0 v0) (node (node (node p1013 p1013) p1014) (node (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))))))) v1) v1 := c4_intro v1 v0 (node (node (node p1013 p1013) p1014) (node (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))))
        rw [op_c4 hn37 hn38 hn39 hy40]
        show v0 = v0
        rfl
  · by_cases hm41 : c2 v2 v3
    · obtain ⟨p1140, p1141, p1142, p1143, ea41, eb41⟩ := c2_elim hm41
      have e41_0 : (node p1140 (node (node (node (node p1141 p1141) p1142) (node (node p1140 p1140) p1143)) (node (node p1141 p1141) p1142))) = v2 := by grind
      subst e41_0
      have e41_1 : (node (node (node (node p1141 p1141) p1142) (node (node p1140 p1140) p1143)) (node (node p1141 p1141) p1142)) = v3 := by grind
      subst e41_1
      rw [op_c2 hm5 hm41]
      show v0 = (op (op (op v1 (op (node v0 v0) (op p1141 (op (node (node (node (node p1141 p1141) p1142) (node (node p1140 p1140) p1143)) (node (node p1141 p1141) p1142)) (node p1140 (node (node (node (node p1141 p1141) p1142) (node (node p1140 p1140) p1143)) (node (node p1141 p1141) p1142))))))) v1) v1)
      have hn42 : ¬ c1 (node (node (node (node p1141 p1141) p1142) (node (node p1140 p1140) p1143)) (node (node p1141 p1141) p1142)) (node p1140 (node (node (node (node p1141 p1141) p1142) (node (node p1140 p1140) p1143)) (node (node p1141 p1141) p1142))) := by
        intro h
        obtain ⟨p1150, p1151, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn43 : ¬ c2 (node (node (node (node p1141 p1141) p1142) (node (node p1140 p1140) p1143)) (node (node p1141 p1141) p1142)) (node p1140 (node (node (node (node p1141 p1141) p1142) (node (node p1140 p1140) p1143)) (node (node p1141 p1141) p1142))) := by
        intro h
        obtain ⟨p1152, p1153, p1154, p1155, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn44 : ¬ c3 (node (node (node (node p1141 p1141) p1142) (node (node p1140 p1140) p1143)) (node (node p1141 p1141) p1142)) (node p1140 (node (node (node (node p1141 p1141) p1142) (node (node p1140 p1140) p1143)) (node (node p1141 p1141) p1142))) := by
        intro h
        obtain ⟨p1156, p1157, p1158, p1159, ea, eb⟩ := c3_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn45 : ¬ c4 (node (node (node (node p1141 p1141) p1142) (node (node p1140 p1140) p1143)) (node (node p1141 p1141) p1142)) (node p1140 (node (node (node (node p1141 p1141) p1142) (node (node p1140 p1140) p1143)) (node (node p1141 p1141) p1142))) := by
        intro h
        obtain ⟨p1160, p1161, p1162, ea, eb⟩ := c4_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      rw [op_free hn42 hn43 hn44 hn45]
      show v0 = (op (op (op v1 (op (node v0 v0) (op p1141 (node (node (node (node (node p1141 p1141) p1142) (node (node p1140 p1140) p1143)) (node (node p1141 p1141) p1142)) (node p1140 (node (node (node (node p1141 p1141) p1142) (node (node p1140 p1140) p1143)) (node (node p1141 p1141) p1142))))))) v1) v1)
      have hn46 : ¬ c1 p1141 (node (node (node (node (node p1141 p1141) p1142) (node (node p1140 p1140) p1143)) (node (node p1141 p1141) p1142)) (node p1140 (node (node (node (node p1141 p1141) p1142) (node (node p1140 p1140) p1143)) (node (node p1141 p1141) p1142)))) := by
        intro h
        obtain ⟨p1163, p1164, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn47 : ¬ c2 p1141 (node (node (node (node (node p1141 p1141) p1142) (node (node p1140 p1140) p1143)) (node (node p1141 p1141) p1142)) (node p1140 (node (node (node (node p1141 p1141) p1142) (node (node p1140 p1140) p1143)) (node (node p1141 p1141) p1142)))) := by
        intro h
        obtain ⟨p1165, p1166, p1167, p1168, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn48 : ¬ c3 p1141 (node (node (node (node (node p1141 p1141) p1142) (node (node p1140 p1140) p1143)) (node (node p1141 p1141) p1142)) (node p1140 (node (node (node (node p1141 p1141) p1142) (node (node p1140 p1140) p1143)) (node (node p1141 p1141) p1142)))) := by
        intro h
        obtain ⟨p1169, p1170, p1171, p1172, ea, eb⟩ := c3_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn49 : ¬ c4 p1141 (node (node (node (node (node p1141 p1141) p1142) (node (node p1140 p1140) p1143)) (node (node p1141 p1141) p1142)) (node p1140 (node (node (node (node p1141 p1141) p1142) (node (node p1140 p1140) p1143)) (node (node p1141 p1141) p1142)))) := by
        intro h
        obtain ⟨p1173, p1174, p1175, ea, eb⟩ := c4_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      rw [op_free hn46 hn47 hn48 hn49]
      show v0 = (op (op (op v1 (op (node v0 v0) (node p1141 (node (node (node (node (node p1141 p1141) p1142) (node (node p1140 p1140) p1143)) (node (node p1141 p1141) p1142)) (node p1140 (node (node (node (node p1141 p1141) p1142) (node (node p1140 p1140) p1143)) (node (node p1141 p1141) p1142))))))) v1) v1)
      have hn50 : ¬ c1 (node v0 v0) (node p1141 (node (node (node (node (node p1141 p1141) p1142) (node (node p1140 p1140) p1143)) (node (node p1141 p1141) p1142)) (node p1140 (node (node (node (node p1141 p1141) p1142) (node (node p1140 p1140) p1143)) (node (node p1141 p1141) p1142))))) := by
        intro h
        obtain ⟨p1176, p1177, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn51 : ¬ c2 (node v0 v0) (node p1141 (node (node (node (node (node p1141 p1141) p1142) (node (node p1140 p1140) p1143)) (node (node p1141 p1141) p1142)) (node p1140 (node (node (node (node p1141 p1141) p1142) (node (node p1140 p1140) p1143)) (node (node p1141 p1141) p1142))))) := by
        intro h
        obtain ⟨p1178, p1179, p1180, p1181, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn52 : ¬ c3 (node v0 v0) (node p1141 (node (node (node (node (node p1141 p1141) p1142) (node (node p1140 p1140) p1143)) (node (node p1141 p1141) p1142)) (node p1140 (node (node (node (node p1141 p1141) p1142) (node (node p1140 p1140) p1143)) (node (node p1141 p1141) p1142))))) := by
        intro h
        obtain ⟨p1182, p1183, p1184, p1185, ea, eb⟩ := c3_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn53 : ¬ c4 (node v0 v0) (node p1141 (node (node (node (node (node p1141 p1141) p1142) (node (node p1140 p1140) p1143)) (node (node p1141 p1141) p1142)) (node p1140 (node (node (node (node p1141 p1141) p1142) (node (node p1140 p1140) p1143)) (node (node p1141 p1141) p1142))))) := by
        intro h
        obtain ⟨p1186, p1187, p1188, ea, eb⟩ := c4_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      rw [op_free hn50 hn51 hn52 hn53]
      show v0 = (op (op (op v1 (node (node v0 v0) (node p1141 (node (node (node (node (node p1141 p1141) p1142) (node (node p1140 p1140) p1143)) (node (node p1141 p1141) p1142)) (node p1140 (node (node (node (node p1141 p1141) p1142) (node (node p1140 p1140) p1143)) (node (node p1141 p1141) p1142))))))) v1) v1)
      have hn54 : ¬ c1 v1 (node (node v0 v0) (node p1141 (node (node (node (node (node p1141 p1141) p1142) (node (node p1140 p1140) p1143)) (node (node p1141 p1141) p1142)) (node p1140 (node (node (node (node p1141 p1141) p1142) (node (node p1140 p1140) p1143)) (node (node p1141 p1141) p1142)))))) := by
        intro h
        obtain ⟨p1189, p1190, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      by_cases hm55 : c2 v1 (node (node v0 v0) (node p1141 (node (node (node (node (node p1141 p1141) p1142) (node (node p1140 p1140) p1143)) (node (node p1141 p1141) p1142)) (node p1140 (node (node (node (node p1141 p1141) p1142) (node (node p1140 p1140) p1143)) (node (node p1141 p1141) p1142))))))
      · obtain ⟨p1191, p1192, p1193, p1194, ea55, eb55⟩ := c2_elim hm55
        have e55_0 : (node (node p1191 p1191) (node (node (node (node (node (node p1191 p1191) (node p1191 p1191)) p1142) (node (node p1140 p1140) p1143)) (node (node (node p1191 p1191) (node p1191 p1191)) p1142)) (node p1140 (node (node (node (node (node p1191 p1191) (node p1191 p1191)) p1142) (node (node p1140 p1140) p1143)) (node (node (node p1191 p1191) (node p1191 p1191)) p1142))))) = v0 := by grind
        subst e55_0
        have e55_1 : (node p1191 (node (node (node (node p1191 p1191) (node (node (node (node (node (node p1191 p1191) (node p1191 p1191)) p1142) (node (node p1140 p1140) p1143)) (node (node (node p1191 p1191) (node p1191 p1191)) p1142)) (node p1140 (node (node (node (node (node p1191 p1191) (node p1191 p1191)) p1142) (node (node p1140 p1140) p1143)) (node (node (node p1191 p1191) (node p1191 p1191)) p1142))))) (node (node p1191 p1191) (node (node (node (node (node (node p1191 p1191) (node p1191 p1191)) p1142) (node (node p1140 p1140) p1143)) (node (node (node p1191 p1191) (node p1191 p1191)) p1142)) (node p1140 (node (node (node (node (node p1191 p1191) (node p1191 p1191)) p1142) (node (node p1140 p1140) p1143)) (node (node (node p1191 p1191) (node p1191 p1191)) p1142)))))) (node (node p1191 p1191) (node (node (node (node (node (node p1191 p1191) (node p1191 p1191)) p1142) (node (node p1140 p1140) p1143)) (node (node (node p1191 p1191) (node p1191 p1191)) p1142)) (node p1140 (node (node (node (node (node p1191 p1191) (node p1191 p1191)) p1142) (node (node p1140 p1140) p1143)) (node (node (node p1191 p1191) (node p1191 p1191)) p1142))))))) = v1 := by grind
        subst e55_1
        have e55_2 : (node p1191 p1191) = p1141 := by grind
        subst e55_2
        have e55_3 : p1191 = p1192 := by grind
        subst e55_3
        have e55_4 : (node (node (node (node (node (node p1191 p1191) (node p1191 p1191)) p1142) (node (node p1140 p1140) p1143)) (node (node (node p1191 p1191) (node p1191 p1191)) p1142)) (node p1140 (node (node (node (node (node p1191 p1191) (node p1191 p1191)) p1142) (node (node p1140 p1140) p1143)) (node (node (node p1191 p1191) (node p1191 p1191)) p1142)))) = p1193 := by grind
        subst e55_4
        have e55_5 : (node (node (node (node (node (node p1191 p1191) (node p1191 p1191)) p1142) (node (node p1140 p1140) p1143)) (node (node (node p1191 p1191) (node p1191 p1191)) p1142)) (node p1140 (node (node (node (node (node p1191 p1191) (node p1191 p1191)) p1142) (node (node p1140 p1140) p1143)) (node (node (node p1191 p1191) (node p1191 p1191)) p1142)))) = p1194 := by grind
        subst e55_5
        rw [op_c2 hn54 hm55]
        show (node (node p1191 p1191) (node (node (node (node (node (node p1191 p1191) (node p1191 p1191)) p1142) (node (node p1140 p1140) p1143)) (node (node (node p1191 p1191) (node p1191 p1191)) p1142)) (node p1140 (node (node (node (node (node p1191 p1191) (node p1191 p1191)) p1142) (node (node p1140 p1140) p1143)) (node (node (node p1191 p1191) (node p1191 p1191)) p1142))))) = (op (op p1191 (node p1191 (node (node (node (node p1191 p1191) (node (node (node (node (node (node p1191 p1191) (node p1191 p1191)) p1142) (node (node p1140 p1140) p1143)) (node (node (node p1191 p1191) (node p1191 p1191)) p1142)) (node p1140 (node (node (node (node (node p1191 p1191) (node p1191 p1191)) p1142) (node (node p1140 p1140) p1143)) (node (node (node p1191 p1191) (node p1191 p1191)) p1142))))) (node (node p1191 p1191) (node (node (node (node (node (node p1191 p1191) (node p1191 p1191)) p1142) (node (node p1140 p1140) p1143)) (node (node (node p1191 p1191) (node p1191 p1191)) p1142)) (node p1140 (node (node (node (node (node p1191 p1191) (node p1191 p1191)) p1142) (node (node p1140 p1140) p1143)) (node (node (node p1191 p1191) (node p1191 p1191)) p1142)))))) (node (node p1191 p1191) (node (node (node (node (node (node p1191 p1191) (node p1191 p1191)) p1142) (node (node p1140 p1140) p1143)) (node (node (node p1191 p1191) (node p1191 p1191)) p1142)) (node p1140 (node (node (node (node (node p1191 p1191) (node p1191 p1191)) p1142) (node (node p1140 p1140) p1143)) (node (node (node p1191 p1191) (node p1191 p1191)) p1142)))))))) (node p1191 (node (node (node (node p1191 p1191) (node (node (node (node (node (node p1191 p1191) (node p1191 p1191)) p1142) (node (node p1140 p1140) p1143)) (node (node (node p1191 p1191) (node p1191 p1191)) p1142)) (node p1140 (node (node (node (node (node p1191 p1191) (node p1191 p1191)) p1142) (node (node p1140 p1140) p1143)) (node (node (node p1191 p1191) (node p1191 p1191)) p1142))))) (node (node p1191 p1191) (node (node (node (node (node (node p1191 p1191) (node p1191 p1191)) p1142) (node (node p1140 p1140) p1143)) (node (node (node p1191 p1191) (node p1191 p1191)) p1142)) (node p1140 (node (node (node (node (node p1191 p1191) (node p1191 p1191)) p1142) (node (node p1140 p1140) p1143)) (node (node (node p1191 p1191) (node p1191 p1191)) p1142)))))) (node (node p1191 p1191) (node (node (node (node (node (node p1191 p1191) (node p1191 p1191)) p1142) (node (node p1140 p1140) p1143)) (node (node (node p1191 p1191) (node p1191 p1191)) p1142)) (node p1140 (node (node (node (node (node p1191 p1191) (node p1191 p1191)) p1142) (node (node p1140 p1140) p1143)) (node (node (node p1191 p1191) (node p1191 p1191)) p1142))))))))
        have hn56 : ¬ c1 p1191 (node p1191 (node (node (node (node p1191 p1191) (node (node (node (node (node (node p1191 p1191) (node p1191 p1191)) p1142) (node (node p1140 p1140) p1143)) (node (node (node p1191 p1191) (node p1191 p1191)) p1142)) (node p1140 (node (node (node (node (node p1191 p1191) (node p1191 p1191)) p1142) (node (node p1140 p1140) p1143)) (node (node (node p1191 p1191) (node p1191 p1191)) p1142))))) (node (node p1191 p1191) (node (node (node (node (node (node p1191 p1191) (node p1191 p1191)) p1142) (node (node p1140 p1140) p1143)) (node (node (node p1191 p1191) (node p1191 p1191)) p1142)) (node p1140 (node (node (node (node (node p1191 p1191) (node p1191 p1191)) p1142) (node (node p1140 p1140) p1143)) (node (node (node p1191 p1191) (node p1191 p1191)) p1142)))))) (node (node p1191 p1191) (node (node (node (node (node (node p1191 p1191) (node p1191 p1191)) p1142) (node (node p1140 p1140) p1143)) (node (node (node p1191 p1191) (node p1191 p1191)) p1142)) (node p1140 (node (node (node (node (node p1191 p1191) (node p1191 p1191)) p1142) (node (node p1140 p1140) p1143)) (node (node (node p1191 p1191) (node p1191 p1191)) p1142))))))) := by
          intro h
          obtain ⟨p1201, p1202, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn57 : ¬ c2 p1191 (node p1191 (node (node (node (node p1191 p1191) (node (node (node (node (node (node p1191 p1191) (node p1191 p1191)) p1142) (node (node p1140 p1140) p1143)) (node (node (node p1191 p1191) (node p1191 p1191)) p1142)) (node p1140 (node (node (node (node (node p1191 p1191) (node p1191 p1191)) p1142) (node (node p1140 p1140) p1143)) (node (node (node p1191 p1191) (node p1191 p1191)) p1142))))) (node (node p1191 p1191) (node (node (node (node (node (node p1191 p1191) (node p1191 p1191)) p1142) (node (node p1140 p1140) p1143)) (node (node (node p1191 p1191) (node p1191 p1191)) p1142)) (node p1140 (node (node (node (node (node p1191 p1191) (node p1191 p1191)) p1142) (node (node p1140 p1140) p1143)) (node (node (node p1191 p1191) (node p1191 p1191)) p1142)))))) (node (node p1191 p1191) (node (node (node (node (node (node p1191 p1191) (node p1191 p1191)) p1142) (node (node p1140 p1140) p1143)) (node (node (node p1191 p1191) (node p1191 p1191)) p1142)) (node p1140 (node (node (node (node (node p1191 p1191) (node p1191 p1191)) p1142) (node (node p1140 p1140) p1143)) (node (node (node p1191 p1191) (node p1191 p1191)) p1142))))))) := by
          intro h
          obtain ⟨p1203, p1204, p1205, p1206, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn58 : ¬ c3 p1191 (node p1191 (node (node (node (node p1191 p1191) (node (node (node (node (node (node p1191 p1191) (node p1191 p1191)) p1142) (node (node p1140 p1140) p1143)) (node (node (node p1191 p1191) (node p1191 p1191)) p1142)) (node p1140 (node (node (node (node (node p1191 p1191) (node p1191 p1191)) p1142) (node (node p1140 p1140) p1143)) (node (node (node p1191 p1191) (node p1191 p1191)) p1142))))) (node (node p1191 p1191) (node (node (node (node (node (node p1191 p1191) (node p1191 p1191)) p1142) (node (node p1140 p1140) p1143)) (node (node (node p1191 p1191) (node p1191 p1191)) p1142)) (node p1140 (node (node (node (node (node p1191 p1191) (node p1191 p1191)) p1142) (node (node p1140 p1140) p1143)) (node (node (node p1191 p1191) (node p1191 p1191)) p1142)))))) (node (node p1191 p1191) (node (node (node (node (node (node p1191 p1191) (node p1191 p1191)) p1142) (node (node p1140 p1140) p1143)) (node (node (node p1191 p1191) (node p1191 p1191)) p1142)) (node p1140 (node (node (node (node (node p1191 p1191) (node p1191 p1191)) p1142) (node (node p1140 p1140) p1143)) (node (node (node p1191 p1191) (node p1191 p1191)) p1142))))))) := by
          intro h
          obtain ⟨p1207, p1208, p1209, p1210, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn59 : ¬ c4 p1191 (node p1191 (node (node (node (node p1191 p1191) (node (node (node (node (node (node p1191 p1191) (node p1191 p1191)) p1142) (node (node p1140 p1140) p1143)) (node (node (node p1191 p1191) (node p1191 p1191)) p1142)) (node p1140 (node (node (node (node (node p1191 p1191) (node p1191 p1191)) p1142) (node (node p1140 p1140) p1143)) (node (node (node p1191 p1191) (node p1191 p1191)) p1142))))) (node (node p1191 p1191) (node (node (node (node (node (node p1191 p1191) (node p1191 p1191)) p1142) (node (node p1140 p1140) p1143)) (node (node (node p1191 p1191) (node p1191 p1191)) p1142)) (node p1140 (node (node (node (node (node p1191 p1191) (node p1191 p1191)) p1142) (node (node p1140 p1140) p1143)) (node (node (node p1191 p1191) (node p1191 p1191)) p1142)))))) (node (node p1191 p1191) (node (node (node (node (node (node p1191 p1191) (node p1191 p1191)) p1142) (node (node p1140 p1140) p1143)) (node (node (node p1191 p1191) (node p1191 p1191)) p1142)) (node p1140 (node (node (node (node (node p1191 p1191) (node p1191 p1191)) p1142) (node (node p1140 p1140) p1143)) (node (node (node p1191 p1191) (node p1191 p1191)) p1142))))))) := by
          intro h
          obtain ⟨p1211, p1212, p1213, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn56 hn57 hn58 hn59]
        show (node (node p1191 p1191) (node (node (node (node (node (node p1191 p1191) (node p1191 p1191)) p1142) (node (node p1140 p1140) p1143)) (node (node (node p1191 p1191) (node p1191 p1191)) p1142)) (node p1140 (node (node (node (node (node p1191 p1191) (node p1191 p1191)) p1142) (node (node p1140 p1140) p1143)) (node (node (node p1191 p1191) (node p1191 p1191)) p1142))))) = (op (node p1191 (node p1191 (node (node (node (node p1191 p1191) (node (node (node (node (node (node p1191 p1191) (node p1191 p1191)) p1142) (node (node p1140 p1140) p1143)) (node (node (node p1191 p1191) (node p1191 p1191)) p1142)) (node p1140 (node (node (node (node (node p1191 p1191) (node p1191 p1191)) p1142) (node (node p1140 p1140) p1143)) (node (node (node p1191 p1191) (node p1191 p1191)) p1142))))) (node (node p1191 p1191) (node (node (node (node (node (node p1191 p1191) (node p1191 p1191)) p1142) (node (node p1140 p1140) p1143)) (node (node (node p1191 p1191) (node p1191 p1191)) p1142)) (node p1140 (node (node (node (node (node p1191 p1191) (node p1191 p1191)) p1142) (node (node p1140 p1140) p1143)) (node (node (node p1191 p1191) (node p1191 p1191)) p1142)))))) (node (node p1191 p1191) (node (node (node (node (node (node p1191 p1191) (node p1191 p1191)) p1142) (node (node p1140 p1140) p1143)) (node (node (node p1191 p1191) (node p1191 p1191)) p1142)) (node p1140 (node (node (node (node (node p1191 p1191) (node p1191 p1191)) p1142) (node (node p1140 p1140) p1143)) (node (node (node p1191 p1191) (node p1191 p1191)) p1142)))))))) (node p1191 (node (node (node (node p1191 p1191) (node (node (node (node (node (node p1191 p1191) (node p1191 p1191)) p1142) (node (node p1140 p1140) p1143)) (node (node (node p1191 p1191) (node p1191 p1191)) p1142)) (node p1140 (node (node (node (node (node p1191 p1191) (node p1191 p1191)) p1142) (node (node p1140 p1140) p1143)) (node (node (node p1191 p1191) (node p1191 p1191)) p1142))))) (node (node p1191 p1191) (node (node (node (node (node (node p1191 p1191) (node p1191 p1191)) p1142) (node (node p1140 p1140) p1143)) (node (node (node p1191 p1191) (node p1191 p1191)) p1142)) (node p1140 (node (node (node (node (node p1191 p1191) (node p1191 p1191)) p1142) (node (node p1140 p1140) p1143)) (node (node (node p1191 p1191) (node p1191 p1191)) p1142)))))) (node (node p1191 p1191) (node (node (node (node (node (node p1191 p1191) (node p1191 p1191)) p1142) (node (node p1140 p1140) p1143)) (node (node (node p1191 p1191) (node p1191 p1191)) p1142)) (node p1140 (node (node (node (node (node p1191 p1191) (node p1191 p1191)) p1142) (node (node p1140 p1140) p1143)) (node (node (node p1191 p1191) (node p1191 p1191)) p1142))))))))
        have hy60 : c1 (node p1191 (node p1191 (node (node (node (node p1191 p1191) (node (node (node (node (node (node p1191 p1191) (node p1191 p1191)) p1142) (node (node p1140 p1140) p1143)) (node (node (node p1191 p1191) (node p1191 p1191)) p1142)) (node p1140 (node (node (node (node (node p1191 p1191) (node p1191 p1191)) p1142) (node (node p1140 p1140) p1143)) (node (node (node p1191 p1191) (node p1191 p1191)) p1142))))) (node (node p1191 p1191) (node (node (node (node (node (node p1191 p1191) (node p1191 p1191)) p1142) (node (node p1140 p1140) p1143)) (node (node (node p1191 p1191) (node p1191 p1191)) p1142)) (node p1140 (node (node (node (node (node p1191 p1191) (node p1191 p1191)) p1142) (node (node p1140 p1140) p1143)) (node (node (node p1191 p1191) (node p1191 p1191)) p1142)))))) (node (node p1191 p1191) (node (node (node (node (node (node p1191 p1191) (node p1191 p1191)) p1142) (node (node p1140 p1140) p1143)) (node (node (node p1191 p1191) (node p1191 p1191)) p1142)) (node p1140 (node (node (node (node (node p1191 p1191) (node p1191 p1191)) p1142) (node (node p1140 p1140) p1143)) (node (node (node p1191 p1191) (node p1191 p1191)) p1142)))))))) (node p1191 (node (node (node (node p1191 p1191) (node (node (node (node (node (node p1191 p1191) (node p1191 p1191)) p1142) (node (node p1140 p1140) p1143)) (node (node (node p1191 p1191) (node p1191 p1191)) p1142)) (node p1140 (node (node (node (node (node p1191 p1191) (node p1191 p1191)) p1142) (node (node p1140 p1140) p1143)) (node (node (node p1191 p1191) (node p1191 p1191)) p1142))))) (node (node p1191 p1191) (node (node (node (node (node (node p1191 p1191) (node p1191 p1191)) p1142) (node (node p1140 p1140) p1143)) (node (node (node p1191 p1191) (node p1191 p1191)) p1142)) (node p1140 (node (node (node (node (node p1191 p1191) (node p1191 p1191)) p1142) (node (node p1140 p1140) p1143)) (node (node (node p1191 p1191) (node p1191 p1191)) p1142)))))) (node (node p1191 p1191) (node (node (node (node (node (node p1191 p1191) (node p1191 p1191)) p1142) (node (node p1140 p1140) p1143)) (node (node (node p1191 p1191) (node p1191 p1191)) p1142)) (node p1140 (node (node (node (node (node p1191 p1191) (node p1191 p1191)) p1142) (node (node p1140 p1140) p1143)) (node (node (node p1191 p1191) (node p1191 p1191)) p1142))))))) := c1_intro p1191 (node (node (node (node (node (node p1191 p1191) (node p1191 p1191)) p1142) (node (node p1140 p1140) p1143)) (node (node (node p1191 p1191) (node p1191 p1191)) p1142)) (node p1140 (node (node (node (node (node p1191 p1191) (node p1191 p1191)) p1142) (node (node p1140 p1140) p1143)) (node (node (node p1191 p1191) (node p1191 p1191)) p1142))))
        rw [op_c1 hy60]
        show (node (node p1191 p1191) (node (node (node (node (node (node p1191 p1191) (node p1191 p1191)) p1142) (node (node p1140 p1140) p1143)) (node (node (node p1191 p1191) (node p1191 p1191)) p1142)) (node p1140 (node (node (node (node (node p1191 p1191) (node p1191 p1191)) p1142) (node (node p1140 p1140) p1143)) (node (node (node p1191 p1191) (node p1191 p1191)) p1142))))) = (node (node p1191 p1191) (node (node (node (node (node (node p1191 p1191) (node p1191 p1191)) p1142) (node (node p1140 p1140) p1143)) (node (node (node p1191 p1191) (node p1191 p1191)) p1142)) (node p1140 (node (node (node (node (node p1191 p1191) (node p1191 p1191)) p1142) (node (node p1140 p1140) p1143)) (node (node (node p1191 p1191) (node p1191 p1191)) p1142)))))
        rfl
      · have hn61 : ¬ c3 v1 (node (node v0 v0) (node p1141 (node (node (node (node (node p1141 p1141) p1142) (node (node p1140 p1140) p1143)) (node (node p1141 p1141) p1142)) (node p1140 (node (node (node (node p1141 p1141) p1142) (node (node p1140 p1140) p1143)) (node (node p1141 p1141) p1142)))))) := by
          intro h
          obtain ⟨p1216, p1217, p1218, p1219, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        by_cases hm62 : c4 v1 (node (node v0 v0) (node p1141 (node (node (node (node (node p1141 p1141) p1142) (node (node p1140 p1140) p1143)) (node (node p1141 p1141) p1142)) (node p1140 (node (node (node (node p1141 p1141) p1142) (node (node p1140 p1140) p1143)) (node (node p1141 p1141) p1142))))))
        · obtain ⟨p1220, p1221, p1222, ea62, eb62⟩ := c4_elim hm62
          have e62_0 : (node (node (node (node v0 v0) (node p1141 (node (node (node (node (node p1141 p1141) p1142) (node (node p1140 p1140) p1143)) (node (node p1141 p1141) p1142)) (node p1140 (node (node (node (node p1141 p1141) p1142) (node (node p1140 p1140) p1143)) (node (node p1141 p1141) p1142)))))) (node (node p1221 p1221) p1222)) (node (node v0 v0) (node p1141 (node (node (node (node (node p1141 p1141) p1142) (node (node p1140 p1140) p1143)) (node (node p1141 p1141) p1142)) (node p1140 (node (node (node (node p1141 p1141) p1142) (node (node p1140 p1140) p1143)) (node (node p1141 p1141) p1142))))))) = v1 := by grind
          subst e62_0
          have e62_1 : (node (node v0 v0) (node p1141 (node (node (node (node (node p1141 p1141) p1142) (node (node p1140 p1140) p1143)) (node (node p1141 p1141) p1142)) (node p1140 (node (node (node (node p1141 p1141) p1142) (node (node p1140 p1140) p1143)) (node (node p1141 p1141) p1142)))))) = p1220 := by grind
          subst e62_1
          rw [op_c4 hn54 hm55 hn61 hm62]
          show v0 = (op (op p1221 (node (node (node (node v0 v0) (node p1141 (node (node (node (node (node p1141 p1141) p1142) (node (node p1140 p1140) p1143)) (node (node p1141 p1141) p1142)) (node p1140 (node (node (node (node p1141 p1141) p1142) (node (node p1140 p1140) p1143)) (node (node p1141 p1141) p1142)))))) (node (node p1221 p1221) p1222)) (node (node v0 v0) (node p1141 (node (node (node (node (node p1141 p1141) p1142) (node (node p1140 p1140) p1143)) (node (node p1141 p1141) p1142)) (node p1140 (node (node (node (node p1141 p1141) p1142) (node (node p1140 p1140) p1143)) (node (node p1141 p1141) p1142)))))))) (node (node (node (node v0 v0) (node p1141 (node (node (node (node (node p1141 p1141) p1142) (node (node p1140 p1140) p1143)) (node (node p1141 p1141) p1142)) (node p1140 (node (node (node (node p1141 p1141) p1142) (node (node p1140 p1140) p1143)) (node (node p1141 p1141) p1142)))))) (node (node p1221 p1221) p1222)) (node (node v0 v0) (node p1141 (node (node (node (node (node p1141 p1141) p1142) (node (node p1140 p1140) p1143)) (node (node p1141 p1141) p1142)) (node p1140 (node (node (node (node p1141 p1141) p1142) (node (node p1140 p1140) p1143)) (node (node p1141 p1141) p1142))))))))
          have hn63 : ¬ c1 p1221 (node (node (node (node v0 v0) (node p1141 (node (node (node (node (node p1141 p1141) p1142) (node (node p1140 p1140) p1143)) (node (node p1141 p1141) p1142)) (node p1140 (node (node (node (node p1141 p1141) p1142) (node (node p1140 p1140) p1143)) (node (node p1141 p1141) p1142)))))) (node (node p1221 p1221) p1222)) (node (node v0 v0) (node p1141 (node (node (node (node (node p1141 p1141) p1142) (node (node p1140 p1140) p1143)) (node (node p1141 p1141) p1142)) (node p1140 (node (node (node (node p1141 p1141) p1142) (node (node p1140 p1140) p1143)) (node (node p1141 p1141) p1142))))))) := by
            intro h
            obtain ⟨p1232, p1233, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn64 : ¬ c2 p1221 (node (node (node (node v0 v0) (node p1141 (node (node (node (node (node p1141 p1141) p1142) (node (node p1140 p1140) p1143)) (node (node p1141 p1141) p1142)) (node p1140 (node (node (node (node p1141 p1141) p1142) (node (node p1140 p1140) p1143)) (node (node p1141 p1141) p1142)))))) (node (node p1221 p1221) p1222)) (node (node v0 v0) (node p1141 (node (node (node (node (node p1141 p1141) p1142) (node (node p1140 p1140) p1143)) (node (node p1141 p1141) p1142)) (node p1140 (node (node (node (node p1141 p1141) p1142) (node (node p1140 p1140) p1143)) (node (node p1141 p1141) p1142))))))) := by
            intro h
            obtain ⟨p1234, p1235, p1236, p1237, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn65 : ¬ c3 p1221 (node (node (node (node v0 v0) (node p1141 (node (node (node (node (node p1141 p1141) p1142) (node (node p1140 p1140) p1143)) (node (node p1141 p1141) p1142)) (node p1140 (node (node (node (node p1141 p1141) p1142) (node (node p1140 p1140) p1143)) (node (node p1141 p1141) p1142)))))) (node (node p1221 p1221) p1222)) (node (node v0 v0) (node p1141 (node (node (node (node (node p1141 p1141) p1142) (node (node p1140 p1140) p1143)) (node (node p1141 p1141) p1142)) (node p1140 (node (node (node (node p1141 p1141) p1142) (node (node p1140 p1140) p1143)) (node (node p1141 p1141) p1142))))))) := by
            intro h
            obtain ⟨p1238, p1239, p1240, p1241, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn66 : ¬ c4 p1221 (node (node (node (node v0 v0) (node p1141 (node (node (node (node (node p1141 p1141) p1142) (node (node p1140 p1140) p1143)) (node (node p1141 p1141) p1142)) (node p1140 (node (node (node (node p1141 p1141) p1142) (node (node p1140 p1140) p1143)) (node (node p1141 p1141) p1142)))))) (node (node p1221 p1221) p1222)) (node (node v0 v0) (node p1141 (node (node (node (node (node p1141 p1141) p1142) (node (node p1140 p1140) p1143)) (node (node p1141 p1141) p1142)) (node p1140 (node (node (node (node p1141 p1141) p1142) (node (node p1140 p1140) p1143)) (node (node p1141 p1141) p1142))))))) := by
            intro h
            obtain ⟨p1242, p1243, p1244, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn63 hn64 hn65 hn66]
          show v0 = (op (node p1221 (node (node (node (node v0 v0) (node p1141 (node (node (node (node (node p1141 p1141) p1142) (node (node p1140 p1140) p1143)) (node (node p1141 p1141) p1142)) (node p1140 (node (node (node (node p1141 p1141) p1142) (node (node p1140 p1140) p1143)) (node (node p1141 p1141) p1142)))))) (node (node p1221 p1221) p1222)) (node (node v0 v0) (node p1141 (node (node (node (node (node p1141 p1141) p1142) (node (node p1140 p1140) p1143)) (node (node p1141 p1141) p1142)) (node p1140 (node (node (node (node p1141 p1141) p1142) (node (node p1140 p1140) p1143)) (node (node p1141 p1141) p1142)))))))) (node (node (node (node v0 v0) (node p1141 (node (node (node (node (node p1141 p1141) p1142) (node (node p1140 p1140) p1143)) (node (node p1141 p1141) p1142)) (node p1140 (node (node (node (node p1141 p1141) p1142) (node (node p1140 p1140) p1143)) (node (node p1141 p1141) p1142)))))) (node (node p1221 p1221) p1222)) (node (node v0 v0) (node p1141 (node (node (node (node (node p1141 p1141) p1142) (node (node p1140 p1140) p1143)) (node (node p1141 p1141) p1142)) (node p1140 (node (node (node (node p1141 p1141) p1142) (node (node p1140 p1140) p1143)) (node (node p1141 p1141) p1142))))))))
          have hn67 : ¬ c1 (node p1221 (node (node (node (node v0 v0) (node p1141 (node (node (node (node (node p1141 p1141) p1142) (node (node p1140 p1140) p1143)) (node (node p1141 p1141) p1142)) (node p1140 (node (node (node (node p1141 p1141) p1142) (node (node p1140 p1140) p1143)) (node (node p1141 p1141) p1142)))))) (node (node p1221 p1221) p1222)) (node (node v0 v0) (node p1141 (node (node (node (node (node p1141 p1141) p1142) (node (node p1140 p1140) p1143)) (node (node p1141 p1141) p1142)) (node p1140 (node (node (node (node p1141 p1141) p1142) (node (node p1140 p1140) p1143)) (node (node p1141 p1141) p1142)))))))) (node (node (node (node v0 v0) (node p1141 (node (node (node (node (node p1141 p1141) p1142) (node (node p1140 p1140) p1143)) (node (node p1141 p1141) p1142)) (node p1140 (node (node (node (node p1141 p1141) p1142) (node (node p1140 p1140) p1143)) (node (node p1141 p1141) p1142)))))) (node (node p1221 p1221) p1222)) (node (node v0 v0) (node p1141 (node (node (node (node (node p1141 p1141) p1142) (node (node p1140 p1140) p1143)) (node (node p1141 p1141) p1142)) (node p1140 (node (node (node (node p1141 p1141) p1142) (node (node p1140 p1140) p1143)) (node (node p1141 p1141) p1142))))))) := by
            intro h
            obtain ⟨p1245, p1246, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hy68 : c2 (node p1221 (node (node (node (node v0 v0) (node p1141 (node (node (node (node (node p1141 p1141) p1142) (node (node p1140 p1140) p1143)) (node (node p1141 p1141) p1142)) (node p1140 (node (node (node (node p1141 p1141) p1142) (node (node p1140 p1140) p1143)) (node (node p1141 p1141) p1142)))))) (node (node p1221 p1221) p1222)) (node (node v0 v0) (node p1141 (node (node (node (node (node p1141 p1141) p1142) (node (node p1140 p1140) p1143)) (node (node p1141 p1141) p1142)) (node p1140 (node (node (node (node p1141 p1141) p1142) (node (node p1140 p1140) p1143)) (node (node p1141 p1141) p1142)))))))) (node (node (node (node v0 v0) (node p1141 (node (node (node (node (node p1141 p1141) p1142) (node (node p1140 p1140) p1143)) (node (node p1141 p1141) p1142)) (node p1140 (node (node (node (node p1141 p1141) p1142) (node (node p1140 p1140) p1143)) (node (node p1141 p1141) p1142)))))) (node (node p1221 p1221) p1222)) (node (node v0 v0) (node p1141 (node (node (node (node (node p1141 p1141) p1142) (node (node p1140 p1140) p1143)) (node (node p1141 p1141) p1142)) (node p1140 (node (node (node (node p1141 p1141) p1142) (node (node p1140 p1140) p1143)) (node (node p1141 p1141) p1142))))))) := c2_intro p1221 v0 (node p1141 (node (node (node (node (node p1141 p1141) p1142) (node (node p1140 p1140) p1143)) (node (node p1141 p1141) p1142)) (node p1140 (node (node (node (node p1141 p1141) p1142) (node (node p1140 p1140) p1143)) (node (node p1141 p1141) p1142))))) p1222
          rw [op_c2 hn67 hy68]
          show v0 = v0
          rfl
        · rw [op_free hn54 hm55 hn61 hm62]
          show v0 = (op (op (node v1 (node (node v0 v0) (node p1141 (node (node (node (node (node p1141 p1141) p1142) (node (node p1140 p1140) p1143)) (node (node p1141 p1141) p1142)) (node p1140 (node (node (node (node p1141 p1141) p1142) (node (node p1140 p1140) p1143)) (node (node p1141 p1141) p1142))))))) v1) v1)
          have hn69 : ¬ c1 (node v1 (node (node v0 v0) (node p1141 (node (node (node (node (node p1141 p1141) p1142) (node (node p1140 p1140) p1143)) (node (node p1141 p1141) p1142)) (node p1140 (node (node (node (node p1141 p1141) p1142) (node (node p1140 p1140) p1143)) (node (node p1141 p1141) p1142))))))) v1 := by
            intro h
            obtain ⟨p1251, p1252, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn70 : ¬ c2 (node v1 (node (node v0 v0) (node p1141 (node (node (node (node (node p1141 p1141) p1142) (node (node p1140 p1140) p1143)) (node (node p1141 p1141) p1142)) (node p1140 (node (node (node (node p1141 p1141) p1142) (node (node p1140 p1140) p1143)) (node (node p1141 p1141) p1142))))))) v1 := by
            intro h
            obtain ⟨p1253, p1254, p1255, p1256, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn71 : ¬ c3 (node v1 (node (node v0 v0) (node p1141 (node (node (node (node (node p1141 p1141) p1142) (node (node p1140 p1140) p1143)) (node (node p1141 p1141) p1142)) (node p1140 (node (node (node (node p1141 p1141) p1142) (node (node p1140 p1140) p1143)) (node (node p1141 p1141) p1142))))))) v1 := by
            intro h
            obtain ⟨p1257, p1258, p1259, p1260, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn72 : ¬ c4 (node v1 (node (node v0 v0) (node p1141 (node (node (node (node (node p1141 p1141) p1142) (node (node p1140 p1140) p1143)) (node (node p1141 p1141) p1142)) (node p1140 (node (node (node (node p1141 p1141) p1142) (node (node p1140 p1140) p1143)) (node (node p1141 p1141) p1142))))))) v1 := by
            intro h
            obtain ⟨p1261, p1262, p1263, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn69 hn70 hn71 hn72]
          show v0 = (op (node (node v1 (node (node v0 v0) (node p1141 (node (node (node (node (node p1141 p1141) p1142) (node (node p1140 p1140) p1143)) (node (node p1141 p1141) p1142)) (node p1140 (node (node (node (node p1141 p1141) p1142) (node (node p1140 p1140) p1143)) (node (node p1141 p1141) p1142))))))) v1) v1)
          have hn73 : ¬ c1 (node (node v1 (node (node v0 v0) (node p1141 (node (node (node (node (node p1141 p1141) p1142) (node (node p1140 p1140) p1143)) (node (node p1141 p1141) p1142)) (node p1140 (node (node (node (node p1141 p1141) p1142) (node (node p1140 p1140) p1143)) (node (node p1141 p1141) p1142))))))) v1) v1 := by
            intro h
            obtain ⟨p1264, p1265, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn74 : ¬ c2 (node (node v1 (node (node v0 v0) (node p1141 (node (node (node (node (node p1141 p1141) p1142) (node (node p1140 p1140) p1143)) (node (node p1141 p1141) p1142)) (node p1140 (node (node (node (node p1141 p1141) p1142) (node (node p1140 p1140) p1143)) (node (node p1141 p1141) p1142))))))) v1) v1 := by
            intro h
            obtain ⟨p1266, p1267, p1268, p1269, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn75 : ¬ c3 (node (node v1 (node (node v0 v0) (node p1141 (node (node (node (node (node p1141 p1141) p1142) (node (node p1140 p1140) p1143)) (node (node p1141 p1141) p1142)) (node p1140 (node (node (node (node p1141 p1141) p1142) (node (node p1140 p1140) p1143)) (node (node p1141 p1141) p1142))))))) v1) v1 := by
            intro h
            obtain ⟨p1270, p1271, p1272, p1273, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hy76 : c4 (node (node v1 (node (node v0 v0) (node p1141 (node (node (node (node (node p1141 p1141) p1142) (node (node p1140 p1140) p1143)) (node (node p1141 p1141) p1142)) (node p1140 (node (node (node (node p1141 p1141) p1142) (node (node p1140 p1140) p1143)) (node (node p1141 p1141) p1142))))))) v1) v1 := c4_intro v1 v0 (node p1141 (node (node (node (node (node p1141 p1141) p1142) (node (node p1140 p1140) p1143)) (node (node p1141 p1141) p1142)) (node p1140 (node (node (node (node p1141 p1141) p1142) (node (node p1140 p1140) p1143)) (node (node p1141 p1141) p1142)))))
          rw [op_c4 hn73 hn74 hn75 hy76]
          show v0 = v0
          rfl
    · by_cases hm77 : c3 v2 v3
      · obtain ⟨p1277, p1278, p1279, p1280, ea77, eb77⟩ := c3_elim hm77
        have e77_0 : (node p1277 (node p1278 (node (node p1279 p1279) (node (node p1277 p1277) (node (node p1278 p1278) p1280))))) = v2 := by grind
        subst e77_0
        have e77_1 : (node p1278 (node (node p1279 p1279) (node (node p1277 p1277) (node (node p1278 p1278) p1280)))) = v3 := by grind
        subst e77_1
        rw [op_c3 hm5 hm41 hm77]
        show v0 = (op (op (op v1 (op (node v0 v0) (op p1279 (op (node p1278 (node (node p1279 p1279) (node (node p1277 p1277) (node (node p1278 p1278) p1280)))) (node p1277 (node p1278 (node (node p1279 p1279) (node (node p1277 p1277) (node (node p1278 p1278) p1280))))))))) v1) v1)
        have hn78 : ¬ c1 (node p1278 (node (node p1279 p1279) (node (node p1277 p1277) (node (node p1278 p1278) p1280)))) (node p1277 (node p1278 (node (node p1279 p1279) (node (node p1277 p1277) (node (node p1278 p1278) p1280))))) := by
          intro h
          obtain ⟨p1291, p1292, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn79 : ¬ c2 (node p1278 (node (node p1279 p1279) (node (node p1277 p1277) (node (node p1278 p1278) p1280)))) (node p1277 (node p1278 (node (node p1279 p1279) (node (node p1277 p1277) (node (node p1278 p1278) p1280))))) := by
          intro h
          obtain ⟨p1293, p1294, p1295, p1296, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn80 : ¬ c3 (node p1278 (node (node p1279 p1279) (node (node p1277 p1277) (node (node p1278 p1278) p1280)))) (node p1277 (node p1278 (node (node p1279 p1279) (node (node p1277 p1277) (node (node p1278 p1278) p1280))))) := by
          intro h
          obtain ⟨p1297, p1298, p1299, p1300, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn81 : ¬ c4 (node p1278 (node (node p1279 p1279) (node (node p1277 p1277) (node (node p1278 p1278) p1280)))) (node p1277 (node p1278 (node (node p1279 p1279) (node (node p1277 p1277) (node (node p1278 p1278) p1280))))) := by
          intro h
          obtain ⟨p1301, p1302, p1303, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn78 hn79 hn80 hn81]
        show v0 = (op (op (op v1 (op (node v0 v0) (op p1279 (node (node p1278 (node (node p1279 p1279) (node (node p1277 p1277) (node (node p1278 p1278) p1280)))) (node p1277 (node p1278 (node (node p1279 p1279) (node (node p1277 p1277) (node (node p1278 p1278) p1280))))))))) v1) v1)
        have hn82 : ¬ c1 p1279 (node (node p1278 (node (node p1279 p1279) (node (node p1277 p1277) (node (node p1278 p1278) p1280)))) (node p1277 (node p1278 (node (node p1279 p1279) (node (node p1277 p1277) (node (node p1278 p1278) p1280)))))) := by
          intro h
          obtain ⟨p1304, p1305, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn83 : ¬ c2 p1279 (node (node p1278 (node (node p1279 p1279) (node (node p1277 p1277) (node (node p1278 p1278) p1280)))) (node p1277 (node p1278 (node (node p1279 p1279) (node (node p1277 p1277) (node (node p1278 p1278) p1280)))))) := by
          intro h
          obtain ⟨p1306, p1307, p1308, p1309, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn84 : ¬ c3 p1279 (node (node p1278 (node (node p1279 p1279) (node (node p1277 p1277) (node (node p1278 p1278) p1280)))) (node p1277 (node p1278 (node (node p1279 p1279) (node (node p1277 p1277) (node (node p1278 p1278) p1280)))))) := by
          intro h
          obtain ⟨p1310, p1311, p1312, p1313, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn85 : ¬ c4 p1279 (node (node p1278 (node (node p1279 p1279) (node (node p1277 p1277) (node (node p1278 p1278) p1280)))) (node p1277 (node p1278 (node (node p1279 p1279) (node (node p1277 p1277) (node (node p1278 p1278) p1280)))))) := by
          intro h
          obtain ⟨p1314, p1315, p1316, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn82 hn83 hn84 hn85]
        show v0 = (op (op (op v1 (op (node v0 v0) (node p1279 (node (node p1278 (node (node p1279 p1279) (node (node p1277 p1277) (node (node p1278 p1278) p1280)))) (node p1277 (node p1278 (node (node p1279 p1279) (node (node p1277 p1277) (node (node p1278 p1278) p1280))))))))) v1) v1)
        have hn86 : ¬ c1 (node v0 v0) (node p1279 (node (node p1278 (node (node p1279 p1279) (node (node p1277 p1277) (node (node p1278 p1278) p1280)))) (node p1277 (node p1278 (node (node p1279 p1279) (node (node p1277 p1277) (node (node p1278 p1278) p1280))))))) := by
          intro h
          obtain ⟨p1317, p1318, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn87 : ¬ c2 (node v0 v0) (node p1279 (node (node p1278 (node (node p1279 p1279) (node (node p1277 p1277) (node (node p1278 p1278) p1280)))) (node p1277 (node p1278 (node (node p1279 p1279) (node (node p1277 p1277) (node (node p1278 p1278) p1280))))))) := by
          intro h
          obtain ⟨p1319, p1320, p1321, p1322, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn88 : ¬ c3 (node v0 v0) (node p1279 (node (node p1278 (node (node p1279 p1279) (node (node p1277 p1277) (node (node p1278 p1278) p1280)))) (node p1277 (node p1278 (node (node p1279 p1279) (node (node p1277 p1277) (node (node p1278 p1278) p1280))))))) := by
          intro h
          obtain ⟨p1323, p1324, p1325, p1326, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn89 : ¬ c4 (node v0 v0) (node p1279 (node (node p1278 (node (node p1279 p1279) (node (node p1277 p1277) (node (node p1278 p1278) p1280)))) (node p1277 (node p1278 (node (node p1279 p1279) (node (node p1277 p1277) (node (node p1278 p1278) p1280))))))) := by
          intro h
          obtain ⟨p1327, p1328, p1329, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn86 hn87 hn88 hn89]
        show v0 = (op (op (op v1 (node (node v0 v0) (node p1279 (node (node p1278 (node (node p1279 p1279) (node (node p1277 p1277) (node (node p1278 p1278) p1280)))) (node p1277 (node p1278 (node (node p1279 p1279) (node (node p1277 p1277) (node (node p1278 p1278) p1280))))))))) v1) v1)
        have hn90 : ¬ c1 v1 (node (node v0 v0) (node p1279 (node (node p1278 (node (node p1279 p1279) (node (node p1277 p1277) (node (node p1278 p1278) p1280)))) (node p1277 (node p1278 (node (node p1279 p1279) (node (node p1277 p1277) (node (node p1278 p1278) p1280)))))))) := by
          intro h
          obtain ⟨p1330, p1331, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        by_cases hm91 : c2 v1 (node (node v0 v0) (node p1279 (node (node p1278 (node (node p1279 p1279) (node (node p1277 p1277) (node (node p1278 p1278) p1280)))) (node p1277 (node p1278 (node (node p1279 p1279) (node (node p1277 p1277) (node (node p1278 p1278) p1280))))))))
        · obtain ⟨p1332, p1333, p1334, p1335, ea91, eb91⟩ := c2_elim hm91
          have e91_0 : (node (node p1332 p1332) (node (node p1278 (node (node (node p1332 p1332) (node p1332 p1332)) (node (node p1277 p1277) (node (node p1278 p1278) p1280)))) (node p1277 (node p1278 (node (node (node p1332 p1332) (node p1332 p1332)) (node (node p1277 p1277) (node (node p1278 p1278) p1280))))))) = v0 := by grind
          subst e91_0
          have e91_1 : (node p1332 (node (node (node (node p1332 p1332) (node (node p1278 (node (node (node p1332 p1332) (node p1332 p1332)) (node (node p1277 p1277) (node (node p1278 p1278) p1280)))) (node p1277 (node p1278 (node (node (node p1332 p1332) (node p1332 p1332)) (node (node p1277 p1277) (node (node p1278 p1278) p1280))))))) (node (node p1332 p1332) (node (node p1278 (node (node (node p1332 p1332) (node p1332 p1332)) (node (node p1277 p1277) (node (node p1278 p1278) p1280)))) (node p1277 (node p1278 (node (node (node p1332 p1332) (node p1332 p1332)) (node (node p1277 p1277) (node (node p1278 p1278) p1280)))))))) (node (node p1332 p1332) (node (node p1278 (node (node (node p1332 p1332) (node p1332 p1332)) (node (node p1277 p1277) (node (node p1278 p1278) p1280)))) (node p1277 (node p1278 (node (node (node p1332 p1332) (node p1332 p1332)) (node (node p1277 p1277) (node (node p1278 p1278) p1280))))))))) = v1 := by grind
          subst e91_1
          have e91_2 : (node p1332 p1332) = p1279 := by grind
          subst e91_2
          have e91_3 : p1332 = p1333 := by grind
          subst e91_3
          have e91_4 : (node (node p1278 (node (node (node p1332 p1332) (node p1332 p1332)) (node (node p1277 p1277) (node (node p1278 p1278) p1280)))) (node p1277 (node p1278 (node (node (node p1332 p1332) (node p1332 p1332)) (node (node p1277 p1277) (node (node p1278 p1278) p1280)))))) = p1334 := by grind
          subst e91_4
          have e91_5 : (node (node p1278 (node (node (node p1332 p1332) (node p1332 p1332)) (node (node p1277 p1277) (node (node p1278 p1278) p1280)))) (node p1277 (node p1278 (node (node (node p1332 p1332) (node p1332 p1332)) (node (node p1277 p1277) (node (node p1278 p1278) p1280)))))) = p1335 := by grind
          subst e91_5
          rw [op_c2 hn90 hm91]
          show (node (node p1332 p1332) (node (node p1278 (node (node (node p1332 p1332) (node p1332 p1332)) (node (node p1277 p1277) (node (node p1278 p1278) p1280)))) (node p1277 (node p1278 (node (node (node p1332 p1332) (node p1332 p1332)) (node (node p1277 p1277) (node (node p1278 p1278) p1280))))))) = (op (op p1332 (node p1332 (node (node (node (node p1332 p1332) (node (node p1278 (node (node (node p1332 p1332) (node p1332 p1332)) (node (node p1277 p1277) (node (node p1278 p1278) p1280)))) (node p1277 (node p1278 (node (node (node p1332 p1332) (node p1332 p1332)) (node (node p1277 p1277) (node (node p1278 p1278) p1280))))))) (node (node p1332 p1332) (node (node p1278 (node (node (node p1332 p1332) (node p1332 p1332)) (node (node p1277 p1277) (node (node p1278 p1278) p1280)))) (node p1277 (node p1278 (node (node (node p1332 p1332) (node p1332 p1332)) (node (node p1277 p1277) (node (node p1278 p1278) p1280)))))))) (node (node p1332 p1332) (node (node p1278 (node (node (node p1332 p1332) (node p1332 p1332)) (node (node p1277 p1277) (node (node p1278 p1278) p1280)))) (node p1277 (node p1278 (node (node (node p1332 p1332) (node p1332 p1332)) (node (node p1277 p1277) (node (node p1278 p1278) p1280)))))))))) (node p1332 (node (node (node (node p1332 p1332) (node (node p1278 (node (node (node p1332 p1332) (node p1332 p1332)) (node (node p1277 p1277) (node (node p1278 p1278) p1280)))) (node p1277 (node p1278 (node (node (node p1332 p1332) (node p1332 p1332)) (node (node p1277 p1277) (node (node p1278 p1278) p1280))))))) (node (node p1332 p1332) (node (node p1278 (node (node (node p1332 p1332) (node p1332 p1332)) (node (node p1277 p1277) (node (node p1278 p1278) p1280)))) (node p1277 (node p1278 (node (node (node p1332 p1332) (node p1332 p1332)) (node (node p1277 p1277) (node (node p1278 p1278) p1280)))))))) (node (node p1332 p1332) (node (node p1278 (node (node (node p1332 p1332) (node p1332 p1332)) (node (node p1277 p1277) (node (node p1278 p1278) p1280)))) (node p1277 (node p1278 (node (node (node p1332 p1332) (node p1332 p1332)) (node (node p1277 p1277) (node (node p1278 p1278) p1280))))))))))
          have hn92 : ¬ c1 p1332 (node p1332 (node (node (node (node p1332 p1332) (node (node p1278 (node (node (node p1332 p1332) (node p1332 p1332)) (node (node p1277 p1277) (node (node p1278 p1278) p1280)))) (node p1277 (node p1278 (node (node (node p1332 p1332) (node p1332 p1332)) (node (node p1277 p1277) (node (node p1278 p1278) p1280))))))) (node (node p1332 p1332) (node (node p1278 (node (node (node p1332 p1332) (node p1332 p1332)) (node (node p1277 p1277) (node (node p1278 p1278) p1280)))) (node p1277 (node p1278 (node (node (node p1332 p1332) (node p1332 p1332)) (node (node p1277 p1277) (node (node p1278 p1278) p1280)))))))) (node (node p1332 p1332) (node (node p1278 (node (node (node p1332 p1332) (node p1332 p1332)) (node (node p1277 p1277) (node (node p1278 p1278) p1280)))) (node p1277 (node p1278 (node (node (node p1332 p1332) (node p1332 p1332)) (node (node p1277 p1277) (node (node p1278 p1278) p1280))))))))) := by
            intro h
            obtain ⟨p1346, p1347, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn93 : ¬ c2 p1332 (node p1332 (node (node (node (node p1332 p1332) (node (node p1278 (node (node (node p1332 p1332) (node p1332 p1332)) (node (node p1277 p1277) (node (node p1278 p1278) p1280)))) (node p1277 (node p1278 (node (node (node p1332 p1332) (node p1332 p1332)) (node (node p1277 p1277) (node (node p1278 p1278) p1280))))))) (node (node p1332 p1332) (node (node p1278 (node (node (node p1332 p1332) (node p1332 p1332)) (node (node p1277 p1277) (node (node p1278 p1278) p1280)))) (node p1277 (node p1278 (node (node (node p1332 p1332) (node p1332 p1332)) (node (node p1277 p1277) (node (node p1278 p1278) p1280)))))))) (node (node p1332 p1332) (node (node p1278 (node (node (node p1332 p1332) (node p1332 p1332)) (node (node p1277 p1277) (node (node p1278 p1278) p1280)))) (node p1277 (node p1278 (node (node (node p1332 p1332) (node p1332 p1332)) (node (node p1277 p1277) (node (node p1278 p1278) p1280))))))))) := by
            intro h
            obtain ⟨p1348, p1349, p1350, p1351, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn94 : ¬ c3 p1332 (node p1332 (node (node (node (node p1332 p1332) (node (node p1278 (node (node (node p1332 p1332) (node p1332 p1332)) (node (node p1277 p1277) (node (node p1278 p1278) p1280)))) (node p1277 (node p1278 (node (node (node p1332 p1332) (node p1332 p1332)) (node (node p1277 p1277) (node (node p1278 p1278) p1280))))))) (node (node p1332 p1332) (node (node p1278 (node (node (node p1332 p1332) (node p1332 p1332)) (node (node p1277 p1277) (node (node p1278 p1278) p1280)))) (node p1277 (node p1278 (node (node (node p1332 p1332) (node p1332 p1332)) (node (node p1277 p1277) (node (node p1278 p1278) p1280)))))))) (node (node p1332 p1332) (node (node p1278 (node (node (node p1332 p1332) (node p1332 p1332)) (node (node p1277 p1277) (node (node p1278 p1278) p1280)))) (node p1277 (node p1278 (node (node (node p1332 p1332) (node p1332 p1332)) (node (node p1277 p1277) (node (node p1278 p1278) p1280))))))))) := by
            intro h
            obtain ⟨p1352, p1353, p1354, p1355, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn95 : ¬ c4 p1332 (node p1332 (node (node (node (node p1332 p1332) (node (node p1278 (node (node (node p1332 p1332) (node p1332 p1332)) (node (node p1277 p1277) (node (node p1278 p1278) p1280)))) (node p1277 (node p1278 (node (node (node p1332 p1332) (node p1332 p1332)) (node (node p1277 p1277) (node (node p1278 p1278) p1280))))))) (node (node p1332 p1332) (node (node p1278 (node (node (node p1332 p1332) (node p1332 p1332)) (node (node p1277 p1277) (node (node p1278 p1278) p1280)))) (node p1277 (node p1278 (node (node (node p1332 p1332) (node p1332 p1332)) (node (node p1277 p1277) (node (node p1278 p1278) p1280)))))))) (node (node p1332 p1332) (node (node p1278 (node (node (node p1332 p1332) (node p1332 p1332)) (node (node p1277 p1277) (node (node p1278 p1278) p1280)))) (node p1277 (node p1278 (node (node (node p1332 p1332) (node p1332 p1332)) (node (node p1277 p1277) (node (node p1278 p1278) p1280))))))))) := by
            intro h
            obtain ⟨p1356, p1357, p1358, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn92 hn93 hn94 hn95]
          show (node (node p1332 p1332) (node (node p1278 (node (node (node p1332 p1332) (node p1332 p1332)) (node (node p1277 p1277) (node (node p1278 p1278) p1280)))) (node p1277 (node p1278 (node (node (node p1332 p1332) (node p1332 p1332)) (node (node p1277 p1277) (node (node p1278 p1278) p1280))))))) = (op (node p1332 (node p1332 (node (node (node (node p1332 p1332) (node (node p1278 (node (node (node p1332 p1332) (node p1332 p1332)) (node (node p1277 p1277) (node (node p1278 p1278) p1280)))) (node p1277 (node p1278 (node (node (node p1332 p1332) (node p1332 p1332)) (node (node p1277 p1277) (node (node p1278 p1278) p1280))))))) (node (node p1332 p1332) (node (node p1278 (node (node (node p1332 p1332) (node p1332 p1332)) (node (node p1277 p1277) (node (node p1278 p1278) p1280)))) (node p1277 (node p1278 (node (node (node p1332 p1332) (node p1332 p1332)) (node (node p1277 p1277) (node (node p1278 p1278) p1280)))))))) (node (node p1332 p1332) (node (node p1278 (node (node (node p1332 p1332) (node p1332 p1332)) (node (node p1277 p1277) (node (node p1278 p1278) p1280)))) (node p1277 (node p1278 (node (node (node p1332 p1332) (node p1332 p1332)) (node (node p1277 p1277) (node (node p1278 p1278) p1280)))))))))) (node p1332 (node (node (node (node p1332 p1332) (node (node p1278 (node (node (node p1332 p1332) (node p1332 p1332)) (node (node p1277 p1277) (node (node p1278 p1278) p1280)))) (node p1277 (node p1278 (node (node (node p1332 p1332) (node p1332 p1332)) (node (node p1277 p1277) (node (node p1278 p1278) p1280))))))) (node (node p1332 p1332) (node (node p1278 (node (node (node p1332 p1332) (node p1332 p1332)) (node (node p1277 p1277) (node (node p1278 p1278) p1280)))) (node p1277 (node p1278 (node (node (node p1332 p1332) (node p1332 p1332)) (node (node p1277 p1277) (node (node p1278 p1278) p1280)))))))) (node (node p1332 p1332) (node (node p1278 (node (node (node p1332 p1332) (node p1332 p1332)) (node (node p1277 p1277) (node (node p1278 p1278) p1280)))) (node p1277 (node p1278 (node (node (node p1332 p1332) (node p1332 p1332)) (node (node p1277 p1277) (node (node p1278 p1278) p1280))))))))))
          have hy96 : c1 (node p1332 (node p1332 (node (node (node (node p1332 p1332) (node (node p1278 (node (node (node p1332 p1332) (node p1332 p1332)) (node (node p1277 p1277) (node (node p1278 p1278) p1280)))) (node p1277 (node p1278 (node (node (node p1332 p1332) (node p1332 p1332)) (node (node p1277 p1277) (node (node p1278 p1278) p1280))))))) (node (node p1332 p1332) (node (node p1278 (node (node (node p1332 p1332) (node p1332 p1332)) (node (node p1277 p1277) (node (node p1278 p1278) p1280)))) (node p1277 (node p1278 (node (node (node p1332 p1332) (node p1332 p1332)) (node (node p1277 p1277) (node (node p1278 p1278) p1280)))))))) (node (node p1332 p1332) (node (node p1278 (node (node (node p1332 p1332) (node p1332 p1332)) (node (node p1277 p1277) (node (node p1278 p1278) p1280)))) (node p1277 (node p1278 (node (node (node p1332 p1332) (node p1332 p1332)) (node (node p1277 p1277) (node (node p1278 p1278) p1280)))))))))) (node p1332 (node (node (node (node p1332 p1332) (node (node p1278 (node (node (node p1332 p1332) (node p1332 p1332)) (node (node p1277 p1277) (node (node p1278 p1278) p1280)))) (node p1277 (node p1278 (node (node (node p1332 p1332) (node p1332 p1332)) (node (node p1277 p1277) (node (node p1278 p1278) p1280))))))) (node (node p1332 p1332) (node (node p1278 (node (node (node p1332 p1332) (node p1332 p1332)) (node (node p1277 p1277) (node (node p1278 p1278) p1280)))) (node p1277 (node p1278 (node (node (node p1332 p1332) (node p1332 p1332)) (node (node p1277 p1277) (node (node p1278 p1278) p1280)))))))) (node (node p1332 p1332) (node (node p1278 (node (node (node p1332 p1332) (node p1332 p1332)) (node (node p1277 p1277) (node (node p1278 p1278) p1280)))) (node p1277 (node p1278 (node (node (node p1332 p1332) (node p1332 p1332)) (node (node p1277 p1277) (node (node p1278 p1278) p1280))))))))) := c1_intro p1332 (node (node p1278 (node (node (node p1332 p1332) (node p1332 p1332)) (node (node p1277 p1277) (node (node p1278 p1278) p1280)))) (node p1277 (node p1278 (node (node (node p1332 p1332) (node p1332 p1332)) (node (node p1277 p1277) (node (node p1278 p1278) p1280))))))
          rw [op_c1 hy96]
          show (node (node p1332 p1332) (node (node p1278 (node (node (node p1332 p1332) (node p1332 p1332)) (node (node p1277 p1277) (node (node p1278 p1278) p1280)))) (node p1277 (node p1278 (node (node (node p1332 p1332) (node p1332 p1332)) (node (node p1277 p1277) (node (node p1278 p1278) p1280))))))) = (node (node p1332 p1332) (node (node p1278 (node (node (node p1332 p1332) (node p1332 p1332)) (node (node p1277 p1277) (node (node p1278 p1278) p1280)))) (node p1277 (node p1278 (node (node (node p1332 p1332) (node p1332 p1332)) (node (node p1277 p1277) (node (node p1278 p1278) p1280)))))))
          rfl
        · have hn97 : ¬ c3 v1 (node (node v0 v0) (node p1279 (node (node p1278 (node (node p1279 p1279) (node (node p1277 p1277) (node (node p1278 p1278) p1280)))) (node p1277 (node p1278 (node (node p1279 p1279) (node (node p1277 p1277) (node (node p1278 p1278) p1280)))))))) := by
            intro h
            obtain ⟨p1361, p1362, p1363, p1364, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          by_cases hm98 : c4 v1 (node (node v0 v0) (node p1279 (node (node p1278 (node (node p1279 p1279) (node (node p1277 p1277) (node (node p1278 p1278) p1280)))) (node p1277 (node p1278 (node (node p1279 p1279) (node (node p1277 p1277) (node (node p1278 p1278) p1280))))))))
          · obtain ⟨p1365, p1366, p1367, ea98, eb98⟩ := c4_elim hm98
            have e98_0 : (node (node (node (node v0 v0) (node p1279 (node (node p1278 (node (node p1279 p1279) (node (node p1277 p1277) (node (node p1278 p1278) p1280)))) (node p1277 (node p1278 (node (node p1279 p1279) (node (node p1277 p1277) (node (node p1278 p1278) p1280)))))))) (node (node p1366 p1366) p1367)) (node (node v0 v0) (node p1279 (node (node p1278 (node (node p1279 p1279) (node (node p1277 p1277) (node (node p1278 p1278) p1280)))) (node p1277 (node p1278 (node (node p1279 p1279) (node (node p1277 p1277) (node (node p1278 p1278) p1280))))))))) = v1 := by grind
            subst e98_0
            have e98_1 : (node (node v0 v0) (node p1279 (node (node p1278 (node (node p1279 p1279) (node (node p1277 p1277) (node (node p1278 p1278) p1280)))) (node p1277 (node p1278 (node (node p1279 p1279) (node (node p1277 p1277) (node (node p1278 p1278) p1280)))))))) = p1365 := by grind
            subst e98_1
            rw [op_c4 hn90 hm91 hn97 hm98]
            show v0 = (op (op p1366 (node (node (node (node v0 v0) (node p1279 (node (node p1278 (node (node p1279 p1279) (node (node p1277 p1277) (node (node p1278 p1278) p1280)))) (node p1277 (node p1278 (node (node p1279 p1279) (node (node p1277 p1277) (node (node p1278 p1278) p1280)))))))) (node (node p1366 p1366) p1367)) (node (node v0 v0) (node p1279 (node (node p1278 (node (node p1279 p1279) (node (node p1277 p1277) (node (node p1278 p1278) p1280)))) (node p1277 (node p1278 (node (node p1279 p1279) (node (node p1277 p1277) (node (node p1278 p1278) p1280)))))))))) (node (node (node (node v0 v0) (node p1279 (node (node p1278 (node (node p1279 p1279) (node (node p1277 p1277) (node (node p1278 p1278) p1280)))) (node p1277 (node p1278 (node (node p1279 p1279) (node (node p1277 p1277) (node (node p1278 p1278) p1280)))))))) (node (node p1366 p1366) p1367)) (node (node v0 v0) (node p1279 (node (node p1278 (node (node p1279 p1279) (node (node p1277 p1277) (node (node p1278 p1278) p1280)))) (node p1277 (node p1278 (node (node p1279 p1279) (node (node p1277 p1277) (node (node p1278 p1278) p1280))))))))))
            have hn99 : ¬ c1 p1366 (node (node (node (node v0 v0) (node p1279 (node (node p1278 (node (node p1279 p1279) (node (node p1277 p1277) (node (node p1278 p1278) p1280)))) (node p1277 (node p1278 (node (node p1279 p1279) (node (node p1277 p1277) (node (node p1278 p1278) p1280)))))))) (node (node p1366 p1366) p1367)) (node (node v0 v0) (node p1279 (node (node p1278 (node (node p1279 p1279) (node (node p1277 p1277) (node (node p1278 p1278) p1280)))) (node p1277 (node p1278 (node (node p1279 p1279) (node (node p1277 p1277) (node (node p1278 p1278) p1280))))))))) := by
              intro h
              obtain ⟨p1381, p1382, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn100 : ¬ c2 p1366 (node (node (node (node v0 v0) (node p1279 (node (node p1278 (node (node p1279 p1279) (node (node p1277 p1277) (node (node p1278 p1278) p1280)))) (node p1277 (node p1278 (node (node p1279 p1279) (node (node p1277 p1277) (node (node p1278 p1278) p1280)))))))) (node (node p1366 p1366) p1367)) (node (node v0 v0) (node p1279 (node (node p1278 (node (node p1279 p1279) (node (node p1277 p1277) (node (node p1278 p1278) p1280)))) (node p1277 (node p1278 (node (node p1279 p1279) (node (node p1277 p1277) (node (node p1278 p1278) p1280))))))))) := by
              intro h
              obtain ⟨p1383, p1384, p1385, p1386, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn101 : ¬ c3 p1366 (node (node (node (node v0 v0) (node p1279 (node (node p1278 (node (node p1279 p1279) (node (node p1277 p1277) (node (node p1278 p1278) p1280)))) (node p1277 (node p1278 (node (node p1279 p1279) (node (node p1277 p1277) (node (node p1278 p1278) p1280)))))))) (node (node p1366 p1366) p1367)) (node (node v0 v0) (node p1279 (node (node p1278 (node (node p1279 p1279) (node (node p1277 p1277) (node (node p1278 p1278) p1280)))) (node p1277 (node p1278 (node (node p1279 p1279) (node (node p1277 p1277) (node (node p1278 p1278) p1280))))))))) := by
              intro h
              obtain ⟨p1387, p1388, p1389, p1390, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn102 : ¬ c4 p1366 (node (node (node (node v0 v0) (node p1279 (node (node p1278 (node (node p1279 p1279) (node (node p1277 p1277) (node (node p1278 p1278) p1280)))) (node p1277 (node p1278 (node (node p1279 p1279) (node (node p1277 p1277) (node (node p1278 p1278) p1280)))))))) (node (node p1366 p1366) p1367)) (node (node v0 v0) (node p1279 (node (node p1278 (node (node p1279 p1279) (node (node p1277 p1277) (node (node p1278 p1278) p1280)))) (node p1277 (node p1278 (node (node p1279 p1279) (node (node p1277 p1277) (node (node p1278 p1278) p1280))))))))) := by
              intro h
              obtain ⟨p1391, p1392, p1393, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn99 hn100 hn101 hn102]
            show v0 = (op (node p1366 (node (node (node (node v0 v0) (node p1279 (node (node p1278 (node (node p1279 p1279) (node (node p1277 p1277) (node (node p1278 p1278) p1280)))) (node p1277 (node p1278 (node (node p1279 p1279) (node (node p1277 p1277) (node (node p1278 p1278) p1280)))))))) (node (node p1366 p1366) p1367)) (node (node v0 v0) (node p1279 (node (node p1278 (node (node p1279 p1279) (node (node p1277 p1277) (node (node p1278 p1278) p1280)))) (node p1277 (node p1278 (node (node p1279 p1279) (node (node p1277 p1277) (node (node p1278 p1278) p1280)))))))))) (node (node (node (node v0 v0) (node p1279 (node (node p1278 (node (node p1279 p1279) (node (node p1277 p1277) (node (node p1278 p1278) p1280)))) (node p1277 (node p1278 (node (node p1279 p1279) (node (node p1277 p1277) (node (node p1278 p1278) p1280)))))))) (node (node p1366 p1366) p1367)) (node (node v0 v0) (node p1279 (node (node p1278 (node (node p1279 p1279) (node (node p1277 p1277) (node (node p1278 p1278) p1280)))) (node p1277 (node p1278 (node (node p1279 p1279) (node (node p1277 p1277) (node (node p1278 p1278) p1280))))))))))
            have hn103 : ¬ c1 (node p1366 (node (node (node (node v0 v0) (node p1279 (node (node p1278 (node (node p1279 p1279) (node (node p1277 p1277) (node (node p1278 p1278) p1280)))) (node p1277 (node p1278 (node (node p1279 p1279) (node (node p1277 p1277) (node (node p1278 p1278) p1280)))))))) (node (node p1366 p1366) p1367)) (node (node v0 v0) (node p1279 (node (node p1278 (node (node p1279 p1279) (node (node p1277 p1277) (node (node p1278 p1278) p1280)))) (node p1277 (node p1278 (node (node p1279 p1279) (node (node p1277 p1277) (node (node p1278 p1278) p1280)))))))))) (node (node (node (node v0 v0) (node p1279 (node (node p1278 (node (node p1279 p1279) (node (node p1277 p1277) (node (node p1278 p1278) p1280)))) (node p1277 (node p1278 (node (node p1279 p1279) (node (node p1277 p1277) (node (node p1278 p1278) p1280)))))))) (node (node p1366 p1366) p1367)) (node (node v0 v0) (node p1279 (node (node p1278 (node (node p1279 p1279) (node (node p1277 p1277) (node (node p1278 p1278) p1280)))) (node p1277 (node p1278 (node (node p1279 p1279) (node (node p1277 p1277) (node (node p1278 p1278) p1280))))))))) := by
              intro h
              obtain ⟨p1394, p1395, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hy104 : c2 (node p1366 (node (node (node (node v0 v0) (node p1279 (node (node p1278 (node (node p1279 p1279) (node (node p1277 p1277) (node (node p1278 p1278) p1280)))) (node p1277 (node p1278 (node (node p1279 p1279) (node (node p1277 p1277) (node (node p1278 p1278) p1280)))))))) (node (node p1366 p1366) p1367)) (node (node v0 v0) (node p1279 (node (node p1278 (node (node p1279 p1279) (node (node p1277 p1277) (node (node p1278 p1278) p1280)))) (node p1277 (node p1278 (node (node p1279 p1279) (node (node p1277 p1277) (node (node p1278 p1278) p1280)))))))))) (node (node (node (node v0 v0) (node p1279 (node (node p1278 (node (node p1279 p1279) (node (node p1277 p1277) (node (node p1278 p1278) p1280)))) (node p1277 (node p1278 (node (node p1279 p1279) (node (node p1277 p1277) (node (node p1278 p1278) p1280)))))))) (node (node p1366 p1366) p1367)) (node (node v0 v0) (node p1279 (node (node p1278 (node (node p1279 p1279) (node (node p1277 p1277) (node (node p1278 p1278) p1280)))) (node p1277 (node p1278 (node (node p1279 p1279) (node (node p1277 p1277) (node (node p1278 p1278) p1280))))))))) := c2_intro p1366 v0 (node p1279 (node (node p1278 (node (node p1279 p1279) (node (node p1277 p1277) (node (node p1278 p1278) p1280)))) (node p1277 (node p1278 (node (node p1279 p1279) (node (node p1277 p1277) (node (node p1278 p1278) p1280))))))) p1367
            rw [op_c2 hn103 hy104]
            show v0 = v0
            rfl
          · rw [op_free hn90 hm91 hn97 hm98]
            show v0 = (op (op (node v1 (node (node v0 v0) (node p1279 (node (node p1278 (node (node p1279 p1279) (node (node p1277 p1277) (node (node p1278 p1278) p1280)))) (node p1277 (node p1278 (node (node p1279 p1279) (node (node p1277 p1277) (node (node p1278 p1278) p1280))))))))) v1) v1)
            have hn105 : ¬ c1 (node v1 (node (node v0 v0) (node p1279 (node (node p1278 (node (node p1279 p1279) (node (node p1277 p1277) (node (node p1278 p1278) p1280)))) (node p1277 (node p1278 (node (node p1279 p1279) (node (node p1277 p1277) (node (node p1278 p1278) p1280))))))))) v1 := by
              intro h
              obtain ⟨p1400, p1401, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn106 : ¬ c2 (node v1 (node (node v0 v0) (node p1279 (node (node p1278 (node (node p1279 p1279) (node (node p1277 p1277) (node (node p1278 p1278) p1280)))) (node p1277 (node p1278 (node (node p1279 p1279) (node (node p1277 p1277) (node (node p1278 p1278) p1280))))))))) v1 := by
              intro h
              obtain ⟨p1402, p1403, p1404, p1405, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn107 : ¬ c3 (node v1 (node (node v0 v0) (node p1279 (node (node p1278 (node (node p1279 p1279) (node (node p1277 p1277) (node (node p1278 p1278) p1280)))) (node p1277 (node p1278 (node (node p1279 p1279) (node (node p1277 p1277) (node (node p1278 p1278) p1280))))))))) v1 := by
              intro h
              obtain ⟨p1406, p1407, p1408, p1409, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn108 : ¬ c4 (node v1 (node (node v0 v0) (node p1279 (node (node p1278 (node (node p1279 p1279) (node (node p1277 p1277) (node (node p1278 p1278) p1280)))) (node p1277 (node p1278 (node (node p1279 p1279) (node (node p1277 p1277) (node (node p1278 p1278) p1280))))))))) v1 := by
              intro h
              obtain ⟨p1410, p1411, p1412, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn105 hn106 hn107 hn108]
            show v0 = (op (node (node v1 (node (node v0 v0) (node p1279 (node (node p1278 (node (node p1279 p1279) (node (node p1277 p1277) (node (node p1278 p1278) p1280)))) (node p1277 (node p1278 (node (node p1279 p1279) (node (node p1277 p1277) (node (node p1278 p1278) p1280))))))))) v1) v1)
            have hn109 : ¬ c1 (node (node v1 (node (node v0 v0) (node p1279 (node (node p1278 (node (node p1279 p1279) (node (node p1277 p1277) (node (node p1278 p1278) p1280)))) (node p1277 (node p1278 (node (node p1279 p1279) (node (node p1277 p1277) (node (node p1278 p1278) p1280))))))))) v1) v1 := by
              intro h
              obtain ⟨p1413, p1414, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn110 : ¬ c2 (node (node v1 (node (node v0 v0) (node p1279 (node (node p1278 (node (node p1279 p1279) (node (node p1277 p1277) (node (node p1278 p1278) p1280)))) (node p1277 (node p1278 (node (node p1279 p1279) (node (node p1277 p1277) (node (node p1278 p1278) p1280))))))))) v1) v1 := by
              intro h
              obtain ⟨p1415, p1416, p1417, p1418, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn111 : ¬ c3 (node (node v1 (node (node v0 v0) (node p1279 (node (node p1278 (node (node p1279 p1279) (node (node p1277 p1277) (node (node p1278 p1278) p1280)))) (node p1277 (node p1278 (node (node p1279 p1279) (node (node p1277 p1277) (node (node p1278 p1278) p1280))))))))) v1) v1 := by
              intro h
              obtain ⟨p1419, p1420, p1421, p1422, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hy112 : c4 (node (node v1 (node (node v0 v0) (node p1279 (node (node p1278 (node (node p1279 p1279) (node (node p1277 p1277) (node (node p1278 p1278) p1280)))) (node p1277 (node p1278 (node (node p1279 p1279) (node (node p1277 p1277) (node (node p1278 p1278) p1280))))))))) v1) v1 := c4_intro v1 v0 (node p1279 (node (node p1278 (node (node p1279 p1279) (node (node p1277 p1277) (node (node p1278 p1278) p1280)))) (node p1277 (node p1278 (node (node p1279 p1279) (node (node p1277 p1277) (node (node p1278 p1278) p1280)))))))
            rw [op_c4 hn109 hn110 hn111 hy112]
            show v0 = v0
            rfl
      · by_cases hm113 : c4 v2 v3
        · obtain ⟨p1426, p1427, p1428, ea113, eb113⟩ := c4_elim hm113
          have e113_0 : (node (node v3 (node (node p1427 p1427) p1428)) v3) = v2 := by grind
          subst e113_0
          have e113_1 : v3 = p1426 := by grind
          subst e113_1
          rw [op_c4 hm5 hm41 hm77 hm113]
          show v0 = (op (op (op v1 (op (node v0 v0) (op p1427 (op v3 (node (node v3 (node (node p1427 p1427) p1428)) v3))))) v1) v1)
          have hn114 : ¬ c1 v3 (node (node v3 (node (node p1427 p1427) p1428)) v3) := by
            intro h
            obtain ⟨p1442, p1443, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn115 : ¬ c2 v3 (node (node v3 (node (node p1427 p1427) p1428)) v3) := by
            intro h
            obtain ⟨p1444, p1445, p1446, p1447, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn116 : ¬ c3 v3 (node (node v3 (node (node p1427 p1427) p1428)) v3) := by
            intro h
            obtain ⟨p1448, p1449, p1450, p1451, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn117 : ¬ c4 v3 (node (node v3 (node (node p1427 p1427) p1428)) v3) := by
            intro h
            obtain ⟨p1452, p1453, p1454, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn114 hn115 hn116 hn117]
          show v0 = (op (op (op v1 (op (node v0 v0) (op p1427 (node v3 (node (node v3 (node (node p1427 p1427) p1428)) v3))))) v1) v1)
          have hn118 : ¬ c1 p1427 (node v3 (node (node v3 (node (node p1427 p1427) p1428)) v3)) := by
            intro h
            obtain ⟨p1455, p1456, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn119 : ¬ c2 p1427 (node v3 (node (node v3 (node (node p1427 p1427) p1428)) v3)) := by
            intro h
            obtain ⟨p1457, p1458, p1459, p1460, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn120 : ¬ c3 p1427 (node v3 (node (node v3 (node (node p1427 p1427) p1428)) v3)) := by
            intro h
            obtain ⟨p1461, p1462, p1463, p1464, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn121 : ¬ c4 p1427 (node v3 (node (node v3 (node (node p1427 p1427) p1428)) v3)) := by
            intro h
            obtain ⟨p1465, p1466, p1467, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn118 hn119 hn120 hn121]
          show v0 = (op (op (op v1 (op (node v0 v0) (node p1427 (node v3 (node (node v3 (node (node p1427 p1427) p1428)) v3))))) v1) v1)
          have hn122 : ¬ c1 (node v0 v0) (node p1427 (node v3 (node (node v3 (node (node p1427 p1427) p1428)) v3))) := by
            intro h
            obtain ⟨p1468, p1469, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn123 : ¬ c2 (node v0 v0) (node p1427 (node v3 (node (node v3 (node (node p1427 p1427) p1428)) v3))) := by
            intro h
            obtain ⟨p1470, p1471, p1472, p1473, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn124 : ¬ c3 (node v0 v0) (node p1427 (node v3 (node (node v3 (node (node p1427 p1427) p1428)) v3))) := by
            intro h
            obtain ⟨p1474, p1475, p1476, p1477, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn125 : ¬ c4 (node v0 v0) (node p1427 (node v3 (node (node v3 (node (node p1427 p1427) p1428)) v3))) := by
            intro h
            obtain ⟨p1478, p1479, p1480, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn122 hn123 hn124 hn125]
          show v0 = (op (op (op v1 (node (node v0 v0) (node p1427 (node v3 (node (node v3 (node (node p1427 p1427) p1428)) v3))))) v1) v1)
          have hn126 : ¬ c1 v1 (node (node v0 v0) (node p1427 (node v3 (node (node v3 (node (node p1427 p1427) p1428)) v3)))) := by
            intro h
            obtain ⟨p1481, p1482, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          by_cases hm127 : c2 v1 (node (node v0 v0) (node p1427 (node v3 (node (node v3 (node (node p1427 p1427) p1428)) v3))))
          · obtain ⟨p1483, p1484, p1485, p1486, ea127, eb127⟩ := c2_elim hm127
            have e127_0 : (node (node p1483 p1483) (node v3 (node (node v3 (node (node (node p1483 p1483) (node p1483 p1483)) p1428)) v3))) = v0 := by grind
            subst e127_0
            have e127_1 : (node p1483 (node (node (node (node p1483 p1483) (node v3 (node (node v3 (node (node (node p1483 p1483) (node p1483 p1483)) p1428)) v3))) (node (node p1483 p1483) (node v3 (node (node v3 (node (node (node p1483 p1483) (node p1483 p1483)) p1428)) v3)))) (node (node p1483 p1483) (node v3 (node (node v3 (node (node (node p1483 p1483) (node p1483 p1483)) p1428)) v3))))) = v1 := by grind
            subst e127_1
            have e127_2 : (node p1483 p1483) = p1427 := by grind
            subst e127_2
            have e127_3 : p1483 = p1484 := by grind
            subst e127_3
            have e127_4 : (node v3 (node (node v3 (node (node (node p1483 p1483) (node p1483 p1483)) p1428)) v3)) = p1485 := by grind
            subst e127_4
            have e127_5 : (node v3 (node (node v3 (node (node (node p1483 p1483) (node p1483 p1483)) p1428)) v3)) = p1486 := by grind
            subst e127_5
            rw [op_c2 hn126 hm127]
            show (node (node p1483 p1483) (node v3 (node (node v3 (node (node (node p1483 p1483) (node p1483 p1483)) p1428)) v3))) = (op (op p1483 (node p1483 (node (node (node (node p1483 p1483) (node v3 (node (node v3 (node (node (node p1483 p1483) (node p1483 p1483)) p1428)) v3))) (node (node p1483 p1483) (node v3 (node (node v3 (node (node (node p1483 p1483) (node p1483 p1483)) p1428)) v3)))) (node (node p1483 p1483) (node v3 (node (node v3 (node (node (node p1483 p1483) (node p1483 p1483)) p1428)) v3)))))) (node p1483 (node (node (node (node p1483 p1483) (node v3 (node (node v3 (node (node (node p1483 p1483) (node p1483 p1483)) p1428)) v3))) (node (node p1483 p1483) (node v3 (node (node v3 (node (node (node p1483 p1483) (node p1483 p1483)) p1428)) v3)))) (node (node p1483 p1483) (node v3 (node (node v3 (node (node (node p1483 p1483) (node p1483 p1483)) p1428)) v3))))))
            have hn128 : ¬ c1 p1483 (node p1483 (node (node (node (node p1483 p1483) (node v3 (node (node v3 (node (node (node p1483 p1483) (node p1483 p1483)) p1428)) v3))) (node (node p1483 p1483) (node v3 (node (node v3 (node (node (node p1483 p1483) (node p1483 p1483)) p1428)) v3)))) (node (node p1483 p1483) (node v3 (node (node v3 (node (node (node p1483 p1483) (node p1483 p1483)) p1428)) v3))))) := by
              intro h
              obtain ⟨p1501, p1502, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn129 : ¬ c2 p1483 (node p1483 (node (node (node (node p1483 p1483) (node v3 (node (node v3 (node (node (node p1483 p1483) (node p1483 p1483)) p1428)) v3))) (node (node p1483 p1483) (node v3 (node (node v3 (node (node (node p1483 p1483) (node p1483 p1483)) p1428)) v3)))) (node (node p1483 p1483) (node v3 (node (node v3 (node (node (node p1483 p1483) (node p1483 p1483)) p1428)) v3))))) := by
              intro h
              obtain ⟨p1503, p1504, p1505, p1506, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn130 : ¬ c3 p1483 (node p1483 (node (node (node (node p1483 p1483) (node v3 (node (node v3 (node (node (node p1483 p1483) (node p1483 p1483)) p1428)) v3))) (node (node p1483 p1483) (node v3 (node (node v3 (node (node (node p1483 p1483) (node p1483 p1483)) p1428)) v3)))) (node (node p1483 p1483) (node v3 (node (node v3 (node (node (node p1483 p1483) (node p1483 p1483)) p1428)) v3))))) := by
              intro h
              obtain ⟨p1507, p1508, p1509, p1510, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn131 : ¬ c4 p1483 (node p1483 (node (node (node (node p1483 p1483) (node v3 (node (node v3 (node (node (node p1483 p1483) (node p1483 p1483)) p1428)) v3))) (node (node p1483 p1483) (node v3 (node (node v3 (node (node (node p1483 p1483) (node p1483 p1483)) p1428)) v3)))) (node (node p1483 p1483) (node v3 (node (node v3 (node (node (node p1483 p1483) (node p1483 p1483)) p1428)) v3))))) := by
              intro h
              obtain ⟨p1511, p1512, p1513, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn128 hn129 hn130 hn131]
            show (node (node p1483 p1483) (node v3 (node (node v3 (node (node (node p1483 p1483) (node p1483 p1483)) p1428)) v3))) = (op (node p1483 (node p1483 (node (node (node (node p1483 p1483) (node v3 (node (node v3 (node (node (node p1483 p1483) (node p1483 p1483)) p1428)) v3))) (node (node p1483 p1483) (node v3 (node (node v3 (node (node (node p1483 p1483) (node p1483 p1483)) p1428)) v3)))) (node (node p1483 p1483) (node v3 (node (node v3 (node (node (node p1483 p1483) (node p1483 p1483)) p1428)) v3)))))) (node p1483 (node (node (node (node p1483 p1483) (node v3 (node (node v3 (node (node (node p1483 p1483) (node p1483 p1483)) p1428)) v3))) (node (node p1483 p1483) (node v3 (node (node v3 (node (node (node p1483 p1483) (node p1483 p1483)) p1428)) v3)))) (node (node p1483 p1483) (node v3 (node (node v3 (node (node (node p1483 p1483) (node p1483 p1483)) p1428)) v3))))))
            have hy132 : c1 (node p1483 (node p1483 (node (node (node (node p1483 p1483) (node v3 (node (node v3 (node (node (node p1483 p1483) (node p1483 p1483)) p1428)) v3))) (node (node p1483 p1483) (node v3 (node (node v3 (node (node (node p1483 p1483) (node p1483 p1483)) p1428)) v3)))) (node (node p1483 p1483) (node v3 (node (node v3 (node (node (node p1483 p1483) (node p1483 p1483)) p1428)) v3)))))) (node p1483 (node (node (node (node p1483 p1483) (node v3 (node (node v3 (node (node (node p1483 p1483) (node p1483 p1483)) p1428)) v3))) (node (node p1483 p1483) (node v3 (node (node v3 (node (node (node p1483 p1483) (node p1483 p1483)) p1428)) v3)))) (node (node p1483 p1483) (node v3 (node (node v3 (node (node (node p1483 p1483) (node p1483 p1483)) p1428)) v3))))) := c1_intro p1483 (node v3 (node (node v3 (node (node (node p1483 p1483) (node p1483 p1483)) p1428)) v3))
            rw [op_c1 hy132]
            show (node (node p1483 p1483) (node v3 (node (node v3 (node (node (node p1483 p1483) (node p1483 p1483)) p1428)) v3))) = (node (node p1483 p1483) (node v3 (node (node v3 (node (node (node p1483 p1483) (node p1483 p1483)) p1428)) v3)))
            rfl
          · by_cases hm133 : c3 v1 (node (node v0 v0) (node p1427 (node v3 (node (node v3 (node (node p1427 p1427) p1428)) v3))))
            · obtain ⟨p1516, p1517, p1518, p1519, ea133, eb133⟩ := c3_elim hm133
              have e133_0 : (node (node p1518 p1518) (node p1518 p1518)) = v0 := by grind
              subst e133_0
              have e133_1 : (node (node (node p1518 p1518) (node p1518 p1518)) (node (node (node (node p1518 p1518) (node p1518 p1518)) (node (node p1518 p1518) (node p1518 p1518))) (node (node p1518 p1518) (node (node (node (node p1518 p1518) (node p1518 p1518)) (node (node p1518 p1518) (node p1518 p1518))) (node (node (node (node (node p1518 p1518) (node p1518 p1518)) (node (node p1518 p1518) (node p1518 p1518))) (node (node (node p1518 p1518) (node p1518 p1518)) (node (node p1518 p1518) (node p1518 p1518)))) (node (node (node p1518 p1518) (node p1518 p1518)) (node (node p1518 p1518) (node p1518 p1518)))))))) = v1 := by grind
              subst e133_1
              have e133_2 : (node (node (node p1518 p1518) (node p1518 p1518)) (node (node p1518 p1518) (node p1518 p1518))) = v3 := by grind
              subst e133_2
              have e133_3 : (node p1518 p1518) = p1427 := by grind
              subst e133_3
              have e133_4 : (node (node p1518 p1518) (node p1518 p1518)) = p1428 := by grind
              subst e133_4
              have e133_5 : (node (node p1518 p1518) (node p1518 p1518)) = p1516 := by grind
              subst e133_5
              have e133_6 : (node (node (node p1518 p1518) (node p1518 p1518)) (node (node p1518 p1518) (node p1518 p1518))) = p1517 := by grind
              subst e133_6
              have e133_7 : (node (node (node p1518 p1518) (node p1518 p1518)) (node (node p1518 p1518) (node p1518 p1518))) = p1519 := by grind
              subst e133_7
              rw [op_c3 hn126 hm127 hm133]
              show (node (node p1518 p1518) (node p1518 p1518)) = (op (op p1518 (node (node (node p1518 p1518) (node p1518 p1518)) (node (node (node (node p1518 p1518) (node p1518 p1518)) (node (node p1518 p1518) (node p1518 p1518))) (node (node p1518 p1518) (node (node (node (node p1518 p1518) (node p1518 p1518)) (node (node p1518 p1518) (node p1518 p1518))) (node (node (node (node (node p1518 p1518) (node p1518 p1518)) (node (node p1518 p1518) (node p1518 p1518))) (node (node (node p1518 p1518) (node p1518 p1518)) (node (node p1518 p1518) (node p1518 p1518)))) (node (node (node p1518 p1518) (node p1518 p1518)) (node (node p1518 p1518) (node p1518 p1518))))))))) (node (node (node p1518 p1518) (node p1518 p1518)) (node (node (node (node p1518 p1518) (node p1518 p1518)) (node (node p1518 p1518) (node p1518 p1518))) (node (node p1518 p1518) (node (node (node (node p1518 p1518) (node p1518 p1518)) (node (node p1518 p1518) (node p1518 p1518))) (node (node (node (node (node p1518 p1518) (node p1518 p1518)) (node (node p1518 p1518) (node p1518 p1518))) (node (node (node p1518 p1518) (node p1518 p1518)) (node (node p1518 p1518) (node p1518 p1518)))) (node (node (node p1518 p1518) (node p1518 p1518)) (node (node p1518 p1518) (node p1518 p1518)))))))))
              have hn134 : ¬ c1 p1518 (node (node (node p1518 p1518) (node p1518 p1518)) (node (node (node (node p1518 p1518) (node p1518 p1518)) (node (node p1518 p1518) (node p1518 p1518))) (node (node p1518 p1518) (node (node (node (node p1518 p1518) (node p1518 p1518)) (node (node p1518 p1518) (node p1518 p1518))) (node (node (node (node (node p1518 p1518) (node p1518 p1518)) (node (node p1518 p1518) (node p1518 p1518))) (node (node (node p1518 p1518) (node p1518 p1518)) (node (node p1518 p1518) (node p1518 p1518)))) (node (node (node p1518 p1518) (node p1518 p1518)) (node (node p1518 p1518) (node p1518 p1518)))))))) := by
                intro h
                obtain ⟨p1538, p1539, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn135 : ¬ c2 p1518 (node (node (node p1518 p1518) (node p1518 p1518)) (node (node (node (node p1518 p1518) (node p1518 p1518)) (node (node p1518 p1518) (node p1518 p1518))) (node (node p1518 p1518) (node (node (node (node p1518 p1518) (node p1518 p1518)) (node (node p1518 p1518) (node p1518 p1518))) (node (node (node (node (node p1518 p1518) (node p1518 p1518)) (node (node p1518 p1518) (node p1518 p1518))) (node (node (node p1518 p1518) (node p1518 p1518)) (node (node p1518 p1518) (node p1518 p1518)))) (node (node (node p1518 p1518) (node p1518 p1518)) (node (node p1518 p1518) (node p1518 p1518)))))))) := by
                intro h
                obtain ⟨p1540, p1541, p1542, p1543, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn136 : ¬ c3 p1518 (node (node (node p1518 p1518) (node p1518 p1518)) (node (node (node (node p1518 p1518) (node p1518 p1518)) (node (node p1518 p1518) (node p1518 p1518))) (node (node p1518 p1518) (node (node (node (node p1518 p1518) (node p1518 p1518)) (node (node p1518 p1518) (node p1518 p1518))) (node (node (node (node (node p1518 p1518) (node p1518 p1518)) (node (node p1518 p1518) (node p1518 p1518))) (node (node (node p1518 p1518) (node p1518 p1518)) (node (node p1518 p1518) (node p1518 p1518)))) (node (node (node p1518 p1518) (node p1518 p1518)) (node (node p1518 p1518) (node p1518 p1518)))))))) := by
                intro h
                obtain ⟨p1544, p1545, p1546, p1547, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn137 : ¬ c4 p1518 (node (node (node p1518 p1518) (node p1518 p1518)) (node (node (node (node p1518 p1518) (node p1518 p1518)) (node (node p1518 p1518) (node p1518 p1518))) (node (node p1518 p1518) (node (node (node (node p1518 p1518) (node p1518 p1518)) (node (node p1518 p1518) (node p1518 p1518))) (node (node (node (node (node p1518 p1518) (node p1518 p1518)) (node (node p1518 p1518) (node p1518 p1518))) (node (node (node p1518 p1518) (node p1518 p1518)) (node (node p1518 p1518) (node p1518 p1518)))) (node (node (node p1518 p1518) (node p1518 p1518)) (node (node p1518 p1518) (node p1518 p1518)))))))) := by
                intro h
                obtain ⟨p1548, p1549, p1550, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn134 hn135 hn136 hn137]
              show (node (node p1518 p1518) (node p1518 p1518)) = (op (node p1518 (node (node (node p1518 p1518) (node p1518 p1518)) (node (node (node (node p1518 p1518) (node p1518 p1518)) (node (node p1518 p1518) (node p1518 p1518))) (node (node p1518 p1518) (node (node (node (node p1518 p1518) (node p1518 p1518)) (node (node p1518 p1518) (node p1518 p1518))) (node (node (node (node (node p1518 p1518) (node p1518 p1518)) (node (node p1518 p1518) (node p1518 p1518))) (node (node (node p1518 p1518) (node p1518 p1518)) (node (node p1518 p1518) (node p1518 p1518)))) (node (node (node p1518 p1518) (node p1518 p1518)) (node (node p1518 p1518) (node p1518 p1518))))))))) (node (node (node p1518 p1518) (node p1518 p1518)) (node (node (node (node p1518 p1518) (node p1518 p1518)) (node (node p1518 p1518) (node p1518 p1518))) (node (node p1518 p1518) (node (node (node (node p1518 p1518) (node p1518 p1518)) (node (node p1518 p1518) (node p1518 p1518))) (node (node (node (node (node p1518 p1518) (node p1518 p1518)) (node (node p1518 p1518) (node p1518 p1518))) (node (node (node p1518 p1518) (node p1518 p1518)) (node (node p1518 p1518) (node p1518 p1518)))) (node (node (node p1518 p1518) (node p1518 p1518)) (node (node p1518 p1518) (node p1518 p1518)))))))))
              have hn138 : ¬ c1 (node p1518 (node (node (node p1518 p1518) (node p1518 p1518)) (node (node (node (node p1518 p1518) (node p1518 p1518)) (node (node p1518 p1518) (node p1518 p1518))) (node (node p1518 p1518) (node (node (node (node p1518 p1518) (node p1518 p1518)) (node (node p1518 p1518) (node p1518 p1518))) (node (node (node (node (node p1518 p1518) (node p1518 p1518)) (node (node p1518 p1518) (node p1518 p1518))) (node (node (node p1518 p1518) (node p1518 p1518)) (node (node p1518 p1518) (node p1518 p1518)))) (node (node (node p1518 p1518) (node p1518 p1518)) (node (node p1518 p1518) (node p1518 p1518))))))))) (node (node (node p1518 p1518) (node p1518 p1518)) (node (node (node (node p1518 p1518) (node p1518 p1518)) (node (node p1518 p1518) (node p1518 p1518))) (node (node p1518 p1518) (node (node (node (node p1518 p1518) (node p1518 p1518)) (node (node p1518 p1518) (node p1518 p1518))) (node (node (node (node (node p1518 p1518) (node p1518 p1518)) (node (node p1518 p1518) (node p1518 p1518))) (node (node (node p1518 p1518) (node p1518 p1518)) (node (node p1518 p1518) (node p1518 p1518)))) (node (node (node p1518 p1518) (node p1518 p1518)) (node (node p1518 p1518) (node p1518 p1518)))))))) := by
                intro h
                obtain ⟨p1551, p1552, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn139 : ¬ c2 (node p1518 (node (node (node p1518 p1518) (node p1518 p1518)) (node (node (node (node p1518 p1518) (node p1518 p1518)) (node (node p1518 p1518) (node p1518 p1518))) (node (node p1518 p1518) (node (node (node (node p1518 p1518) (node p1518 p1518)) (node (node p1518 p1518) (node p1518 p1518))) (node (node (node (node (node p1518 p1518) (node p1518 p1518)) (node (node p1518 p1518) (node p1518 p1518))) (node (node (node p1518 p1518) (node p1518 p1518)) (node (node p1518 p1518) (node p1518 p1518)))) (node (node (node p1518 p1518) (node p1518 p1518)) (node (node p1518 p1518) (node p1518 p1518))))))))) (node (node (node p1518 p1518) (node p1518 p1518)) (node (node (node (node p1518 p1518) (node p1518 p1518)) (node (node p1518 p1518) (node p1518 p1518))) (node (node p1518 p1518) (node (node (node (node p1518 p1518) (node p1518 p1518)) (node (node p1518 p1518) (node p1518 p1518))) (node (node (node (node (node p1518 p1518) (node p1518 p1518)) (node (node p1518 p1518) (node p1518 p1518))) (node (node (node p1518 p1518) (node p1518 p1518)) (node (node p1518 p1518) (node p1518 p1518)))) (node (node (node p1518 p1518) (node p1518 p1518)) (node (node p1518 p1518) (node p1518 p1518)))))))) := by
                intro h
                obtain ⟨p1553, p1554, p1555, p1556, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hy140 : c3 (node p1518 (node (node (node p1518 p1518) (node p1518 p1518)) (node (node (node (node p1518 p1518) (node p1518 p1518)) (node (node p1518 p1518) (node p1518 p1518))) (node (node p1518 p1518) (node (node (node (node p1518 p1518) (node p1518 p1518)) (node (node p1518 p1518) (node p1518 p1518))) (node (node (node (node (node p1518 p1518) (node p1518 p1518)) (node (node p1518 p1518) (node p1518 p1518))) (node (node (node p1518 p1518) (node p1518 p1518)) (node (node p1518 p1518) (node p1518 p1518)))) (node (node (node p1518 p1518) (node p1518 p1518)) (node (node p1518 p1518) (node p1518 p1518))))))))) (node (node (node p1518 p1518) (node p1518 p1518)) (node (node (node (node p1518 p1518) (node p1518 p1518)) (node (node p1518 p1518) (node p1518 p1518))) (node (node p1518 p1518) (node (node (node (node p1518 p1518) (node p1518 p1518)) (node (node p1518 p1518) (node p1518 p1518))) (node (node (node (node (node p1518 p1518) (node p1518 p1518)) (node (node p1518 p1518) (node p1518 p1518))) (node (node (node p1518 p1518) (node p1518 p1518)) (node (node p1518 p1518) (node p1518 p1518)))) (node (node (node p1518 p1518) (node p1518 p1518)) (node (node p1518 p1518) (node p1518 p1518)))))))) := c3_intro p1518 (node (node p1518 p1518) (node p1518 p1518)) (node (node p1518 p1518) (node p1518 p1518)) (node (node (node (node (node p1518 p1518) (node p1518 p1518)) (node (node p1518 p1518) (node p1518 p1518))) (node (node (node p1518 p1518) (node p1518 p1518)) (node (node p1518 p1518) (node p1518 p1518)))) (node (node (node p1518 p1518) (node p1518 p1518)) (node (node p1518 p1518) (node p1518 p1518))))
              rw [op_c3 hn138 hn139 hy140]
              show (node (node p1518 p1518) (node p1518 p1518)) = (node (node p1518 p1518) (node p1518 p1518))
              rfl
            · by_cases hm141 : c4 v1 (node (node v0 v0) (node p1427 (node v3 (node (node v3 (node (node p1427 p1427) p1428)) v3))))
              · obtain ⟨p1561, p1562, p1563, ea141, eb141⟩ := c4_elim hm141
                have e141_0 : (node (node (node (node v0 v0) (node p1427 (node v3 (node (node v3 (node (node p1427 p1427) p1428)) v3)))) (node (node p1562 p1562) p1563)) (node (node v0 v0) (node p1427 (node v3 (node (node v3 (node (node p1427 p1427) p1428)) v3))))) = v1 := by grind
                subst e141_0
                have e141_1 : (node (node v0 v0) (node p1427 (node v3 (node (node v3 (node (node p1427 p1427) p1428)) v3)))) = p1561 := by grind
                subst e141_1
                rw [op_c4 hn126 hm127 hm133 hm141]
                show v0 = (op (op p1562 (node (node (node (node v0 v0) (node p1427 (node v3 (node (node v3 (node (node p1427 p1427) p1428)) v3)))) (node (node p1562 p1562) p1563)) (node (node v0 v0) (node p1427 (node v3 (node (node v3 (node (node p1427 p1427) p1428)) v3)))))) (node (node (node (node v0 v0) (node p1427 (node v3 (node (node v3 (node (node p1427 p1427) p1428)) v3)))) (node (node p1562 p1562) p1563)) (node (node v0 v0) (node p1427 (node v3 (node (node v3 (node (node p1427 p1427) p1428)) v3))))))
                have hn142 : ¬ c1 p1562 (node (node (node (node v0 v0) (node p1427 (node v3 (node (node v3 (node (node p1427 p1427) p1428)) v3)))) (node (node p1562 p1562) p1563)) (node (node v0 v0) (node p1427 (node v3 (node (node v3 (node (node p1427 p1427) p1428)) v3))))) := by
                  intro h
                  obtain ⟨p1585, p1586, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn143 : ¬ c2 p1562 (node (node (node (node v0 v0) (node p1427 (node v3 (node (node v3 (node (node p1427 p1427) p1428)) v3)))) (node (node p1562 p1562) p1563)) (node (node v0 v0) (node p1427 (node v3 (node (node v3 (node (node p1427 p1427) p1428)) v3))))) := by
                  intro h
                  obtain ⟨p1587, p1588, p1589, p1590, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn144 : ¬ c3 p1562 (node (node (node (node v0 v0) (node p1427 (node v3 (node (node v3 (node (node p1427 p1427) p1428)) v3)))) (node (node p1562 p1562) p1563)) (node (node v0 v0) (node p1427 (node v3 (node (node v3 (node (node p1427 p1427) p1428)) v3))))) := by
                  intro h
                  obtain ⟨p1591, p1592, p1593, p1594, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn145 : ¬ c4 p1562 (node (node (node (node v0 v0) (node p1427 (node v3 (node (node v3 (node (node p1427 p1427) p1428)) v3)))) (node (node p1562 p1562) p1563)) (node (node v0 v0) (node p1427 (node v3 (node (node v3 (node (node p1427 p1427) p1428)) v3))))) := by
                  intro h
                  obtain ⟨p1595, p1596, p1597, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                rw [op_free hn142 hn143 hn144 hn145]
                show v0 = (op (node p1562 (node (node (node (node v0 v0) (node p1427 (node v3 (node (node v3 (node (node p1427 p1427) p1428)) v3)))) (node (node p1562 p1562) p1563)) (node (node v0 v0) (node p1427 (node v3 (node (node v3 (node (node p1427 p1427) p1428)) v3)))))) (node (node (node (node v0 v0) (node p1427 (node v3 (node (node v3 (node (node p1427 p1427) p1428)) v3)))) (node (node p1562 p1562) p1563)) (node (node v0 v0) (node p1427 (node v3 (node (node v3 (node (node p1427 p1427) p1428)) v3))))))
                have hn146 : ¬ c1 (node p1562 (node (node (node (node v0 v0) (node p1427 (node v3 (node (node v3 (node (node p1427 p1427) p1428)) v3)))) (node (node p1562 p1562) p1563)) (node (node v0 v0) (node p1427 (node v3 (node (node v3 (node (node p1427 p1427) p1428)) v3)))))) (node (node (node (node v0 v0) (node p1427 (node v3 (node (node v3 (node (node p1427 p1427) p1428)) v3)))) (node (node p1562 p1562) p1563)) (node (node v0 v0) (node p1427 (node v3 (node (node v3 (node (node p1427 p1427) p1428)) v3))))) := by
                  intro h
                  obtain ⟨p1598, p1599, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hy147 : c2 (node p1562 (node (node (node (node v0 v0) (node p1427 (node v3 (node (node v3 (node (node p1427 p1427) p1428)) v3)))) (node (node p1562 p1562) p1563)) (node (node v0 v0) (node p1427 (node v3 (node (node v3 (node (node p1427 p1427) p1428)) v3)))))) (node (node (node (node v0 v0) (node p1427 (node v3 (node (node v3 (node (node p1427 p1427) p1428)) v3)))) (node (node p1562 p1562) p1563)) (node (node v0 v0) (node p1427 (node v3 (node (node v3 (node (node p1427 p1427) p1428)) v3))))) := c2_intro p1562 v0 (node p1427 (node v3 (node (node v3 (node (node p1427 p1427) p1428)) v3))) p1563
                rw [op_c2 hn146 hy147]
                show v0 = v0
                rfl
              · rw [op_free hn126 hm127 hm133 hm141]
                show v0 = (op (op (node v1 (node (node v0 v0) (node p1427 (node v3 (node (node v3 (node (node p1427 p1427) p1428)) v3))))) v1) v1)
                have hn148 : ¬ c1 (node v1 (node (node v0 v0) (node p1427 (node v3 (node (node v3 (node (node p1427 p1427) p1428)) v3))))) v1 := by
                  intro h
                  obtain ⟨p1604, p1605, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn149 : ¬ c2 (node v1 (node (node v0 v0) (node p1427 (node v3 (node (node v3 (node (node p1427 p1427) p1428)) v3))))) v1 := by
                  intro h
                  obtain ⟨p1606, p1607, p1608, p1609, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn150 : ¬ c3 (node v1 (node (node v0 v0) (node p1427 (node v3 (node (node v3 (node (node p1427 p1427) p1428)) v3))))) v1 := by
                  intro h
                  obtain ⟨p1610, p1611, p1612, p1613, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn151 : ¬ c4 (node v1 (node (node v0 v0) (node p1427 (node v3 (node (node v3 (node (node p1427 p1427) p1428)) v3))))) v1 := by
                  intro h
                  obtain ⟨p1614, p1615, p1616, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                rw [op_free hn148 hn149 hn150 hn151]
                show v0 = (op (node (node v1 (node (node v0 v0) (node p1427 (node v3 (node (node v3 (node (node p1427 p1427) p1428)) v3))))) v1) v1)
                have hn152 : ¬ c1 (node (node v1 (node (node v0 v0) (node p1427 (node v3 (node (node v3 (node (node p1427 p1427) p1428)) v3))))) v1) v1 := by
                  intro h
                  obtain ⟨p1617, p1618, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn153 : ¬ c2 (node (node v1 (node (node v0 v0) (node p1427 (node v3 (node (node v3 (node (node p1427 p1427) p1428)) v3))))) v1) v1 := by
                  intro h
                  obtain ⟨p1619, p1620, p1621, p1622, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn154 : ¬ c3 (node (node v1 (node (node v0 v0) (node p1427 (node v3 (node (node v3 (node (node p1427 p1427) p1428)) v3))))) v1) v1 := by
                  intro h
                  obtain ⟨p1623, p1624, p1625, p1626, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hy155 : c4 (node (node v1 (node (node v0 v0) (node p1427 (node v3 (node (node v3 (node (node p1427 p1427) p1428)) v3))))) v1) v1 := c4_intro v1 v0 (node p1427 (node v3 (node (node v3 (node (node p1427 p1427) p1428)) v3)))
                rw [op_c4 hn152 hn153 hn154 hy155]
                show v0 = v0
                rfl
        · rw [op_free hm5 hm41 hm77 hm113]
          show v0 = (op (op (op v1 (op (node v0 v0) (op (node v2 v3) (op v3 v2)))) v1) v1)
          by_cases hm156 : c1 v3 v2
          · obtain ⟨p1630, p1631, ea156, eb156⟩ := c1_elim hm156
            have e156_0 : (node p1630 (node (node (node (node p1630 p1630) p1631) (node (node p1630 p1630) p1631)) (node (node p1630 p1630) p1631))) = v2 := by grind
            subst e156_0
            have e156_1 : (node p1630 (node p1630 (node (node (node (node p1630 p1630) p1631) (node (node p1630 p1630) p1631)) (node (node p1630 p1630) p1631)))) = v3 := by grind
            subst e156_1
            rw [op_c1 hm156]
            show v0 = (op (op (op v1 (op (node v0 v0) (op (node (node p1630 (node (node (node (node p1630 p1630) p1631) (node (node p1630 p1630) p1631)) (node (node p1630 p1630) p1631))) (node p1630 (node p1630 (node (node (node (node p1630 p1630) p1631) (node (node p1630 p1630) p1631)) (node (node p1630 p1630) p1631))))) (node (node p1630 p1630) p1631)))) v1) v1)
            have hn157 : ¬ c1 (node (node p1630 (node (node (node (node p1630 p1630) p1631) (node (node p1630 p1630) p1631)) (node (node p1630 p1630) p1631))) (node p1630 (node p1630 (node (node (node (node p1630 p1630) p1631) (node (node p1630 p1630) p1631)) (node (node p1630 p1630) p1631))))) (node (node p1630 p1630) p1631) := by
              intro h
              obtain ⟨p1647, p1648, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn158 : ¬ c2 (node (node p1630 (node (node (node (node p1630 p1630) p1631) (node (node p1630 p1630) p1631)) (node (node p1630 p1630) p1631))) (node p1630 (node p1630 (node (node (node (node p1630 p1630) p1631) (node (node p1630 p1630) p1631)) (node (node p1630 p1630) p1631))))) (node (node p1630 p1630) p1631) := by
              intro h
              obtain ⟨p1649, p1650, p1651, p1652, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn159 : ¬ c3 (node (node p1630 (node (node (node (node p1630 p1630) p1631) (node (node p1630 p1630) p1631)) (node (node p1630 p1630) p1631))) (node p1630 (node p1630 (node (node (node (node p1630 p1630) p1631) (node (node p1630 p1630) p1631)) (node (node p1630 p1630) p1631))))) (node (node p1630 p1630) p1631) := by
              intro h
              obtain ⟨p1653, p1654, p1655, p1656, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn160 : ¬ c4 (node (node p1630 (node (node (node (node p1630 p1630) p1631) (node (node p1630 p1630) p1631)) (node (node p1630 p1630) p1631))) (node p1630 (node p1630 (node (node (node (node p1630 p1630) p1631) (node (node p1630 p1630) p1631)) (node (node p1630 p1630) p1631))))) (node (node p1630 p1630) p1631) := by
              intro h
              obtain ⟨p1657, p1658, p1659, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn157 hn158 hn159 hn160]
            show v0 = (op (op (op v1 (op (node v0 v0) (node (node (node p1630 (node (node (node (node p1630 p1630) p1631) (node (node p1630 p1630) p1631)) (node (node p1630 p1630) p1631))) (node p1630 (node p1630 (node (node (node (node p1630 p1630) p1631) (node (node p1630 p1630) p1631)) (node (node p1630 p1630) p1631))))) (node (node p1630 p1630) p1631)))) v1) v1)
            have hn161 : ¬ c1 (node v0 v0) (node (node (node p1630 (node (node (node (node p1630 p1630) p1631) (node (node p1630 p1630) p1631)) (node (node p1630 p1630) p1631))) (node p1630 (node p1630 (node (node (node (node p1630 p1630) p1631) (node (node p1630 p1630) p1631)) (node (node p1630 p1630) p1631))))) (node (node p1630 p1630) p1631)) := by
              intro h
              obtain ⟨p1660, p1661, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn162 : ¬ c2 (node v0 v0) (node (node (node p1630 (node (node (node (node p1630 p1630) p1631) (node (node p1630 p1630) p1631)) (node (node p1630 p1630) p1631))) (node p1630 (node p1630 (node (node (node (node p1630 p1630) p1631) (node (node p1630 p1630) p1631)) (node (node p1630 p1630) p1631))))) (node (node p1630 p1630) p1631)) := by
              intro h
              obtain ⟨p1662, p1663, p1664, p1665, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn163 : ¬ c3 (node v0 v0) (node (node (node p1630 (node (node (node (node p1630 p1630) p1631) (node (node p1630 p1630) p1631)) (node (node p1630 p1630) p1631))) (node p1630 (node p1630 (node (node (node (node p1630 p1630) p1631) (node (node p1630 p1630) p1631)) (node (node p1630 p1630) p1631))))) (node (node p1630 p1630) p1631)) := by
              intro h
              obtain ⟨p1666, p1667, p1668, p1669, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn164 : ¬ c4 (node v0 v0) (node (node (node p1630 (node (node (node (node p1630 p1630) p1631) (node (node p1630 p1630) p1631)) (node (node p1630 p1630) p1631))) (node p1630 (node p1630 (node (node (node (node p1630 p1630) p1631) (node (node p1630 p1630) p1631)) (node (node p1630 p1630) p1631))))) (node (node p1630 p1630) p1631)) := by
              intro h
              obtain ⟨p1670, p1671, p1672, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn161 hn162 hn163 hn164]
            show v0 = (op (op (op v1 (node (node v0 v0) (node (node (node p1630 (node (node (node (node p1630 p1630) p1631) (node (node p1630 p1630) p1631)) (node (node p1630 p1630) p1631))) (node p1630 (node p1630 (node (node (node (node p1630 p1630) p1631) (node (node p1630 p1630) p1631)) (node (node p1630 p1630) p1631))))) (node (node p1630 p1630) p1631)))) v1) v1)
            have hn165 : ¬ c1 v1 (node (node v0 v0) (node (node (node p1630 (node (node (node (node p1630 p1630) p1631) (node (node p1630 p1630) p1631)) (node (node p1630 p1630) p1631))) (node p1630 (node p1630 (node (node (node (node p1630 p1630) p1631) (node (node p1630 p1630) p1631)) (node (node p1630 p1630) p1631))))) (node (node p1630 p1630) p1631))) := by
              intro h
              obtain ⟨p1673, p1674, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn166 : ¬ c2 v1 (node (node v0 v0) (node (node (node p1630 (node (node (node (node p1630 p1630) p1631) (node (node p1630 p1630) p1631)) (node (node p1630 p1630) p1631))) (node p1630 (node p1630 (node (node (node (node p1630 p1630) p1631) (node (node p1630 p1630) p1631)) (node (node p1630 p1630) p1631))))) (node (node p1630 p1630) p1631))) := by
              intro h
              obtain ⟨p1675, p1676, p1677, p1678, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn167 : ¬ c3 v1 (node (node v0 v0) (node (node (node p1630 (node (node (node (node p1630 p1630) p1631) (node (node p1630 p1630) p1631)) (node (node p1630 p1630) p1631))) (node p1630 (node p1630 (node (node (node (node p1630 p1630) p1631) (node (node p1630 p1630) p1631)) (node (node p1630 p1630) p1631))))) (node (node p1630 p1630) p1631))) := by
              intro h
              obtain ⟨p1679, p1680, p1681, p1682, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            by_cases hm168 : c4 v1 (node (node v0 v0) (node (node (node p1630 (node (node (node (node p1630 p1630) p1631) (node (node p1630 p1630) p1631)) (node (node p1630 p1630) p1631))) (node p1630 (node p1630 (node (node (node (node p1630 p1630) p1631) (node (node p1630 p1630) p1631)) (node (node p1630 p1630) p1631))))) (node (node p1630 p1630) p1631)))
            · obtain ⟨p1683, p1684, p1685, ea168, eb168⟩ := c4_elim hm168
              have e168_0 : (node (node (node (node v0 v0) (node (node (node p1630 (node (node (node (node p1630 p1630) p1631) (node (node p1630 p1630) p1631)) (node (node p1630 p1630) p1631))) (node p1630 (node p1630 (node (node (node (node p1630 p1630) p1631) (node (node p1630 p1630) p1631)) (node (node p1630 p1630) p1631))))) (node (node p1630 p1630) p1631))) (node (node p1684 p1684) p1685)) (node (node v0 v0) (node (node (node p1630 (node (node (node (node p1630 p1630) p1631) (node (node p1630 p1630) p1631)) (node (node p1630 p1630) p1631))) (node p1630 (node p1630 (node (node (node (node p1630 p1630) p1631) (node (node p1630 p1630) p1631)) (node (node p1630 p1630) p1631))))) (node (node p1630 p1630) p1631)))) = v1 := by grind
              subst e168_0
              have e168_1 : (node (node v0 v0) (node (node (node p1630 (node (node (node (node p1630 p1630) p1631) (node (node p1630 p1630) p1631)) (node (node p1630 p1630) p1631))) (node p1630 (node p1630 (node (node (node (node p1630 p1630) p1631) (node (node p1630 p1630) p1631)) (node (node p1630 p1630) p1631))))) (node (node p1630 p1630) p1631))) = p1683 := by grind
              subst e168_1
              rw [op_c4 hn165 hn166 hn167 hm168]
              show v0 = (op (op p1684 (node (node (node (node v0 v0) (node (node (node p1630 (node (node (node (node p1630 p1630) p1631) (node (node p1630 p1630) p1631)) (node (node p1630 p1630) p1631))) (node p1630 (node p1630 (node (node (node (node p1630 p1630) p1631) (node (node p1630 p1630) p1631)) (node (node p1630 p1630) p1631))))) (node (node p1630 p1630) p1631))) (node (node p1684 p1684) p1685)) (node (node v0 v0) (node (node (node p1630 (node (node (node (node p1630 p1630) p1631) (node (node p1630 p1630) p1631)) (node (node p1630 p1630) p1631))) (node p1630 (node p1630 (node (node (node (node p1630 p1630) p1631) (node (node p1630 p1630) p1631)) (node (node p1630 p1630) p1631))))) (node (node p1630 p1630) p1631))))) (node (node (node (node v0 v0) (node (node (node p1630 (node (node (node (node p1630 p1630) p1631) (node (node p1630 p1630) p1631)) (node (node p1630 p1630) p1631))) (node p1630 (node p1630 (node (node (node (node p1630 p1630) p1631) (node (node p1630 p1630) p1631)) (node (node p1630 p1630) p1631))))) (node (node p1630 p1630) p1631))) (node (node p1684 p1684) p1685)) (node (node v0 v0) (node (node (node p1630 (node (node (node (node p1630 p1630) p1631) (node (node p1630 p1630) p1631)) (node (node p1630 p1630) p1631))) (node p1630 (node p1630 (node (node (node (node p1630 p1630) p1631) (node (node p1630 p1630) p1631)) (node (node p1630 p1630) p1631))))) (node (node p1630 p1630) p1631)))))
              have hn169 : ¬ c1 p1684 (node (node (node (node v0 v0) (node (node (node p1630 (node (node (node (node p1630 p1630) p1631) (node (node p1630 p1630) p1631)) (node (node p1630 p1630) p1631))) (node p1630 (node p1630 (node (node (node (node p1630 p1630) p1631) (node (node p1630 p1630) p1631)) (node (node p1630 p1630) p1631))))) (node (node p1630 p1630) p1631))) (node (node p1684 p1684) p1685)) (node (node v0 v0) (node (node (node p1630 (node (node (node (node p1630 p1630) p1631) (node (node p1630 p1630) p1631)) (node (node p1630 p1630) p1631))) (node p1630 (node p1630 (node (node (node (node p1630 p1630) p1631) (node (node p1630 p1630) p1631)) (node (node p1630 p1630) p1631))))) (node (node p1630 p1630) p1631)))) := by
                intro h
                obtain ⟨p1702, p1703, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn170 : ¬ c2 p1684 (node (node (node (node v0 v0) (node (node (node p1630 (node (node (node (node p1630 p1630) p1631) (node (node p1630 p1630) p1631)) (node (node p1630 p1630) p1631))) (node p1630 (node p1630 (node (node (node (node p1630 p1630) p1631) (node (node p1630 p1630) p1631)) (node (node p1630 p1630) p1631))))) (node (node p1630 p1630) p1631))) (node (node p1684 p1684) p1685)) (node (node v0 v0) (node (node (node p1630 (node (node (node (node p1630 p1630) p1631) (node (node p1630 p1630) p1631)) (node (node p1630 p1630) p1631))) (node p1630 (node p1630 (node (node (node (node p1630 p1630) p1631) (node (node p1630 p1630) p1631)) (node (node p1630 p1630) p1631))))) (node (node p1630 p1630) p1631)))) := by
                intro h
                obtain ⟨p1704, p1705, p1706, p1707, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn171 : ¬ c3 p1684 (node (node (node (node v0 v0) (node (node (node p1630 (node (node (node (node p1630 p1630) p1631) (node (node p1630 p1630) p1631)) (node (node p1630 p1630) p1631))) (node p1630 (node p1630 (node (node (node (node p1630 p1630) p1631) (node (node p1630 p1630) p1631)) (node (node p1630 p1630) p1631))))) (node (node p1630 p1630) p1631))) (node (node p1684 p1684) p1685)) (node (node v0 v0) (node (node (node p1630 (node (node (node (node p1630 p1630) p1631) (node (node p1630 p1630) p1631)) (node (node p1630 p1630) p1631))) (node p1630 (node p1630 (node (node (node (node p1630 p1630) p1631) (node (node p1630 p1630) p1631)) (node (node p1630 p1630) p1631))))) (node (node p1630 p1630) p1631)))) := by
                intro h
                obtain ⟨p1708, p1709, p1710, p1711, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn172 : ¬ c4 p1684 (node (node (node (node v0 v0) (node (node (node p1630 (node (node (node (node p1630 p1630) p1631) (node (node p1630 p1630) p1631)) (node (node p1630 p1630) p1631))) (node p1630 (node p1630 (node (node (node (node p1630 p1630) p1631) (node (node p1630 p1630) p1631)) (node (node p1630 p1630) p1631))))) (node (node p1630 p1630) p1631))) (node (node p1684 p1684) p1685)) (node (node v0 v0) (node (node (node p1630 (node (node (node (node p1630 p1630) p1631) (node (node p1630 p1630) p1631)) (node (node p1630 p1630) p1631))) (node p1630 (node p1630 (node (node (node (node p1630 p1630) p1631) (node (node p1630 p1630) p1631)) (node (node p1630 p1630) p1631))))) (node (node p1630 p1630) p1631)))) := by
                intro h
                obtain ⟨p1712, p1713, p1714, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn169 hn170 hn171 hn172]
              show v0 = (op (node p1684 (node (node (node (node v0 v0) (node (node (node p1630 (node (node (node (node p1630 p1630) p1631) (node (node p1630 p1630) p1631)) (node (node p1630 p1630) p1631))) (node p1630 (node p1630 (node (node (node (node p1630 p1630) p1631) (node (node p1630 p1630) p1631)) (node (node p1630 p1630) p1631))))) (node (node p1630 p1630) p1631))) (node (node p1684 p1684) p1685)) (node (node v0 v0) (node (node (node p1630 (node (node (node (node p1630 p1630) p1631) (node (node p1630 p1630) p1631)) (node (node p1630 p1630) p1631))) (node p1630 (node p1630 (node (node (node (node p1630 p1630) p1631) (node (node p1630 p1630) p1631)) (node (node p1630 p1630) p1631))))) (node (node p1630 p1630) p1631))))) (node (node (node (node v0 v0) (node (node (node p1630 (node (node (node (node p1630 p1630) p1631) (node (node p1630 p1630) p1631)) (node (node p1630 p1630) p1631))) (node p1630 (node p1630 (node (node (node (node p1630 p1630) p1631) (node (node p1630 p1630) p1631)) (node (node p1630 p1630) p1631))))) (node (node p1630 p1630) p1631))) (node (node p1684 p1684) p1685)) (node (node v0 v0) (node (node (node p1630 (node (node (node (node p1630 p1630) p1631) (node (node p1630 p1630) p1631)) (node (node p1630 p1630) p1631))) (node p1630 (node p1630 (node (node (node (node p1630 p1630) p1631) (node (node p1630 p1630) p1631)) (node (node p1630 p1630) p1631))))) (node (node p1630 p1630) p1631)))))
              have hn173 : ¬ c1 (node p1684 (node (node (node (node v0 v0) (node (node (node p1630 (node (node (node (node p1630 p1630) p1631) (node (node p1630 p1630) p1631)) (node (node p1630 p1630) p1631))) (node p1630 (node p1630 (node (node (node (node p1630 p1630) p1631) (node (node p1630 p1630) p1631)) (node (node p1630 p1630) p1631))))) (node (node p1630 p1630) p1631))) (node (node p1684 p1684) p1685)) (node (node v0 v0) (node (node (node p1630 (node (node (node (node p1630 p1630) p1631) (node (node p1630 p1630) p1631)) (node (node p1630 p1630) p1631))) (node p1630 (node p1630 (node (node (node (node p1630 p1630) p1631) (node (node p1630 p1630) p1631)) (node (node p1630 p1630) p1631))))) (node (node p1630 p1630) p1631))))) (node (node (node (node v0 v0) (node (node (node p1630 (node (node (node (node p1630 p1630) p1631) (node (node p1630 p1630) p1631)) (node (node p1630 p1630) p1631))) (node p1630 (node p1630 (node (node (node (node p1630 p1630) p1631) (node (node p1630 p1630) p1631)) (node (node p1630 p1630) p1631))))) (node (node p1630 p1630) p1631))) (node (node p1684 p1684) p1685)) (node (node v0 v0) (node (node (node p1630 (node (node (node (node p1630 p1630) p1631) (node (node p1630 p1630) p1631)) (node (node p1630 p1630) p1631))) (node p1630 (node p1630 (node (node (node (node p1630 p1630) p1631) (node (node p1630 p1630) p1631)) (node (node p1630 p1630) p1631))))) (node (node p1630 p1630) p1631)))) := by
                intro h
                obtain ⟨p1715, p1716, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hy174 : c2 (node p1684 (node (node (node (node v0 v0) (node (node (node p1630 (node (node (node (node p1630 p1630) p1631) (node (node p1630 p1630) p1631)) (node (node p1630 p1630) p1631))) (node p1630 (node p1630 (node (node (node (node p1630 p1630) p1631) (node (node p1630 p1630) p1631)) (node (node p1630 p1630) p1631))))) (node (node p1630 p1630) p1631))) (node (node p1684 p1684) p1685)) (node (node v0 v0) (node (node (node p1630 (node (node (node (node p1630 p1630) p1631) (node (node p1630 p1630) p1631)) (node (node p1630 p1630) p1631))) (node p1630 (node p1630 (node (node (node (node p1630 p1630) p1631) (node (node p1630 p1630) p1631)) (node (node p1630 p1630) p1631))))) (node (node p1630 p1630) p1631))))) (node (node (node (node v0 v0) (node (node (node p1630 (node (node (node (node p1630 p1630) p1631) (node (node p1630 p1630) p1631)) (node (node p1630 p1630) p1631))) (node p1630 (node p1630 (node (node (node (node p1630 p1630) p1631) (node (node p1630 p1630) p1631)) (node (node p1630 p1630) p1631))))) (node (node p1630 p1630) p1631))) (node (node p1684 p1684) p1685)) (node (node v0 v0) (node (node (node p1630 (node (node (node (node p1630 p1630) p1631) (node (node p1630 p1630) p1631)) (node (node p1630 p1630) p1631))) (node p1630 (node p1630 (node (node (node (node p1630 p1630) p1631) (node (node p1630 p1630) p1631)) (node (node p1630 p1630) p1631))))) (node (node p1630 p1630) p1631)))) := c2_intro p1684 v0 (node (node (node p1630 (node (node (node (node p1630 p1630) p1631) (node (node p1630 p1630) p1631)) (node (node p1630 p1630) p1631))) (node p1630 (node p1630 (node (node (node (node p1630 p1630) p1631) (node (node p1630 p1630) p1631)) (node (node p1630 p1630) p1631))))) (node (node p1630 p1630) p1631)) p1685
              rw [op_c2 hn173 hy174]
              show v0 = v0
              rfl
            · rw [op_free hn165 hn166 hn167 hm168]
              show v0 = (op (op (node v1 (node (node v0 v0) (node (node (node p1630 (node (node (node (node p1630 p1630) p1631) (node (node p1630 p1630) p1631)) (node (node p1630 p1630) p1631))) (node p1630 (node p1630 (node (node (node (node p1630 p1630) p1631) (node (node p1630 p1630) p1631)) (node (node p1630 p1630) p1631))))) (node (node p1630 p1630) p1631)))) v1) v1)
              have hn175 : ¬ c1 (node v1 (node (node v0 v0) (node (node (node p1630 (node (node (node (node p1630 p1630) p1631) (node (node p1630 p1630) p1631)) (node (node p1630 p1630) p1631))) (node p1630 (node p1630 (node (node (node (node p1630 p1630) p1631) (node (node p1630 p1630) p1631)) (node (node p1630 p1630) p1631))))) (node (node p1630 p1630) p1631)))) v1 := by
                intro h
                obtain ⟨p1721, p1722, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn176 : ¬ c2 (node v1 (node (node v0 v0) (node (node (node p1630 (node (node (node (node p1630 p1630) p1631) (node (node p1630 p1630) p1631)) (node (node p1630 p1630) p1631))) (node p1630 (node p1630 (node (node (node (node p1630 p1630) p1631) (node (node p1630 p1630) p1631)) (node (node p1630 p1630) p1631))))) (node (node p1630 p1630) p1631)))) v1 := by
                intro h
                obtain ⟨p1723, p1724, p1725, p1726, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn177 : ¬ c3 (node v1 (node (node v0 v0) (node (node (node p1630 (node (node (node (node p1630 p1630) p1631) (node (node p1630 p1630) p1631)) (node (node p1630 p1630) p1631))) (node p1630 (node p1630 (node (node (node (node p1630 p1630) p1631) (node (node p1630 p1630) p1631)) (node (node p1630 p1630) p1631))))) (node (node p1630 p1630) p1631)))) v1 := by
                intro h
                obtain ⟨p1727, p1728, p1729, p1730, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn178 : ¬ c4 (node v1 (node (node v0 v0) (node (node (node p1630 (node (node (node (node p1630 p1630) p1631) (node (node p1630 p1630) p1631)) (node (node p1630 p1630) p1631))) (node p1630 (node p1630 (node (node (node (node p1630 p1630) p1631) (node (node p1630 p1630) p1631)) (node (node p1630 p1630) p1631))))) (node (node p1630 p1630) p1631)))) v1 := by
                intro h
                obtain ⟨p1731, p1732, p1733, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn175 hn176 hn177 hn178]
              show v0 = (op (node (node v1 (node (node v0 v0) (node (node (node p1630 (node (node (node (node p1630 p1630) p1631) (node (node p1630 p1630) p1631)) (node (node p1630 p1630) p1631))) (node p1630 (node p1630 (node (node (node (node p1630 p1630) p1631) (node (node p1630 p1630) p1631)) (node (node p1630 p1630) p1631))))) (node (node p1630 p1630) p1631)))) v1) v1)
              have hn179 : ¬ c1 (node (node v1 (node (node v0 v0) (node (node (node p1630 (node (node (node (node p1630 p1630) p1631) (node (node p1630 p1630) p1631)) (node (node p1630 p1630) p1631))) (node p1630 (node p1630 (node (node (node (node p1630 p1630) p1631) (node (node p1630 p1630) p1631)) (node (node p1630 p1630) p1631))))) (node (node p1630 p1630) p1631)))) v1) v1 := by
                intro h
                obtain ⟨p1734, p1735, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn180 : ¬ c2 (node (node v1 (node (node v0 v0) (node (node (node p1630 (node (node (node (node p1630 p1630) p1631) (node (node p1630 p1630) p1631)) (node (node p1630 p1630) p1631))) (node p1630 (node p1630 (node (node (node (node p1630 p1630) p1631) (node (node p1630 p1630) p1631)) (node (node p1630 p1630) p1631))))) (node (node p1630 p1630) p1631)))) v1) v1 := by
                intro h
                obtain ⟨p1736, p1737, p1738, p1739, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn181 : ¬ c3 (node (node v1 (node (node v0 v0) (node (node (node p1630 (node (node (node (node p1630 p1630) p1631) (node (node p1630 p1630) p1631)) (node (node p1630 p1630) p1631))) (node p1630 (node p1630 (node (node (node (node p1630 p1630) p1631) (node (node p1630 p1630) p1631)) (node (node p1630 p1630) p1631))))) (node (node p1630 p1630) p1631)))) v1) v1 := by
                intro h
                obtain ⟨p1740, p1741, p1742, p1743, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hy182 : c4 (node (node v1 (node (node v0 v0) (node (node (node p1630 (node (node (node (node p1630 p1630) p1631) (node (node p1630 p1630) p1631)) (node (node p1630 p1630) p1631))) (node p1630 (node p1630 (node (node (node (node p1630 p1630) p1631) (node (node p1630 p1630) p1631)) (node (node p1630 p1630) p1631))))) (node (node p1630 p1630) p1631)))) v1) v1 := c4_intro v1 v0 (node (node (node p1630 (node (node (node (node p1630 p1630) p1631) (node (node p1630 p1630) p1631)) (node (node p1630 p1630) p1631))) (node p1630 (node p1630 (node (node (node (node p1630 p1630) p1631) (node (node p1630 p1630) p1631)) (node (node p1630 p1630) p1631))))) (node (node p1630 p1630) p1631))
              rw [op_c4 hn179 hn180 hn181 hy182]
              show v0 = v0
              rfl
          · by_cases hm183 : c2 v3 v2
            · obtain ⟨p1747, p1748, p1749, p1750, ea183, eb183⟩ := c2_elim hm183
              have e183_0 : (node (node (node (node p1748 p1748) p1749) (node (node p1747 p1747) p1750)) (node (node p1748 p1748) p1749)) = v2 := by grind
              subst e183_0
              have e183_1 : (node p1747 (node (node (node (node p1748 p1748) p1749) (node (node p1747 p1747) p1750)) (node (node p1748 p1748) p1749))) = v3 := by grind
              subst e183_1
              rw [op_c2 hm156 hm183]
              show v0 = (op (op (op v1 (op (node v0 v0) (op (node (node (node (node (node p1748 p1748) p1749) (node (node p1747 p1747) p1750)) (node (node p1748 p1748) p1749)) (node p1747 (node (node (node (node p1748 p1748) p1749) (node (node p1747 p1747) p1750)) (node (node p1748 p1748) p1749)))) p1748))) v1) v1)
              have hn184 : ¬ c1 (node (node (node (node (node p1748 p1748) p1749) (node (node p1747 p1747) p1750)) (node (node p1748 p1748) p1749)) (node p1747 (node (node (node (node p1748 p1748) p1749) (node (node p1747 p1747) p1750)) (node (node p1748 p1748) p1749)))) p1748 := by
                intro h
                obtain ⟨p1770, p1771, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn185 : ¬ c2 (node (node (node (node (node p1748 p1748) p1749) (node (node p1747 p1747) p1750)) (node (node p1748 p1748) p1749)) (node p1747 (node (node (node (node p1748 p1748) p1749) (node (node p1747 p1747) p1750)) (node (node p1748 p1748) p1749)))) p1748 := by
                intro h
                obtain ⟨p1772, p1773, p1774, p1775, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn186 : ¬ c3 (node (node (node (node (node p1748 p1748) p1749) (node (node p1747 p1747) p1750)) (node (node p1748 p1748) p1749)) (node p1747 (node (node (node (node p1748 p1748) p1749) (node (node p1747 p1747) p1750)) (node (node p1748 p1748) p1749)))) p1748 := by
                intro h
                obtain ⟨p1776, p1777, p1778, p1779, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn187 : ¬ c4 (node (node (node (node (node p1748 p1748) p1749) (node (node p1747 p1747) p1750)) (node (node p1748 p1748) p1749)) (node p1747 (node (node (node (node p1748 p1748) p1749) (node (node p1747 p1747) p1750)) (node (node p1748 p1748) p1749)))) p1748 := by
                intro h
                obtain ⟨p1780, p1781, p1782, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn184 hn185 hn186 hn187]
              show v0 = (op (op (op v1 (op (node v0 v0) (node (node (node (node (node (node p1748 p1748) p1749) (node (node p1747 p1747) p1750)) (node (node p1748 p1748) p1749)) (node p1747 (node (node (node (node p1748 p1748) p1749) (node (node p1747 p1747) p1750)) (node (node p1748 p1748) p1749)))) p1748))) v1) v1)
              have hn188 : ¬ c1 (node v0 v0) (node (node (node (node (node (node p1748 p1748) p1749) (node (node p1747 p1747) p1750)) (node (node p1748 p1748) p1749)) (node p1747 (node (node (node (node p1748 p1748) p1749) (node (node p1747 p1747) p1750)) (node (node p1748 p1748) p1749)))) p1748) := by
                intro h
                obtain ⟨p1783, p1784, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn189 : ¬ c2 (node v0 v0) (node (node (node (node (node (node p1748 p1748) p1749) (node (node p1747 p1747) p1750)) (node (node p1748 p1748) p1749)) (node p1747 (node (node (node (node p1748 p1748) p1749) (node (node p1747 p1747) p1750)) (node (node p1748 p1748) p1749)))) p1748) := by
                intro h
                obtain ⟨p1785, p1786, p1787, p1788, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn190 : ¬ c3 (node v0 v0) (node (node (node (node (node (node p1748 p1748) p1749) (node (node p1747 p1747) p1750)) (node (node p1748 p1748) p1749)) (node p1747 (node (node (node (node p1748 p1748) p1749) (node (node p1747 p1747) p1750)) (node (node p1748 p1748) p1749)))) p1748) := by
                intro h
                obtain ⟨p1789, p1790, p1791, p1792, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn191 : ¬ c4 (node v0 v0) (node (node (node (node (node (node p1748 p1748) p1749) (node (node p1747 p1747) p1750)) (node (node p1748 p1748) p1749)) (node p1747 (node (node (node (node p1748 p1748) p1749) (node (node p1747 p1747) p1750)) (node (node p1748 p1748) p1749)))) p1748) := by
                intro h
                obtain ⟨p1793, p1794, p1795, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn188 hn189 hn190 hn191]
              show v0 = (op (op (op v1 (node (node v0 v0) (node (node (node (node (node (node p1748 p1748) p1749) (node (node p1747 p1747) p1750)) (node (node p1748 p1748) p1749)) (node p1747 (node (node (node (node p1748 p1748) p1749) (node (node p1747 p1747) p1750)) (node (node p1748 p1748) p1749)))) p1748))) v1) v1)
              have hn192 : ¬ c1 v1 (node (node v0 v0) (node (node (node (node (node (node p1748 p1748) p1749) (node (node p1747 p1747) p1750)) (node (node p1748 p1748) p1749)) (node p1747 (node (node (node (node p1748 p1748) p1749) (node (node p1747 p1747) p1750)) (node (node p1748 p1748) p1749)))) p1748)) := by
                intro h
                obtain ⟨p1796, p1797, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn193 : ¬ c2 v1 (node (node v0 v0) (node (node (node (node (node (node p1748 p1748) p1749) (node (node p1747 p1747) p1750)) (node (node p1748 p1748) p1749)) (node p1747 (node (node (node (node p1748 p1748) p1749) (node (node p1747 p1747) p1750)) (node (node p1748 p1748) p1749)))) p1748)) := by
                intro h
                obtain ⟨p1798, p1799, p1800, p1801, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn194 : ¬ c3 v1 (node (node v0 v0) (node (node (node (node (node (node p1748 p1748) p1749) (node (node p1747 p1747) p1750)) (node (node p1748 p1748) p1749)) (node p1747 (node (node (node (node p1748 p1748) p1749) (node (node p1747 p1747) p1750)) (node (node p1748 p1748) p1749)))) p1748)) := by
                intro h
                obtain ⟨p1802, p1803, p1804, p1805, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              by_cases hm195 : c4 v1 (node (node v0 v0) (node (node (node (node (node (node p1748 p1748) p1749) (node (node p1747 p1747) p1750)) (node (node p1748 p1748) p1749)) (node p1747 (node (node (node (node p1748 p1748) p1749) (node (node p1747 p1747) p1750)) (node (node p1748 p1748) p1749)))) p1748))
              · obtain ⟨p1806, p1807, p1808, ea195, eb195⟩ := c4_elim hm195
                have e195_0 : (node (node (node (node v0 v0) (node (node (node (node (node (node p1748 p1748) p1749) (node (node p1747 p1747) p1750)) (node (node p1748 p1748) p1749)) (node p1747 (node (node (node (node p1748 p1748) p1749) (node (node p1747 p1747) p1750)) (node (node p1748 p1748) p1749)))) p1748)) (node (node p1807 p1807) p1808)) (node (node v0 v0) (node (node (node (node (node (node p1748 p1748) p1749) (node (node p1747 p1747) p1750)) (node (node p1748 p1748) p1749)) (node p1747 (node (node (node (node p1748 p1748) p1749) (node (node p1747 p1747) p1750)) (node (node p1748 p1748) p1749)))) p1748))) = v1 := by grind
                subst e195_0
                have e195_1 : (node (node v0 v0) (node (node (node (node (node (node p1748 p1748) p1749) (node (node p1747 p1747) p1750)) (node (node p1748 p1748) p1749)) (node p1747 (node (node (node (node p1748 p1748) p1749) (node (node p1747 p1747) p1750)) (node (node p1748 p1748) p1749)))) p1748)) = p1806 := by grind
                subst e195_1
                rw [op_c4 hn192 hn193 hn194 hm195]
                show v0 = (op (op p1807 (node (node (node (node v0 v0) (node (node (node (node (node (node p1748 p1748) p1749) (node (node p1747 p1747) p1750)) (node (node p1748 p1748) p1749)) (node p1747 (node (node (node (node p1748 p1748) p1749) (node (node p1747 p1747) p1750)) (node (node p1748 p1748) p1749)))) p1748)) (node (node p1807 p1807) p1808)) (node (node v0 v0) (node (node (node (node (node (node p1748 p1748) p1749) (node (node p1747 p1747) p1750)) (node (node p1748 p1748) p1749)) (node p1747 (node (node (node (node p1748 p1748) p1749) (node (node p1747 p1747) p1750)) (node (node p1748 p1748) p1749)))) p1748)))) (node (node (node (node v0 v0) (node (node (node (node (node (node p1748 p1748) p1749) (node (node p1747 p1747) p1750)) (node (node p1748 p1748) p1749)) (node p1747 (node (node (node (node p1748 p1748) p1749) (node (node p1747 p1747) p1750)) (node (node p1748 p1748) p1749)))) p1748)) (node (node p1807 p1807) p1808)) (node (node v0 v0) (node (node (node (node (node (node p1748 p1748) p1749) (node (node p1747 p1747) p1750)) (node (node p1748 p1748) p1749)) (node p1747 (node (node (node (node p1748 p1748) p1749) (node (node p1747 p1747) p1750)) (node (node p1748 p1748) p1749)))) p1748))))
                have hn196 : ¬ c1 p1807 (node (node (node (node v0 v0) (node (node (node (node (node (node p1748 p1748) p1749) (node (node p1747 p1747) p1750)) (node (node p1748 p1748) p1749)) (node p1747 (node (node (node (node p1748 p1748) p1749) (node (node p1747 p1747) p1750)) (node (node p1748 p1748) p1749)))) p1748)) (node (node p1807 p1807) p1808)) (node (node v0 v0) (node (node (node (node (node (node p1748 p1748) p1749) (node (node p1747 p1747) p1750)) (node (node p1748 p1748) p1749)) (node p1747 (node (node (node (node p1748 p1748) p1749) (node (node p1747 p1747) p1750)) (node (node p1748 p1748) p1749)))) p1748))) := by
                  intro h
                  obtain ⟨p1827, p1828, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn197 : ¬ c2 p1807 (node (node (node (node v0 v0) (node (node (node (node (node (node p1748 p1748) p1749) (node (node p1747 p1747) p1750)) (node (node p1748 p1748) p1749)) (node p1747 (node (node (node (node p1748 p1748) p1749) (node (node p1747 p1747) p1750)) (node (node p1748 p1748) p1749)))) p1748)) (node (node p1807 p1807) p1808)) (node (node v0 v0) (node (node (node (node (node (node p1748 p1748) p1749) (node (node p1747 p1747) p1750)) (node (node p1748 p1748) p1749)) (node p1747 (node (node (node (node p1748 p1748) p1749) (node (node p1747 p1747) p1750)) (node (node p1748 p1748) p1749)))) p1748))) := by
                  intro h
                  obtain ⟨p1829, p1830, p1831, p1832, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn198 : ¬ c3 p1807 (node (node (node (node v0 v0) (node (node (node (node (node (node p1748 p1748) p1749) (node (node p1747 p1747) p1750)) (node (node p1748 p1748) p1749)) (node p1747 (node (node (node (node p1748 p1748) p1749) (node (node p1747 p1747) p1750)) (node (node p1748 p1748) p1749)))) p1748)) (node (node p1807 p1807) p1808)) (node (node v0 v0) (node (node (node (node (node (node p1748 p1748) p1749) (node (node p1747 p1747) p1750)) (node (node p1748 p1748) p1749)) (node p1747 (node (node (node (node p1748 p1748) p1749) (node (node p1747 p1747) p1750)) (node (node p1748 p1748) p1749)))) p1748))) := by
                  intro h
                  obtain ⟨p1833, p1834, p1835, p1836, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn199 : ¬ c4 p1807 (node (node (node (node v0 v0) (node (node (node (node (node (node p1748 p1748) p1749) (node (node p1747 p1747) p1750)) (node (node p1748 p1748) p1749)) (node p1747 (node (node (node (node p1748 p1748) p1749) (node (node p1747 p1747) p1750)) (node (node p1748 p1748) p1749)))) p1748)) (node (node p1807 p1807) p1808)) (node (node v0 v0) (node (node (node (node (node (node p1748 p1748) p1749) (node (node p1747 p1747) p1750)) (node (node p1748 p1748) p1749)) (node p1747 (node (node (node (node p1748 p1748) p1749) (node (node p1747 p1747) p1750)) (node (node p1748 p1748) p1749)))) p1748))) := by
                  intro h
                  obtain ⟨p1837, p1838, p1839, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                rw [op_free hn196 hn197 hn198 hn199]
                show v0 = (op (node p1807 (node (node (node (node v0 v0) (node (node (node (node (node (node p1748 p1748) p1749) (node (node p1747 p1747) p1750)) (node (node p1748 p1748) p1749)) (node p1747 (node (node (node (node p1748 p1748) p1749) (node (node p1747 p1747) p1750)) (node (node p1748 p1748) p1749)))) p1748)) (node (node p1807 p1807) p1808)) (node (node v0 v0) (node (node (node (node (node (node p1748 p1748) p1749) (node (node p1747 p1747) p1750)) (node (node p1748 p1748) p1749)) (node p1747 (node (node (node (node p1748 p1748) p1749) (node (node p1747 p1747) p1750)) (node (node p1748 p1748) p1749)))) p1748)))) (node (node (node (node v0 v0) (node (node (node (node (node (node p1748 p1748) p1749) (node (node p1747 p1747) p1750)) (node (node p1748 p1748) p1749)) (node p1747 (node (node (node (node p1748 p1748) p1749) (node (node p1747 p1747) p1750)) (node (node p1748 p1748) p1749)))) p1748)) (node (node p1807 p1807) p1808)) (node (node v0 v0) (node (node (node (node (node (node p1748 p1748) p1749) (node (node p1747 p1747) p1750)) (node (node p1748 p1748) p1749)) (node p1747 (node (node (node (node p1748 p1748) p1749) (node (node p1747 p1747) p1750)) (node (node p1748 p1748) p1749)))) p1748))))
                have hn200 : ¬ c1 (node p1807 (node (node (node (node v0 v0) (node (node (node (node (node (node p1748 p1748) p1749) (node (node p1747 p1747) p1750)) (node (node p1748 p1748) p1749)) (node p1747 (node (node (node (node p1748 p1748) p1749) (node (node p1747 p1747) p1750)) (node (node p1748 p1748) p1749)))) p1748)) (node (node p1807 p1807) p1808)) (node (node v0 v0) (node (node (node (node (node (node p1748 p1748) p1749) (node (node p1747 p1747) p1750)) (node (node p1748 p1748) p1749)) (node p1747 (node (node (node (node p1748 p1748) p1749) (node (node p1747 p1747) p1750)) (node (node p1748 p1748) p1749)))) p1748)))) (node (node (node (node v0 v0) (node (node (node (node (node (node p1748 p1748) p1749) (node (node p1747 p1747) p1750)) (node (node p1748 p1748) p1749)) (node p1747 (node (node (node (node p1748 p1748) p1749) (node (node p1747 p1747) p1750)) (node (node p1748 p1748) p1749)))) p1748)) (node (node p1807 p1807) p1808)) (node (node v0 v0) (node (node (node (node (node (node p1748 p1748) p1749) (node (node p1747 p1747) p1750)) (node (node p1748 p1748) p1749)) (node p1747 (node (node (node (node p1748 p1748) p1749) (node (node p1747 p1747) p1750)) (node (node p1748 p1748) p1749)))) p1748))) := by
                  intro h
                  obtain ⟨p1840, p1841, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hy201 : c2 (node p1807 (node (node (node (node v0 v0) (node (node (node (node (node (node p1748 p1748) p1749) (node (node p1747 p1747) p1750)) (node (node p1748 p1748) p1749)) (node p1747 (node (node (node (node p1748 p1748) p1749) (node (node p1747 p1747) p1750)) (node (node p1748 p1748) p1749)))) p1748)) (node (node p1807 p1807) p1808)) (node (node v0 v0) (node (node (node (node (node (node p1748 p1748) p1749) (node (node p1747 p1747) p1750)) (node (node p1748 p1748) p1749)) (node p1747 (node (node (node (node p1748 p1748) p1749) (node (node p1747 p1747) p1750)) (node (node p1748 p1748) p1749)))) p1748)))) (node (node (node (node v0 v0) (node (node (node (node (node (node p1748 p1748) p1749) (node (node p1747 p1747) p1750)) (node (node p1748 p1748) p1749)) (node p1747 (node (node (node (node p1748 p1748) p1749) (node (node p1747 p1747) p1750)) (node (node p1748 p1748) p1749)))) p1748)) (node (node p1807 p1807) p1808)) (node (node v0 v0) (node (node (node (node (node (node p1748 p1748) p1749) (node (node p1747 p1747) p1750)) (node (node p1748 p1748) p1749)) (node p1747 (node (node (node (node p1748 p1748) p1749) (node (node p1747 p1747) p1750)) (node (node p1748 p1748) p1749)))) p1748))) := c2_intro p1807 v0 (node (node (node (node (node (node p1748 p1748) p1749) (node (node p1747 p1747) p1750)) (node (node p1748 p1748) p1749)) (node p1747 (node (node (node (node p1748 p1748) p1749) (node (node p1747 p1747) p1750)) (node (node p1748 p1748) p1749)))) p1748) p1808
                rw [op_c2 hn200 hy201]
                show v0 = v0
                rfl
              · rw [op_free hn192 hn193 hn194 hm195]
                show v0 = (op (op (node v1 (node (node v0 v0) (node (node (node (node (node (node p1748 p1748) p1749) (node (node p1747 p1747) p1750)) (node (node p1748 p1748) p1749)) (node p1747 (node (node (node (node p1748 p1748) p1749) (node (node p1747 p1747) p1750)) (node (node p1748 p1748) p1749)))) p1748))) v1) v1)
                have hn202 : ¬ c1 (node v1 (node (node v0 v0) (node (node (node (node (node (node p1748 p1748) p1749) (node (node p1747 p1747) p1750)) (node (node p1748 p1748) p1749)) (node p1747 (node (node (node (node p1748 p1748) p1749) (node (node p1747 p1747) p1750)) (node (node p1748 p1748) p1749)))) p1748))) v1 := by
                  intro h
                  obtain ⟨p1846, p1847, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn203 : ¬ c2 (node v1 (node (node v0 v0) (node (node (node (node (node (node p1748 p1748) p1749) (node (node p1747 p1747) p1750)) (node (node p1748 p1748) p1749)) (node p1747 (node (node (node (node p1748 p1748) p1749) (node (node p1747 p1747) p1750)) (node (node p1748 p1748) p1749)))) p1748))) v1 := by
                  intro h
                  obtain ⟨p1848, p1849, p1850, p1851, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn204 : ¬ c3 (node v1 (node (node v0 v0) (node (node (node (node (node (node p1748 p1748) p1749) (node (node p1747 p1747) p1750)) (node (node p1748 p1748) p1749)) (node p1747 (node (node (node (node p1748 p1748) p1749) (node (node p1747 p1747) p1750)) (node (node p1748 p1748) p1749)))) p1748))) v1 := by
                  intro h
                  obtain ⟨p1852, p1853, p1854, p1855, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn205 : ¬ c4 (node v1 (node (node v0 v0) (node (node (node (node (node (node p1748 p1748) p1749) (node (node p1747 p1747) p1750)) (node (node p1748 p1748) p1749)) (node p1747 (node (node (node (node p1748 p1748) p1749) (node (node p1747 p1747) p1750)) (node (node p1748 p1748) p1749)))) p1748))) v1 := by
                  intro h
                  obtain ⟨p1856, p1857, p1858, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                rw [op_free hn202 hn203 hn204 hn205]
                show v0 = (op (node (node v1 (node (node v0 v0) (node (node (node (node (node (node p1748 p1748) p1749) (node (node p1747 p1747) p1750)) (node (node p1748 p1748) p1749)) (node p1747 (node (node (node (node p1748 p1748) p1749) (node (node p1747 p1747) p1750)) (node (node p1748 p1748) p1749)))) p1748))) v1) v1)
                have hn206 : ¬ c1 (node (node v1 (node (node v0 v0) (node (node (node (node (node (node p1748 p1748) p1749) (node (node p1747 p1747) p1750)) (node (node p1748 p1748) p1749)) (node p1747 (node (node (node (node p1748 p1748) p1749) (node (node p1747 p1747) p1750)) (node (node p1748 p1748) p1749)))) p1748))) v1) v1 := by
                  intro h
                  obtain ⟨p1859, p1860, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn207 : ¬ c2 (node (node v1 (node (node v0 v0) (node (node (node (node (node (node p1748 p1748) p1749) (node (node p1747 p1747) p1750)) (node (node p1748 p1748) p1749)) (node p1747 (node (node (node (node p1748 p1748) p1749) (node (node p1747 p1747) p1750)) (node (node p1748 p1748) p1749)))) p1748))) v1) v1 := by
                  intro h
                  obtain ⟨p1861, p1862, p1863, p1864, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn208 : ¬ c3 (node (node v1 (node (node v0 v0) (node (node (node (node (node (node p1748 p1748) p1749) (node (node p1747 p1747) p1750)) (node (node p1748 p1748) p1749)) (node p1747 (node (node (node (node p1748 p1748) p1749) (node (node p1747 p1747) p1750)) (node (node p1748 p1748) p1749)))) p1748))) v1) v1 := by
                  intro h
                  obtain ⟨p1865, p1866, p1867, p1868, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hy209 : c4 (node (node v1 (node (node v0 v0) (node (node (node (node (node (node p1748 p1748) p1749) (node (node p1747 p1747) p1750)) (node (node p1748 p1748) p1749)) (node p1747 (node (node (node (node p1748 p1748) p1749) (node (node p1747 p1747) p1750)) (node (node p1748 p1748) p1749)))) p1748))) v1) v1 := c4_intro v1 v0 (node (node (node (node (node (node p1748 p1748) p1749) (node (node p1747 p1747) p1750)) (node (node p1748 p1748) p1749)) (node p1747 (node (node (node (node p1748 p1748) p1749) (node (node p1747 p1747) p1750)) (node (node p1748 p1748) p1749)))) p1748)
                rw [op_c4 hn206 hn207 hn208 hy209]
                show v0 = v0
                rfl
            · by_cases hm210 : c3 v3 v2
              · obtain ⟨p1872, p1873, p1874, p1875, ea210, eb210⟩ := c3_elim hm210
                have e210_0 : (node p1873 (node (node p1874 p1874) (node (node p1872 p1872) (node (node p1873 p1873) p1875)))) = v2 := by grind
                subst e210_0
                have e210_1 : (node p1872 (node p1873 (node (node p1874 p1874) (node (node p1872 p1872) (node (node p1873 p1873) p1875))))) = v3 := by grind
                subst e210_1
                rw [op_c3 hm156 hm183 hm210]
                show v0 = (op (op (op v1 (op (node v0 v0) (op (node (node p1873 (node (node p1874 p1874) (node (node p1872 p1872) (node (node p1873 p1873) p1875)))) (node p1872 (node p1873 (node (node p1874 p1874) (node (node p1872 p1872) (node (node p1873 p1873) p1875)))))) p1874))) v1) v1)
                have hn211 : ¬ c1 (node (node p1873 (node (node p1874 p1874) (node (node p1872 p1872) (node (node p1873 p1873) p1875)))) (node p1872 (node p1873 (node (node p1874 p1874) (node (node p1872 p1872) (node (node p1873 p1873) p1875)))))) p1874 := by
                  intro h
                  obtain ⟨p1899, p1900, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn212 : ¬ c2 (node (node p1873 (node (node p1874 p1874) (node (node p1872 p1872) (node (node p1873 p1873) p1875)))) (node p1872 (node p1873 (node (node p1874 p1874) (node (node p1872 p1872) (node (node p1873 p1873) p1875)))))) p1874 := by
                  intro h
                  obtain ⟨p1901, p1902, p1903, p1904, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn213 : ¬ c3 (node (node p1873 (node (node p1874 p1874) (node (node p1872 p1872) (node (node p1873 p1873) p1875)))) (node p1872 (node p1873 (node (node p1874 p1874) (node (node p1872 p1872) (node (node p1873 p1873) p1875)))))) p1874 := by
                  intro h
                  obtain ⟨p1905, p1906, p1907, p1908, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn214 : ¬ c4 (node (node p1873 (node (node p1874 p1874) (node (node p1872 p1872) (node (node p1873 p1873) p1875)))) (node p1872 (node p1873 (node (node p1874 p1874) (node (node p1872 p1872) (node (node p1873 p1873) p1875)))))) p1874 := by
                  intro h
                  obtain ⟨p1909, p1910, p1911, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                rw [op_free hn211 hn212 hn213 hn214]
                show v0 = (op (op (op v1 (op (node v0 v0) (node (node (node p1873 (node (node p1874 p1874) (node (node p1872 p1872) (node (node p1873 p1873) p1875)))) (node p1872 (node p1873 (node (node p1874 p1874) (node (node p1872 p1872) (node (node p1873 p1873) p1875)))))) p1874))) v1) v1)
                have hn215 : ¬ c1 (node v0 v0) (node (node (node p1873 (node (node p1874 p1874) (node (node p1872 p1872) (node (node p1873 p1873) p1875)))) (node p1872 (node p1873 (node (node p1874 p1874) (node (node p1872 p1872) (node (node p1873 p1873) p1875)))))) p1874) := by
                  intro h
                  obtain ⟨p1912, p1913, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn216 : ¬ c2 (node v0 v0) (node (node (node p1873 (node (node p1874 p1874) (node (node p1872 p1872) (node (node p1873 p1873) p1875)))) (node p1872 (node p1873 (node (node p1874 p1874) (node (node p1872 p1872) (node (node p1873 p1873) p1875)))))) p1874) := by
                  intro h
                  obtain ⟨p1914, p1915, p1916, p1917, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn217 : ¬ c3 (node v0 v0) (node (node (node p1873 (node (node p1874 p1874) (node (node p1872 p1872) (node (node p1873 p1873) p1875)))) (node p1872 (node p1873 (node (node p1874 p1874) (node (node p1872 p1872) (node (node p1873 p1873) p1875)))))) p1874) := by
                  intro h
                  obtain ⟨p1918, p1919, p1920, p1921, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn218 : ¬ c4 (node v0 v0) (node (node (node p1873 (node (node p1874 p1874) (node (node p1872 p1872) (node (node p1873 p1873) p1875)))) (node p1872 (node p1873 (node (node p1874 p1874) (node (node p1872 p1872) (node (node p1873 p1873) p1875)))))) p1874) := by
                  intro h
                  obtain ⟨p1922, p1923, p1924, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                rw [op_free hn215 hn216 hn217 hn218]
                show v0 = (op (op (op v1 (node (node v0 v0) (node (node (node p1873 (node (node p1874 p1874) (node (node p1872 p1872) (node (node p1873 p1873) p1875)))) (node p1872 (node p1873 (node (node p1874 p1874) (node (node p1872 p1872) (node (node p1873 p1873) p1875)))))) p1874))) v1) v1)
                have hn219 : ¬ c1 v1 (node (node v0 v0) (node (node (node p1873 (node (node p1874 p1874) (node (node p1872 p1872) (node (node p1873 p1873) p1875)))) (node p1872 (node p1873 (node (node p1874 p1874) (node (node p1872 p1872) (node (node p1873 p1873) p1875)))))) p1874)) := by
                  intro h
                  obtain ⟨p1925, p1926, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn220 : ¬ c2 v1 (node (node v0 v0) (node (node (node p1873 (node (node p1874 p1874) (node (node p1872 p1872) (node (node p1873 p1873) p1875)))) (node p1872 (node p1873 (node (node p1874 p1874) (node (node p1872 p1872) (node (node p1873 p1873) p1875)))))) p1874)) := by
                  intro h
                  obtain ⟨p1927, p1928, p1929, p1930, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn221 : ¬ c3 v1 (node (node v0 v0) (node (node (node p1873 (node (node p1874 p1874) (node (node p1872 p1872) (node (node p1873 p1873) p1875)))) (node p1872 (node p1873 (node (node p1874 p1874) (node (node p1872 p1872) (node (node p1873 p1873) p1875)))))) p1874)) := by
                  intro h
                  obtain ⟨p1931, p1932, p1933, p1934, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                by_cases hm222 : c4 v1 (node (node v0 v0) (node (node (node p1873 (node (node p1874 p1874) (node (node p1872 p1872) (node (node p1873 p1873) p1875)))) (node p1872 (node p1873 (node (node p1874 p1874) (node (node p1872 p1872) (node (node p1873 p1873) p1875)))))) p1874))
                · obtain ⟨p1935, p1936, p1937, ea222, eb222⟩ := c4_elim hm222
                  have e222_0 : (node (node (node (node v0 v0) (node (node (node p1873 (node (node p1874 p1874) (node (node p1872 p1872) (node (node p1873 p1873) p1875)))) (node p1872 (node p1873 (node (node p1874 p1874) (node (node p1872 p1872) (node (node p1873 p1873) p1875)))))) p1874)) (node (node p1936 p1936) p1937)) (node (node v0 v0) (node (node (node p1873 (node (node p1874 p1874) (node (node p1872 p1872) (node (node p1873 p1873) p1875)))) (node p1872 (node p1873 (node (node p1874 p1874) (node (node p1872 p1872) (node (node p1873 p1873) p1875)))))) p1874))) = v1 := by grind
                  subst e222_0
                  have e222_1 : (node (node v0 v0) (node (node (node p1873 (node (node p1874 p1874) (node (node p1872 p1872) (node (node p1873 p1873) p1875)))) (node p1872 (node p1873 (node (node p1874 p1874) (node (node p1872 p1872) (node (node p1873 p1873) p1875)))))) p1874)) = p1935 := by grind
                  subst e222_1
                  rw [op_c4 hn219 hn220 hn221 hm222]
                  show v0 = (op (op p1936 (node (node (node (node v0 v0) (node (node (node p1873 (node (node p1874 p1874) (node (node p1872 p1872) (node (node p1873 p1873) p1875)))) (node p1872 (node p1873 (node (node p1874 p1874) (node (node p1872 p1872) (node (node p1873 p1873) p1875)))))) p1874)) (node (node p1936 p1936) p1937)) (node (node v0 v0) (node (node (node p1873 (node (node p1874 p1874) (node (node p1872 p1872) (node (node p1873 p1873) p1875)))) (node p1872 (node p1873 (node (node p1874 p1874) (node (node p1872 p1872) (node (node p1873 p1873) p1875)))))) p1874)))) (node (node (node (node v0 v0) (node (node (node p1873 (node (node p1874 p1874) (node (node p1872 p1872) (node (node p1873 p1873) p1875)))) (node p1872 (node p1873 (node (node p1874 p1874) (node (node p1872 p1872) (node (node p1873 p1873) p1875)))))) p1874)) (node (node p1936 p1936) p1937)) (node (node v0 v0) (node (node (node p1873 (node (node p1874 p1874) (node (node p1872 p1872) (node (node p1873 p1873) p1875)))) (node p1872 (node p1873 (node (node p1874 p1874) (node (node p1872 p1872) (node (node p1873 p1873) p1875)))))) p1874))))
                  have hn223 : ¬ c1 p1936 (node (node (node (node v0 v0) (node (node (node p1873 (node (node p1874 p1874) (node (node p1872 p1872) (node (node p1873 p1873) p1875)))) (node p1872 (node p1873 (node (node p1874 p1874) (node (node p1872 p1872) (node (node p1873 p1873) p1875)))))) p1874)) (node (node p1936 p1936) p1937)) (node (node v0 v0) (node (node (node p1873 (node (node p1874 p1874) (node (node p1872 p1872) (node (node p1873 p1873) p1875)))) (node p1872 (node p1873 (node (node p1874 p1874) (node (node p1872 p1872) (node (node p1873 p1873) p1875)))))) p1874))) := by
                    intro h
                    obtain ⟨p1960, p1961, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn224 : ¬ c2 p1936 (node (node (node (node v0 v0) (node (node (node p1873 (node (node p1874 p1874) (node (node p1872 p1872) (node (node p1873 p1873) p1875)))) (node p1872 (node p1873 (node (node p1874 p1874) (node (node p1872 p1872) (node (node p1873 p1873) p1875)))))) p1874)) (node (node p1936 p1936) p1937)) (node (node v0 v0) (node (node (node p1873 (node (node p1874 p1874) (node (node p1872 p1872) (node (node p1873 p1873) p1875)))) (node p1872 (node p1873 (node (node p1874 p1874) (node (node p1872 p1872) (node (node p1873 p1873) p1875)))))) p1874))) := by
                    intro h
                    obtain ⟨p1962, p1963, p1964, p1965, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn225 : ¬ c3 p1936 (node (node (node (node v0 v0) (node (node (node p1873 (node (node p1874 p1874) (node (node p1872 p1872) (node (node p1873 p1873) p1875)))) (node p1872 (node p1873 (node (node p1874 p1874) (node (node p1872 p1872) (node (node p1873 p1873) p1875)))))) p1874)) (node (node p1936 p1936) p1937)) (node (node v0 v0) (node (node (node p1873 (node (node p1874 p1874) (node (node p1872 p1872) (node (node p1873 p1873) p1875)))) (node p1872 (node p1873 (node (node p1874 p1874) (node (node p1872 p1872) (node (node p1873 p1873) p1875)))))) p1874))) := by
                    intro h
                    obtain ⟨p1966, p1967, p1968, p1969, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn226 : ¬ c4 p1936 (node (node (node (node v0 v0) (node (node (node p1873 (node (node p1874 p1874) (node (node p1872 p1872) (node (node p1873 p1873) p1875)))) (node p1872 (node p1873 (node (node p1874 p1874) (node (node p1872 p1872) (node (node p1873 p1873) p1875)))))) p1874)) (node (node p1936 p1936) p1937)) (node (node v0 v0) (node (node (node p1873 (node (node p1874 p1874) (node (node p1872 p1872) (node (node p1873 p1873) p1875)))) (node p1872 (node p1873 (node (node p1874 p1874) (node (node p1872 p1872) (node (node p1873 p1873) p1875)))))) p1874))) := by
                    intro h
                    obtain ⟨p1970, p1971, p1972, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  rw [op_free hn223 hn224 hn225 hn226]
                  show v0 = (op (node p1936 (node (node (node (node v0 v0) (node (node (node p1873 (node (node p1874 p1874) (node (node p1872 p1872) (node (node p1873 p1873) p1875)))) (node p1872 (node p1873 (node (node p1874 p1874) (node (node p1872 p1872) (node (node p1873 p1873) p1875)))))) p1874)) (node (node p1936 p1936) p1937)) (node (node v0 v0) (node (node (node p1873 (node (node p1874 p1874) (node (node p1872 p1872) (node (node p1873 p1873) p1875)))) (node p1872 (node p1873 (node (node p1874 p1874) (node (node p1872 p1872) (node (node p1873 p1873) p1875)))))) p1874)))) (node (node (node (node v0 v0) (node (node (node p1873 (node (node p1874 p1874) (node (node p1872 p1872) (node (node p1873 p1873) p1875)))) (node p1872 (node p1873 (node (node p1874 p1874) (node (node p1872 p1872) (node (node p1873 p1873) p1875)))))) p1874)) (node (node p1936 p1936) p1937)) (node (node v0 v0) (node (node (node p1873 (node (node p1874 p1874) (node (node p1872 p1872) (node (node p1873 p1873) p1875)))) (node p1872 (node p1873 (node (node p1874 p1874) (node (node p1872 p1872) (node (node p1873 p1873) p1875)))))) p1874))))
                  have hn227 : ¬ c1 (node p1936 (node (node (node (node v0 v0) (node (node (node p1873 (node (node p1874 p1874) (node (node p1872 p1872) (node (node p1873 p1873) p1875)))) (node p1872 (node p1873 (node (node p1874 p1874) (node (node p1872 p1872) (node (node p1873 p1873) p1875)))))) p1874)) (node (node p1936 p1936) p1937)) (node (node v0 v0) (node (node (node p1873 (node (node p1874 p1874) (node (node p1872 p1872) (node (node p1873 p1873) p1875)))) (node p1872 (node p1873 (node (node p1874 p1874) (node (node p1872 p1872) (node (node p1873 p1873) p1875)))))) p1874)))) (node (node (node (node v0 v0) (node (node (node p1873 (node (node p1874 p1874) (node (node p1872 p1872) (node (node p1873 p1873) p1875)))) (node p1872 (node p1873 (node (node p1874 p1874) (node (node p1872 p1872) (node (node p1873 p1873) p1875)))))) p1874)) (node (node p1936 p1936) p1937)) (node (node v0 v0) (node (node (node p1873 (node (node p1874 p1874) (node (node p1872 p1872) (node (node p1873 p1873) p1875)))) (node p1872 (node p1873 (node (node p1874 p1874) (node (node p1872 p1872) (node (node p1873 p1873) p1875)))))) p1874))) := by
                    intro h
                    obtain ⟨p1973, p1974, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hy228 : c2 (node p1936 (node (node (node (node v0 v0) (node (node (node p1873 (node (node p1874 p1874) (node (node p1872 p1872) (node (node p1873 p1873) p1875)))) (node p1872 (node p1873 (node (node p1874 p1874) (node (node p1872 p1872) (node (node p1873 p1873) p1875)))))) p1874)) (node (node p1936 p1936) p1937)) (node (node v0 v0) (node (node (node p1873 (node (node p1874 p1874) (node (node p1872 p1872) (node (node p1873 p1873) p1875)))) (node p1872 (node p1873 (node (node p1874 p1874) (node (node p1872 p1872) (node (node p1873 p1873) p1875)))))) p1874)))) (node (node (node (node v0 v0) (node (node (node p1873 (node (node p1874 p1874) (node (node p1872 p1872) (node (node p1873 p1873) p1875)))) (node p1872 (node p1873 (node (node p1874 p1874) (node (node p1872 p1872) (node (node p1873 p1873) p1875)))))) p1874)) (node (node p1936 p1936) p1937)) (node (node v0 v0) (node (node (node p1873 (node (node p1874 p1874) (node (node p1872 p1872) (node (node p1873 p1873) p1875)))) (node p1872 (node p1873 (node (node p1874 p1874) (node (node p1872 p1872) (node (node p1873 p1873) p1875)))))) p1874))) := c2_intro p1936 v0 (node (node (node p1873 (node (node p1874 p1874) (node (node p1872 p1872) (node (node p1873 p1873) p1875)))) (node p1872 (node p1873 (node (node p1874 p1874) (node (node p1872 p1872) (node (node p1873 p1873) p1875)))))) p1874) p1937
                  rw [op_c2 hn227 hy228]
                  show v0 = v0
                  rfl
                · rw [op_free hn219 hn220 hn221 hm222]
                  show v0 = (op (op (node v1 (node (node v0 v0) (node (node (node p1873 (node (node p1874 p1874) (node (node p1872 p1872) (node (node p1873 p1873) p1875)))) (node p1872 (node p1873 (node (node p1874 p1874) (node (node p1872 p1872) (node (node p1873 p1873) p1875)))))) p1874))) v1) v1)
                  have hn229 : ¬ c1 (node v1 (node (node v0 v0) (node (node (node p1873 (node (node p1874 p1874) (node (node p1872 p1872) (node (node p1873 p1873) p1875)))) (node p1872 (node p1873 (node (node p1874 p1874) (node (node p1872 p1872) (node (node p1873 p1873) p1875)))))) p1874))) v1 := by
                    intro h
                    obtain ⟨p1979, p1980, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn230 : ¬ c2 (node v1 (node (node v0 v0) (node (node (node p1873 (node (node p1874 p1874) (node (node p1872 p1872) (node (node p1873 p1873) p1875)))) (node p1872 (node p1873 (node (node p1874 p1874) (node (node p1872 p1872) (node (node p1873 p1873) p1875)))))) p1874))) v1 := by
                    intro h
                    obtain ⟨p1981, p1982, p1983, p1984, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn231 : ¬ c3 (node v1 (node (node v0 v0) (node (node (node p1873 (node (node p1874 p1874) (node (node p1872 p1872) (node (node p1873 p1873) p1875)))) (node p1872 (node p1873 (node (node p1874 p1874) (node (node p1872 p1872) (node (node p1873 p1873) p1875)))))) p1874))) v1 := by
                    intro h
                    obtain ⟨p1985, p1986, p1987, p1988, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn232 : ¬ c4 (node v1 (node (node v0 v0) (node (node (node p1873 (node (node p1874 p1874) (node (node p1872 p1872) (node (node p1873 p1873) p1875)))) (node p1872 (node p1873 (node (node p1874 p1874) (node (node p1872 p1872) (node (node p1873 p1873) p1875)))))) p1874))) v1 := by
                    intro h
                    obtain ⟨p1989, p1990, p1991, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  rw [op_free hn229 hn230 hn231 hn232]
                  show v0 = (op (node (node v1 (node (node v0 v0) (node (node (node p1873 (node (node p1874 p1874) (node (node p1872 p1872) (node (node p1873 p1873) p1875)))) (node p1872 (node p1873 (node (node p1874 p1874) (node (node p1872 p1872) (node (node p1873 p1873) p1875)))))) p1874))) v1) v1)
                  have hn233 : ¬ c1 (node (node v1 (node (node v0 v0) (node (node (node p1873 (node (node p1874 p1874) (node (node p1872 p1872) (node (node p1873 p1873) p1875)))) (node p1872 (node p1873 (node (node p1874 p1874) (node (node p1872 p1872) (node (node p1873 p1873) p1875)))))) p1874))) v1) v1 := by
                    intro h
                    obtain ⟨p1992, p1993, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn234 : ¬ c2 (node (node v1 (node (node v0 v0) (node (node (node p1873 (node (node p1874 p1874) (node (node p1872 p1872) (node (node p1873 p1873) p1875)))) (node p1872 (node p1873 (node (node p1874 p1874) (node (node p1872 p1872) (node (node p1873 p1873) p1875)))))) p1874))) v1) v1 := by
                    intro h
                    obtain ⟨p1994, p1995, p1996, p1997, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn235 : ¬ c3 (node (node v1 (node (node v0 v0) (node (node (node p1873 (node (node p1874 p1874) (node (node p1872 p1872) (node (node p1873 p1873) p1875)))) (node p1872 (node p1873 (node (node p1874 p1874) (node (node p1872 p1872) (node (node p1873 p1873) p1875)))))) p1874))) v1) v1 := by
                    intro h
                    obtain ⟨p1998, p1999, p2000, p2001, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hy236 : c4 (node (node v1 (node (node v0 v0) (node (node (node p1873 (node (node p1874 p1874) (node (node p1872 p1872) (node (node p1873 p1873) p1875)))) (node p1872 (node p1873 (node (node p1874 p1874) (node (node p1872 p1872) (node (node p1873 p1873) p1875)))))) p1874))) v1) v1 := c4_intro v1 v0 (node (node (node p1873 (node (node p1874 p1874) (node (node p1872 p1872) (node (node p1873 p1873) p1875)))) (node p1872 (node p1873 (node (node p1874 p1874) (node (node p1872 p1872) (node (node p1873 p1873) p1875)))))) p1874)
                  rw [op_c4 hn233 hn234 hn235 hy236]
                  show v0 = v0
                  rfl
              · by_cases hm237 : c4 v3 v2
                · obtain ⟨p2005, p2006, p2007, ea237, eb237⟩ := c4_elim hm237
                  have e237_0 : (node (node v2 (node (node p2006 p2006) p2007)) v2) = v3 := by grind
                  subst e237_0
                  have e237_1 : v2 = p2005 := by grind
                  subst e237_1
                  rw [op_c4 hm156 hm183 hm210 hm237]
                  show v0 = (op (op (op v1 (op (node v0 v0) (op (node v2 (node (node v2 (node (node p2006 p2006) p2007)) v2)) p2006))) v1) v1)
                  have hn238 : ¬ c1 (node v2 (node (node v2 (node (node p2006 p2006) p2007)) v2)) p2006 := by
                    intro h
                    obtain ⟨p2034, p2035, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn239 : ¬ c2 (node v2 (node (node v2 (node (node p2006 p2006) p2007)) v2)) p2006 := by
                    intro h
                    obtain ⟨p2036, p2037, p2038, p2039, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn240 : ¬ c3 (node v2 (node (node v2 (node (node p2006 p2006) p2007)) v2)) p2006 := by
                    intro h
                    obtain ⟨p2040, p2041, p2042, p2043, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn241 : ¬ c4 (node v2 (node (node v2 (node (node p2006 p2006) p2007)) v2)) p2006 := by
                    intro h
                    obtain ⟨p2044, p2045, p2046, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  rw [op_free hn238 hn239 hn240 hn241]
                  show v0 = (op (op (op v1 (op (node v0 v0) (node (node v2 (node (node v2 (node (node p2006 p2006) p2007)) v2)) p2006))) v1) v1)
                  have hn242 : ¬ c1 (node v0 v0) (node (node v2 (node (node v2 (node (node p2006 p2006) p2007)) v2)) p2006) := by
                    intro h
                    obtain ⟨p2047, p2048, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn243 : ¬ c2 (node v0 v0) (node (node v2 (node (node v2 (node (node p2006 p2006) p2007)) v2)) p2006) := by
                    intro h
                    obtain ⟨p2049, p2050, p2051, p2052, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn244 : ¬ c3 (node v0 v0) (node (node v2 (node (node v2 (node (node p2006 p2006) p2007)) v2)) p2006) := by
                    intro h
                    obtain ⟨p2053, p2054, p2055, p2056, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn245 : ¬ c4 (node v0 v0) (node (node v2 (node (node v2 (node (node p2006 p2006) p2007)) v2)) p2006) := by
                    intro h
                    obtain ⟨p2057, p2058, p2059, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  rw [op_free hn242 hn243 hn244 hn245]
                  show v0 = (op (op (op v1 (node (node v0 v0) (node (node v2 (node (node v2 (node (node p2006 p2006) p2007)) v2)) p2006))) v1) v1)
                  have hn246 : ¬ c1 v1 (node (node v0 v0) (node (node v2 (node (node v2 (node (node p2006 p2006) p2007)) v2)) p2006)) := by
                    intro h
                    obtain ⟨p2060, p2061, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn247 : ¬ c2 v1 (node (node v0 v0) (node (node v2 (node (node v2 (node (node p2006 p2006) p2007)) v2)) p2006)) := by
                    intro h
                    obtain ⟨p2062, p2063, p2064, p2065, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn248 : ¬ c3 v1 (node (node v0 v0) (node (node v2 (node (node v2 (node (node p2006 p2006) p2007)) v2)) p2006)) := by
                    intro h
                    obtain ⟨p2066, p2067, p2068, p2069, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  by_cases hm249 : c4 v1 (node (node v0 v0) (node (node v2 (node (node v2 (node (node p2006 p2006) p2007)) v2)) p2006))
                  · obtain ⟨p2070, p2071, p2072, ea249, eb249⟩ := c4_elim hm249
                    have e249_0 : (node (node (node (node v0 v0) (node (node v2 (node (node v2 (node (node p2006 p2006) p2007)) v2)) p2006)) (node (node p2071 p2071) p2072)) (node (node v0 v0) (node (node v2 (node (node v2 (node (node p2006 p2006) p2007)) v2)) p2006))) = v1 := by grind
                    subst e249_0
                    have e249_1 : (node (node v0 v0) (node (node v2 (node (node v2 (node (node p2006 p2006) p2007)) v2)) p2006)) = p2070 := by grind
                    subst e249_1
                    rw [op_c4 hn246 hn247 hn248 hm249]
                    show v0 = (op (op p2071 (node (node (node (node v0 v0) (node (node v2 (node (node v2 (node (node p2006 p2006) p2007)) v2)) p2006)) (node (node p2071 p2071) p2072)) (node (node v0 v0) (node (node v2 (node (node v2 (node (node p2006 p2006) p2007)) v2)) p2006)))) (node (node (node (node v0 v0) (node (node v2 (node (node v2 (node (node p2006 p2006) p2007)) v2)) p2006)) (node (node p2071 p2071) p2072)) (node (node v0 v0) (node (node v2 (node (node v2 (node (node p2006 p2006) p2007)) v2)) p2006))))
                    have hn250 : ¬ c1 p2071 (node (node (node (node v0 v0) (node (node v2 (node (node v2 (node (node p2006 p2006) p2007)) v2)) p2006)) (node (node p2071 p2071) p2072)) (node (node v0 v0) (node (node v2 (node (node v2 (node (node p2006 p2006) p2007)) v2)) p2006))) := by
                      intro h
                      obtain ⟨p2099, p2100, ea, eb⟩ := c1_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn251 : ¬ c2 p2071 (node (node (node (node v0 v0) (node (node v2 (node (node v2 (node (node p2006 p2006) p2007)) v2)) p2006)) (node (node p2071 p2071) p2072)) (node (node v0 v0) (node (node v2 (node (node v2 (node (node p2006 p2006) p2007)) v2)) p2006))) := by
                      intro h
                      obtain ⟨p2101, p2102, p2103, p2104, ea, eb⟩ := c2_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn252 : ¬ c3 p2071 (node (node (node (node v0 v0) (node (node v2 (node (node v2 (node (node p2006 p2006) p2007)) v2)) p2006)) (node (node p2071 p2071) p2072)) (node (node v0 v0) (node (node v2 (node (node v2 (node (node p2006 p2006) p2007)) v2)) p2006))) := by
                      intro h
                      obtain ⟨p2105, p2106, p2107, p2108, ea, eb⟩ := c3_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn253 : ¬ c4 p2071 (node (node (node (node v0 v0) (node (node v2 (node (node v2 (node (node p2006 p2006) p2007)) v2)) p2006)) (node (node p2071 p2071) p2072)) (node (node v0 v0) (node (node v2 (node (node v2 (node (node p2006 p2006) p2007)) v2)) p2006))) := by
                      intro h
                      obtain ⟨p2109, p2110, p2111, ea, eb⟩ := c4_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    rw [op_free hn250 hn251 hn252 hn253]
                    show v0 = (op (node p2071 (node (node (node (node v0 v0) (node (node v2 (node (node v2 (node (node p2006 p2006) p2007)) v2)) p2006)) (node (node p2071 p2071) p2072)) (node (node v0 v0) (node (node v2 (node (node v2 (node (node p2006 p2006) p2007)) v2)) p2006)))) (node (node (node (node v0 v0) (node (node v2 (node (node v2 (node (node p2006 p2006) p2007)) v2)) p2006)) (node (node p2071 p2071) p2072)) (node (node v0 v0) (node (node v2 (node (node v2 (node (node p2006 p2006) p2007)) v2)) p2006))))
                    have hn254 : ¬ c1 (node p2071 (node (node (node (node v0 v0) (node (node v2 (node (node v2 (node (node p2006 p2006) p2007)) v2)) p2006)) (node (node p2071 p2071) p2072)) (node (node v0 v0) (node (node v2 (node (node v2 (node (node p2006 p2006) p2007)) v2)) p2006)))) (node (node (node (node v0 v0) (node (node v2 (node (node v2 (node (node p2006 p2006) p2007)) v2)) p2006)) (node (node p2071 p2071) p2072)) (node (node v0 v0) (node (node v2 (node (node v2 (node (node p2006 p2006) p2007)) v2)) p2006))) := by
                      intro h
                      obtain ⟨p2112, p2113, ea, eb⟩ := c1_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hy255 : c2 (node p2071 (node (node (node (node v0 v0) (node (node v2 (node (node v2 (node (node p2006 p2006) p2007)) v2)) p2006)) (node (node p2071 p2071) p2072)) (node (node v0 v0) (node (node v2 (node (node v2 (node (node p2006 p2006) p2007)) v2)) p2006)))) (node (node (node (node v0 v0) (node (node v2 (node (node v2 (node (node p2006 p2006) p2007)) v2)) p2006)) (node (node p2071 p2071) p2072)) (node (node v0 v0) (node (node v2 (node (node v2 (node (node p2006 p2006) p2007)) v2)) p2006))) := c2_intro p2071 v0 (node (node v2 (node (node v2 (node (node p2006 p2006) p2007)) v2)) p2006) p2072
                    rw [op_c2 hn254 hy255]
                    show v0 = v0
                    rfl
                  · rw [op_free hn246 hn247 hn248 hm249]
                    show v0 = (op (op (node v1 (node (node v0 v0) (node (node v2 (node (node v2 (node (node p2006 p2006) p2007)) v2)) p2006))) v1) v1)
                    have hn256 : ¬ c1 (node v1 (node (node v0 v0) (node (node v2 (node (node v2 (node (node p2006 p2006) p2007)) v2)) p2006))) v1 := by
                      intro h
                      obtain ⟨p2118, p2119, ea, eb⟩ := c1_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn257 : ¬ c2 (node v1 (node (node v0 v0) (node (node v2 (node (node v2 (node (node p2006 p2006) p2007)) v2)) p2006))) v1 := by
                      intro h
                      obtain ⟨p2120, p2121, p2122, p2123, ea, eb⟩ := c2_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn258 : ¬ c3 (node v1 (node (node v0 v0) (node (node v2 (node (node v2 (node (node p2006 p2006) p2007)) v2)) p2006))) v1 := by
                      intro h
                      obtain ⟨p2124, p2125, p2126, p2127, ea, eb⟩ := c3_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn259 : ¬ c4 (node v1 (node (node v0 v0) (node (node v2 (node (node v2 (node (node p2006 p2006) p2007)) v2)) p2006))) v1 := by
                      intro h
                      obtain ⟨p2128, p2129, p2130, ea, eb⟩ := c4_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    rw [op_free hn256 hn257 hn258 hn259]
                    show v0 = (op (node (node v1 (node (node v0 v0) (node (node v2 (node (node v2 (node (node p2006 p2006) p2007)) v2)) p2006))) v1) v1)
                    have hn260 : ¬ c1 (node (node v1 (node (node v0 v0) (node (node v2 (node (node v2 (node (node p2006 p2006) p2007)) v2)) p2006))) v1) v1 := by
                      intro h
                      obtain ⟨p2131, p2132, ea, eb⟩ := c1_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn261 : ¬ c2 (node (node v1 (node (node v0 v0) (node (node v2 (node (node v2 (node (node p2006 p2006) p2007)) v2)) p2006))) v1) v1 := by
                      intro h
                      obtain ⟨p2133, p2134, p2135, p2136, ea, eb⟩ := c2_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn262 : ¬ c3 (node (node v1 (node (node v0 v0) (node (node v2 (node (node v2 (node (node p2006 p2006) p2007)) v2)) p2006))) v1) v1 := by
                      intro h
                      obtain ⟨p2137, p2138, p2139, p2140, ea, eb⟩ := c3_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hy263 : c4 (node (node v1 (node (node v0 v0) (node (node v2 (node (node v2 (node (node p2006 p2006) p2007)) v2)) p2006))) v1) v1 := c4_intro v1 v0 (node (node v2 (node (node v2 (node (node p2006 p2006) p2007)) v2)) p2006)
                    rw [op_c4 hn260 hn261 hn262 hy263]
                    show v0 = v0
                    rfl
                · rw [op_free hm156 hm183 hm210 hm237]
                  show v0 = (op (op (op v1 (op (node v0 v0) (op (node v2 v3) (node v3 v2)))) v1) v1)
                  have hn264 : ¬ c1 (node v2 v3) (node v3 v2) := by
                    intro h
                    obtain ⟨p2144, p2145, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn265 : ¬ c2 (node v2 v3) (node v3 v2) := by
                    intro h
                    obtain ⟨p2146, p2147, p2148, p2149, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn266 : ¬ c3 (node v2 v3) (node v3 v2) := by
                    intro h
                    obtain ⟨p2150, p2151, p2152, p2153, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn267 : ¬ c4 (node v2 v3) (node v3 v2) := by
                    intro h
                    obtain ⟨p2154, p2155, p2156, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  rw [op_free hn264 hn265 hn266 hn267]
                  show v0 = (op (op (op v1 (op (node v0 v0) (node (node v2 v3) (node v3 v2)))) v1) v1)
                  have hn268 : ¬ c1 (node v0 v0) (node (node v2 v3) (node v3 v2)) := by
                    intro h
                    obtain ⟨p2157, p2158, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn269 : ¬ c2 (node v0 v0) (node (node v2 v3) (node v3 v2)) := by
                    intro h
                    obtain ⟨p2159, p2160, p2161, p2162, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn270 : ¬ c3 (node v0 v0) (node (node v2 v3) (node v3 v2)) := by
                    intro h
                    obtain ⟨p2163, p2164, p2165, p2166, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn271 : ¬ c4 (node v0 v0) (node (node v2 v3) (node v3 v2)) := by
                    intro h
                    obtain ⟨p2167, p2168, p2169, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  rw [op_free hn268 hn269 hn270 hn271]
                  show v0 = (op (op (op v1 (node (node v0 v0) (node (node v2 v3) (node v3 v2)))) v1) v1)
                  have hn272 : ¬ c1 v1 (node (node v0 v0) (node (node v2 v3) (node v3 v2))) := by
                    intro h
                    obtain ⟨p2170, p2171, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  by_cases hm273 : c2 v1 (node (node v0 v0) (node (node v2 v3) (node v3 v2)))
                  · obtain ⟨p2172, p2173, p2174, p2175, ea273, eb273⟩ := c2_elim hm273
                    have e273_0 : (node (node p2172 p2172) (node p2172 p2172)) = v0 := by grind
                    subst e273_0
                    have e273_1 : (node p2172 (node (node (node (node p2172 p2172) (node p2172 p2172)) (node (node p2172 p2172) (node p2172 p2172))) (node (node p2172 p2172) (node p2172 p2172)))) = v1 := by grind
                    subst e273_1
                    have e273_2 : p2172 = v2 := by grind
                    subst e273_2
                    have e273_3 : p2172 = v3 := by grind
                    subst e273_3
                    have e273_4 : p2172 = p2173 := by grind
                    subst e273_4
                    have e273_5 : (node p2172 p2172) = p2174 := by grind
                    subst e273_5
                    have e273_6 : (node p2172 p2172) = p2175 := by grind
                    subst e273_6
                    rw [op_c2 hn272 hm273]
                    show (node (node p2172 p2172) (node p2172 p2172)) = (op (op p2172 (node p2172 (node (node (node (node p2172 p2172) (node p2172 p2172)) (node (node p2172 p2172) (node p2172 p2172))) (node (node p2172 p2172) (node p2172 p2172))))) (node p2172 (node (node (node (node p2172 p2172) (node p2172 p2172)) (node (node p2172 p2172) (node p2172 p2172))) (node (node p2172 p2172) (node p2172 p2172)))))
                    have hn274 : ¬ c1 p2172 (node p2172 (node (node (node (node p2172 p2172) (node p2172 p2172)) (node (node p2172 p2172) (node p2172 p2172))) (node (node p2172 p2172) (node p2172 p2172)))) := by
                      intro h
                      obtain ⟨p2206, p2207, ea, eb⟩ := c1_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn275 : ¬ c2 p2172 (node p2172 (node (node (node (node p2172 p2172) (node p2172 p2172)) (node (node p2172 p2172) (node p2172 p2172))) (node (node p2172 p2172) (node p2172 p2172)))) := by
                      intro h
                      obtain ⟨p2208, p2209, p2210, p2211, ea, eb⟩ := c2_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn276 : ¬ c3 p2172 (node p2172 (node (node (node (node p2172 p2172) (node p2172 p2172)) (node (node p2172 p2172) (node p2172 p2172))) (node (node p2172 p2172) (node p2172 p2172)))) := by
                      intro h
                      obtain ⟨p2212, p2213, p2214, p2215, ea, eb⟩ := c3_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn277 : ¬ c4 p2172 (node p2172 (node (node (node (node p2172 p2172) (node p2172 p2172)) (node (node p2172 p2172) (node p2172 p2172))) (node (node p2172 p2172) (node p2172 p2172)))) := by
                      intro h
                      obtain ⟨p2216, p2217, p2218, ea, eb⟩ := c4_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    rw [op_free hn274 hn275 hn276 hn277]
                    show (node (node p2172 p2172) (node p2172 p2172)) = (op (node p2172 (node p2172 (node (node (node (node p2172 p2172) (node p2172 p2172)) (node (node p2172 p2172) (node p2172 p2172))) (node (node p2172 p2172) (node p2172 p2172))))) (node p2172 (node (node (node (node p2172 p2172) (node p2172 p2172)) (node (node p2172 p2172) (node p2172 p2172))) (node (node p2172 p2172) (node p2172 p2172)))))
                    have hy278 : c1 (node p2172 (node p2172 (node (node (node (node p2172 p2172) (node p2172 p2172)) (node (node p2172 p2172) (node p2172 p2172))) (node (node p2172 p2172) (node p2172 p2172))))) (node p2172 (node (node (node (node p2172 p2172) (node p2172 p2172)) (node (node p2172 p2172) (node p2172 p2172))) (node (node p2172 p2172) (node p2172 p2172)))) := c1_intro p2172 (node p2172 p2172)
                    rw [op_c1 hy278]
                    show (node (node p2172 p2172) (node p2172 p2172)) = (node (node p2172 p2172) (node p2172 p2172))
                    rfl
                  · by_cases hm279 : c3 v1 (node (node v0 v0) (node (node v2 v3) (node v3 v2)))
                    · obtain ⟨p2221, p2222, p2223, p2224, ea279, eb279⟩ := c3_elim hm279
                      have e279_0 : (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))))))) = v1 := by grind
                      subst e279_0
                      have e279_1 : (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) = v2 := by grind
                      subst e279_1
                      have e279_2 : (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) = v3 := by grind
                      subst e279_2
                      have e279_3 : (node (node v0 v0) (node v0 v0)) = p2221 := by grind
                      subst e279_3
                      have e279_4 : (node v0 v0) = p2222 := by grind
                      subst e279_4
                      have e279_5 : (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) = p2223 := by grind
                      subst e279_5
                      have e279_6 : (node (node v0 v0) (node v0 v0)) = p2224 := by grind
                      subst e279_6
                      rw [op_c3 hn272 hm273 hm279]
                      show v0 = (op (op (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))))))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))))))))
                      have hn280 : ¬ c1 (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))))))) := by
                        intro h
                        obtain ⟨p2259, p2260, ea, eb⟩ := c1_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn281 : ¬ c2 (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))))))) := by
                        intro h
                        obtain ⟨p2261, p2262, p2263, p2264, ea, eb⟩ := c2_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn282 : ¬ c3 (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))))))) := by
                        intro h
                        obtain ⟨p2265, p2266, p2267, p2268, ea, eb⟩ := c3_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn283 : ¬ c4 (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))))))) := by
                        intro h
                        obtain ⟨p2269, p2270, p2271, ea, eb⟩ := c4_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      rw [op_free hn280 hn281 hn282 hn283]
                      show v0 = (op (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))))))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))))))))
                      have hn284 : ¬ c1 (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))))))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))))))) := by
                        intro h
                        obtain ⟨p2272, p2273, ea, eb⟩ := c1_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn285 : ¬ c2 (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))))))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))))))) := by
                        intro h
                        obtain ⟨p2274, p2275, p2276, p2277, ea, eb⟩ := c2_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hy286 : c3 (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))))))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))))))) := c3_intro (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node v0 v0) (node v0 v0)) v0 (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))
                      rw [op_c3 hn284 hn285 hy286]
                      show v0 = v0
                      rfl
                    · by_cases hm287 : c4 v1 (node (node v0 v0) (node (node v2 v3) (node v3 v2)))
                      · obtain ⟨p2282, p2283, p2284, ea287, eb287⟩ := c4_elim hm287
                        have e287_0 : (node (node (node (node v0 v0) (node (node v2 v3) (node v3 v2))) (node (node p2283 p2283) p2284)) (node (node v0 v0) (node (node v2 v3) (node v3 v2)))) = v1 := by grind
                        subst e287_0
                        have e287_1 : (node (node v0 v0) (node (node v2 v3) (node v3 v2))) = p2282 := by grind
                        subst e287_1
                        rw [op_c4 hn272 hm273 hm279 hm287]
                        show v0 = (op (op p2283 (node (node (node (node v0 v0) (node (node v2 v3) (node v3 v2))) (node (node p2283 p2283) p2284)) (node (node v0 v0) (node (node v2 v3) (node v3 v2))))) (node (node (node (node v0 v0) (node (node v2 v3) (node v3 v2))) (node (node p2283 p2283) p2284)) (node (node v0 v0) (node (node v2 v3) (node v3 v2)))))
                        have hn288 : ¬ c1 p2283 (node (node (node (node v0 v0) (node (node v2 v3) (node v3 v2))) (node (node p2283 p2283) p2284)) (node (node v0 v0) (node (node v2 v3) (node v3 v2)))) := by
                          intro h
                          obtain ⟨p2322, p2323, ea, eb⟩ := c1_elim h
                          have s1 := congrArg sz ea
                          have s2 := congrArg sz eb
                          first
                            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                            | grind [sz]
                        have hn289 : ¬ c2 p2283 (node (node (node (node v0 v0) (node (node v2 v3) (node v3 v2))) (node (node p2283 p2283) p2284)) (node (node v0 v0) (node (node v2 v3) (node v3 v2)))) := by
                          intro h
                          obtain ⟨p2324, p2325, p2326, p2327, ea, eb⟩ := c2_elim h
                          have s1 := congrArg sz ea
                          have s2 := congrArg sz eb
                          first
                            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                            | grind [sz]
                        have hn290 : ¬ c3 p2283 (node (node (node (node v0 v0) (node (node v2 v3) (node v3 v2))) (node (node p2283 p2283) p2284)) (node (node v0 v0) (node (node v2 v3) (node v3 v2)))) := by
                          intro h
                          obtain ⟨p2328, p2329, p2330, p2331, ea, eb⟩ := c3_elim h
                          have s1 := congrArg sz ea
                          have s2 := congrArg sz eb
                          first
                            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                            | grind [sz]
                        have hn291 : ¬ c4 p2283 (node (node (node (node v0 v0) (node (node v2 v3) (node v3 v2))) (node (node p2283 p2283) p2284)) (node (node v0 v0) (node (node v2 v3) (node v3 v2)))) := by
                          intro h
                          obtain ⟨p2332, p2333, p2334, ea, eb⟩ := c4_elim h
                          have s1 := congrArg sz ea
                          have s2 := congrArg sz eb
                          first
                            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                            | grind [sz]
                        rw [op_free hn288 hn289 hn290 hn291]
                        show v0 = (op (node p2283 (node (node (node (node v0 v0) (node (node v2 v3) (node v3 v2))) (node (node p2283 p2283) p2284)) (node (node v0 v0) (node (node v2 v3) (node v3 v2))))) (node (node (node (node v0 v0) (node (node v2 v3) (node v3 v2))) (node (node p2283 p2283) p2284)) (node (node v0 v0) (node (node v2 v3) (node v3 v2)))))
                        have hn292 : ¬ c1 (node p2283 (node (node (node (node v0 v0) (node (node v2 v3) (node v3 v2))) (node (node p2283 p2283) p2284)) (node (node v0 v0) (node (node v2 v3) (node v3 v2))))) (node (node (node (node v0 v0) (node (node v2 v3) (node v3 v2))) (node (node p2283 p2283) p2284)) (node (node v0 v0) (node (node v2 v3) (node v3 v2)))) := by
                          intro h
                          obtain ⟨p2335, p2336, ea, eb⟩ := c1_elim h
                          have s1 := congrArg sz ea
                          have s2 := congrArg sz eb
                          first
                            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                            | grind [sz]
                        have hy293 : c2 (node p2283 (node (node (node (node v0 v0) (node (node v2 v3) (node v3 v2))) (node (node p2283 p2283) p2284)) (node (node v0 v0) (node (node v2 v3) (node v3 v2))))) (node (node (node (node v0 v0) (node (node v2 v3) (node v3 v2))) (node (node p2283 p2283) p2284)) (node (node v0 v0) (node (node v2 v3) (node v3 v2)))) := c2_intro p2283 v0 (node (node v2 v3) (node v3 v2)) p2284
                        rw [op_c2 hn292 hy293]
                        show v0 = v0
                        rfl
                      · rw [op_free hn272 hm273 hm279 hm287]
                        show v0 = (op (op (node v1 (node (node v0 v0) (node (node v2 v3) (node v3 v2)))) v1) v1)
                        have hn294 : ¬ c1 (node v1 (node (node v0 v0) (node (node v2 v3) (node v3 v2)))) v1 := by
                          intro h
                          obtain ⟨p2341, p2342, ea, eb⟩ := c1_elim h
                          have s1 := congrArg sz ea
                          have s2 := congrArg sz eb
                          first
                            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                            | grind [sz]
                        have hn295 : ¬ c2 (node v1 (node (node v0 v0) (node (node v2 v3) (node v3 v2)))) v1 := by
                          intro h
                          obtain ⟨p2343, p2344, p2345, p2346, ea, eb⟩ := c2_elim h
                          have s1 := congrArg sz ea
                          have s2 := congrArg sz eb
                          first
                            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                            | grind [sz]
                        have hn296 : ¬ c3 (node v1 (node (node v0 v0) (node (node v2 v3) (node v3 v2)))) v1 := by
                          intro h
                          obtain ⟨p2347, p2348, p2349, p2350, ea, eb⟩ := c3_elim h
                          have s1 := congrArg sz ea
                          have s2 := congrArg sz eb
                          first
                            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                            | grind [sz]
                        have hn297 : ¬ c4 (node v1 (node (node v0 v0) (node (node v2 v3) (node v3 v2)))) v1 := by
                          intro h
                          obtain ⟨p2351, p2352, p2353, ea, eb⟩ := c4_elim h
                          have s1 := congrArg sz ea
                          have s2 := congrArg sz eb
                          first
                            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                            | grind [sz]
                        rw [op_free hn294 hn295 hn296 hn297]
                        show v0 = (op (node (node v1 (node (node v0 v0) (node (node v2 v3) (node v3 v2)))) v1) v1)
                        have hn298 : ¬ c1 (node (node v1 (node (node v0 v0) (node (node v2 v3) (node v3 v2)))) v1) v1 := by
                          intro h
                          obtain ⟨p2354, p2355, ea, eb⟩ := c1_elim h
                          have s1 := congrArg sz ea
                          have s2 := congrArg sz eb
                          first
                            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                            | grind [sz]
                        have hn299 : ¬ c2 (node (node v1 (node (node v0 v0) (node (node v2 v3) (node v3 v2)))) v1) v1 := by
                          intro h
                          obtain ⟨p2356, p2357, p2358, p2359, ea, eb⟩ := c2_elim h
                          have s1 := congrArg sz ea
                          have s2 := congrArg sz eb
                          first
                            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                            | grind [sz]
                        have hn300 : ¬ c3 (node (node v1 (node (node v0 v0) (node (node v2 v3) (node v3 v2)))) v1) v1 := by
                          intro h
                          obtain ⟨p2360, p2361, p2362, p2363, ea, eb⟩ := c3_elim h
                          have s1 := congrArg sz ea
                          have s2 := congrArg sz eb
                          first
                            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                            | grind [sz]
                        have hy301 : c4 (node (node v1 (node (node v0 v0) (node (node v2 v3) (node v3 v2)))) v1) v1 := c4_intro v1 v0 (node (node v2 v3) (node v3 v2))
                        rw [op_c4 hn298 hn299 hn300 hy301]
                        show v0 = v0
                        rfl

end MDLab.TermModel.A571a611e62

#print axioms MDLab.TermModel.A571a611e62.law
