/-!
# A term model for  x = ((y*((x*x)*((z*(w*z))*z)))*y)*y  (4 rules)

Written by p8/leanmodel9.py from the exact completion (p8/kb9.py) of the law.  Carrier: all binary trees;
product: the first rule whose left side the pair matches, else the node.  Core Lean 4, no imports.
-/

namespace MDLab.TermModel.A2593c9e0cb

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

theorem law (v0 v1 v2 v3 : Tr) : v0 = (op (op (op v1 (op (op v0 v0) (op (op v2 (op v3 v2)) v2))) v1) v1) := by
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
  show v0 = (op (op (op v1 (op (node v0 v0) (op (op v2 (op v3 v2)) v2))) v1) v1)
  by_cases hm5 : c1 v3 v2
  · obtain ⟨p1013, p1014, ea5, eb5⟩ := c1_elim hm5
    have e5_0 : (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) = v2 := by grind
    subst e5_0
    have e5_1 : (node p1013 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) = v3 := by grind
    subst e5_1
    rw [op_c1 hm5]
    show v0 = (op (op (op v1 (op (node v0 v0) (op (op (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node (node p1013 p1013) p1014)) (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))))) v1) v1)
    have hn6 : ¬ c1 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node (node p1013 p1013) p1014) := by
      intro h
      obtain ⟨p1017, p1018, ea, eb⟩ := c1_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    have hn7 : ¬ c2 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node (node p1013 p1013) p1014) := by
      intro h
      obtain ⟨p1019, p1020, p1021, p1022, ea, eb⟩ := c2_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    have hn8 : ¬ c3 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node (node p1013 p1013) p1014) := by
      intro h
      obtain ⟨p1023, p1024, p1025, p1026, ea, eb⟩ := c3_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    have hn9 : ¬ c4 (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node (node p1013 p1013) p1014) := by
      intro h
      obtain ⟨p1027, p1028, p1029, ea, eb⟩ := c4_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    rw [op_free hn6 hn7 hn8 hn9]
    show v0 = (op (op (op v1 (op (node v0 v0) (op (node (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node (node p1013 p1013) p1014)) (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))))) v1) v1)
    have hn10 : ¬ c1 (node (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node (node p1013 p1013) p1014)) (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) := by
      intro h
      obtain ⟨p1030, p1031, ea, eb⟩ := c1_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    have hn11 : ¬ c2 (node (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node (node p1013 p1013) p1014)) (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) := by
      intro h
      obtain ⟨p1032, p1033, p1034, p1035, ea, eb⟩ := c2_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    have hn12 : ¬ c3 (node (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node (node p1013 p1013) p1014)) (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) := by
      intro h
      obtain ⟨p1036, p1037, p1038, p1039, ea, eb⟩ := c3_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    have hn13 : ¬ c4 (node (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node (node p1013 p1013) p1014)) (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) := by
      intro h
      obtain ⟨p1040, p1041, p1042, ea, eb⟩ := c4_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    rw [op_free hn10 hn11 hn12 hn13]
    show v0 = (op (op (op v1 (op (node v0 v0) (node (node (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node (node p1013 p1013) p1014)) (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))))) v1) v1)
    have hn14 : ¬ c1 (node v0 v0) (node (node (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node (node p1013 p1013) p1014)) (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) := by
      intro h
      obtain ⟨p1043, p1044, ea, eb⟩ := c1_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    have hn15 : ¬ c2 (node v0 v0) (node (node (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node (node p1013 p1013) p1014)) (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) := by
      intro h
      obtain ⟨p1045, p1046, p1047, p1048, ea, eb⟩ := c2_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    have hn16 : ¬ c3 (node v0 v0) (node (node (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node (node p1013 p1013) p1014)) (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) := by
      intro h
      obtain ⟨p1049, p1050, p1051, p1052, ea, eb⟩ := c3_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    have hn17 : ¬ c4 (node v0 v0) (node (node (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node (node p1013 p1013) p1014)) (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) := by
      intro h
      obtain ⟨p1053, p1054, p1055, ea, eb⟩ := c4_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    rw [op_free hn14 hn15 hn16 hn17]
    show v0 = (op (op (op v1 (node (node v0 v0) (node (node (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node (node p1013 p1013) p1014)) (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))))) v1) v1)
    have hn18 : ¬ c1 v1 (node (node v0 v0) (node (node (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node (node p1013 p1013) p1014)) (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))) := by
      intro h
      obtain ⟨p1056, p1057, ea, eb⟩ := c1_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    have hn19 : ¬ c2 v1 (node (node v0 v0) (node (node (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node (node p1013 p1013) p1014)) (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))) := by
      intro h
      obtain ⟨p1058, p1059, p1060, p1061, ea, eb⟩ := c2_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    have hn20 : ¬ c3 v1 (node (node v0 v0) (node (node (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node (node p1013 p1013) p1014)) (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))) := by
      intro h
      obtain ⟨p1062, p1063, p1064, p1065, ea, eb⟩ := c3_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    by_cases hm21 : c4 v1 (node (node v0 v0) (node (node (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node (node p1013 p1013) p1014)) (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))))
    · obtain ⟨p1066, p1067, p1068, ea21, eb21⟩ := c4_elim hm21
      have e21_0 : (node (node (node (node v0 v0) (node (node (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node (node p1013 p1013) p1014)) (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))) (node (node p1067 p1067) p1068)) (node (node v0 v0) (node (node (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node (node p1013 p1013) p1014)) (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))))) = v1 := by grind
      subst e21_0
      have e21_1 : (node (node v0 v0) (node (node (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node (node p1013 p1013) p1014)) (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))) = p1066 := by grind
      subst e21_1
      rw [op_c4 hn18 hn19 hn20 hm21]
      show v0 = (op (op p1067 (node (node (node (node v0 v0) (node (node (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node (node p1013 p1013) p1014)) (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))) (node (node p1067 p1067) p1068)) (node (node v0 v0) (node (node (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node (node p1013 p1013) p1014)) (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))))) (node (node (node (node v0 v0) (node (node (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node (node p1013 p1013) p1014)) (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))) (node (node p1067 p1067) p1068)) (node (node v0 v0) (node (node (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node (node p1013 p1013) p1014)) (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))))))
      have hn22 : ¬ c1 p1067 (node (node (node (node v0 v0) (node (node (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node (node p1013 p1013) p1014)) (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))) (node (node p1067 p1067) p1068)) (node (node v0 v0) (node (node (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node (node p1013 p1013) p1014)) (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))))) := by
        intro h
        obtain ⟨p1072, p1073, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn23 : ¬ c2 p1067 (node (node (node (node v0 v0) (node (node (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node (node p1013 p1013) p1014)) (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))) (node (node p1067 p1067) p1068)) (node (node v0 v0) (node (node (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node (node p1013 p1013) p1014)) (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))))) := by
        intro h
        obtain ⟨p1074, p1075, p1076, p1077, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn24 : ¬ c3 p1067 (node (node (node (node v0 v0) (node (node (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node (node p1013 p1013) p1014)) (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))) (node (node p1067 p1067) p1068)) (node (node v0 v0) (node (node (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node (node p1013 p1013) p1014)) (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))))) := by
        intro h
        obtain ⟨p1078, p1079, p1080, p1081, ea, eb⟩ := c3_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn25 : ¬ c4 p1067 (node (node (node (node v0 v0) (node (node (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node (node p1013 p1013) p1014)) (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))) (node (node p1067 p1067) p1068)) (node (node v0 v0) (node (node (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node (node p1013 p1013) p1014)) (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))))) := by
        intro h
        obtain ⟨p1082, p1083, p1084, ea, eb⟩ := c4_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      rw [op_free hn22 hn23 hn24 hn25]
      show v0 = (op (node p1067 (node (node (node (node v0 v0) (node (node (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node (node p1013 p1013) p1014)) (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))) (node (node p1067 p1067) p1068)) (node (node v0 v0) (node (node (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node (node p1013 p1013) p1014)) (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))))) (node (node (node (node v0 v0) (node (node (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node (node p1013 p1013) p1014)) (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))) (node (node p1067 p1067) p1068)) (node (node v0 v0) (node (node (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node (node p1013 p1013) p1014)) (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))))))
      have hn26 : ¬ c1 (node p1067 (node (node (node (node v0 v0) (node (node (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node (node p1013 p1013) p1014)) (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))) (node (node p1067 p1067) p1068)) (node (node v0 v0) (node (node (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node (node p1013 p1013) p1014)) (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))))) (node (node (node (node v0 v0) (node (node (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node (node p1013 p1013) p1014)) (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))) (node (node p1067 p1067) p1068)) (node (node v0 v0) (node (node (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node (node p1013 p1013) p1014)) (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))))) := by
        intro h
        obtain ⟨p1085, p1086, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hy27 : c2 (node p1067 (node (node (node (node v0 v0) (node (node (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node (node p1013 p1013) p1014)) (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))) (node (node p1067 p1067) p1068)) (node (node v0 v0) (node (node (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node (node p1013 p1013) p1014)) (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))))) (node (node (node (node v0 v0) (node (node (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node (node p1013 p1013) p1014)) (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))) (node (node p1067 p1067) p1068)) (node (node v0 v0) (node (node (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node (node p1013 p1013) p1014)) (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))))) := c2_intro p1067 v0 (node (node (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node (node p1013 p1013) p1014)) (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))) p1068
      rw [op_c2 hn26 hy27]
      show v0 = v0
      rfl
    · rw [op_free hn18 hn19 hn20 hm21]
      show v0 = (op (op (node v1 (node (node v0 v0) (node (node (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node (node p1013 p1013) p1014)) (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))))) v1) v1)
      have hn28 : ¬ c1 (node v1 (node (node v0 v0) (node (node (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node (node p1013 p1013) p1014)) (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))))) v1 := by
        intro h
        obtain ⟨p1091, p1092, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn29 : ¬ c2 (node v1 (node (node v0 v0) (node (node (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node (node p1013 p1013) p1014)) (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))))) v1 := by
        intro h
        obtain ⟨p1093, p1094, p1095, p1096, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn30 : ¬ c3 (node v1 (node (node v0 v0) (node (node (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node (node p1013 p1013) p1014)) (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))))) v1 := by
        intro h
        obtain ⟨p1097, p1098, p1099, p1100, ea, eb⟩ := c3_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn31 : ¬ c4 (node v1 (node (node v0 v0) (node (node (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node (node p1013 p1013) p1014)) (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))))) v1 := by
        intro h
        obtain ⟨p1101, p1102, p1103, ea, eb⟩ := c4_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      rw [op_free hn28 hn29 hn30 hn31]
      show v0 = (op (node (node v1 (node (node v0 v0) (node (node (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node (node p1013 p1013) p1014)) (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))))) v1) v1)
      have hn32 : ¬ c1 (node (node v1 (node (node v0 v0) (node (node (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node (node p1013 p1013) p1014)) (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))))) v1) v1 := by
        intro h
        obtain ⟨p1104, p1105, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn33 : ¬ c2 (node (node v1 (node (node v0 v0) (node (node (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node (node p1013 p1013) p1014)) (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))))) v1) v1 := by
        intro h
        obtain ⟨p1106, p1107, p1108, p1109, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn34 : ¬ c3 (node (node v1 (node (node v0 v0) (node (node (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node (node p1013 p1013) p1014)) (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))))) v1) v1 := by
        intro h
        obtain ⟨p1110, p1111, p1112, p1113, ea, eb⟩ := c3_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hy35 : c4 (node (node v1 (node (node v0 v0) (node (node (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node (node p1013 p1013) p1014)) (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014)))))) v1) v1 := c4_intro v1 v0 (node (node (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))) (node (node p1013 p1013) p1014)) (node p1013 (node (node (node (node p1013 p1013) p1014) (node (node p1013 p1013) p1014)) (node (node p1013 p1013) p1014))))
      rw [op_c4 hn32 hn33 hn34 hy35]
      show v0 = v0
      rfl
  · by_cases hm36 : c2 v3 v2
    · obtain ⟨p1117, p1118, p1119, p1120, ea36, eb36⟩ := c2_elim hm36
      have e36_0 : (node (node (node (node p1118 p1118) p1119) (node (node p1117 p1117) p1120)) (node (node p1118 p1118) p1119)) = v2 := by grind
      subst e36_0
      have e36_1 : (node p1117 (node (node (node (node p1118 p1118) p1119) (node (node p1117 p1117) p1120)) (node (node p1118 p1118) p1119))) = v3 := by grind
      subst e36_1
      rw [op_c2 hm5 hm36]
      show v0 = (op (op (op v1 (op (node v0 v0) (op (op (node (node (node (node p1118 p1118) p1119) (node (node p1117 p1117) p1120)) (node (node p1118 p1118) p1119)) p1118) (node (node (node (node p1118 p1118) p1119) (node (node p1117 p1117) p1120)) (node (node p1118 p1118) p1119))))) v1) v1)
      have hn37 : ¬ c1 (node (node (node (node p1118 p1118) p1119) (node (node p1117 p1117) p1120)) (node (node p1118 p1118) p1119)) p1118 := by
        intro h
        obtain ⟨p1127, p1128, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn38 : ¬ c2 (node (node (node (node p1118 p1118) p1119) (node (node p1117 p1117) p1120)) (node (node p1118 p1118) p1119)) p1118 := by
        intro h
        obtain ⟨p1129, p1130, p1131, p1132, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn39 : ¬ c3 (node (node (node (node p1118 p1118) p1119) (node (node p1117 p1117) p1120)) (node (node p1118 p1118) p1119)) p1118 := by
        intro h
        obtain ⟨p1133, p1134, p1135, p1136, ea, eb⟩ := c3_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn40 : ¬ c4 (node (node (node (node p1118 p1118) p1119) (node (node p1117 p1117) p1120)) (node (node p1118 p1118) p1119)) p1118 := by
        intro h
        obtain ⟨p1137, p1138, p1139, ea, eb⟩ := c4_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      rw [op_free hn37 hn38 hn39 hn40]
      show v0 = (op (op (op v1 (op (node v0 v0) (op (node (node (node (node (node p1118 p1118) p1119) (node (node p1117 p1117) p1120)) (node (node p1118 p1118) p1119)) p1118) (node (node (node (node p1118 p1118) p1119) (node (node p1117 p1117) p1120)) (node (node p1118 p1118) p1119))))) v1) v1)
      have hn41 : ¬ c1 (node (node (node (node (node p1118 p1118) p1119) (node (node p1117 p1117) p1120)) (node (node p1118 p1118) p1119)) p1118) (node (node (node (node p1118 p1118) p1119) (node (node p1117 p1117) p1120)) (node (node p1118 p1118) p1119)) := by
        intro h
        obtain ⟨p1140, p1141, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn42 : ¬ c2 (node (node (node (node (node p1118 p1118) p1119) (node (node p1117 p1117) p1120)) (node (node p1118 p1118) p1119)) p1118) (node (node (node (node p1118 p1118) p1119) (node (node p1117 p1117) p1120)) (node (node p1118 p1118) p1119)) := by
        intro h
        obtain ⟨p1142, p1143, p1144, p1145, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn43 : ¬ c3 (node (node (node (node (node p1118 p1118) p1119) (node (node p1117 p1117) p1120)) (node (node p1118 p1118) p1119)) p1118) (node (node (node (node p1118 p1118) p1119) (node (node p1117 p1117) p1120)) (node (node p1118 p1118) p1119)) := by
        intro h
        obtain ⟨p1146, p1147, p1148, p1149, ea, eb⟩ := c3_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn44 : ¬ c4 (node (node (node (node (node p1118 p1118) p1119) (node (node p1117 p1117) p1120)) (node (node p1118 p1118) p1119)) p1118) (node (node (node (node p1118 p1118) p1119) (node (node p1117 p1117) p1120)) (node (node p1118 p1118) p1119)) := by
        intro h
        obtain ⟨p1150, p1151, p1152, ea, eb⟩ := c4_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      rw [op_free hn41 hn42 hn43 hn44]
      show v0 = (op (op (op v1 (op (node v0 v0) (node (node (node (node (node (node p1118 p1118) p1119) (node (node p1117 p1117) p1120)) (node (node p1118 p1118) p1119)) p1118) (node (node (node (node p1118 p1118) p1119) (node (node p1117 p1117) p1120)) (node (node p1118 p1118) p1119))))) v1) v1)
      have hn45 : ¬ c1 (node v0 v0) (node (node (node (node (node (node p1118 p1118) p1119) (node (node p1117 p1117) p1120)) (node (node p1118 p1118) p1119)) p1118) (node (node (node (node p1118 p1118) p1119) (node (node p1117 p1117) p1120)) (node (node p1118 p1118) p1119))) := by
        intro h
        obtain ⟨p1153, p1154, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn46 : ¬ c2 (node v0 v0) (node (node (node (node (node (node p1118 p1118) p1119) (node (node p1117 p1117) p1120)) (node (node p1118 p1118) p1119)) p1118) (node (node (node (node p1118 p1118) p1119) (node (node p1117 p1117) p1120)) (node (node p1118 p1118) p1119))) := by
        intro h
        obtain ⟨p1155, p1156, p1157, p1158, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn47 : ¬ c3 (node v0 v0) (node (node (node (node (node (node p1118 p1118) p1119) (node (node p1117 p1117) p1120)) (node (node p1118 p1118) p1119)) p1118) (node (node (node (node p1118 p1118) p1119) (node (node p1117 p1117) p1120)) (node (node p1118 p1118) p1119))) := by
        intro h
        obtain ⟨p1159, p1160, p1161, p1162, ea, eb⟩ := c3_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn48 : ¬ c4 (node v0 v0) (node (node (node (node (node (node p1118 p1118) p1119) (node (node p1117 p1117) p1120)) (node (node p1118 p1118) p1119)) p1118) (node (node (node (node p1118 p1118) p1119) (node (node p1117 p1117) p1120)) (node (node p1118 p1118) p1119))) := by
        intro h
        obtain ⟨p1163, p1164, p1165, ea, eb⟩ := c4_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      rw [op_free hn45 hn46 hn47 hn48]
      show v0 = (op (op (op v1 (node (node v0 v0) (node (node (node (node (node (node p1118 p1118) p1119) (node (node p1117 p1117) p1120)) (node (node p1118 p1118) p1119)) p1118) (node (node (node (node p1118 p1118) p1119) (node (node p1117 p1117) p1120)) (node (node p1118 p1118) p1119))))) v1) v1)
      have hn49 : ¬ c1 v1 (node (node v0 v0) (node (node (node (node (node (node p1118 p1118) p1119) (node (node p1117 p1117) p1120)) (node (node p1118 p1118) p1119)) p1118) (node (node (node (node p1118 p1118) p1119) (node (node p1117 p1117) p1120)) (node (node p1118 p1118) p1119)))) := by
        intro h
        obtain ⟨p1166, p1167, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn50 : ¬ c2 v1 (node (node v0 v0) (node (node (node (node (node (node p1118 p1118) p1119) (node (node p1117 p1117) p1120)) (node (node p1118 p1118) p1119)) p1118) (node (node (node (node p1118 p1118) p1119) (node (node p1117 p1117) p1120)) (node (node p1118 p1118) p1119)))) := by
        intro h
        obtain ⟨p1168, p1169, p1170, p1171, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn51 : ¬ c3 v1 (node (node v0 v0) (node (node (node (node (node (node p1118 p1118) p1119) (node (node p1117 p1117) p1120)) (node (node p1118 p1118) p1119)) p1118) (node (node (node (node p1118 p1118) p1119) (node (node p1117 p1117) p1120)) (node (node p1118 p1118) p1119)))) := by
        intro h
        obtain ⟨p1172, p1173, p1174, p1175, ea, eb⟩ := c3_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      by_cases hm52 : c4 v1 (node (node v0 v0) (node (node (node (node (node (node p1118 p1118) p1119) (node (node p1117 p1117) p1120)) (node (node p1118 p1118) p1119)) p1118) (node (node (node (node p1118 p1118) p1119) (node (node p1117 p1117) p1120)) (node (node p1118 p1118) p1119))))
      · obtain ⟨p1176, p1177, p1178, ea52, eb52⟩ := c4_elim hm52
        have e52_0 : (node (node (node (node v0 v0) (node (node (node (node (node (node p1118 p1118) p1119) (node (node p1117 p1117) p1120)) (node (node p1118 p1118) p1119)) p1118) (node (node (node (node p1118 p1118) p1119) (node (node p1117 p1117) p1120)) (node (node p1118 p1118) p1119)))) (node (node p1177 p1177) p1178)) (node (node v0 v0) (node (node (node (node (node (node p1118 p1118) p1119) (node (node p1117 p1117) p1120)) (node (node p1118 p1118) p1119)) p1118) (node (node (node (node p1118 p1118) p1119) (node (node p1117 p1117) p1120)) (node (node p1118 p1118) p1119))))) = v1 := by grind
        subst e52_0
        have e52_1 : (node (node v0 v0) (node (node (node (node (node (node p1118 p1118) p1119) (node (node p1117 p1117) p1120)) (node (node p1118 p1118) p1119)) p1118) (node (node (node (node p1118 p1118) p1119) (node (node p1117 p1117) p1120)) (node (node p1118 p1118) p1119)))) = p1176 := by grind
        subst e52_1
        rw [op_c4 hn49 hn50 hn51 hm52]
        show v0 = (op (op p1177 (node (node (node (node v0 v0) (node (node (node (node (node (node p1118 p1118) p1119) (node (node p1117 p1117) p1120)) (node (node p1118 p1118) p1119)) p1118) (node (node (node (node p1118 p1118) p1119) (node (node p1117 p1117) p1120)) (node (node p1118 p1118) p1119)))) (node (node p1177 p1177) p1178)) (node (node v0 v0) (node (node (node (node (node (node p1118 p1118) p1119) (node (node p1117 p1117) p1120)) (node (node p1118 p1118) p1119)) p1118) (node (node (node (node p1118 p1118) p1119) (node (node p1117 p1117) p1120)) (node (node p1118 p1118) p1119)))))) (node (node (node (node v0 v0) (node (node (node (node (node (node p1118 p1118) p1119) (node (node p1117 p1117) p1120)) (node (node p1118 p1118) p1119)) p1118) (node (node (node (node p1118 p1118) p1119) (node (node p1117 p1117) p1120)) (node (node p1118 p1118) p1119)))) (node (node p1177 p1177) p1178)) (node (node v0 v0) (node (node (node (node (node (node p1118 p1118) p1119) (node (node p1117 p1117) p1120)) (node (node p1118 p1118) p1119)) p1118) (node (node (node (node p1118 p1118) p1119) (node (node p1117 p1117) p1120)) (node (node p1118 p1118) p1119))))))
        have hn53 : ¬ c1 p1177 (node (node (node (node v0 v0) (node (node (node (node (node (node p1118 p1118) p1119) (node (node p1117 p1117) p1120)) (node (node p1118 p1118) p1119)) p1118) (node (node (node (node p1118 p1118) p1119) (node (node p1117 p1117) p1120)) (node (node p1118 p1118) p1119)))) (node (node p1177 p1177) p1178)) (node (node v0 v0) (node (node (node (node (node (node p1118 p1118) p1119) (node (node p1117 p1117) p1120)) (node (node p1118 p1118) p1119)) p1118) (node (node (node (node p1118 p1118) p1119) (node (node p1117 p1117) p1120)) (node (node p1118 p1118) p1119))))) := by
          intro h
          obtain ⟨p1184, p1185, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn54 : ¬ c2 p1177 (node (node (node (node v0 v0) (node (node (node (node (node (node p1118 p1118) p1119) (node (node p1117 p1117) p1120)) (node (node p1118 p1118) p1119)) p1118) (node (node (node (node p1118 p1118) p1119) (node (node p1117 p1117) p1120)) (node (node p1118 p1118) p1119)))) (node (node p1177 p1177) p1178)) (node (node v0 v0) (node (node (node (node (node (node p1118 p1118) p1119) (node (node p1117 p1117) p1120)) (node (node p1118 p1118) p1119)) p1118) (node (node (node (node p1118 p1118) p1119) (node (node p1117 p1117) p1120)) (node (node p1118 p1118) p1119))))) := by
          intro h
          obtain ⟨p1186, p1187, p1188, p1189, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn55 : ¬ c3 p1177 (node (node (node (node v0 v0) (node (node (node (node (node (node p1118 p1118) p1119) (node (node p1117 p1117) p1120)) (node (node p1118 p1118) p1119)) p1118) (node (node (node (node p1118 p1118) p1119) (node (node p1117 p1117) p1120)) (node (node p1118 p1118) p1119)))) (node (node p1177 p1177) p1178)) (node (node v0 v0) (node (node (node (node (node (node p1118 p1118) p1119) (node (node p1117 p1117) p1120)) (node (node p1118 p1118) p1119)) p1118) (node (node (node (node p1118 p1118) p1119) (node (node p1117 p1117) p1120)) (node (node p1118 p1118) p1119))))) := by
          intro h
          obtain ⟨p1190, p1191, p1192, p1193, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn56 : ¬ c4 p1177 (node (node (node (node v0 v0) (node (node (node (node (node (node p1118 p1118) p1119) (node (node p1117 p1117) p1120)) (node (node p1118 p1118) p1119)) p1118) (node (node (node (node p1118 p1118) p1119) (node (node p1117 p1117) p1120)) (node (node p1118 p1118) p1119)))) (node (node p1177 p1177) p1178)) (node (node v0 v0) (node (node (node (node (node (node p1118 p1118) p1119) (node (node p1117 p1117) p1120)) (node (node p1118 p1118) p1119)) p1118) (node (node (node (node p1118 p1118) p1119) (node (node p1117 p1117) p1120)) (node (node p1118 p1118) p1119))))) := by
          intro h
          obtain ⟨p1194, p1195, p1196, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn53 hn54 hn55 hn56]
        show v0 = (op (node p1177 (node (node (node (node v0 v0) (node (node (node (node (node (node p1118 p1118) p1119) (node (node p1117 p1117) p1120)) (node (node p1118 p1118) p1119)) p1118) (node (node (node (node p1118 p1118) p1119) (node (node p1117 p1117) p1120)) (node (node p1118 p1118) p1119)))) (node (node p1177 p1177) p1178)) (node (node v0 v0) (node (node (node (node (node (node p1118 p1118) p1119) (node (node p1117 p1117) p1120)) (node (node p1118 p1118) p1119)) p1118) (node (node (node (node p1118 p1118) p1119) (node (node p1117 p1117) p1120)) (node (node p1118 p1118) p1119)))))) (node (node (node (node v0 v0) (node (node (node (node (node (node p1118 p1118) p1119) (node (node p1117 p1117) p1120)) (node (node p1118 p1118) p1119)) p1118) (node (node (node (node p1118 p1118) p1119) (node (node p1117 p1117) p1120)) (node (node p1118 p1118) p1119)))) (node (node p1177 p1177) p1178)) (node (node v0 v0) (node (node (node (node (node (node p1118 p1118) p1119) (node (node p1117 p1117) p1120)) (node (node p1118 p1118) p1119)) p1118) (node (node (node (node p1118 p1118) p1119) (node (node p1117 p1117) p1120)) (node (node p1118 p1118) p1119))))))
        have hn57 : ¬ c1 (node p1177 (node (node (node (node v0 v0) (node (node (node (node (node (node p1118 p1118) p1119) (node (node p1117 p1117) p1120)) (node (node p1118 p1118) p1119)) p1118) (node (node (node (node p1118 p1118) p1119) (node (node p1117 p1117) p1120)) (node (node p1118 p1118) p1119)))) (node (node p1177 p1177) p1178)) (node (node v0 v0) (node (node (node (node (node (node p1118 p1118) p1119) (node (node p1117 p1117) p1120)) (node (node p1118 p1118) p1119)) p1118) (node (node (node (node p1118 p1118) p1119) (node (node p1117 p1117) p1120)) (node (node p1118 p1118) p1119)))))) (node (node (node (node v0 v0) (node (node (node (node (node (node p1118 p1118) p1119) (node (node p1117 p1117) p1120)) (node (node p1118 p1118) p1119)) p1118) (node (node (node (node p1118 p1118) p1119) (node (node p1117 p1117) p1120)) (node (node p1118 p1118) p1119)))) (node (node p1177 p1177) p1178)) (node (node v0 v0) (node (node (node (node (node (node p1118 p1118) p1119) (node (node p1117 p1117) p1120)) (node (node p1118 p1118) p1119)) p1118) (node (node (node (node p1118 p1118) p1119) (node (node p1117 p1117) p1120)) (node (node p1118 p1118) p1119))))) := by
          intro h
          obtain ⟨p1197, p1198, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hy58 : c2 (node p1177 (node (node (node (node v0 v0) (node (node (node (node (node (node p1118 p1118) p1119) (node (node p1117 p1117) p1120)) (node (node p1118 p1118) p1119)) p1118) (node (node (node (node p1118 p1118) p1119) (node (node p1117 p1117) p1120)) (node (node p1118 p1118) p1119)))) (node (node p1177 p1177) p1178)) (node (node v0 v0) (node (node (node (node (node (node p1118 p1118) p1119) (node (node p1117 p1117) p1120)) (node (node p1118 p1118) p1119)) p1118) (node (node (node (node p1118 p1118) p1119) (node (node p1117 p1117) p1120)) (node (node p1118 p1118) p1119)))))) (node (node (node (node v0 v0) (node (node (node (node (node (node p1118 p1118) p1119) (node (node p1117 p1117) p1120)) (node (node p1118 p1118) p1119)) p1118) (node (node (node (node p1118 p1118) p1119) (node (node p1117 p1117) p1120)) (node (node p1118 p1118) p1119)))) (node (node p1177 p1177) p1178)) (node (node v0 v0) (node (node (node (node (node (node p1118 p1118) p1119) (node (node p1117 p1117) p1120)) (node (node p1118 p1118) p1119)) p1118) (node (node (node (node p1118 p1118) p1119) (node (node p1117 p1117) p1120)) (node (node p1118 p1118) p1119))))) := c2_intro p1177 v0 (node (node (node (node (node (node p1118 p1118) p1119) (node (node p1117 p1117) p1120)) (node (node p1118 p1118) p1119)) p1118) (node (node (node (node p1118 p1118) p1119) (node (node p1117 p1117) p1120)) (node (node p1118 p1118) p1119))) p1178
        rw [op_c2 hn57 hy58]
        show v0 = v0
        rfl
      · rw [op_free hn49 hn50 hn51 hm52]
        show v0 = (op (op (node v1 (node (node v0 v0) (node (node (node (node (node (node p1118 p1118) p1119) (node (node p1117 p1117) p1120)) (node (node p1118 p1118) p1119)) p1118) (node (node (node (node p1118 p1118) p1119) (node (node p1117 p1117) p1120)) (node (node p1118 p1118) p1119))))) v1) v1)
        have hn59 : ¬ c1 (node v1 (node (node v0 v0) (node (node (node (node (node (node p1118 p1118) p1119) (node (node p1117 p1117) p1120)) (node (node p1118 p1118) p1119)) p1118) (node (node (node (node p1118 p1118) p1119) (node (node p1117 p1117) p1120)) (node (node p1118 p1118) p1119))))) v1 := by
          intro h
          obtain ⟨p1203, p1204, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn60 : ¬ c2 (node v1 (node (node v0 v0) (node (node (node (node (node (node p1118 p1118) p1119) (node (node p1117 p1117) p1120)) (node (node p1118 p1118) p1119)) p1118) (node (node (node (node p1118 p1118) p1119) (node (node p1117 p1117) p1120)) (node (node p1118 p1118) p1119))))) v1 := by
          intro h
          obtain ⟨p1205, p1206, p1207, p1208, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn61 : ¬ c3 (node v1 (node (node v0 v0) (node (node (node (node (node (node p1118 p1118) p1119) (node (node p1117 p1117) p1120)) (node (node p1118 p1118) p1119)) p1118) (node (node (node (node p1118 p1118) p1119) (node (node p1117 p1117) p1120)) (node (node p1118 p1118) p1119))))) v1 := by
          intro h
          obtain ⟨p1209, p1210, p1211, p1212, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn62 : ¬ c4 (node v1 (node (node v0 v0) (node (node (node (node (node (node p1118 p1118) p1119) (node (node p1117 p1117) p1120)) (node (node p1118 p1118) p1119)) p1118) (node (node (node (node p1118 p1118) p1119) (node (node p1117 p1117) p1120)) (node (node p1118 p1118) p1119))))) v1 := by
          intro h
          obtain ⟨p1213, p1214, p1215, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn59 hn60 hn61 hn62]
        show v0 = (op (node (node v1 (node (node v0 v0) (node (node (node (node (node (node p1118 p1118) p1119) (node (node p1117 p1117) p1120)) (node (node p1118 p1118) p1119)) p1118) (node (node (node (node p1118 p1118) p1119) (node (node p1117 p1117) p1120)) (node (node p1118 p1118) p1119))))) v1) v1)
        have hn63 : ¬ c1 (node (node v1 (node (node v0 v0) (node (node (node (node (node (node p1118 p1118) p1119) (node (node p1117 p1117) p1120)) (node (node p1118 p1118) p1119)) p1118) (node (node (node (node p1118 p1118) p1119) (node (node p1117 p1117) p1120)) (node (node p1118 p1118) p1119))))) v1) v1 := by
          intro h
          obtain ⟨p1216, p1217, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn64 : ¬ c2 (node (node v1 (node (node v0 v0) (node (node (node (node (node (node p1118 p1118) p1119) (node (node p1117 p1117) p1120)) (node (node p1118 p1118) p1119)) p1118) (node (node (node (node p1118 p1118) p1119) (node (node p1117 p1117) p1120)) (node (node p1118 p1118) p1119))))) v1) v1 := by
          intro h
          obtain ⟨p1218, p1219, p1220, p1221, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn65 : ¬ c3 (node (node v1 (node (node v0 v0) (node (node (node (node (node (node p1118 p1118) p1119) (node (node p1117 p1117) p1120)) (node (node p1118 p1118) p1119)) p1118) (node (node (node (node p1118 p1118) p1119) (node (node p1117 p1117) p1120)) (node (node p1118 p1118) p1119))))) v1) v1 := by
          intro h
          obtain ⟨p1222, p1223, p1224, p1225, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hy66 : c4 (node (node v1 (node (node v0 v0) (node (node (node (node (node (node p1118 p1118) p1119) (node (node p1117 p1117) p1120)) (node (node p1118 p1118) p1119)) p1118) (node (node (node (node p1118 p1118) p1119) (node (node p1117 p1117) p1120)) (node (node p1118 p1118) p1119))))) v1) v1 := c4_intro v1 v0 (node (node (node (node (node (node p1118 p1118) p1119) (node (node p1117 p1117) p1120)) (node (node p1118 p1118) p1119)) p1118) (node (node (node (node p1118 p1118) p1119) (node (node p1117 p1117) p1120)) (node (node p1118 p1118) p1119)))
        rw [op_c4 hn63 hn64 hn65 hy66]
        show v0 = v0
        rfl
    · by_cases hm67 : c3 v3 v2
      · obtain ⟨p1229, p1230, p1231, p1232, ea67, eb67⟩ := c3_elim hm67
        have e67_0 : (node p1230 (node (node p1231 p1231) (node (node p1229 p1229) (node (node p1230 p1230) p1232)))) = v2 := by grind
        subst e67_0
        have e67_1 : (node p1229 (node p1230 (node (node p1231 p1231) (node (node p1229 p1229) (node (node p1230 p1230) p1232))))) = v3 := by grind
        subst e67_1
        rw [op_c3 hm5 hm36 hm67]
        show v0 = (op (op (op v1 (op (node v0 v0) (op (op (node p1230 (node (node p1231 p1231) (node (node p1229 p1229) (node (node p1230 p1230) p1232)))) p1231) (node p1230 (node (node p1231 p1231) (node (node p1229 p1229) (node (node p1230 p1230) p1232))))))) v1) v1)
        have hn68 : ¬ c1 (node p1230 (node (node p1231 p1231) (node (node p1229 p1229) (node (node p1230 p1230) p1232)))) p1231 := by
          intro h
          obtain ⟨p1243, p1244, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn69 : ¬ c2 (node p1230 (node (node p1231 p1231) (node (node p1229 p1229) (node (node p1230 p1230) p1232)))) p1231 := by
          intro h
          obtain ⟨p1245, p1246, p1247, p1248, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn70 : ¬ c3 (node p1230 (node (node p1231 p1231) (node (node p1229 p1229) (node (node p1230 p1230) p1232)))) p1231 := by
          intro h
          obtain ⟨p1249, p1250, p1251, p1252, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn71 : ¬ c4 (node p1230 (node (node p1231 p1231) (node (node p1229 p1229) (node (node p1230 p1230) p1232)))) p1231 := by
          intro h
          obtain ⟨p1253, p1254, p1255, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn68 hn69 hn70 hn71]
        show v0 = (op (op (op v1 (op (node v0 v0) (op (node (node p1230 (node (node p1231 p1231) (node (node p1229 p1229) (node (node p1230 p1230) p1232)))) p1231) (node p1230 (node (node p1231 p1231) (node (node p1229 p1229) (node (node p1230 p1230) p1232))))))) v1) v1)
        have hn72 : ¬ c1 (node (node p1230 (node (node p1231 p1231) (node (node p1229 p1229) (node (node p1230 p1230) p1232)))) p1231) (node p1230 (node (node p1231 p1231) (node (node p1229 p1229) (node (node p1230 p1230) p1232)))) := by
          intro h
          obtain ⟨p1256, p1257, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn73 : ¬ c2 (node (node p1230 (node (node p1231 p1231) (node (node p1229 p1229) (node (node p1230 p1230) p1232)))) p1231) (node p1230 (node (node p1231 p1231) (node (node p1229 p1229) (node (node p1230 p1230) p1232)))) := by
          intro h
          obtain ⟨p1258, p1259, p1260, p1261, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn74 : ¬ c3 (node (node p1230 (node (node p1231 p1231) (node (node p1229 p1229) (node (node p1230 p1230) p1232)))) p1231) (node p1230 (node (node p1231 p1231) (node (node p1229 p1229) (node (node p1230 p1230) p1232)))) := by
          intro h
          obtain ⟨p1262, p1263, p1264, p1265, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn75 : ¬ c4 (node (node p1230 (node (node p1231 p1231) (node (node p1229 p1229) (node (node p1230 p1230) p1232)))) p1231) (node p1230 (node (node p1231 p1231) (node (node p1229 p1229) (node (node p1230 p1230) p1232)))) := by
          intro h
          obtain ⟨p1266, p1267, p1268, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn72 hn73 hn74 hn75]
        show v0 = (op (op (op v1 (op (node v0 v0) (node (node (node p1230 (node (node p1231 p1231) (node (node p1229 p1229) (node (node p1230 p1230) p1232)))) p1231) (node p1230 (node (node p1231 p1231) (node (node p1229 p1229) (node (node p1230 p1230) p1232))))))) v1) v1)
        have hn76 : ¬ c1 (node v0 v0) (node (node (node p1230 (node (node p1231 p1231) (node (node p1229 p1229) (node (node p1230 p1230) p1232)))) p1231) (node p1230 (node (node p1231 p1231) (node (node p1229 p1229) (node (node p1230 p1230) p1232))))) := by
          intro h
          obtain ⟨p1269, p1270, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn77 : ¬ c2 (node v0 v0) (node (node (node p1230 (node (node p1231 p1231) (node (node p1229 p1229) (node (node p1230 p1230) p1232)))) p1231) (node p1230 (node (node p1231 p1231) (node (node p1229 p1229) (node (node p1230 p1230) p1232))))) := by
          intro h
          obtain ⟨p1271, p1272, p1273, p1274, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn78 : ¬ c3 (node v0 v0) (node (node (node p1230 (node (node p1231 p1231) (node (node p1229 p1229) (node (node p1230 p1230) p1232)))) p1231) (node p1230 (node (node p1231 p1231) (node (node p1229 p1229) (node (node p1230 p1230) p1232))))) := by
          intro h
          obtain ⟨p1275, p1276, p1277, p1278, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn79 : ¬ c4 (node v0 v0) (node (node (node p1230 (node (node p1231 p1231) (node (node p1229 p1229) (node (node p1230 p1230) p1232)))) p1231) (node p1230 (node (node p1231 p1231) (node (node p1229 p1229) (node (node p1230 p1230) p1232))))) := by
          intro h
          obtain ⟨p1279, p1280, p1281, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn76 hn77 hn78 hn79]
        show v0 = (op (op (op v1 (node (node v0 v0) (node (node (node p1230 (node (node p1231 p1231) (node (node p1229 p1229) (node (node p1230 p1230) p1232)))) p1231) (node p1230 (node (node p1231 p1231) (node (node p1229 p1229) (node (node p1230 p1230) p1232))))))) v1) v1)
        have hn80 : ¬ c1 v1 (node (node v0 v0) (node (node (node p1230 (node (node p1231 p1231) (node (node p1229 p1229) (node (node p1230 p1230) p1232)))) p1231) (node p1230 (node (node p1231 p1231) (node (node p1229 p1229) (node (node p1230 p1230) p1232)))))) := by
          intro h
          obtain ⟨p1282, p1283, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn81 : ¬ c2 v1 (node (node v0 v0) (node (node (node p1230 (node (node p1231 p1231) (node (node p1229 p1229) (node (node p1230 p1230) p1232)))) p1231) (node p1230 (node (node p1231 p1231) (node (node p1229 p1229) (node (node p1230 p1230) p1232)))))) := by
          intro h
          obtain ⟨p1284, p1285, p1286, p1287, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn82 : ¬ c3 v1 (node (node v0 v0) (node (node (node p1230 (node (node p1231 p1231) (node (node p1229 p1229) (node (node p1230 p1230) p1232)))) p1231) (node p1230 (node (node p1231 p1231) (node (node p1229 p1229) (node (node p1230 p1230) p1232)))))) := by
          intro h
          obtain ⟨p1288, p1289, p1290, p1291, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        by_cases hm83 : c4 v1 (node (node v0 v0) (node (node (node p1230 (node (node p1231 p1231) (node (node p1229 p1229) (node (node p1230 p1230) p1232)))) p1231) (node p1230 (node (node p1231 p1231) (node (node p1229 p1229) (node (node p1230 p1230) p1232))))))
        · obtain ⟨p1292, p1293, p1294, ea83, eb83⟩ := c4_elim hm83
          have e83_0 : (node (node (node (node v0 v0) (node (node (node p1230 (node (node p1231 p1231) (node (node p1229 p1229) (node (node p1230 p1230) p1232)))) p1231) (node p1230 (node (node p1231 p1231) (node (node p1229 p1229) (node (node p1230 p1230) p1232)))))) (node (node p1293 p1293) p1294)) (node (node v0 v0) (node (node (node p1230 (node (node p1231 p1231) (node (node p1229 p1229) (node (node p1230 p1230) p1232)))) p1231) (node p1230 (node (node p1231 p1231) (node (node p1229 p1229) (node (node p1230 p1230) p1232))))))) = v1 := by grind
          subst e83_0
          have e83_1 : (node (node v0 v0) (node (node (node p1230 (node (node p1231 p1231) (node (node p1229 p1229) (node (node p1230 p1230) p1232)))) p1231) (node p1230 (node (node p1231 p1231) (node (node p1229 p1229) (node (node p1230 p1230) p1232)))))) = p1292 := by grind
          subst e83_1
          rw [op_c4 hn80 hn81 hn82 hm83]
          show v0 = (op (op p1293 (node (node (node (node v0 v0) (node (node (node p1230 (node (node p1231 p1231) (node (node p1229 p1229) (node (node p1230 p1230) p1232)))) p1231) (node p1230 (node (node p1231 p1231) (node (node p1229 p1229) (node (node p1230 p1230) p1232)))))) (node (node p1293 p1293) p1294)) (node (node v0 v0) (node (node (node p1230 (node (node p1231 p1231) (node (node p1229 p1229) (node (node p1230 p1230) p1232)))) p1231) (node p1230 (node (node p1231 p1231) (node (node p1229 p1229) (node (node p1230 p1230) p1232)))))))) (node (node (node (node v0 v0) (node (node (node p1230 (node (node p1231 p1231) (node (node p1229 p1229) (node (node p1230 p1230) p1232)))) p1231) (node p1230 (node (node p1231 p1231) (node (node p1229 p1229) (node (node p1230 p1230) p1232)))))) (node (node p1293 p1293) p1294)) (node (node v0 v0) (node (node (node p1230 (node (node p1231 p1231) (node (node p1229 p1229) (node (node p1230 p1230) p1232)))) p1231) (node p1230 (node (node p1231 p1231) (node (node p1229 p1229) (node (node p1230 p1230) p1232))))))))
          have hn84 : ¬ c1 p1293 (node (node (node (node v0 v0) (node (node (node p1230 (node (node p1231 p1231) (node (node p1229 p1229) (node (node p1230 p1230) p1232)))) p1231) (node p1230 (node (node p1231 p1231) (node (node p1229 p1229) (node (node p1230 p1230) p1232)))))) (node (node p1293 p1293) p1294)) (node (node v0 v0) (node (node (node p1230 (node (node p1231 p1231) (node (node p1229 p1229) (node (node p1230 p1230) p1232)))) p1231) (node p1230 (node (node p1231 p1231) (node (node p1229 p1229) (node (node p1230 p1230) p1232))))))) := by
            intro h
            obtain ⟨p1304, p1305, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn85 : ¬ c2 p1293 (node (node (node (node v0 v0) (node (node (node p1230 (node (node p1231 p1231) (node (node p1229 p1229) (node (node p1230 p1230) p1232)))) p1231) (node p1230 (node (node p1231 p1231) (node (node p1229 p1229) (node (node p1230 p1230) p1232)))))) (node (node p1293 p1293) p1294)) (node (node v0 v0) (node (node (node p1230 (node (node p1231 p1231) (node (node p1229 p1229) (node (node p1230 p1230) p1232)))) p1231) (node p1230 (node (node p1231 p1231) (node (node p1229 p1229) (node (node p1230 p1230) p1232))))))) := by
            intro h
            obtain ⟨p1306, p1307, p1308, p1309, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn86 : ¬ c3 p1293 (node (node (node (node v0 v0) (node (node (node p1230 (node (node p1231 p1231) (node (node p1229 p1229) (node (node p1230 p1230) p1232)))) p1231) (node p1230 (node (node p1231 p1231) (node (node p1229 p1229) (node (node p1230 p1230) p1232)))))) (node (node p1293 p1293) p1294)) (node (node v0 v0) (node (node (node p1230 (node (node p1231 p1231) (node (node p1229 p1229) (node (node p1230 p1230) p1232)))) p1231) (node p1230 (node (node p1231 p1231) (node (node p1229 p1229) (node (node p1230 p1230) p1232))))))) := by
            intro h
            obtain ⟨p1310, p1311, p1312, p1313, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn87 : ¬ c4 p1293 (node (node (node (node v0 v0) (node (node (node p1230 (node (node p1231 p1231) (node (node p1229 p1229) (node (node p1230 p1230) p1232)))) p1231) (node p1230 (node (node p1231 p1231) (node (node p1229 p1229) (node (node p1230 p1230) p1232)))))) (node (node p1293 p1293) p1294)) (node (node v0 v0) (node (node (node p1230 (node (node p1231 p1231) (node (node p1229 p1229) (node (node p1230 p1230) p1232)))) p1231) (node p1230 (node (node p1231 p1231) (node (node p1229 p1229) (node (node p1230 p1230) p1232))))))) := by
            intro h
            obtain ⟨p1314, p1315, p1316, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn84 hn85 hn86 hn87]
          show v0 = (op (node p1293 (node (node (node (node v0 v0) (node (node (node p1230 (node (node p1231 p1231) (node (node p1229 p1229) (node (node p1230 p1230) p1232)))) p1231) (node p1230 (node (node p1231 p1231) (node (node p1229 p1229) (node (node p1230 p1230) p1232)))))) (node (node p1293 p1293) p1294)) (node (node v0 v0) (node (node (node p1230 (node (node p1231 p1231) (node (node p1229 p1229) (node (node p1230 p1230) p1232)))) p1231) (node p1230 (node (node p1231 p1231) (node (node p1229 p1229) (node (node p1230 p1230) p1232)))))))) (node (node (node (node v0 v0) (node (node (node p1230 (node (node p1231 p1231) (node (node p1229 p1229) (node (node p1230 p1230) p1232)))) p1231) (node p1230 (node (node p1231 p1231) (node (node p1229 p1229) (node (node p1230 p1230) p1232)))))) (node (node p1293 p1293) p1294)) (node (node v0 v0) (node (node (node p1230 (node (node p1231 p1231) (node (node p1229 p1229) (node (node p1230 p1230) p1232)))) p1231) (node p1230 (node (node p1231 p1231) (node (node p1229 p1229) (node (node p1230 p1230) p1232))))))))
          have hn88 : ¬ c1 (node p1293 (node (node (node (node v0 v0) (node (node (node p1230 (node (node p1231 p1231) (node (node p1229 p1229) (node (node p1230 p1230) p1232)))) p1231) (node p1230 (node (node p1231 p1231) (node (node p1229 p1229) (node (node p1230 p1230) p1232)))))) (node (node p1293 p1293) p1294)) (node (node v0 v0) (node (node (node p1230 (node (node p1231 p1231) (node (node p1229 p1229) (node (node p1230 p1230) p1232)))) p1231) (node p1230 (node (node p1231 p1231) (node (node p1229 p1229) (node (node p1230 p1230) p1232)))))))) (node (node (node (node v0 v0) (node (node (node p1230 (node (node p1231 p1231) (node (node p1229 p1229) (node (node p1230 p1230) p1232)))) p1231) (node p1230 (node (node p1231 p1231) (node (node p1229 p1229) (node (node p1230 p1230) p1232)))))) (node (node p1293 p1293) p1294)) (node (node v0 v0) (node (node (node p1230 (node (node p1231 p1231) (node (node p1229 p1229) (node (node p1230 p1230) p1232)))) p1231) (node p1230 (node (node p1231 p1231) (node (node p1229 p1229) (node (node p1230 p1230) p1232))))))) := by
            intro h
            obtain ⟨p1317, p1318, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hy89 : c2 (node p1293 (node (node (node (node v0 v0) (node (node (node p1230 (node (node p1231 p1231) (node (node p1229 p1229) (node (node p1230 p1230) p1232)))) p1231) (node p1230 (node (node p1231 p1231) (node (node p1229 p1229) (node (node p1230 p1230) p1232)))))) (node (node p1293 p1293) p1294)) (node (node v0 v0) (node (node (node p1230 (node (node p1231 p1231) (node (node p1229 p1229) (node (node p1230 p1230) p1232)))) p1231) (node p1230 (node (node p1231 p1231) (node (node p1229 p1229) (node (node p1230 p1230) p1232)))))))) (node (node (node (node v0 v0) (node (node (node p1230 (node (node p1231 p1231) (node (node p1229 p1229) (node (node p1230 p1230) p1232)))) p1231) (node p1230 (node (node p1231 p1231) (node (node p1229 p1229) (node (node p1230 p1230) p1232)))))) (node (node p1293 p1293) p1294)) (node (node v0 v0) (node (node (node p1230 (node (node p1231 p1231) (node (node p1229 p1229) (node (node p1230 p1230) p1232)))) p1231) (node p1230 (node (node p1231 p1231) (node (node p1229 p1229) (node (node p1230 p1230) p1232))))))) := c2_intro p1293 v0 (node (node (node p1230 (node (node p1231 p1231) (node (node p1229 p1229) (node (node p1230 p1230) p1232)))) p1231) (node p1230 (node (node p1231 p1231) (node (node p1229 p1229) (node (node p1230 p1230) p1232))))) p1294
          rw [op_c2 hn88 hy89]
          show v0 = v0
          rfl
        · rw [op_free hn80 hn81 hn82 hm83]
          show v0 = (op (op (node v1 (node (node v0 v0) (node (node (node p1230 (node (node p1231 p1231) (node (node p1229 p1229) (node (node p1230 p1230) p1232)))) p1231) (node p1230 (node (node p1231 p1231) (node (node p1229 p1229) (node (node p1230 p1230) p1232))))))) v1) v1)
          have hn90 : ¬ c1 (node v1 (node (node v0 v0) (node (node (node p1230 (node (node p1231 p1231) (node (node p1229 p1229) (node (node p1230 p1230) p1232)))) p1231) (node p1230 (node (node p1231 p1231) (node (node p1229 p1229) (node (node p1230 p1230) p1232))))))) v1 := by
            intro h
            obtain ⟨p1323, p1324, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn91 : ¬ c2 (node v1 (node (node v0 v0) (node (node (node p1230 (node (node p1231 p1231) (node (node p1229 p1229) (node (node p1230 p1230) p1232)))) p1231) (node p1230 (node (node p1231 p1231) (node (node p1229 p1229) (node (node p1230 p1230) p1232))))))) v1 := by
            intro h
            obtain ⟨p1325, p1326, p1327, p1328, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn92 : ¬ c3 (node v1 (node (node v0 v0) (node (node (node p1230 (node (node p1231 p1231) (node (node p1229 p1229) (node (node p1230 p1230) p1232)))) p1231) (node p1230 (node (node p1231 p1231) (node (node p1229 p1229) (node (node p1230 p1230) p1232))))))) v1 := by
            intro h
            obtain ⟨p1329, p1330, p1331, p1332, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn93 : ¬ c4 (node v1 (node (node v0 v0) (node (node (node p1230 (node (node p1231 p1231) (node (node p1229 p1229) (node (node p1230 p1230) p1232)))) p1231) (node p1230 (node (node p1231 p1231) (node (node p1229 p1229) (node (node p1230 p1230) p1232))))))) v1 := by
            intro h
            obtain ⟨p1333, p1334, p1335, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn90 hn91 hn92 hn93]
          show v0 = (op (node (node v1 (node (node v0 v0) (node (node (node p1230 (node (node p1231 p1231) (node (node p1229 p1229) (node (node p1230 p1230) p1232)))) p1231) (node p1230 (node (node p1231 p1231) (node (node p1229 p1229) (node (node p1230 p1230) p1232))))))) v1) v1)
          have hn94 : ¬ c1 (node (node v1 (node (node v0 v0) (node (node (node p1230 (node (node p1231 p1231) (node (node p1229 p1229) (node (node p1230 p1230) p1232)))) p1231) (node p1230 (node (node p1231 p1231) (node (node p1229 p1229) (node (node p1230 p1230) p1232))))))) v1) v1 := by
            intro h
            obtain ⟨p1336, p1337, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn95 : ¬ c2 (node (node v1 (node (node v0 v0) (node (node (node p1230 (node (node p1231 p1231) (node (node p1229 p1229) (node (node p1230 p1230) p1232)))) p1231) (node p1230 (node (node p1231 p1231) (node (node p1229 p1229) (node (node p1230 p1230) p1232))))))) v1) v1 := by
            intro h
            obtain ⟨p1338, p1339, p1340, p1341, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn96 : ¬ c3 (node (node v1 (node (node v0 v0) (node (node (node p1230 (node (node p1231 p1231) (node (node p1229 p1229) (node (node p1230 p1230) p1232)))) p1231) (node p1230 (node (node p1231 p1231) (node (node p1229 p1229) (node (node p1230 p1230) p1232))))))) v1) v1 := by
            intro h
            obtain ⟨p1342, p1343, p1344, p1345, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hy97 : c4 (node (node v1 (node (node v0 v0) (node (node (node p1230 (node (node p1231 p1231) (node (node p1229 p1229) (node (node p1230 p1230) p1232)))) p1231) (node p1230 (node (node p1231 p1231) (node (node p1229 p1229) (node (node p1230 p1230) p1232))))))) v1) v1 := c4_intro v1 v0 (node (node (node p1230 (node (node p1231 p1231) (node (node p1229 p1229) (node (node p1230 p1230) p1232)))) p1231) (node p1230 (node (node p1231 p1231) (node (node p1229 p1229) (node (node p1230 p1230) p1232)))))
          rw [op_c4 hn94 hn95 hn96 hy97]
          show v0 = v0
          rfl
      · by_cases hm98 : c4 v3 v2
        · obtain ⟨p1349, p1350, p1351, ea98, eb98⟩ := c4_elim hm98
          have e98_0 : (node (node v2 (node (node p1350 p1350) p1351)) v2) = v3 := by grind
          subst e98_0
          have e98_1 : v2 = p1349 := by grind
          subst e98_1
          rw [op_c4 hm5 hm36 hm67 hm98]
          show v0 = (op (op (op v1 (op (node v0 v0) (op (op v2 p1350) v2))) v1) v1)
          by_cases hm99 : c1 v2 p1350
          · obtain ⟨p1365, p1366, ea99, eb99⟩ := c1_elim hm99
            have e99_0 : (node p1365 (node p1365 (node (node (node (node p1365 p1365) p1366) (node (node p1365 p1365) p1366)) (node (node p1365 p1365) p1366)))) = v2 := by grind
            subst e99_0
            have e99_1 : (node p1365 (node (node (node (node p1365 p1365) p1366) (node (node p1365 p1365) p1366)) (node (node p1365 p1365) p1366))) = p1350 := by grind
            subst e99_1
            rw [op_c1 hm99]
            show v0 = (op (op (op v1 (op (node v0 v0) (op (node (node p1365 p1365) p1366) (node p1365 (node p1365 (node (node (node (node p1365 p1365) p1366) (node (node p1365 p1365) p1366)) (node (node p1365 p1365) p1366))))))) v1) v1)
            have hn100 : ¬ c1 (node (node p1365 p1365) p1366) (node p1365 (node p1365 (node (node (node (node p1365 p1365) p1366) (node (node p1365 p1365) p1366)) (node (node p1365 p1365) p1366)))) := by
              intro h
              obtain ⟨p1379, p1380, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn101 : ¬ c2 (node (node p1365 p1365) p1366) (node p1365 (node p1365 (node (node (node (node p1365 p1365) p1366) (node (node p1365 p1365) p1366)) (node (node p1365 p1365) p1366)))) := by
              intro h
              obtain ⟨p1381, p1382, p1383, p1384, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn102 : ¬ c3 (node (node p1365 p1365) p1366) (node p1365 (node p1365 (node (node (node (node p1365 p1365) p1366) (node (node p1365 p1365) p1366)) (node (node p1365 p1365) p1366)))) := by
              intro h
              obtain ⟨p1385, p1386, p1387, p1388, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn103 : ¬ c4 (node (node p1365 p1365) p1366) (node p1365 (node p1365 (node (node (node (node p1365 p1365) p1366) (node (node p1365 p1365) p1366)) (node (node p1365 p1365) p1366)))) := by
              intro h
              obtain ⟨p1389, p1390, p1391, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn100 hn101 hn102 hn103]
            show v0 = (op (op (op v1 (op (node v0 v0) (node (node (node p1365 p1365) p1366) (node p1365 (node p1365 (node (node (node (node p1365 p1365) p1366) (node (node p1365 p1365) p1366)) (node (node p1365 p1365) p1366))))))) v1) v1)
            have hn104 : ¬ c1 (node v0 v0) (node (node (node p1365 p1365) p1366) (node p1365 (node p1365 (node (node (node (node p1365 p1365) p1366) (node (node p1365 p1365) p1366)) (node (node p1365 p1365) p1366))))) := by
              intro h
              obtain ⟨p1392, p1393, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn105 : ¬ c2 (node v0 v0) (node (node (node p1365 p1365) p1366) (node p1365 (node p1365 (node (node (node (node p1365 p1365) p1366) (node (node p1365 p1365) p1366)) (node (node p1365 p1365) p1366))))) := by
              intro h
              obtain ⟨p1394, p1395, p1396, p1397, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn106 : ¬ c3 (node v0 v0) (node (node (node p1365 p1365) p1366) (node p1365 (node p1365 (node (node (node (node p1365 p1365) p1366) (node (node p1365 p1365) p1366)) (node (node p1365 p1365) p1366))))) := by
              intro h
              obtain ⟨p1398, p1399, p1400, p1401, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn107 : ¬ c4 (node v0 v0) (node (node (node p1365 p1365) p1366) (node p1365 (node p1365 (node (node (node (node p1365 p1365) p1366) (node (node p1365 p1365) p1366)) (node (node p1365 p1365) p1366))))) := by
              intro h
              obtain ⟨p1402, p1403, p1404, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn104 hn105 hn106 hn107]
            show v0 = (op (op (op v1 (node (node v0 v0) (node (node (node p1365 p1365) p1366) (node p1365 (node p1365 (node (node (node (node p1365 p1365) p1366) (node (node p1365 p1365) p1366)) (node (node p1365 p1365) p1366))))))) v1) v1)
            have hn108 : ¬ c1 v1 (node (node v0 v0) (node (node (node p1365 p1365) p1366) (node p1365 (node p1365 (node (node (node (node p1365 p1365) p1366) (node (node p1365 p1365) p1366)) (node (node p1365 p1365) p1366)))))) := by
              intro h
              obtain ⟨p1405, p1406, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            by_cases hm109 : c2 v1 (node (node v0 v0) (node (node (node p1365 p1365) p1366) (node p1365 (node p1365 (node (node (node (node p1365 p1365) p1366) (node (node p1365 p1365) p1366)) (node (node p1365 p1365) p1366))))))
            · obtain ⟨p1407, p1408, p1409, p1410, ea109, eb109⟩ := c2_elim hm109
              have e109_0 : (node (node (node p1365 p1365) (node p1365 p1365)) (node p1365 (node p1365 (node (node (node (node p1365 p1365) (node p1365 p1365)) (node (node p1365 p1365) (node p1365 p1365))) (node (node p1365 p1365) (node p1365 p1365)))))) = v0 := by grind
              subst e109_0
              have e109_1 : (node (node p1365 p1365) (node (node (node (node (node p1365 p1365) (node p1365 p1365)) (node p1365 (node p1365 (node (node (node (node p1365 p1365) (node p1365 p1365)) (node (node p1365 p1365) (node p1365 p1365))) (node (node p1365 p1365) (node p1365 p1365)))))) (node (node (node p1365 p1365) (node p1365 p1365)) (node p1365 (node p1365 (node (node (node (node p1365 p1365) (node p1365 p1365)) (node (node p1365 p1365) (node p1365 p1365))) (node (node p1365 p1365) (node p1365 p1365))))))) (node (node (node p1365 p1365) (node p1365 p1365)) (node p1365 (node p1365 (node (node (node (node p1365 p1365) (node p1365 p1365)) (node (node p1365 p1365) (node p1365 p1365))) (node (node p1365 p1365) (node p1365 p1365)))))))) = v1 := by grind
              subst e109_1
              have e109_2 : (node p1365 p1365) = p1366 := by grind
              subst e109_2
              have e109_3 : (node p1365 p1365) = p1407 := by grind
              subst e109_3
              have e109_4 : (node p1365 p1365) = p1408 := by grind
              subst e109_4
              have e109_5 : (node p1365 (node p1365 (node (node (node (node p1365 p1365) (node p1365 p1365)) (node (node p1365 p1365) (node p1365 p1365))) (node (node p1365 p1365) (node p1365 p1365))))) = p1409 := by grind
              subst e109_5
              have e109_6 : (node p1365 (node p1365 (node (node (node (node p1365 p1365) (node p1365 p1365)) (node (node p1365 p1365) (node p1365 p1365))) (node (node p1365 p1365) (node p1365 p1365))))) = p1410 := by grind
              subst e109_6
              rw [op_c2 hn108 hm109]
              show (node (node (node p1365 p1365) (node p1365 p1365)) (node p1365 (node p1365 (node (node (node (node p1365 p1365) (node p1365 p1365)) (node (node p1365 p1365) (node p1365 p1365))) (node (node p1365 p1365) (node p1365 p1365)))))) = (op (op (node p1365 p1365) (node (node p1365 p1365) (node (node (node (node (node p1365 p1365) (node p1365 p1365)) (node p1365 (node p1365 (node (node (node (node p1365 p1365) (node p1365 p1365)) (node (node p1365 p1365) (node p1365 p1365))) (node (node p1365 p1365) (node p1365 p1365)))))) (node (node (node p1365 p1365) (node p1365 p1365)) (node p1365 (node p1365 (node (node (node (node p1365 p1365) (node p1365 p1365)) (node (node p1365 p1365) (node p1365 p1365))) (node (node p1365 p1365) (node p1365 p1365))))))) (node (node (node p1365 p1365) (node p1365 p1365)) (node p1365 (node p1365 (node (node (node (node p1365 p1365) (node p1365 p1365)) (node (node p1365 p1365) (node p1365 p1365))) (node (node p1365 p1365) (node p1365 p1365))))))))) (node (node p1365 p1365) (node (node (node (node (node p1365 p1365) (node p1365 p1365)) (node p1365 (node p1365 (node (node (node (node p1365 p1365) (node p1365 p1365)) (node (node p1365 p1365) (node p1365 p1365))) (node (node p1365 p1365) (node p1365 p1365)))))) (node (node (node p1365 p1365) (node p1365 p1365)) (node p1365 (node p1365 (node (node (node (node p1365 p1365) (node p1365 p1365)) (node (node p1365 p1365) (node p1365 p1365))) (node (node p1365 p1365) (node p1365 p1365))))))) (node (node (node p1365 p1365) (node p1365 p1365)) (node p1365 (node p1365 (node (node (node (node p1365 p1365) (node p1365 p1365)) (node (node p1365 p1365) (node p1365 p1365))) (node (node p1365 p1365) (node p1365 p1365)))))))))
              have hn110 : ¬ c1 (node p1365 p1365) (node (node p1365 p1365) (node (node (node (node (node p1365 p1365) (node p1365 p1365)) (node p1365 (node p1365 (node (node (node (node p1365 p1365) (node p1365 p1365)) (node (node p1365 p1365) (node p1365 p1365))) (node (node p1365 p1365) (node p1365 p1365)))))) (node (node (node p1365 p1365) (node p1365 p1365)) (node p1365 (node p1365 (node (node (node (node p1365 p1365) (node p1365 p1365)) (node (node p1365 p1365) (node p1365 p1365))) (node (node p1365 p1365) (node p1365 p1365))))))) (node (node (node p1365 p1365) (node p1365 p1365)) (node p1365 (node p1365 (node (node (node (node p1365 p1365) (node p1365 p1365)) (node (node p1365 p1365) (node p1365 p1365))) (node (node p1365 p1365) (node p1365 p1365)))))))) := by
                intro h
                obtain ⟨p1425, p1426, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn111 : ¬ c2 (node p1365 p1365) (node (node p1365 p1365) (node (node (node (node (node p1365 p1365) (node p1365 p1365)) (node p1365 (node p1365 (node (node (node (node p1365 p1365) (node p1365 p1365)) (node (node p1365 p1365) (node p1365 p1365))) (node (node p1365 p1365) (node p1365 p1365)))))) (node (node (node p1365 p1365) (node p1365 p1365)) (node p1365 (node p1365 (node (node (node (node p1365 p1365) (node p1365 p1365)) (node (node p1365 p1365) (node p1365 p1365))) (node (node p1365 p1365) (node p1365 p1365))))))) (node (node (node p1365 p1365) (node p1365 p1365)) (node p1365 (node p1365 (node (node (node (node p1365 p1365) (node p1365 p1365)) (node (node p1365 p1365) (node p1365 p1365))) (node (node p1365 p1365) (node p1365 p1365)))))))) := by
                intro h
                obtain ⟨p1427, p1428, p1429, p1430, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn112 : ¬ c3 (node p1365 p1365) (node (node p1365 p1365) (node (node (node (node (node p1365 p1365) (node p1365 p1365)) (node p1365 (node p1365 (node (node (node (node p1365 p1365) (node p1365 p1365)) (node (node p1365 p1365) (node p1365 p1365))) (node (node p1365 p1365) (node p1365 p1365)))))) (node (node (node p1365 p1365) (node p1365 p1365)) (node p1365 (node p1365 (node (node (node (node p1365 p1365) (node p1365 p1365)) (node (node p1365 p1365) (node p1365 p1365))) (node (node p1365 p1365) (node p1365 p1365))))))) (node (node (node p1365 p1365) (node p1365 p1365)) (node p1365 (node p1365 (node (node (node (node p1365 p1365) (node p1365 p1365)) (node (node p1365 p1365) (node p1365 p1365))) (node (node p1365 p1365) (node p1365 p1365)))))))) := by
                intro h
                obtain ⟨p1431, p1432, p1433, p1434, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn113 : ¬ c4 (node p1365 p1365) (node (node p1365 p1365) (node (node (node (node (node p1365 p1365) (node p1365 p1365)) (node p1365 (node p1365 (node (node (node (node p1365 p1365) (node p1365 p1365)) (node (node p1365 p1365) (node p1365 p1365))) (node (node p1365 p1365) (node p1365 p1365)))))) (node (node (node p1365 p1365) (node p1365 p1365)) (node p1365 (node p1365 (node (node (node (node p1365 p1365) (node p1365 p1365)) (node (node p1365 p1365) (node p1365 p1365))) (node (node p1365 p1365) (node p1365 p1365))))))) (node (node (node p1365 p1365) (node p1365 p1365)) (node p1365 (node p1365 (node (node (node (node p1365 p1365) (node p1365 p1365)) (node (node p1365 p1365) (node p1365 p1365))) (node (node p1365 p1365) (node p1365 p1365)))))))) := by
                intro h
                obtain ⟨p1435, p1436, p1437, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn110 hn111 hn112 hn113]
              show (node (node (node p1365 p1365) (node p1365 p1365)) (node p1365 (node p1365 (node (node (node (node p1365 p1365) (node p1365 p1365)) (node (node p1365 p1365) (node p1365 p1365))) (node (node p1365 p1365) (node p1365 p1365)))))) = (op (node (node p1365 p1365) (node (node p1365 p1365) (node (node (node (node (node p1365 p1365) (node p1365 p1365)) (node p1365 (node p1365 (node (node (node (node p1365 p1365) (node p1365 p1365)) (node (node p1365 p1365) (node p1365 p1365))) (node (node p1365 p1365) (node p1365 p1365)))))) (node (node (node p1365 p1365) (node p1365 p1365)) (node p1365 (node p1365 (node (node (node (node p1365 p1365) (node p1365 p1365)) (node (node p1365 p1365) (node p1365 p1365))) (node (node p1365 p1365) (node p1365 p1365))))))) (node (node (node p1365 p1365) (node p1365 p1365)) (node p1365 (node p1365 (node (node (node (node p1365 p1365) (node p1365 p1365)) (node (node p1365 p1365) (node p1365 p1365))) (node (node p1365 p1365) (node p1365 p1365))))))))) (node (node p1365 p1365) (node (node (node (node (node p1365 p1365) (node p1365 p1365)) (node p1365 (node p1365 (node (node (node (node p1365 p1365) (node p1365 p1365)) (node (node p1365 p1365) (node p1365 p1365))) (node (node p1365 p1365) (node p1365 p1365)))))) (node (node (node p1365 p1365) (node p1365 p1365)) (node p1365 (node p1365 (node (node (node (node p1365 p1365) (node p1365 p1365)) (node (node p1365 p1365) (node p1365 p1365))) (node (node p1365 p1365) (node p1365 p1365))))))) (node (node (node p1365 p1365) (node p1365 p1365)) (node p1365 (node p1365 (node (node (node (node p1365 p1365) (node p1365 p1365)) (node (node p1365 p1365) (node p1365 p1365))) (node (node p1365 p1365) (node p1365 p1365)))))))))
              have hy114 : c1 (node (node p1365 p1365) (node (node p1365 p1365) (node (node (node (node (node p1365 p1365) (node p1365 p1365)) (node p1365 (node p1365 (node (node (node (node p1365 p1365) (node p1365 p1365)) (node (node p1365 p1365) (node p1365 p1365))) (node (node p1365 p1365) (node p1365 p1365)))))) (node (node (node p1365 p1365) (node p1365 p1365)) (node p1365 (node p1365 (node (node (node (node p1365 p1365) (node p1365 p1365)) (node (node p1365 p1365) (node p1365 p1365))) (node (node p1365 p1365) (node p1365 p1365))))))) (node (node (node p1365 p1365) (node p1365 p1365)) (node p1365 (node p1365 (node (node (node (node p1365 p1365) (node p1365 p1365)) (node (node p1365 p1365) (node p1365 p1365))) (node (node p1365 p1365) (node p1365 p1365))))))))) (node (node p1365 p1365) (node (node (node (node (node p1365 p1365) (node p1365 p1365)) (node p1365 (node p1365 (node (node (node (node p1365 p1365) (node p1365 p1365)) (node (node p1365 p1365) (node p1365 p1365))) (node (node p1365 p1365) (node p1365 p1365)))))) (node (node (node p1365 p1365) (node p1365 p1365)) (node p1365 (node p1365 (node (node (node (node p1365 p1365) (node p1365 p1365)) (node (node p1365 p1365) (node p1365 p1365))) (node (node p1365 p1365) (node p1365 p1365))))))) (node (node (node p1365 p1365) (node p1365 p1365)) (node p1365 (node p1365 (node (node (node (node p1365 p1365) (node p1365 p1365)) (node (node p1365 p1365) (node p1365 p1365))) (node (node p1365 p1365) (node p1365 p1365)))))))) := c1_intro (node p1365 p1365) (node p1365 (node p1365 (node (node (node (node p1365 p1365) (node p1365 p1365)) (node (node p1365 p1365) (node p1365 p1365))) (node (node p1365 p1365) (node p1365 p1365)))))
              rw [op_c1 hy114]
              show (node (node (node p1365 p1365) (node p1365 p1365)) (node p1365 (node p1365 (node (node (node (node p1365 p1365) (node p1365 p1365)) (node (node p1365 p1365) (node p1365 p1365))) (node (node p1365 p1365) (node p1365 p1365)))))) = (node (node (node p1365 p1365) (node p1365 p1365)) (node p1365 (node p1365 (node (node (node (node p1365 p1365) (node p1365 p1365)) (node (node p1365 p1365) (node p1365 p1365))) (node (node p1365 p1365) (node p1365 p1365))))))
              rfl
            · by_cases hm115 : c3 v1 (node (node v0 v0) (node (node (node p1365 p1365) p1366) (node p1365 (node p1365 (node (node (node (node p1365 p1365) p1366) (node (node p1365 p1365) p1366)) (node (node p1365 p1365) p1366))))))
              · obtain ⟨p1440, p1441, p1442, p1443, ea115, eb115⟩ := c3_elim hm115
                have e115_0 : (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))) (node (node (node v0 v0) (node v0 v0)) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))))) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))))))))) = v1 := by grind
                subst e115_0
                have e115_1 : (node (node v0 v0) (node v0 v0)) = p1365 := by grind
                subst e115_1
                have e115_2 : (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) = p1366 := by grind
                subst e115_2
                have e115_3 : (node v0 v0) = p1440 := by grind
                subst e115_3
                have e115_4 : (node v0 v0) = p1441 := by grind
                subst e115_4
                have e115_5 : (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) = p1442 := by grind
                subst e115_5
                have e115_6 : (node (node (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))))) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))))) = p1443 := by grind
                subst e115_6
                rw [op_c3 hn108 hm109 hm115]
                show v0 = (op (op (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))) (node (node (node v0 v0) (node v0 v0)) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))))) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))))))))))) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))) (node (node (node v0 v0) (node v0 v0)) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))))) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))))))))))
                have hn116 : ¬ c1 (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))) (node (node (node v0 v0) (node v0 v0)) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))))) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))))))))) := by
                  intro h
                  obtain ⟨p1462, p1463, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn117 : ¬ c2 (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))) (node (node (node v0 v0) (node v0 v0)) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))))) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))))))))) := by
                  intro h
                  obtain ⟨p1464, p1465, p1466, p1467, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn118 : ¬ c3 (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))) (node (node (node v0 v0) (node v0 v0)) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))))) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))))))))) := by
                  intro h
                  obtain ⟨p1468, p1469, p1470, p1471, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn119 : ¬ c4 (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))) (node (node (node v0 v0) (node v0 v0)) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))))) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))))))))) := by
                  intro h
                  obtain ⟨p1472, p1473, p1474, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                rw [op_free hn116 hn117 hn118 hn119]
                show v0 = (op (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))) (node (node (node v0 v0) (node v0 v0)) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))))) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))))))))))) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))) (node (node (node v0 v0) (node v0 v0)) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))))) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))))))))))
                have hn120 : ¬ c1 (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))) (node (node (node v0 v0) (node v0 v0)) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))))) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))))))))))) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))) (node (node (node v0 v0) (node v0 v0)) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))))) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))))))))) := by
                  intro h
                  obtain ⟨p1475, p1476, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn121 : ¬ c2 (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))) (node (node (node v0 v0) (node v0 v0)) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))))) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))))))))))) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))) (node (node (node v0 v0) (node v0 v0)) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))))) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))))))))) := by
                  intro h
                  obtain ⟨p1477, p1478, p1479, p1480, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hy122 : c3 (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))) (node (node (node v0 v0) (node v0 v0)) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))))) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))))))))))) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))) (node (node (node v0 v0) (node v0 v0)) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))))) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))))))))) := c3_intro (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node v0 v0) v0 (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))))) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))))))
                rw [op_c3 hn120 hn121 hy122]
                show v0 = v0
                rfl
              · by_cases hm123 : c4 v1 (node (node v0 v0) (node (node (node p1365 p1365) p1366) (node p1365 (node p1365 (node (node (node (node p1365 p1365) p1366) (node (node p1365 p1365) p1366)) (node (node p1365 p1365) p1366))))))
                · obtain ⟨p1485, p1486, p1487, ea123, eb123⟩ := c4_elim hm123
                  have e123_0 : (node (node (node (node v0 v0) (node (node (node p1365 p1365) p1366) (node p1365 (node p1365 (node (node (node (node p1365 p1365) p1366) (node (node p1365 p1365) p1366)) (node (node p1365 p1365) p1366)))))) (node (node p1486 p1486) p1487)) (node (node v0 v0) (node (node (node p1365 p1365) p1366) (node p1365 (node p1365 (node (node (node (node p1365 p1365) p1366) (node (node p1365 p1365) p1366)) (node (node p1365 p1365) p1366))))))) = v1 := by grind
                  subst e123_0
                  have e123_1 : (node (node v0 v0) (node (node (node p1365 p1365) p1366) (node p1365 (node p1365 (node (node (node (node p1365 p1365) p1366) (node (node p1365 p1365) p1366)) (node (node p1365 p1365) p1366)))))) = p1485 := by grind
                  subst e123_1
                  rw [op_c4 hn108 hm109 hm115 hm123]
                  show v0 = (op (op p1486 (node (node (node (node v0 v0) (node (node (node p1365 p1365) p1366) (node p1365 (node p1365 (node (node (node (node p1365 p1365) p1366) (node (node p1365 p1365) p1366)) (node (node p1365 p1365) p1366)))))) (node (node p1486 p1486) p1487)) (node (node v0 v0) (node (node (node p1365 p1365) p1366) (node p1365 (node p1365 (node (node (node (node p1365 p1365) p1366) (node (node p1365 p1365) p1366)) (node (node p1365 p1365) p1366)))))))) (node (node (node (node v0 v0) (node (node (node p1365 p1365) p1366) (node p1365 (node p1365 (node (node (node (node p1365 p1365) p1366) (node (node p1365 p1365) p1366)) (node (node p1365 p1365) p1366)))))) (node (node p1486 p1486) p1487)) (node (node v0 v0) (node (node (node p1365 p1365) p1366) (node p1365 (node p1365 (node (node (node (node p1365 p1365) p1366) (node (node p1365 p1365) p1366)) (node (node p1365 p1365) p1366))))))))
                  have hn124 : ¬ c1 p1486 (node (node (node (node v0 v0) (node (node (node p1365 p1365) p1366) (node p1365 (node p1365 (node (node (node (node p1365 p1365) p1366) (node (node p1365 p1365) p1366)) (node (node p1365 p1365) p1366)))))) (node (node p1486 p1486) p1487)) (node (node v0 v0) (node (node (node p1365 p1365) p1366) (node p1365 (node p1365 (node (node (node (node p1365 p1365) p1366) (node (node p1365 p1365) p1366)) (node (node p1365 p1365) p1366))))))) := by
                    intro h
                    obtain ⟨p1509, p1510, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn125 : ¬ c2 p1486 (node (node (node (node v0 v0) (node (node (node p1365 p1365) p1366) (node p1365 (node p1365 (node (node (node (node p1365 p1365) p1366) (node (node p1365 p1365) p1366)) (node (node p1365 p1365) p1366)))))) (node (node p1486 p1486) p1487)) (node (node v0 v0) (node (node (node p1365 p1365) p1366) (node p1365 (node p1365 (node (node (node (node p1365 p1365) p1366) (node (node p1365 p1365) p1366)) (node (node p1365 p1365) p1366))))))) := by
                    intro h
                    obtain ⟨p1511, p1512, p1513, p1514, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn126 : ¬ c3 p1486 (node (node (node (node v0 v0) (node (node (node p1365 p1365) p1366) (node p1365 (node p1365 (node (node (node (node p1365 p1365) p1366) (node (node p1365 p1365) p1366)) (node (node p1365 p1365) p1366)))))) (node (node p1486 p1486) p1487)) (node (node v0 v0) (node (node (node p1365 p1365) p1366) (node p1365 (node p1365 (node (node (node (node p1365 p1365) p1366) (node (node p1365 p1365) p1366)) (node (node p1365 p1365) p1366))))))) := by
                    intro h
                    obtain ⟨p1515, p1516, p1517, p1518, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn127 : ¬ c4 p1486 (node (node (node (node v0 v0) (node (node (node p1365 p1365) p1366) (node p1365 (node p1365 (node (node (node (node p1365 p1365) p1366) (node (node p1365 p1365) p1366)) (node (node p1365 p1365) p1366)))))) (node (node p1486 p1486) p1487)) (node (node v0 v0) (node (node (node p1365 p1365) p1366) (node p1365 (node p1365 (node (node (node (node p1365 p1365) p1366) (node (node p1365 p1365) p1366)) (node (node p1365 p1365) p1366))))))) := by
                    intro h
                    obtain ⟨p1519, p1520, p1521, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  rw [op_free hn124 hn125 hn126 hn127]
                  show v0 = (op (node p1486 (node (node (node (node v0 v0) (node (node (node p1365 p1365) p1366) (node p1365 (node p1365 (node (node (node (node p1365 p1365) p1366) (node (node p1365 p1365) p1366)) (node (node p1365 p1365) p1366)))))) (node (node p1486 p1486) p1487)) (node (node v0 v0) (node (node (node p1365 p1365) p1366) (node p1365 (node p1365 (node (node (node (node p1365 p1365) p1366) (node (node p1365 p1365) p1366)) (node (node p1365 p1365) p1366)))))))) (node (node (node (node v0 v0) (node (node (node p1365 p1365) p1366) (node p1365 (node p1365 (node (node (node (node p1365 p1365) p1366) (node (node p1365 p1365) p1366)) (node (node p1365 p1365) p1366)))))) (node (node p1486 p1486) p1487)) (node (node v0 v0) (node (node (node p1365 p1365) p1366) (node p1365 (node p1365 (node (node (node (node p1365 p1365) p1366) (node (node p1365 p1365) p1366)) (node (node p1365 p1365) p1366))))))))
                  have hn128 : ¬ c1 (node p1486 (node (node (node (node v0 v0) (node (node (node p1365 p1365) p1366) (node p1365 (node p1365 (node (node (node (node p1365 p1365) p1366) (node (node p1365 p1365) p1366)) (node (node p1365 p1365) p1366)))))) (node (node p1486 p1486) p1487)) (node (node v0 v0) (node (node (node p1365 p1365) p1366) (node p1365 (node p1365 (node (node (node (node p1365 p1365) p1366) (node (node p1365 p1365) p1366)) (node (node p1365 p1365) p1366)))))))) (node (node (node (node v0 v0) (node (node (node p1365 p1365) p1366) (node p1365 (node p1365 (node (node (node (node p1365 p1365) p1366) (node (node p1365 p1365) p1366)) (node (node p1365 p1365) p1366)))))) (node (node p1486 p1486) p1487)) (node (node v0 v0) (node (node (node p1365 p1365) p1366) (node p1365 (node p1365 (node (node (node (node p1365 p1365) p1366) (node (node p1365 p1365) p1366)) (node (node p1365 p1365) p1366))))))) := by
                    intro h
                    obtain ⟨p1522, p1523, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hy129 : c2 (node p1486 (node (node (node (node v0 v0) (node (node (node p1365 p1365) p1366) (node p1365 (node p1365 (node (node (node (node p1365 p1365) p1366) (node (node p1365 p1365) p1366)) (node (node p1365 p1365) p1366)))))) (node (node p1486 p1486) p1487)) (node (node v0 v0) (node (node (node p1365 p1365) p1366) (node p1365 (node p1365 (node (node (node (node p1365 p1365) p1366) (node (node p1365 p1365) p1366)) (node (node p1365 p1365) p1366)))))))) (node (node (node (node v0 v0) (node (node (node p1365 p1365) p1366) (node p1365 (node p1365 (node (node (node (node p1365 p1365) p1366) (node (node p1365 p1365) p1366)) (node (node p1365 p1365) p1366)))))) (node (node p1486 p1486) p1487)) (node (node v0 v0) (node (node (node p1365 p1365) p1366) (node p1365 (node p1365 (node (node (node (node p1365 p1365) p1366) (node (node p1365 p1365) p1366)) (node (node p1365 p1365) p1366))))))) := c2_intro p1486 v0 (node (node (node p1365 p1365) p1366) (node p1365 (node p1365 (node (node (node (node p1365 p1365) p1366) (node (node p1365 p1365) p1366)) (node (node p1365 p1365) p1366))))) p1487
                  rw [op_c2 hn128 hy129]
                  show v0 = v0
                  rfl
                · rw [op_free hn108 hm109 hm115 hm123]
                  show v0 = (op (op (node v1 (node (node v0 v0) (node (node (node p1365 p1365) p1366) (node p1365 (node p1365 (node (node (node (node p1365 p1365) p1366) (node (node p1365 p1365) p1366)) (node (node p1365 p1365) p1366))))))) v1) v1)
                  have hn130 : ¬ c1 (node v1 (node (node v0 v0) (node (node (node p1365 p1365) p1366) (node p1365 (node p1365 (node (node (node (node p1365 p1365) p1366) (node (node p1365 p1365) p1366)) (node (node p1365 p1365) p1366))))))) v1 := by
                    intro h
                    obtain ⟨p1528, p1529, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn131 : ¬ c2 (node v1 (node (node v0 v0) (node (node (node p1365 p1365) p1366) (node p1365 (node p1365 (node (node (node (node p1365 p1365) p1366) (node (node p1365 p1365) p1366)) (node (node p1365 p1365) p1366))))))) v1 := by
                    intro h
                    obtain ⟨p1530, p1531, p1532, p1533, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn132 : ¬ c3 (node v1 (node (node v0 v0) (node (node (node p1365 p1365) p1366) (node p1365 (node p1365 (node (node (node (node p1365 p1365) p1366) (node (node p1365 p1365) p1366)) (node (node p1365 p1365) p1366))))))) v1 := by
                    intro h
                    obtain ⟨p1534, p1535, p1536, p1537, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn133 : ¬ c4 (node v1 (node (node v0 v0) (node (node (node p1365 p1365) p1366) (node p1365 (node p1365 (node (node (node (node p1365 p1365) p1366) (node (node p1365 p1365) p1366)) (node (node p1365 p1365) p1366))))))) v1 := by
                    intro h
                    obtain ⟨p1538, p1539, p1540, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  rw [op_free hn130 hn131 hn132 hn133]
                  show v0 = (op (node (node v1 (node (node v0 v0) (node (node (node p1365 p1365) p1366) (node p1365 (node p1365 (node (node (node (node p1365 p1365) p1366) (node (node p1365 p1365) p1366)) (node (node p1365 p1365) p1366))))))) v1) v1)
                  have hn134 : ¬ c1 (node (node v1 (node (node v0 v0) (node (node (node p1365 p1365) p1366) (node p1365 (node p1365 (node (node (node (node p1365 p1365) p1366) (node (node p1365 p1365) p1366)) (node (node p1365 p1365) p1366))))))) v1) v1 := by
                    intro h
                    obtain ⟨p1541, p1542, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn135 : ¬ c2 (node (node v1 (node (node v0 v0) (node (node (node p1365 p1365) p1366) (node p1365 (node p1365 (node (node (node (node p1365 p1365) p1366) (node (node p1365 p1365) p1366)) (node (node p1365 p1365) p1366))))))) v1) v1 := by
                    intro h
                    obtain ⟨p1543, p1544, p1545, p1546, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn136 : ¬ c3 (node (node v1 (node (node v0 v0) (node (node (node p1365 p1365) p1366) (node p1365 (node p1365 (node (node (node (node p1365 p1365) p1366) (node (node p1365 p1365) p1366)) (node (node p1365 p1365) p1366))))))) v1) v1 := by
                    intro h
                    obtain ⟨p1547, p1548, p1549, p1550, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hy137 : c4 (node (node v1 (node (node v0 v0) (node (node (node p1365 p1365) p1366) (node p1365 (node p1365 (node (node (node (node p1365 p1365) p1366) (node (node p1365 p1365) p1366)) (node (node p1365 p1365) p1366))))))) v1) v1 := c4_intro v1 v0 (node (node (node p1365 p1365) p1366) (node p1365 (node p1365 (node (node (node (node p1365 p1365) p1366) (node (node p1365 p1365) p1366)) (node (node p1365 p1365) p1366)))))
                  rw [op_c4 hn134 hn135 hn136 hy137]
                  show v0 = v0
                  rfl
          · by_cases hm138 : c2 v2 p1350
            · obtain ⟨p1554, p1555, p1556, p1557, ea138, eb138⟩ := c2_elim hm138
              have e138_0 : (node p1554 (node (node (node (node p1555 p1555) p1556) (node (node p1554 p1554) p1557)) (node (node p1555 p1555) p1556))) = v2 := by grind
              subst e138_0
              have e138_1 : (node (node (node (node p1555 p1555) p1556) (node (node p1554 p1554) p1557)) (node (node p1555 p1555) p1556)) = p1350 := by grind
              subst e138_1
              rw [op_c2 hm99 hm138]
              show v0 = (op (op (op v1 (op (node v0 v0) (op p1555 (node p1554 (node (node (node (node p1555 p1555) p1556) (node (node p1554 p1554) p1557)) (node (node p1555 p1555) p1556)))))) v1) v1)
              have hn139 : ¬ c1 p1555 (node p1554 (node (node (node (node p1555 p1555) p1556) (node (node p1554 p1554) p1557)) (node (node p1555 p1555) p1556))) := by
                intro h
                obtain ⟨p1574, p1575, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn140 : ¬ c2 p1555 (node p1554 (node (node (node (node p1555 p1555) p1556) (node (node p1554 p1554) p1557)) (node (node p1555 p1555) p1556))) := by
                intro h
                obtain ⟨p1576, p1577, p1578, p1579, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn141 : ¬ c3 p1555 (node p1554 (node (node (node (node p1555 p1555) p1556) (node (node p1554 p1554) p1557)) (node (node p1555 p1555) p1556))) := by
                intro h
                obtain ⟨p1580, p1581, p1582, p1583, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn142 : ¬ c4 p1555 (node p1554 (node (node (node (node p1555 p1555) p1556) (node (node p1554 p1554) p1557)) (node (node p1555 p1555) p1556))) := by
                intro h
                obtain ⟨p1584, p1585, p1586, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn139 hn140 hn141 hn142]
              show v0 = (op (op (op v1 (op (node v0 v0) (node p1555 (node p1554 (node (node (node (node p1555 p1555) p1556) (node (node p1554 p1554) p1557)) (node (node p1555 p1555) p1556)))))) v1) v1)
              have hn143 : ¬ c1 (node v0 v0) (node p1555 (node p1554 (node (node (node (node p1555 p1555) p1556) (node (node p1554 p1554) p1557)) (node (node p1555 p1555) p1556)))) := by
                intro h
                obtain ⟨p1587, p1588, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn144 : ¬ c2 (node v0 v0) (node p1555 (node p1554 (node (node (node (node p1555 p1555) p1556) (node (node p1554 p1554) p1557)) (node (node p1555 p1555) p1556)))) := by
                intro h
                obtain ⟨p1589, p1590, p1591, p1592, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn145 : ¬ c3 (node v0 v0) (node p1555 (node p1554 (node (node (node (node p1555 p1555) p1556) (node (node p1554 p1554) p1557)) (node (node p1555 p1555) p1556)))) := by
                intro h
                obtain ⟨p1593, p1594, p1595, p1596, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn146 : ¬ c4 (node v0 v0) (node p1555 (node p1554 (node (node (node (node p1555 p1555) p1556) (node (node p1554 p1554) p1557)) (node (node p1555 p1555) p1556)))) := by
                intro h
                obtain ⟨p1597, p1598, p1599, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn143 hn144 hn145 hn146]
              show v0 = (op (op (op v1 (node (node v0 v0) (node p1555 (node p1554 (node (node (node (node p1555 p1555) p1556) (node (node p1554 p1554) p1557)) (node (node p1555 p1555) p1556)))))) v1) v1)
              have hn147 : ¬ c1 v1 (node (node v0 v0) (node p1555 (node p1554 (node (node (node (node p1555 p1555) p1556) (node (node p1554 p1554) p1557)) (node (node p1555 p1555) p1556))))) := by
                intro h
                obtain ⟨p1600, p1601, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              by_cases hm148 : c2 v1 (node (node v0 v0) (node p1555 (node p1554 (node (node (node (node p1555 p1555) p1556) (node (node p1554 p1554) p1557)) (node (node p1555 p1555) p1556)))))
              · obtain ⟨p1602, p1603, p1604, p1605, ea148, eb148⟩ := c2_elim hm148
                have e148_0 : (node (node p1602 p1602) (node p1554 (node (node (node (node (node p1602 p1602) (node p1602 p1602)) p1556) (node (node p1554 p1554) p1557)) (node (node (node p1602 p1602) (node p1602 p1602)) p1556)))) = v0 := by grind
                subst e148_0
                have e148_1 : (node p1602 (node (node (node (node p1602 p1602) (node p1554 (node (node (node (node (node p1602 p1602) (node p1602 p1602)) p1556) (node (node p1554 p1554) p1557)) (node (node (node p1602 p1602) (node p1602 p1602)) p1556)))) (node (node p1602 p1602) (node p1554 (node (node (node (node (node p1602 p1602) (node p1602 p1602)) p1556) (node (node p1554 p1554) p1557)) (node (node (node p1602 p1602) (node p1602 p1602)) p1556))))) (node (node p1602 p1602) (node p1554 (node (node (node (node (node p1602 p1602) (node p1602 p1602)) p1556) (node (node p1554 p1554) p1557)) (node (node (node p1602 p1602) (node p1602 p1602)) p1556)))))) = v1 := by grind
                subst e148_1
                have e148_2 : (node p1602 p1602) = p1555 := by grind
                subst e148_2
                have e148_3 : p1602 = p1603 := by grind
                subst e148_3
                have e148_4 : (node p1554 (node (node (node (node (node p1602 p1602) (node p1602 p1602)) p1556) (node (node p1554 p1554) p1557)) (node (node (node p1602 p1602) (node p1602 p1602)) p1556))) = p1604 := by grind
                subst e148_4
                have e148_5 : (node p1554 (node (node (node (node (node p1602 p1602) (node p1602 p1602)) p1556) (node (node p1554 p1554) p1557)) (node (node (node p1602 p1602) (node p1602 p1602)) p1556))) = p1605 := by grind
                subst e148_5
                rw [op_c2 hn147 hm148]
                show (node (node p1602 p1602) (node p1554 (node (node (node (node (node p1602 p1602) (node p1602 p1602)) p1556) (node (node p1554 p1554) p1557)) (node (node (node p1602 p1602) (node p1602 p1602)) p1556)))) = (op (op p1602 (node p1602 (node (node (node (node p1602 p1602) (node p1554 (node (node (node (node (node p1602 p1602) (node p1602 p1602)) p1556) (node (node p1554 p1554) p1557)) (node (node (node p1602 p1602) (node p1602 p1602)) p1556)))) (node (node p1602 p1602) (node p1554 (node (node (node (node (node p1602 p1602) (node p1602 p1602)) p1556) (node (node p1554 p1554) p1557)) (node (node (node p1602 p1602) (node p1602 p1602)) p1556))))) (node (node p1602 p1602) (node p1554 (node (node (node (node (node p1602 p1602) (node p1602 p1602)) p1556) (node (node p1554 p1554) p1557)) (node (node (node p1602 p1602) (node p1602 p1602)) p1556))))))) (node p1602 (node (node (node (node p1602 p1602) (node p1554 (node (node (node (node (node p1602 p1602) (node p1602 p1602)) p1556) (node (node p1554 p1554) p1557)) (node (node (node p1602 p1602) (node p1602 p1602)) p1556)))) (node (node p1602 p1602) (node p1554 (node (node (node (node (node p1602 p1602) (node p1602 p1602)) p1556) (node (node p1554 p1554) p1557)) (node (node (node p1602 p1602) (node p1602 p1602)) p1556))))) (node (node p1602 p1602) (node p1554 (node (node (node (node (node p1602 p1602) (node p1602 p1602)) p1556) (node (node p1554 p1554) p1557)) (node (node (node p1602 p1602) (node p1602 p1602)) p1556)))))))
                have hn149 : ¬ c1 p1602 (node p1602 (node (node (node (node p1602 p1602) (node p1554 (node (node (node (node (node p1602 p1602) (node p1602 p1602)) p1556) (node (node p1554 p1554) p1557)) (node (node (node p1602 p1602) (node p1602 p1602)) p1556)))) (node (node p1602 p1602) (node p1554 (node (node (node (node (node p1602 p1602) (node p1602 p1602)) p1556) (node (node p1554 p1554) p1557)) (node (node (node p1602 p1602) (node p1602 p1602)) p1556))))) (node (node p1602 p1602) (node p1554 (node (node (node (node (node p1602 p1602) (node p1602 p1602)) p1556) (node (node p1554 p1554) p1557)) (node (node (node p1602 p1602) (node p1602 p1602)) p1556)))))) := by
                  intro h
                  obtain ⟨p1622, p1623, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn150 : ¬ c2 p1602 (node p1602 (node (node (node (node p1602 p1602) (node p1554 (node (node (node (node (node p1602 p1602) (node p1602 p1602)) p1556) (node (node p1554 p1554) p1557)) (node (node (node p1602 p1602) (node p1602 p1602)) p1556)))) (node (node p1602 p1602) (node p1554 (node (node (node (node (node p1602 p1602) (node p1602 p1602)) p1556) (node (node p1554 p1554) p1557)) (node (node (node p1602 p1602) (node p1602 p1602)) p1556))))) (node (node p1602 p1602) (node p1554 (node (node (node (node (node p1602 p1602) (node p1602 p1602)) p1556) (node (node p1554 p1554) p1557)) (node (node (node p1602 p1602) (node p1602 p1602)) p1556)))))) := by
                  intro h
                  obtain ⟨p1624, p1625, p1626, p1627, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn151 : ¬ c3 p1602 (node p1602 (node (node (node (node p1602 p1602) (node p1554 (node (node (node (node (node p1602 p1602) (node p1602 p1602)) p1556) (node (node p1554 p1554) p1557)) (node (node (node p1602 p1602) (node p1602 p1602)) p1556)))) (node (node p1602 p1602) (node p1554 (node (node (node (node (node p1602 p1602) (node p1602 p1602)) p1556) (node (node p1554 p1554) p1557)) (node (node (node p1602 p1602) (node p1602 p1602)) p1556))))) (node (node p1602 p1602) (node p1554 (node (node (node (node (node p1602 p1602) (node p1602 p1602)) p1556) (node (node p1554 p1554) p1557)) (node (node (node p1602 p1602) (node p1602 p1602)) p1556)))))) := by
                  intro h
                  obtain ⟨p1628, p1629, p1630, p1631, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn152 : ¬ c4 p1602 (node p1602 (node (node (node (node p1602 p1602) (node p1554 (node (node (node (node (node p1602 p1602) (node p1602 p1602)) p1556) (node (node p1554 p1554) p1557)) (node (node (node p1602 p1602) (node p1602 p1602)) p1556)))) (node (node p1602 p1602) (node p1554 (node (node (node (node (node p1602 p1602) (node p1602 p1602)) p1556) (node (node p1554 p1554) p1557)) (node (node (node p1602 p1602) (node p1602 p1602)) p1556))))) (node (node p1602 p1602) (node p1554 (node (node (node (node (node p1602 p1602) (node p1602 p1602)) p1556) (node (node p1554 p1554) p1557)) (node (node (node p1602 p1602) (node p1602 p1602)) p1556)))))) := by
                  intro h
                  obtain ⟨p1632, p1633, p1634, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                rw [op_free hn149 hn150 hn151 hn152]
                show (node (node p1602 p1602) (node p1554 (node (node (node (node (node p1602 p1602) (node p1602 p1602)) p1556) (node (node p1554 p1554) p1557)) (node (node (node p1602 p1602) (node p1602 p1602)) p1556)))) = (op (node p1602 (node p1602 (node (node (node (node p1602 p1602) (node p1554 (node (node (node (node (node p1602 p1602) (node p1602 p1602)) p1556) (node (node p1554 p1554) p1557)) (node (node (node p1602 p1602) (node p1602 p1602)) p1556)))) (node (node p1602 p1602) (node p1554 (node (node (node (node (node p1602 p1602) (node p1602 p1602)) p1556) (node (node p1554 p1554) p1557)) (node (node (node p1602 p1602) (node p1602 p1602)) p1556))))) (node (node p1602 p1602) (node p1554 (node (node (node (node (node p1602 p1602) (node p1602 p1602)) p1556) (node (node p1554 p1554) p1557)) (node (node (node p1602 p1602) (node p1602 p1602)) p1556))))))) (node p1602 (node (node (node (node p1602 p1602) (node p1554 (node (node (node (node (node p1602 p1602) (node p1602 p1602)) p1556) (node (node p1554 p1554) p1557)) (node (node (node p1602 p1602) (node p1602 p1602)) p1556)))) (node (node p1602 p1602) (node p1554 (node (node (node (node (node p1602 p1602) (node p1602 p1602)) p1556) (node (node p1554 p1554) p1557)) (node (node (node p1602 p1602) (node p1602 p1602)) p1556))))) (node (node p1602 p1602) (node p1554 (node (node (node (node (node p1602 p1602) (node p1602 p1602)) p1556) (node (node p1554 p1554) p1557)) (node (node (node p1602 p1602) (node p1602 p1602)) p1556)))))))
                have hy153 : c1 (node p1602 (node p1602 (node (node (node (node p1602 p1602) (node p1554 (node (node (node (node (node p1602 p1602) (node p1602 p1602)) p1556) (node (node p1554 p1554) p1557)) (node (node (node p1602 p1602) (node p1602 p1602)) p1556)))) (node (node p1602 p1602) (node p1554 (node (node (node (node (node p1602 p1602) (node p1602 p1602)) p1556) (node (node p1554 p1554) p1557)) (node (node (node p1602 p1602) (node p1602 p1602)) p1556))))) (node (node p1602 p1602) (node p1554 (node (node (node (node (node p1602 p1602) (node p1602 p1602)) p1556) (node (node p1554 p1554) p1557)) (node (node (node p1602 p1602) (node p1602 p1602)) p1556))))))) (node p1602 (node (node (node (node p1602 p1602) (node p1554 (node (node (node (node (node p1602 p1602) (node p1602 p1602)) p1556) (node (node p1554 p1554) p1557)) (node (node (node p1602 p1602) (node p1602 p1602)) p1556)))) (node (node p1602 p1602) (node p1554 (node (node (node (node (node p1602 p1602) (node p1602 p1602)) p1556) (node (node p1554 p1554) p1557)) (node (node (node p1602 p1602) (node p1602 p1602)) p1556))))) (node (node p1602 p1602) (node p1554 (node (node (node (node (node p1602 p1602) (node p1602 p1602)) p1556) (node (node p1554 p1554) p1557)) (node (node (node p1602 p1602) (node p1602 p1602)) p1556)))))) := c1_intro p1602 (node p1554 (node (node (node (node (node p1602 p1602) (node p1602 p1602)) p1556) (node (node p1554 p1554) p1557)) (node (node (node p1602 p1602) (node p1602 p1602)) p1556)))
                rw [op_c1 hy153]
                show (node (node p1602 p1602) (node p1554 (node (node (node (node (node p1602 p1602) (node p1602 p1602)) p1556) (node (node p1554 p1554) p1557)) (node (node (node p1602 p1602) (node p1602 p1602)) p1556)))) = (node (node p1602 p1602) (node p1554 (node (node (node (node (node p1602 p1602) (node p1602 p1602)) p1556) (node (node p1554 p1554) p1557)) (node (node (node p1602 p1602) (node p1602 p1602)) p1556))))
                rfl
              · by_cases hm154 : c3 v1 (node (node v0 v0) (node p1555 (node p1554 (node (node (node (node p1555 p1555) p1556) (node (node p1554 p1554) p1557)) (node (node p1555 p1555) p1556)))))
                · obtain ⟨p1637, p1638, p1639, p1640, ea154, eb154⟩ := c3_elim hm154
                  have e154_0 : (node (node p1637 p1637) (node p1637 p1637)) = v0 := by grind
                  subst e154_0
                  have e154_1 : (node p1637 (node (node (node (node p1637 p1637) (node p1637 p1637)) (node (node p1637 p1637) (node p1637 p1637))) (node (node p1637 p1637) (node (node p1637 p1637) (node (node (node (node (node p1637 p1637) (node p1637 p1637)) (node (node p1637 p1637) (node p1637 p1637))) (node (node (node p1637 p1637) (node p1637 p1637)) (node (node p1637 p1637) (node p1637 p1637)))) (node (node (node p1637 p1637) (node p1637 p1637)) (node (node p1637 p1637) (node p1637 p1637)))))))) = v1 := by grind
                  subst e154_1
                  have e154_2 : (node p1637 p1637) = p1554 := by grind
                  subst e154_2
                  have e154_3 : (node p1637 p1637) = p1555 := by grind
                  subst e154_3
                  have e154_4 : (node (node p1637 p1637) (node p1637 p1637)) = p1556 := by grind
                  subst e154_4
                  have e154_5 : (node (node p1637 p1637) (node p1637 p1637)) = p1557 := by grind
                  subst e154_5
                  have e154_6 : (node (node (node p1637 p1637) (node p1637 p1637)) (node (node p1637 p1637) (node p1637 p1637))) = p1638 := by grind
                  subst e154_6
                  have e154_7 : p1637 = p1639 := by grind
                  subst e154_7
                  have e154_8 : (node (node (node p1637 p1637) (node p1637 p1637)) (node (node p1637 p1637) (node p1637 p1637))) = p1640 := by grind
                  subst e154_8
                  rw [op_c3 hn147 hm148 hm154]
                  show (node (node p1637 p1637) (node p1637 p1637)) = (op (op p1637 (node p1637 (node (node (node (node p1637 p1637) (node p1637 p1637)) (node (node p1637 p1637) (node p1637 p1637))) (node (node p1637 p1637) (node (node p1637 p1637) (node (node (node (node (node p1637 p1637) (node p1637 p1637)) (node (node p1637 p1637) (node p1637 p1637))) (node (node (node p1637 p1637) (node p1637 p1637)) (node (node p1637 p1637) (node p1637 p1637)))) (node (node (node p1637 p1637) (node p1637 p1637)) (node (node p1637 p1637) (node p1637 p1637))))))))) (node p1637 (node (node (node (node p1637 p1637) (node p1637 p1637)) (node (node p1637 p1637) (node p1637 p1637))) (node (node p1637 p1637) (node (node p1637 p1637) (node (node (node (node (node p1637 p1637) (node p1637 p1637)) (node (node p1637 p1637) (node p1637 p1637))) (node (node (node p1637 p1637) (node p1637 p1637)) (node (node p1637 p1637) (node p1637 p1637)))) (node (node (node p1637 p1637) (node p1637 p1637)) (node (node p1637 p1637) (node p1637 p1637)))))))))
                  have hn155 : ¬ c1 p1637 (node p1637 (node (node (node (node p1637 p1637) (node p1637 p1637)) (node (node p1637 p1637) (node p1637 p1637))) (node (node p1637 p1637) (node (node p1637 p1637) (node (node (node (node (node p1637 p1637) (node p1637 p1637)) (node (node p1637 p1637) (node p1637 p1637))) (node (node (node p1637 p1637) (node p1637 p1637)) (node (node p1637 p1637) (node p1637 p1637)))) (node (node (node p1637 p1637) (node p1637 p1637)) (node (node p1637 p1637) (node p1637 p1637)))))))) := by
                    intro h
                    obtain ⟨p1661, p1662, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn156 : ¬ c2 p1637 (node p1637 (node (node (node (node p1637 p1637) (node p1637 p1637)) (node (node p1637 p1637) (node p1637 p1637))) (node (node p1637 p1637) (node (node p1637 p1637) (node (node (node (node (node p1637 p1637) (node p1637 p1637)) (node (node p1637 p1637) (node p1637 p1637))) (node (node (node p1637 p1637) (node p1637 p1637)) (node (node p1637 p1637) (node p1637 p1637)))) (node (node (node p1637 p1637) (node p1637 p1637)) (node (node p1637 p1637) (node p1637 p1637)))))))) := by
                    intro h
                    obtain ⟨p1663, p1664, p1665, p1666, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn157 : ¬ c3 p1637 (node p1637 (node (node (node (node p1637 p1637) (node p1637 p1637)) (node (node p1637 p1637) (node p1637 p1637))) (node (node p1637 p1637) (node (node p1637 p1637) (node (node (node (node (node p1637 p1637) (node p1637 p1637)) (node (node p1637 p1637) (node p1637 p1637))) (node (node (node p1637 p1637) (node p1637 p1637)) (node (node p1637 p1637) (node p1637 p1637)))) (node (node (node p1637 p1637) (node p1637 p1637)) (node (node p1637 p1637) (node p1637 p1637)))))))) := by
                    intro h
                    obtain ⟨p1667, p1668, p1669, p1670, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn158 : ¬ c4 p1637 (node p1637 (node (node (node (node p1637 p1637) (node p1637 p1637)) (node (node p1637 p1637) (node p1637 p1637))) (node (node p1637 p1637) (node (node p1637 p1637) (node (node (node (node (node p1637 p1637) (node p1637 p1637)) (node (node p1637 p1637) (node p1637 p1637))) (node (node (node p1637 p1637) (node p1637 p1637)) (node (node p1637 p1637) (node p1637 p1637)))) (node (node (node p1637 p1637) (node p1637 p1637)) (node (node p1637 p1637) (node p1637 p1637)))))))) := by
                    intro h
                    obtain ⟨p1671, p1672, p1673, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  rw [op_free hn155 hn156 hn157 hn158]
                  show (node (node p1637 p1637) (node p1637 p1637)) = (op (node p1637 (node p1637 (node (node (node (node p1637 p1637) (node p1637 p1637)) (node (node p1637 p1637) (node p1637 p1637))) (node (node p1637 p1637) (node (node p1637 p1637) (node (node (node (node (node p1637 p1637) (node p1637 p1637)) (node (node p1637 p1637) (node p1637 p1637))) (node (node (node p1637 p1637) (node p1637 p1637)) (node (node p1637 p1637) (node p1637 p1637)))) (node (node (node p1637 p1637) (node p1637 p1637)) (node (node p1637 p1637) (node p1637 p1637))))))))) (node p1637 (node (node (node (node p1637 p1637) (node p1637 p1637)) (node (node p1637 p1637) (node p1637 p1637))) (node (node p1637 p1637) (node (node p1637 p1637) (node (node (node (node (node p1637 p1637) (node p1637 p1637)) (node (node p1637 p1637) (node p1637 p1637))) (node (node (node p1637 p1637) (node p1637 p1637)) (node (node p1637 p1637) (node p1637 p1637)))) (node (node (node p1637 p1637) (node p1637 p1637)) (node (node p1637 p1637) (node p1637 p1637)))))))))
                  have hn159 : ¬ c1 (node p1637 (node p1637 (node (node (node (node p1637 p1637) (node p1637 p1637)) (node (node p1637 p1637) (node p1637 p1637))) (node (node p1637 p1637) (node (node p1637 p1637) (node (node (node (node (node p1637 p1637) (node p1637 p1637)) (node (node p1637 p1637) (node p1637 p1637))) (node (node (node p1637 p1637) (node p1637 p1637)) (node (node p1637 p1637) (node p1637 p1637)))) (node (node (node p1637 p1637) (node p1637 p1637)) (node (node p1637 p1637) (node p1637 p1637))))))))) (node p1637 (node (node (node (node p1637 p1637) (node p1637 p1637)) (node (node p1637 p1637) (node p1637 p1637))) (node (node p1637 p1637) (node (node p1637 p1637) (node (node (node (node (node p1637 p1637) (node p1637 p1637)) (node (node p1637 p1637) (node p1637 p1637))) (node (node (node p1637 p1637) (node p1637 p1637)) (node (node p1637 p1637) (node p1637 p1637)))) (node (node (node p1637 p1637) (node p1637 p1637)) (node (node p1637 p1637) (node p1637 p1637)))))))) := by
                    intro h
                    obtain ⟨p1674, p1675, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn160 : ¬ c2 (node p1637 (node p1637 (node (node (node (node p1637 p1637) (node p1637 p1637)) (node (node p1637 p1637) (node p1637 p1637))) (node (node p1637 p1637) (node (node p1637 p1637) (node (node (node (node (node p1637 p1637) (node p1637 p1637)) (node (node p1637 p1637) (node p1637 p1637))) (node (node (node p1637 p1637) (node p1637 p1637)) (node (node p1637 p1637) (node p1637 p1637)))) (node (node (node p1637 p1637) (node p1637 p1637)) (node (node p1637 p1637) (node p1637 p1637))))))))) (node p1637 (node (node (node (node p1637 p1637) (node p1637 p1637)) (node (node p1637 p1637) (node p1637 p1637))) (node (node p1637 p1637) (node (node p1637 p1637) (node (node (node (node (node p1637 p1637) (node p1637 p1637)) (node (node p1637 p1637) (node p1637 p1637))) (node (node (node p1637 p1637) (node p1637 p1637)) (node (node p1637 p1637) (node p1637 p1637)))) (node (node (node p1637 p1637) (node p1637 p1637)) (node (node p1637 p1637) (node p1637 p1637)))))))) := by
                    intro h
                    obtain ⟨p1676, p1677, p1678, p1679, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hy161 : c3 (node p1637 (node p1637 (node (node (node (node p1637 p1637) (node p1637 p1637)) (node (node p1637 p1637) (node p1637 p1637))) (node (node p1637 p1637) (node (node p1637 p1637) (node (node (node (node (node p1637 p1637) (node p1637 p1637)) (node (node p1637 p1637) (node p1637 p1637))) (node (node (node p1637 p1637) (node p1637 p1637)) (node (node p1637 p1637) (node p1637 p1637)))) (node (node (node p1637 p1637) (node p1637 p1637)) (node (node p1637 p1637) (node p1637 p1637))))))))) (node p1637 (node (node (node (node p1637 p1637) (node p1637 p1637)) (node (node p1637 p1637) (node p1637 p1637))) (node (node p1637 p1637) (node (node p1637 p1637) (node (node (node (node (node p1637 p1637) (node p1637 p1637)) (node (node p1637 p1637) (node p1637 p1637))) (node (node (node p1637 p1637) (node p1637 p1637)) (node (node p1637 p1637) (node p1637 p1637)))) (node (node (node p1637 p1637) (node p1637 p1637)) (node (node p1637 p1637) (node p1637 p1637)))))))) := c3_intro p1637 p1637 (node (node p1637 p1637) (node p1637 p1637)) (node (node (node (node (node p1637 p1637) (node p1637 p1637)) (node (node p1637 p1637) (node p1637 p1637))) (node (node (node p1637 p1637) (node p1637 p1637)) (node (node p1637 p1637) (node p1637 p1637)))) (node (node (node p1637 p1637) (node p1637 p1637)) (node (node p1637 p1637) (node p1637 p1637))))
                  rw [op_c3 hn159 hn160 hy161]
                  show (node (node p1637 p1637) (node p1637 p1637)) = (node (node p1637 p1637) (node p1637 p1637))
                  rfl
                · by_cases hm162 : c4 v1 (node (node v0 v0) (node p1555 (node p1554 (node (node (node (node p1555 p1555) p1556) (node (node p1554 p1554) p1557)) (node (node p1555 p1555) p1556)))))
                  · obtain ⟨p1684, p1685, p1686, ea162, eb162⟩ := c4_elim hm162
                    have e162_0 : (node (node (node (node v0 v0) (node p1555 (node p1554 (node (node (node (node p1555 p1555) p1556) (node (node p1554 p1554) p1557)) (node (node p1555 p1555) p1556))))) (node (node p1685 p1685) p1686)) (node (node v0 v0) (node p1555 (node p1554 (node (node (node (node p1555 p1555) p1556) (node (node p1554 p1554) p1557)) (node (node p1555 p1555) p1556)))))) = v1 := by grind
                    subst e162_0
                    have e162_1 : (node (node v0 v0) (node p1555 (node p1554 (node (node (node (node p1555 p1555) p1556) (node (node p1554 p1554) p1557)) (node (node p1555 p1555) p1556))))) = p1684 := by grind
                    subst e162_1
                    rw [op_c4 hn147 hm148 hm154 hm162]
                    show v0 = (op (op p1685 (node (node (node (node v0 v0) (node p1555 (node p1554 (node (node (node (node p1555 p1555) p1556) (node (node p1554 p1554) p1557)) (node (node p1555 p1555) p1556))))) (node (node p1685 p1685) p1686)) (node (node v0 v0) (node p1555 (node p1554 (node (node (node (node p1555 p1555) p1556) (node (node p1554 p1554) p1557)) (node (node p1555 p1555) p1556))))))) (node (node (node (node v0 v0) (node p1555 (node p1554 (node (node (node (node p1555 p1555) p1556) (node (node p1554 p1554) p1557)) (node (node p1555 p1555) p1556))))) (node (node p1685 p1685) p1686)) (node (node v0 v0) (node p1555 (node p1554 (node (node (node (node p1555 p1555) p1556) (node (node p1554 p1554) p1557)) (node (node p1555 p1555) p1556)))))))
                    have hn163 : ¬ c1 p1685 (node (node (node (node v0 v0) (node p1555 (node p1554 (node (node (node (node p1555 p1555) p1556) (node (node p1554 p1554) p1557)) (node (node p1555 p1555) p1556))))) (node (node p1685 p1685) p1686)) (node (node v0 v0) (node p1555 (node p1554 (node (node (node (node p1555 p1555) p1556) (node (node p1554 p1554) p1557)) (node (node p1555 p1555) p1556)))))) := by
                      intro h
                      obtain ⟨p1710, p1711, ea, eb⟩ := c1_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn164 : ¬ c2 p1685 (node (node (node (node v0 v0) (node p1555 (node p1554 (node (node (node (node p1555 p1555) p1556) (node (node p1554 p1554) p1557)) (node (node p1555 p1555) p1556))))) (node (node p1685 p1685) p1686)) (node (node v0 v0) (node p1555 (node p1554 (node (node (node (node p1555 p1555) p1556) (node (node p1554 p1554) p1557)) (node (node p1555 p1555) p1556)))))) := by
                      intro h
                      obtain ⟨p1712, p1713, p1714, p1715, ea, eb⟩ := c2_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn165 : ¬ c3 p1685 (node (node (node (node v0 v0) (node p1555 (node p1554 (node (node (node (node p1555 p1555) p1556) (node (node p1554 p1554) p1557)) (node (node p1555 p1555) p1556))))) (node (node p1685 p1685) p1686)) (node (node v0 v0) (node p1555 (node p1554 (node (node (node (node p1555 p1555) p1556) (node (node p1554 p1554) p1557)) (node (node p1555 p1555) p1556)))))) := by
                      intro h
                      obtain ⟨p1716, p1717, p1718, p1719, ea, eb⟩ := c3_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn166 : ¬ c4 p1685 (node (node (node (node v0 v0) (node p1555 (node p1554 (node (node (node (node p1555 p1555) p1556) (node (node p1554 p1554) p1557)) (node (node p1555 p1555) p1556))))) (node (node p1685 p1685) p1686)) (node (node v0 v0) (node p1555 (node p1554 (node (node (node (node p1555 p1555) p1556) (node (node p1554 p1554) p1557)) (node (node p1555 p1555) p1556)))))) := by
                      intro h
                      obtain ⟨p1720, p1721, p1722, ea, eb⟩ := c4_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    rw [op_free hn163 hn164 hn165 hn166]
                    show v0 = (op (node p1685 (node (node (node (node v0 v0) (node p1555 (node p1554 (node (node (node (node p1555 p1555) p1556) (node (node p1554 p1554) p1557)) (node (node p1555 p1555) p1556))))) (node (node p1685 p1685) p1686)) (node (node v0 v0) (node p1555 (node p1554 (node (node (node (node p1555 p1555) p1556) (node (node p1554 p1554) p1557)) (node (node p1555 p1555) p1556))))))) (node (node (node (node v0 v0) (node p1555 (node p1554 (node (node (node (node p1555 p1555) p1556) (node (node p1554 p1554) p1557)) (node (node p1555 p1555) p1556))))) (node (node p1685 p1685) p1686)) (node (node v0 v0) (node p1555 (node p1554 (node (node (node (node p1555 p1555) p1556) (node (node p1554 p1554) p1557)) (node (node p1555 p1555) p1556)))))))
                    have hn167 : ¬ c1 (node p1685 (node (node (node (node v0 v0) (node p1555 (node p1554 (node (node (node (node p1555 p1555) p1556) (node (node p1554 p1554) p1557)) (node (node p1555 p1555) p1556))))) (node (node p1685 p1685) p1686)) (node (node v0 v0) (node p1555 (node p1554 (node (node (node (node p1555 p1555) p1556) (node (node p1554 p1554) p1557)) (node (node p1555 p1555) p1556))))))) (node (node (node (node v0 v0) (node p1555 (node p1554 (node (node (node (node p1555 p1555) p1556) (node (node p1554 p1554) p1557)) (node (node p1555 p1555) p1556))))) (node (node p1685 p1685) p1686)) (node (node v0 v0) (node p1555 (node p1554 (node (node (node (node p1555 p1555) p1556) (node (node p1554 p1554) p1557)) (node (node p1555 p1555) p1556)))))) := by
                      intro h
                      obtain ⟨p1723, p1724, ea, eb⟩ := c1_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hy168 : c2 (node p1685 (node (node (node (node v0 v0) (node p1555 (node p1554 (node (node (node (node p1555 p1555) p1556) (node (node p1554 p1554) p1557)) (node (node p1555 p1555) p1556))))) (node (node p1685 p1685) p1686)) (node (node v0 v0) (node p1555 (node p1554 (node (node (node (node p1555 p1555) p1556) (node (node p1554 p1554) p1557)) (node (node p1555 p1555) p1556))))))) (node (node (node (node v0 v0) (node p1555 (node p1554 (node (node (node (node p1555 p1555) p1556) (node (node p1554 p1554) p1557)) (node (node p1555 p1555) p1556))))) (node (node p1685 p1685) p1686)) (node (node v0 v0) (node p1555 (node p1554 (node (node (node (node p1555 p1555) p1556) (node (node p1554 p1554) p1557)) (node (node p1555 p1555) p1556)))))) := c2_intro p1685 v0 (node p1555 (node p1554 (node (node (node (node p1555 p1555) p1556) (node (node p1554 p1554) p1557)) (node (node p1555 p1555) p1556)))) p1686
                    rw [op_c2 hn167 hy168]
                    show v0 = v0
                    rfl
                  · rw [op_free hn147 hm148 hm154 hm162]
                    show v0 = (op (op (node v1 (node (node v0 v0) (node p1555 (node p1554 (node (node (node (node p1555 p1555) p1556) (node (node p1554 p1554) p1557)) (node (node p1555 p1555) p1556)))))) v1) v1)
                    have hn169 : ¬ c1 (node v1 (node (node v0 v0) (node p1555 (node p1554 (node (node (node (node p1555 p1555) p1556) (node (node p1554 p1554) p1557)) (node (node p1555 p1555) p1556)))))) v1 := by
                      intro h
                      obtain ⟨p1729, p1730, ea, eb⟩ := c1_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn170 : ¬ c2 (node v1 (node (node v0 v0) (node p1555 (node p1554 (node (node (node (node p1555 p1555) p1556) (node (node p1554 p1554) p1557)) (node (node p1555 p1555) p1556)))))) v1 := by
                      intro h
                      obtain ⟨p1731, p1732, p1733, p1734, ea, eb⟩ := c2_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn171 : ¬ c3 (node v1 (node (node v0 v0) (node p1555 (node p1554 (node (node (node (node p1555 p1555) p1556) (node (node p1554 p1554) p1557)) (node (node p1555 p1555) p1556)))))) v1 := by
                      intro h
                      obtain ⟨p1735, p1736, p1737, p1738, ea, eb⟩ := c3_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn172 : ¬ c4 (node v1 (node (node v0 v0) (node p1555 (node p1554 (node (node (node (node p1555 p1555) p1556) (node (node p1554 p1554) p1557)) (node (node p1555 p1555) p1556)))))) v1 := by
                      intro h
                      obtain ⟨p1739, p1740, p1741, ea, eb⟩ := c4_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    rw [op_free hn169 hn170 hn171 hn172]
                    show v0 = (op (node (node v1 (node (node v0 v0) (node p1555 (node p1554 (node (node (node (node p1555 p1555) p1556) (node (node p1554 p1554) p1557)) (node (node p1555 p1555) p1556)))))) v1) v1)
                    have hn173 : ¬ c1 (node (node v1 (node (node v0 v0) (node p1555 (node p1554 (node (node (node (node p1555 p1555) p1556) (node (node p1554 p1554) p1557)) (node (node p1555 p1555) p1556)))))) v1) v1 := by
                      intro h
                      obtain ⟨p1742, p1743, ea, eb⟩ := c1_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn174 : ¬ c2 (node (node v1 (node (node v0 v0) (node p1555 (node p1554 (node (node (node (node p1555 p1555) p1556) (node (node p1554 p1554) p1557)) (node (node p1555 p1555) p1556)))))) v1) v1 := by
                      intro h
                      obtain ⟨p1744, p1745, p1746, p1747, ea, eb⟩ := c2_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn175 : ¬ c3 (node (node v1 (node (node v0 v0) (node p1555 (node p1554 (node (node (node (node p1555 p1555) p1556) (node (node p1554 p1554) p1557)) (node (node p1555 p1555) p1556)))))) v1) v1 := by
                      intro h
                      obtain ⟨p1748, p1749, p1750, p1751, ea, eb⟩ := c3_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hy176 : c4 (node (node v1 (node (node v0 v0) (node p1555 (node p1554 (node (node (node (node p1555 p1555) p1556) (node (node p1554 p1554) p1557)) (node (node p1555 p1555) p1556)))))) v1) v1 := c4_intro v1 v0 (node p1555 (node p1554 (node (node (node (node p1555 p1555) p1556) (node (node p1554 p1554) p1557)) (node (node p1555 p1555) p1556))))
                    rw [op_c4 hn173 hn174 hn175 hy176]
                    show v0 = v0
                    rfl
            · by_cases hm177 : c3 v2 p1350
              · obtain ⟨p1755, p1756, p1757, p1758, ea177, eb177⟩ := c3_elim hm177
                have e177_0 : (node p1755 (node p1756 (node (node p1757 p1757) (node (node p1755 p1755) (node (node p1756 p1756) p1758))))) = v2 := by grind
                subst e177_0
                have e177_1 : (node p1756 (node (node p1757 p1757) (node (node p1755 p1755) (node (node p1756 p1756) p1758)))) = p1350 := by grind
                subst e177_1
                rw [op_c3 hm99 hm138 hm177]
                show v0 = (op (op (op v1 (op (node v0 v0) (op p1757 (node p1755 (node p1756 (node (node p1757 p1757) (node (node p1755 p1755) (node (node p1756 p1756) p1758)))))))) v1) v1)
                have hn178 : ¬ c1 p1757 (node p1755 (node p1756 (node (node p1757 p1757) (node (node p1755 p1755) (node (node p1756 p1756) p1758))))) := by
                  intro h
                  obtain ⟨p1779, p1780, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn179 : ¬ c2 p1757 (node p1755 (node p1756 (node (node p1757 p1757) (node (node p1755 p1755) (node (node p1756 p1756) p1758))))) := by
                  intro h
                  obtain ⟨p1781, p1782, p1783, p1784, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn180 : ¬ c3 p1757 (node p1755 (node p1756 (node (node p1757 p1757) (node (node p1755 p1755) (node (node p1756 p1756) p1758))))) := by
                  intro h
                  obtain ⟨p1785, p1786, p1787, p1788, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn181 : ¬ c4 p1757 (node p1755 (node p1756 (node (node p1757 p1757) (node (node p1755 p1755) (node (node p1756 p1756) p1758))))) := by
                  intro h
                  obtain ⟨p1789, p1790, p1791, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                rw [op_free hn178 hn179 hn180 hn181]
                show v0 = (op (op (op v1 (op (node v0 v0) (node p1757 (node p1755 (node p1756 (node (node p1757 p1757) (node (node p1755 p1755) (node (node p1756 p1756) p1758)))))))) v1) v1)
                have hn182 : ¬ c1 (node v0 v0) (node p1757 (node p1755 (node p1756 (node (node p1757 p1757) (node (node p1755 p1755) (node (node p1756 p1756) p1758)))))) := by
                  intro h
                  obtain ⟨p1792, p1793, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn183 : ¬ c2 (node v0 v0) (node p1757 (node p1755 (node p1756 (node (node p1757 p1757) (node (node p1755 p1755) (node (node p1756 p1756) p1758)))))) := by
                  intro h
                  obtain ⟨p1794, p1795, p1796, p1797, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn184 : ¬ c3 (node v0 v0) (node p1757 (node p1755 (node p1756 (node (node p1757 p1757) (node (node p1755 p1755) (node (node p1756 p1756) p1758)))))) := by
                  intro h
                  obtain ⟨p1798, p1799, p1800, p1801, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn185 : ¬ c4 (node v0 v0) (node p1757 (node p1755 (node p1756 (node (node p1757 p1757) (node (node p1755 p1755) (node (node p1756 p1756) p1758)))))) := by
                  intro h
                  obtain ⟨p1802, p1803, p1804, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                rw [op_free hn182 hn183 hn184 hn185]
                show v0 = (op (op (op v1 (node (node v0 v0) (node p1757 (node p1755 (node p1756 (node (node p1757 p1757) (node (node p1755 p1755) (node (node p1756 p1756) p1758)))))))) v1) v1)
                have hn186 : ¬ c1 v1 (node (node v0 v0) (node p1757 (node p1755 (node p1756 (node (node p1757 p1757) (node (node p1755 p1755) (node (node p1756 p1756) p1758))))))) := by
                  intro h
                  obtain ⟨p1805, p1806, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                by_cases hm187 : c2 v1 (node (node v0 v0) (node p1757 (node p1755 (node p1756 (node (node p1757 p1757) (node (node p1755 p1755) (node (node p1756 p1756) p1758)))))))
                · obtain ⟨p1807, p1808, p1809, p1810, ea187, eb187⟩ := c2_elim hm187
                  have e187_0 : (node (node p1807 p1807) (node p1755 (node p1756 (node (node (node p1807 p1807) (node p1807 p1807)) (node (node p1755 p1755) (node (node p1756 p1756) p1758)))))) = v0 := by grind
                  subst e187_0
                  have e187_1 : (node p1807 (node (node (node (node p1807 p1807) (node p1755 (node p1756 (node (node (node p1807 p1807) (node p1807 p1807)) (node (node p1755 p1755) (node (node p1756 p1756) p1758)))))) (node (node p1807 p1807) (node p1755 (node p1756 (node (node (node p1807 p1807) (node p1807 p1807)) (node (node p1755 p1755) (node (node p1756 p1756) p1758))))))) (node (node p1807 p1807) (node p1755 (node p1756 (node (node (node p1807 p1807) (node p1807 p1807)) (node (node p1755 p1755) (node (node p1756 p1756) p1758)))))))) = v1 := by grind
                  subst e187_1
                  have e187_2 : (node p1807 p1807) = p1757 := by grind
                  subst e187_2
                  have e187_3 : p1807 = p1808 := by grind
                  subst e187_3
                  have e187_4 : (node p1755 (node p1756 (node (node (node p1807 p1807) (node p1807 p1807)) (node (node p1755 p1755) (node (node p1756 p1756) p1758))))) = p1809 := by grind
                  subst e187_4
                  have e187_5 : (node p1755 (node p1756 (node (node (node p1807 p1807) (node p1807 p1807)) (node (node p1755 p1755) (node (node p1756 p1756) p1758))))) = p1810 := by grind
                  subst e187_5
                  rw [op_c2 hn186 hm187]
                  show (node (node p1807 p1807) (node p1755 (node p1756 (node (node (node p1807 p1807) (node p1807 p1807)) (node (node p1755 p1755) (node (node p1756 p1756) p1758)))))) = (op (op p1807 (node p1807 (node (node (node (node p1807 p1807) (node p1755 (node p1756 (node (node (node p1807 p1807) (node p1807 p1807)) (node (node p1755 p1755) (node (node p1756 p1756) p1758)))))) (node (node p1807 p1807) (node p1755 (node p1756 (node (node (node p1807 p1807) (node p1807 p1807)) (node (node p1755 p1755) (node (node p1756 p1756) p1758))))))) (node (node p1807 p1807) (node p1755 (node p1756 (node (node (node p1807 p1807) (node p1807 p1807)) (node (node p1755 p1755) (node (node p1756 p1756) p1758))))))))) (node p1807 (node (node (node (node p1807 p1807) (node p1755 (node p1756 (node (node (node p1807 p1807) (node p1807 p1807)) (node (node p1755 p1755) (node (node p1756 p1756) p1758)))))) (node (node p1807 p1807) (node p1755 (node p1756 (node (node (node p1807 p1807) (node p1807 p1807)) (node (node p1755 p1755) (node (node p1756 p1756) p1758))))))) (node (node p1807 p1807) (node p1755 (node p1756 (node (node (node p1807 p1807) (node p1807 p1807)) (node (node p1755 p1755) (node (node p1756 p1756) p1758)))))))))
                  have hn188 : ¬ c1 p1807 (node p1807 (node (node (node (node p1807 p1807) (node p1755 (node p1756 (node (node (node p1807 p1807) (node p1807 p1807)) (node (node p1755 p1755) (node (node p1756 p1756) p1758)))))) (node (node p1807 p1807) (node p1755 (node p1756 (node (node (node p1807 p1807) (node p1807 p1807)) (node (node p1755 p1755) (node (node p1756 p1756) p1758))))))) (node (node p1807 p1807) (node p1755 (node p1756 (node (node (node p1807 p1807) (node p1807 p1807)) (node (node p1755 p1755) (node (node p1756 p1756) p1758)))))))) := by
                    intro h
                    obtain ⟨p1831, p1832, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn189 : ¬ c2 p1807 (node p1807 (node (node (node (node p1807 p1807) (node p1755 (node p1756 (node (node (node p1807 p1807) (node p1807 p1807)) (node (node p1755 p1755) (node (node p1756 p1756) p1758)))))) (node (node p1807 p1807) (node p1755 (node p1756 (node (node (node p1807 p1807) (node p1807 p1807)) (node (node p1755 p1755) (node (node p1756 p1756) p1758))))))) (node (node p1807 p1807) (node p1755 (node p1756 (node (node (node p1807 p1807) (node p1807 p1807)) (node (node p1755 p1755) (node (node p1756 p1756) p1758)))))))) := by
                    intro h
                    obtain ⟨p1833, p1834, p1835, p1836, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn190 : ¬ c3 p1807 (node p1807 (node (node (node (node p1807 p1807) (node p1755 (node p1756 (node (node (node p1807 p1807) (node p1807 p1807)) (node (node p1755 p1755) (node (node p1756 p1756) p1758)))))) (node (node p1807 p1807) (node p1755 (node p1756 (node (node (node p1807 p1807) (node p1807 p1807)) (node (node p1755 p1755) (node (node p1756 p1756) p1758))))))) (node (node p1807 p1807) (node p1755 (node p1756 (node (node (node p1807 p1807) (node p1807 p1807)) (node (node p1755 p1755) (node (node p1756 p1756) p1758)))))))) := by
                    intro h
                    obtain ⟨p1837, p1838, p1839, p1840, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn191 : ¬ c4 p1807 (node p1807 (node (node (node (node p1807 p1807) (node p1755 (node p1756 (node (node (node p1807 p1807) (node p1807 p1807)) (node (node p1755 p1755) (node (node p1756 p1756) p1758)))))) (node (node p1807 p1807) (node p1755 (node p1756 (node (node (node p1807 p1807) (node p1807 p1807)) (node (node p1755 p1755) (node (node p1756 p1756) p1758))))))) (node (node p1807 p1807) (node p1755 (node p1756 (node (node (node p1807 p1807) (node p1807 p1807)) (node (node p1755 p1755) (node (node p1756 p1756) p1758)))))))) := by
                    intro h
                    obtain ⟨p1841, p1842, p1843, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  rw [op_free hn188 hn189 hn190 hn191]
                  show (node (node p1807 p1807) (node p1755 (node p1756 (node (node (node p1807 p1807) (node p1807 p1807)) (node (node p1755 p1755) (node (node p1756 p1756) p1758)))))) = (op (node p1807 (node p1807 (node (node (node (node p1807 p1807) (node p1755 (node p1756 (node (node (node p1807 p1807) (node p1807 p1807)) (node (node p1755 p1755) (node (node p1756 p1756) p1758)))))) (node (node p1807 p1807) (node p1755 (node p1756 (node (node (node p1807 p1807) (node p1807 p1807)) (node (node p1755 p1755) (node (node p1756 p1756) p1758))))))) (node (node p1807 p1807) (node p1755 (node p1756 (node (node (node p1807 p1807) (node p1807 p1807)) (node (node p1755 p1755) (node (node p1756 p1756) p1758))))))))) (node p1807 (node (node (node (node p1807 p1807) (node p1755 (node p1756 (node (node (node p1807 p1807) (node p1807 p1807)) (node (node p1755 p1755) (node (node p1756 p1756) p1758)))))) (node (node p1807 p1807) (node p1755 (node p1756 (node (node (node p1807 p1807) (node p1807 p1807)) (node (node p1755 p1755) (node (node p1756 p1756) p1758))))))) (node (node p1807 p1807) (node p1755 (node p1756 (node (node (node p1807 p1807) (node p1807 p1807)) (node (node p1755 p1755) (node (node p1756 p1756) p1758)))))))))
                  have hy192 : c1 (node p1807 (node p1807 (node (node (node (node p1807 p1807) (node p1755 (node p1756 (node (node (node p1807 p1807) (node p1807 p1807)) (node (node p1755 p1755) (node (node p1756 p1756) p1758)))))) (node (node p1807 p1807) (node p1755 (node p1756 (node (node (node p1807 p1807) (node p1807 p1807)) (node (node p1755 p1755) (node (node p1756 p1756) p1758))))))) (node (node p1807 p1807) (node p1755 (node p1756 (node (node (node p1807 p1807) (node p1807 p1807)) (node (node p1755 p1755) (node (node p1756 p1756) p1758))))))))) (node p1807 (node (node (node (node p1807 p1807) (node p1755 (node p1756 (node (node (node p1807 p1807) (node p1807 p1807)) (node (node p1755 p1755) (node (node p1756 p1756) p1758)))))) (node (node p1807 p1807) (node p1755 (node p1756 (node (node (node p1807 p1807) (node p1807 p1807)) (node (node p1755 p1755) (node (node p1756 p1756) p1758))))))) (node (node p1807 p1807) (node p1755 (node p1756 (node (node (node p1807 p1807) (node p1807 p1807)) (node (node p1755 p1755) (node (node p1756 p1756) p1758)))))))) := c1_intro p1807 (node p1755 (node p1756 (node (node (node p1807 p1807) (node p1807 p1807)) (node (node p1755 p1755) (node (node p1756 p1756) p1758)))))
                  rw [op_c1 hy192]
                  show (node (node p1807 p1807) (node p1755 (node p1756 (node (node (node p1807 p1807) (node p1807 p1807)) (node (node p1755 p1755) (node (node p1756 p1756) p1758)))))) = (node (node p1807 p1807) (node p1755 (node p1756 (node (node (node p1807 p1807) (node p1807 p1807)) (node (node p1755 p1755) (node (node p1756 p1756) p1758))))))
                  rfl
                · by_cases hm193 : c3 v1 (node (node v0 v0) (node p1757 (node p1755 (node p1756 (node (node p1757 p1757) (node (node p1755 p1755) (node (node p1756 p1756) p1758)))))))
                  · obtain ⟨p1846, p1847, p1848, p1849, ea193, eb193⟩ := c3_elim hm193
                    have e193_0 : (node p1846 (node (node v0 v0) (node (node p1848 p1848) (node (node p1846 p1846) (node (node (node v0 v0) (node v0 v0)) (node (node (node p1848 p1848) (node p1848 p1848)) (node (node (node p1846 p1846) (node p1846 p1846)) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) p1758)))))))) = v1 := by grind
                    subst e193_0
                    have e193_1 : (node p1846 p1846) = p1755 := by grind
                    subst e193_1
                    have e193_2 : (node (node v0 v0) (node v0 v0)) = p1756 := by grind
                    subst e193_2
                    have e193_3 : (node p1848 p1848) = p1757 := by grind
                    subst e193_3
                    have e193_4 : (node v0 v0) = p1847 := by grind
                    subst e193_4
                    have e193_5 : (node (node (node p1848 p1848) (node p1848 p1848)) (node (node (node p1846 p1846) (node p1846 p1846)) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) p1758))) = p1849 := by grind
                    subst e193_5
                    rw [op_c3 hn186 hm187 hm193]
                    show v0 = (op (op p1848 (node p1846 (node (node v0 v0) (node (node p1848 p1848) (node (node p1846 p1846) (node (node (node v0 v0) (node v0 v0)) (node (node (node p1848 p1848) (node p1848 p1848)) (node (node (node p1846 p1846) (node p1846 p1846)) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) p1758))))))))) (node p1846 (node (node v0 v0) (node (node p1848 p1848) (node (node p1846 p1846) (node (node (node v0 v0) (node v0 v0)) (node (node (node p1848 p1848) (node p1848 p1848)) (node (node (node p1846 p1846) (node p1846 p1846)) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) p1758)))))))))
                    have hn194 : ¬ c1 p1848 (node p1846 (node (node v0 v0) (node (node p1848 p1848) (node (node p1846 p1846) (node (node (node v0 v0) (node v0 v0)) (node (node (node p1848 p1848) (node p1848 p1848)) (node (node (node p1846 p1846) (node p1846 p1846)) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) p1758)))))))) := by
                      intro h
                      obtain ⟨p1874, p1875, ea, eb⟩ := c1_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn195 : ¬ c2 p1848 (node p1846 (node (node v0 v0) (node (node p1848 p1848) (node (node p1846 p1846) (node (node (node v0 v0) (node v0 v0)) (node (node (node p1848 p1848) (node p1848 p1848)) (node (node (node p1846 p1846) (node p1846 p1846)) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) p1758)))))))) := by
                      intro h
                      obtain ⟨p1876, p1877, p1878, p1879, ea, eb⟩ := c2_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn196 : ¬ c3 p1848 (node p1846 (node (node v0 v0) (node (node p1848 p1848) (node (node p1846 p1846) (node (node (node v0 v0) (node v0 v0)) (node (node (node p1848 p1848) (node p1848 p1848)) (node (node (node p1846 p1846) (node p1846 p1846)) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) p1758)))))))) := by
                      intro h
                      obtain ⟨p1880, p1881, p1882, p1883, ea, eb⟩ := c3_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn197 : ¬ c4 p1848 (node p1846 (node (node v0 v0) (node (node p1848 p1848) (node (node p1846 p1846) (node (node (node v0 v0) (node v0 v0)) (node (node (node p1848 p1848) (node p1848 p1848)) (node (node (node p1846 p1846) (node p1846 p1846)) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) p1758)))))))) := by
                      intro h
                      obtain ⟨p1884, p1885, p1886, ea, eb⟩ := c4_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    rw [op_free hn194 hn195 hn196 hn197]
                    show v0 = (op (node p1848 (node p1846 (node (node v0 v0) (node (node p1848 p1848) (node (node p1846 p1846) (node (node (node v0 v0) (node v0 v0)) (node (node (node p1848 p1848) (node p1848 p1848)) (node (node (node p1846 p1846) (node p1846 p1846)) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) p1758))))))))) (node p1846 (node (node v0 v0) (node (node p1848 p1848) (node (node p1846 p1846) (node (node (node v0 v0) (node v0 v0)) (node (node (node p1848 p1848) (node p1848 p1848)) (node (node (node p1846 p1846) (node p1846 p1846)) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) p1758)))))))))
                    have hn198 : ¬ c1 (node p1848 (node p1846 (node (node v0 v0) (node (node p1848 p1848) (node (node p1846 p1846) (node (node (node v0 v0) (node v0 v0)) (node (node (node p1848 p1848) (node p1848 p1848)) (node (node (node p1846 p1846) (node p1846 p1846)) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) p1758))))))))) (node p1846 (node (node v0 v0) (node (node p1848 p1848) (node (node p1846 p1846) (node (node (node v0 v0) (node v0 v0)) (node (node (node p1848 p1848) (node p1848 p1848)) (node (node (node p1846 p1846) (node p1846 p1846)) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) p1758)))))))) := by
                      intro h
                      obtain ⟨p1887, p1888, ea, eb⟩ := c1_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn199 : ¬ c2 (node p1848 (node p1846 (node (node v0 v0) (node (node p1848 p1848) (node (node p1846 p1846) (node (node (node v0 v0) (node v0 v0)) (node (node (node p1848 p1848) (node p1848 p1848)) (node (node (node p1846 p1846) (node p1846 p1846)) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) p1758))))))))) (node p1846 (node (node v0 v0) (node (node p1848 p1848) (node (node p1846 p1846) (node (node (node v0 v0) (node v0 v0)) (node (node (node p1848 p1848) (node p1848 p1848)) (node (node (node p1846 p1846) (node p1846 p1846)) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) p1758)))))))) := by
                      intro h
                      obtain ⟨p1889, p1890, p1891, p1892, ea, eb⟩ := c2_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hy200 : c3 (node p1848 (node p1846 (node (node v0 v0) (node (node p1848 p1848) (node (node p1846 p1846) (node (node (node v0 v0) (node v0 v0)) (node (node (node p1848 p1848) (node p1848 p1848)) (node (node (node p1846 p1846) (node p1846 p1846)) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) p1758))))))))) (node p1846 (node (node v0 v0) (node (node p1848 p1848) (node (node p1846 p1846) (node (node (node v0 v0) (node v0 v0)) (node (node (node p1848 p1848) (node p1848 p1848)) (node (node (node p1846 p1846) (node p1846 p1846)) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) p1758)))))))) := c3_intro p1848 p1846 v0 (node (node (node v0 v0) (node v0 v0)) (node (node (node p1848 p1848) (node p1848 p1848)) (node (node (node p1846 p1846) (node p1846 p1846)) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) p1758))))
                    rw [op_c3 hn198 hn199 hy200]
                    show v0 = v0
                    rfl
                  · by_cases hm201 : c4 v1 (node (node v0 v0) (node p1757 (node p1755 (node p1756 (node (node p1757 p1757) (node (node p1755 p1755) (node (node p1756 p1756) p1758)))))))
                    · obtain ⟨p1897, p1898, p1899, ea201, eb201⟩ := c4_elim hm201
                      have e201_0 : (node (node (node (node v0 v0) (node p1757 (node p1755 (node p1756 (node (node p1757 p1757) (node (node p1755 p1755) (node (node p1756 p1756) p1758))))))) (node (node p1898 p1898) p1899)) (node (node v0 v0) (node p1757 (node p1755 (node p1756 (node (node p1757 p1757) (node (node p1755 p1755) (node (node p1756 p1756) p1758)))))))) = v1 := by grind
                      subst e201_0
                      have e201_1 : (node (node v0 v0) (node p1757 (node p1755 (node p1756 (node (node p1757 p1757) (node (node p1755 p1755) (node (node p1756 p1756) p1758))))))) = p1897 := by grind
                      subst e201_1
                      rw [op_c4 hn186 hm187 hm193 hm201]
                      show v0 = (op (op p1898 (node (node (node (node v0 v0) (node p1757 (node p1755 (node p1756 (node (node p1757 p1757) (node (node p1755 p1755) (node (node p1756 p1756) p1758))))))) (node (node p1898 p1898) p1899)) (node (node v0 v0) (node p1757 (node p1755 (node p1756 (node (node p1757 p1757) (node (node p1755 p1755) (node (node p1756 p1756) p1758))))))))) (node (node (node (node v0 v0) (node p1757 (node p1755 (node p1756 (node (node p1757 p1757) (node (node p1755 p1755) (node (node p1756 p1756) p1758))))))) (node (node p1898 p1898) p1899)) (node (node v0 v0) (node p1757 (node p1755 (node p1756 (node (node p1757 p1757) (node (node p1755 p1755) (node (node p1756 p1756) p1758)))))))))
                      have hn202 : ¬ c1 p1898 (node (node (node (node v0 v0) (node p1757 (node p1755 (node p1756 (node (node p1757 p1757) (node (node p1755 p1755) (node (node p1756 p1756) p1758))))))) (node (node p1898 p1898) p1899)) (node (node v0 v0) (node p1757 (node p1755 (node p1756 (node (node p1757 p1757) (node (node p1755 p1755) (node (node p1756 p1756) p1758)))))))) := by
                        intro h
                        obtain ⟨p1927, p1928, ea, eb⟩ := c1_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn203 : ¬ c2 p1898 (node (node (node (node v0 v0) (node p1757 (node p1755 (node p1756 (node (node p1757 p1757) (node (node p1755 p1755) (node (node p1756 p1756) p1758))))))) (node (node p1898 p1898) p1899)) (node (node v0 v0) (node p1757 (node p1755 (node p1756 (node (node p1757 p1757) (node (node p1755 p1755) (node (node p1756 p1756) p1758)))))))) := by
                        intro h
                        obtain ⟨p1929, p1930, p1931, p1932, ea, eb⟩ := c2_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn204 : ¬ c3 p1898 (node (node (node (node v0 v0) (node p1757 (node p1755 (node p1756 (node (node p1757 p1757) (node (node p1755 p1755) (node (node p1756 p1756) p1758))))))) (node (node p1898 p1898) p1899)) (node (node v0 v0) (node p1757 (node p1755 (node p1756 (node (node p1757 p1757) (node (node p1755 p1755) (node (node p1756 p1756) p1758)))))))) := by
                        intro h
                        obtain ⟨p1933, p1934, p1935, p1936, ea, eb⟩ := c3_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn205 : ¬ c4 p1898 (node (node (node (node v0 v0) (node p1757 (node p1755 (node p1756 (node (node p1757 p1757) (node (node p1755 p1755) (node (node p1756 p1756) p1758))))))) (node (node p1898 p1898) p1899)) (node (node v0 v0) (node p1757 (node p1755 (node p1756 (node (node p1757 p1757) (node (node p1755 p1755) (node (node p1756 p1756) p1758)))))))) := by
                        intro h
                        obtain ⟨p1937, p1938, p1939, ea, eb⟩ := c4_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      rw [op_free hn202 hn203 hn204 hn205]
                      show v0 = (op (node p1898 (node (node (node (node v0 v0) (node p1757 (node p1755 (node p1756 (node (node p1757 p1757) (node (node p1755 p1755) (node (node p1756 p1756) p1758))))))) (node (node p1898 p1898) p1899)) (node (node v0 v0) (node p1757 (node p1755 (node p1756 (node (node p1757 p1757) (node (node p1755 p1755) (node (node p1756 p1756) p1758))))))))) (node (node (node (node v0 v0) (node p1757 (node p1755 (node p1756 (node (node p1757 p1757) (node (node p1755 p1755) (node (node p1756 p1756) p1758))))))) (node (node p1898 p1898) p1899)) (node (node v0 v0) (node p1757 (node p1755 (node p1756 (node (node p1757 p1757) (node (node p1755 p1755) (node (node p1756 p1756) p1758)))))))))
                      have hn206 : ¬ c1 (node p1898 (node (node (node (node v0 v0) (node p1757 (node p1755 (node p1756 (node (node p1757 p1757) (node (node p1755 p1755) (node (node p1756 p1756) p1758))))))) (node (node p1898 p1898) p1899)) (node (node v0 v0) (node p1757 (node p1755 (node p1756 (node (node p1757 p1757) (node (node p1755 p1755) (node (node p1756 p1756) p1758))))))))) (node (node (node (node v0 v0) (node p1757 (node p1755 (node p1756 (node (node p1757 p1757) (node (node p1755 p1755) (node (node p1756 p1756) p1758))))))) (node (node p1898 p1898) p1899)) (node (node v0 v0) (node p1757 (node p1755 (node p1756 (node (node p1757 p1757) (node (node p1755 p1755) (node (node p1756 p1756) p1758)))))))) := by
                        intro h
                        obtain ⟨p1940, p1941, ea, eb⟩ := c1_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hy207 : c2 (node p1898 (node (node (node (node v0 v0) (node p1757 (node p1755 (node p1756 (node (node p1757 p1757) (node (node p1755 p1755) (node (node p1756 p1756) p1758))))))) (node (node p1898 p1898) p1899)) (node (node v0 v0) (node p1757 (node p1755 (node p1756 (node (node p1757 p1757) (node (node p1755 p1755) (node (node p1756 p1756) p1758))))))))) (node (node (node (node v0 v0) (node p1757 (node p1755 (node p1756 (node (node p1757 p1757) (node (node p1755 p1755) (node (node p1756 p1756) p1758))))))) (node (node p1898 p1898) p1899)) (node (node v0 v0) (node p1757 (node p1755 (node p1756 (node (node p1757 p1757) (node (node p1755 p1755) (node (node p1756 p1756) p1758)))))))) := c2_intro p1898 v0 (node p1757 (node p1755 (node p1756 (node (node p1757 p1757) (node (node p1755 p1755) (node (node p1756 p1756) p1758)))))) p1899
                      rw [op_c2 hn206 hy207]
                      show v0 = v0
                      rfl
                    · rw [op_free hn186 hm187 hm193 hm201]
                      show v0 = (op (op (node v1 (node (node v0 v0) (node p1757 (node p1755 (node p1756 (node (node p1757 p1757) (node (node p1755 p1755) (node (node p1756 p1756) p1758)))))))) v1) v1)
                      have hn208 : ¬ c1 (node v1 (node (node v0 v0) (node p1757 (node p1755 (node p1756 (node (node p1757 p1757) (node (node p1755 p1755) (node (node p1756 p1756) p1758)))))))) v1 := by
                        intro h
                        obtain ⟨p1946, p1947, ea, eb⟩ := c1_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn209 : ¬ c2 (node v1 (node (node v0 v0) (node p1757 (node p1755 (node p1756 (node (node p1757 p1757) (node (node p1755 p1755) (node (node p1756 p1756) p1758)))))))) v1 := by
                        intro h
                        obtain ⟨p1948, p1949, p1950, p1951, ea, eb⟩ := c2_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn210 : ¬ c3 (node v1 (node (node v0 v0) (node p1757 (node p1755 (node p1756 (node (node p1757 p1757) (node (node p1755 p1755) (node (node p1756 p1756) p1758)))))))) v1 := by
                        intro h
                        obtain ⟨p1952, p1953, p1954, p1955, ea, eb⟩ := c3_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn211 : ¬ c4 (node v1 (node (node v0 v0) (node p1757 (node p1755 (node p1756 (node (node p1757 p1757) (node (node p1755 p1755) (node (node p1756 p1756) p1758)))))))) v1 := by
                        intro h
                        obtain ⟨p1956, p1957, p1958, ea, eb⟩ := c4_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      rw [op_free hn208 hn209 hn210 hn211]
                      show v0 = (op (node (node v1 (node (node v0 v0) (node p1757 (node p1755 (node p1756 (node (node p1757 p1757) (node (node p1755 p1755) (node (node p1756 p1756) p1758)))))))) v1) v1)
                      have hn212 : ¬ c1 (node (node v1 (node (node v0 v0) (node p1757 (node p1755 (node p1756 (node (node p1757 p1757) (node (node p1755 p1755) (node (node p1756 p1756) p1758)))))))) v1) v1 := by
                        intro h
                        obtain ⟨p1959, p1960, ea, eb⟩ := c1_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn213 : ¬ c2 (node (node v1 (node (node v0 v0) (node p1757 (node p1755 (node p1756 (node (node p1757 p1757) (node (node p1755 p1755) (node (node p1756 p1756) p1758)))))))) v1) v1 := by
                        intro h
                        obtain ⟨p1961, p1962, p1963, p1964, ea, eb⟩ := c2_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn214 : ¬ c3 (node (node v1 (node (node v0 v0) (node p1757 (node p1755 (node p1756 (node (node p1757 p1757) (node (node p1755 p1755) (node (node p1756 p1756) p1758)))))))) v1) v1 := by
                        intro h
                        obtain ⟨p1965, p1966, p1967, p1968, ea, eb⟩ := c3_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hy215 : c4 (node (node v1 (node (node v0 v0) (node p1757 (node p1755 (node p1756 (node (node p1757 p1757) (node (node p1755 p1755) (node (node p1756 p1756) p1758)))))))) v1) v1 := c4_intro v1 v0 (node p1757 (node p1755 (node p1756 (node (node p1757 p1757) (node (node p1755 p1755) (node (node p1756 p1756) p1758))))))
                      rw [op_c4 hn212 hn213 hn214 hy215]
                      show v0 = v0
                      rfl
              · by_cases hm216 : c4 v2 p1350
                · obtain ⟨p1972, p1973, p1974, ea216, eb216⟩ := c4_elim hm216
                  have e216_0 : (node (node p1350 (node (node p1973 p1973) p1974)) p1350) = v2 := by grind
                  subst e216_0
                  have e216_1 : p1350 = p1972 := by grind
                  subst e216_1
                  rw [op_c4 hm99 hm138 hm177 hm216]
                  show v0 = (op (op (op v1 (op (node v0 v0) (op p1973 (node (node p1350 (node (node p1973 p1973) p1974)) p1350)))) v1) v1)
                  have hn217 : ¬ c1 p1973 (node (node p1350 (node (node p1973 p1973) p1974)) p1350) := by
                    intro h
                    obtain ⟨p1998, p1999, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn218 : ¬ c2 p1973 (node (node p1350 (node (node p1973 p1973) p1974)) p1350) := by
                    intro h
                    obtain ⟨p2000, p2001, p2002, p2003, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn219 : ¬ c3 p1973 (node (node p1350 (node (node p1973 p1973) p1974)) p1350) := by
                    intro h
                    obtain ⟨p2004, p2005, p2006, p2007, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn220 : ¬ c4 p1973 (node (node p1350 (node (node p1973 p1973) p1974)) p1350) := by
                    intro h
                    obtain ⟨p2008, p2009, p2010, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  rw [op_free hn217 hn218 hn219 hn220]
                  show v0 = (op (op (op v1 (op (node v0 v0) (node p1973 (node (node p1350 (node (node p1973 p1973) p1974)) p1350)))) v1) v1)
                  have hn221 : ¬ c1 (node v0 v0) (node p1973 (node (node p1350 (node (node p1973 p1973) p1974)) p1350)) := by
                    intro h
                    obtain ⟨p2011, p2012, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn222 : ¬ c2 (node v0 v0) (node p1973 (node (node p1350 (node (node p1973 p1973) p1974)) p1350)) := by
                    intro h
                    obtain ⟨p2013, p2014, p2015, p2016, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn223 : ¬ c3 (node v0 v0) (node p1973 (node (node p1350 (node (node p1973 p1973) p1974)) p1350)) := by
                    intro h
                    obtain ⟨p2017, p2018, p2019, p2020, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn224 : ¬ c4 (node v0 v0) (node p1973 (node (node p1350 (node (node p1973 p1973) p1974)) p1350)) := by
                    intro h
                    obtain ⟨p2021, p2022, p2023, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  rw [op_free hn221 hn222 hn223 hn224]
                  show v0 = (op (op (op v1 (node (node v0 v0) (node p1973 (node (node p1350 (node (node p1973 p1973) p1974)) p1350)))) v1) v1)
                  have hn225 : ¬ c1 v1 (node (node v0 v0) (node p1973 (node (node p1350 (node (node p1973 p1973) p1974)) p1350))) := by
                    intro h
                    obtain ⟨p2024, p2025, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  by_cases hm226 : c2 v1 (node (node v0 v0) (node p1973 (node (node p1350 (node (node p1973 p1973) p1974)) p1350)))
                  · obtain ⟨p2026, p2027, p2028, p2029, ea226, eb226⟩ := c2_elim hm226
                    have e226_0 : (node (node p2026 p2026) (node (node p1350 (node (node (node p2026 p2026) (node p2026 p2026)) p1974)) p1350)) = v0 := by grind
                    subst e226_0
                    have e226_1 : (node p2026 (node (node (node (node p2026 p2026) (node (node p1350 (node (node (node p2026 p2026) (node p2026 p2026)) p1974)) p1350)) (node (node p2026 p2026) (node (node p1350 (node (node (node p2026 p2026) (node p2026 p2026)) p1974)) p1350))) (node (node p2026 p2026) (node (node p1350 (node (node (node p2026 p2026) (node p2026 p2026)) p1974)) p1350)))) = v1 := by grind
                    subst e226_1
                    have e226_2 : (node p2026 p2026) = p1973 := by grind
                    subst e226_2
                    have e226_3 : p2026 = p2027 := by grind
                    subst e226_3
                    have e226_4 : (node (node p1350 (node (node (node p2026 p2026) (node p2026 p2026)) p1974)) p1350) = p2028 := by grind
                    subst e226_4
                    have e226_5 : (node (node p1350 (node (node (node p2026 p2026) (node p2026 p2026)) p1974)) p1350) = p2029 := by grind
                    subst e226_5
                    rw [op_c2 hn225 hm226]
                    show (node (node p2026 p2026) (node (node p1350 (node (node (node p2026 p2026) (node p2026 p2026)) p1974)) p1350)) = (op (op p2026 (node p2026 (node (node (node (node p2026 p2026) (node (node p1350 (node (node (node p2026 p2026) (node p2026 p2026)) p1974)) p1350)) (node (node p2026 p2026) (node (node p1350 (node (node (node p2026 p2026) (node p2026 p2026)) p1974)) p1350))) (node (node p2026 p2026) (node (node p1350 (node (node (node p2026 p2026) (node p2026 p2026)) p1974)) p1350))))) (node p2026 (node (node (node (node p2026 p2026) (node (node p1350 (node (node (node p2026 p2026) (node p2026 p2026)) p1974)) p1350)) (node (node p2026 p2026) (node (node p1350 (node (node (node p2026 p2026) (node p2026 p2026)) p1974)) p1350))) (node (node p2026 p2026) (node (node p1350 (node (node (node p2026 p2026) (node p2026 p2026)) p1974)) p1350)))))
                    have hn227 : ¬ c1 p2026 (node p2026 (node (node (node (node p2026 p2026) (node (node p1350 (node (node (node p2026 p2026) (node p2026 p2026)) p1974)) p1350)) (node (node p2026 p2026) (node (node p1350 (node (node (node p2026 p2026) (node p2026 p2026)) p1974)) p1350))) (node (node p2026 p2026) (node (node p1350 (node (node (node p2026 p2026) (node p2026 p2026)) p1974)) p1350)))) := by
                      intro h
                      obtain ⟨p2054, p2055, ea, eb⟩ := c1_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn228 : ¬ c2 p2026 (node p2026 (node (node (node (node p2026 p2026) (node (node p1350 (node (node (node p2026 p2026) (node p2026 p2026)) p1974)) p1350)) (node (node p2026 p2026) (node (node p1350 (node (node (node p2026 p2026) (node p2026 p2026)) p1974)) p1350))) (node (node p2026 p2026) (node (node p1350 (node (node (node p2026 p2026) (node p2026 p2026)) p1974)) p1350)))) := by
                      intro h
                      obtain ⟨p2056, p2057, p2058, p2059, ea, eb⟩ := c2_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn229 : ¬ c3 p2026 (node p2026 (node (node (node (node p2026 p2026) (node (node p1350 (node (node (node p2026 p2026) (node p2026 p2026)) p1974)) p1350)) (node (node p2026 p2026) (node (node p1350 (node (node (node p2026 p2026) (node p2026 p2026)) p1974)) p1350))) (node (node p2026 p2026) (node (node p1350 (node (node (node p2026 p2026) (node p2026 p2026)) p1974)) p1350)))) := by
                      intro h
                      obtain ⟨p2060, p2061, p2062, p2063, ea, eb⟩ := c3_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn230 : ¬ c4 p2026 (node p2026 (node (node (node (node p2026 p2026) (node (node p1350 (node (node (node p2026 p2026) (node p2026 p2026)) p1974)) p1350)) (node (node p2026 p2026) (node (node p1350 (node (node (node p2026 p2026) (node p2026 p2026)) p1974)) p1350))) (node (node p2026 p2026) (node (node p1350 (node (node (node p2026 p2026) (node p2026 p2026)) p1974)) p1350)))) := by
                      intro h
                      obtain ⟨p2064, p2065, p2066, ea, eb⟩ := c4_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    rw [op_free hn227 hn228 hn229 hn230]
                    show (node (node p2026 p2026) (node (node p1350 (node (node (node p2026 p2026) (node p2026 p2026)) p1974)) p1350)) = (op (node p2026 (node p2026 (node (node (node (node p2026 p2026) (node (node p1350 (node (node (node p2026 p2026) (node p2026 p2026)) p1974)) p1350)) (node (node p2026 p2026) (node (node p1350 (node (node (node p2026 p2026) (node p2026 p2026)) p1974)) p1350))) (node (node p2026 p2026) (node (node p1350 (node (node (node p2026 p2026) (node p2026 p2026)) p1974)) p1350))))) (node p2026 (node (node (node (node p2026 p2026) (node (node p1350 (node (node (node p2026 p2026) (node p2026 p2026)) p1974)) p1350)) (node (node p2026 p2026) (node (node p1350 (node (node (node p2026 p2026) (node p2026 p2026)) p1974)) p1350))) (node (node p2026 p2026) (node (node p1350 (node (node (node p2026 p2026) (node p2026 p2026)) p1974)) p1350)))))
                    have hy231 : c1 (node p2026 (node p2026 (node (node (node (node p2026 p2026) (node (node p1350 (node (node (node p2026 p2026) (node p2026 p2026)) p1974)) p1350)) (node (node p2026 p2026) (node (node p1350 (node (node (node p2026 p2026) (node p2026 p2026)) p1974)) p1350))) (node (node p2026 p2026) (node (node p1350 (node (node (node p2026 p2026) (node p2026 p2026)) p1974)) p1350))))) (node p2026 (node (node (node (node p2026 p2026) (node (node p1350 (node (node (node p2026 p2026) (node p2026 p2026)) p1974)) p1350)) (node (node p2026 p2026) (node (node p1350 (node (node (node p2026 p2026) (node p2026 p2026)) p1974)) p1350))) (node (node p2026 p2026) (node (node p1350 (node (node (node p2026 p2026) (node p2026 p2026)) p1974)) p1350)))) := c1_intro p2026 (node (node p1350 (node (node (node p2026 p2026) (node p2026 p2026)) p1974)) p1350)
                    rw [op_c1 hy231]
                    show (node (node p2026 p2026) (node (node p1350 (node (node (node p2026 p2026) (node p2026 p2026)) p1974)) p1350)) = (node (node p2026 p2026) (node (node p1350 (node (node (node p2026 p2026) (node p2026 p2026)) p1974)) p1350))
                    rfl
                  · by_cases hm232 : c3 v1 (node (node v0 v0) (node p1973 (node (node p1350 (node (node p1973 p1973) p1974)) p1350)))
                    · obtain ⟨p2069, p2070, p2071, p2072, ea232, eb232⟩ := c3_elim hm232
                      have e232_0 : (node (node (node (node v0 v0) (node v0 v0)) p2072) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p2072) (node (node (node v0 v0) (node v0 v0)) p2072)) (node (node (node v0 v0) (node v0 v0)) p2072))))) = v1 := by grind
                      subst e232_0
                      have e232_1 : (node (node (node v0 v0) (node v0 v0)) p2072) = p1350 := by grind
                      subst e232_1
                      have e232_2 : (node v0 v0) = p1973 := by grind
                      subst e232_2
                      have e232_3 : p2072 = p1974 := by grind
                      subst e232_3
                      have e232_4 : (node (node (node v0 v0) (node v0 v0)) p2072) = p2069 := by grind
                      subst e232_4
                      have e232_5 : (node v0 v0) = p2070 := by grind
                      subst e232_5
                      have e232_6 : v0 = p2071 := by grind
                      subst e232_6
                      rw [op_c3 hn225 hm226 hm232]
                      show v0 = (op (op v0 (node (node (node (node v0 v0) (node v0 v0)) p2072) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p2072) (node (node (node v0 v0) (node v0 v0)) p2072)) (node (node (node v0 v0) (node v0 v0)) p2072)))))) (node (node (node (node v0 v0) (node v0 v0)) p2072) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p2072) (node (node (node v0 v0) (node v0 v0)) p2072)) (node (node (node v0 v0) (node v0 v0)) p2072))))))
                      have hn233 : ¬ c1 v0 (node (node (node (node v0 v0) (node v0 v0)) p2072) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p2072) (node (node (node v0 v0) (node v0 v0)) p2072)) (node (node (node v0 v0) (node v0 v0)) p2072))))) := by
                        intro h
                        obtain ⟨p2101, p2102, ea, eb⟩ := c1_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn234 : ¬ c2 v0 (node (node (node (node v0 v0) (node v0 v0)) p2072) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p2072) (node (node (node v0 v0) (node v0 v0)) p2072)) (node (node (node v0 v0) (node v0 v0)) p2072))))) := by
                        intro h
                        obtain ⟨p2103, p2104, p2105, p2106, ea, eb⟩ := c2_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn235 : ¬ c3 v0 (node (node (node (node v0 v0) (node v0 v0)) p2072) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p2072) (node (node (node v0 v0) (node v0 v0)) p2072)) (node (node (node v0 v0) (node v0 v0)) p2072))))) := by
                        intro h
                        obtain ⟨p2107, p2108, p2109, p2110, ea, eb⟩ := c3_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn236 : ¬ c4 v0 (node (node (node (node v0 v0) (node v0 v0)) p2072) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p2072) (node (node (node v0 v0) (node v0 v0)) p2072)) (node (node (node v0 v0) (node v0 v0)) p2072))))) := by
                        intro h
                        obtain ⟨p2111, p2112, p2113, ea, eb⟩ := c4_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      rw [op_free hn233 hn234 hn235 hn236]
                      show v0 = (op (node v0 (node (node (node (node v0 v0) (node v0 v0)) p2072) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p2072) (node (node (node v0 v0) (node v0 v0)) p2072)) (node (node (node v0 v0) (node v0 v0)) p2072)))))) (node (node (node (node v0 v0) (node v0 v0)) p2072) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p2072) (node (node (node v0 v0) (node v0 v0)) p2072)) (node (node (node v0 v0) (node v0 v0)) p2072))))))
                      have hn237 : ¬ c1 (node v0 (node (node (node (node v0 v0) (node v0 v0)) p2072) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p2072) (node (node (node v0 v0) (node v0 v0)) p2072)) (node (node (node v0 v0) (node v0 v0)) p2072)))))) (node (node (node (node v0 v0) (node v0 v0)) p2072) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p2072) (node (node (node v0 v0) (node v0 v0)) p2072)) (node (node (node v0 v0) (node v0 v0)) p2072))))) := by
                        intro h
                        obtain ⟨p2114, p2115, ea, eb⟩ := c1_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn238 : ¬ c2 (node v0 (node (node (node (node v0 v0) (node v0 v0)) p2072) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p2072) (node (node (node v0 v0) (node v0 v0)) p2072)) (node (node (node v0 v0) (node v0 v0)) p2072)))))) (node (node (node (node v0 v0) (node v0 v0)) p2072) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p2072) (node (node (node v0 v0) (node v0 v0)) p2072)) (node (node (node v0 v0) (node v0 v0)) p2072))))) := by
                        intro h
                        obtain ⟨p2116, p2117, p2118, p2119, ea, eb⟩ := c2_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hy239 : c3 (node v0 (node (node (node (node v0 v0) (node v0 v0)) p2072) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p2072) (node (node (node v0 v0) (node v0 v0)) p2072)) (node (node (node v0 v0) (node v0 v0)) p2072)))))) (node (node (node (node v0 v0) (node v0 v0)) p2072) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p2072) (node (node (node v0 v0) (node v0 v0)) p2072)) (node (node (node v0 v0) (node v0 v0)) p2072))))) := c3_intro v0 (node (node (node v0 v0) (node v0 v0)) p2072) v0 (node (node (node v0 v0) (node v0 v0)) p2072)
                      rw [op_c3 hn237 hn238 hy239]
                      show v0 = v0
                      rfl
                    · by_cases hm240 : c4 v1 (node (node v0 v0) (node p1973 (node (node p1350 (node (node p1973 p1973) p1974)) p1350)))
                      · obtain ⟨p2124, p2125, p2126, ea240, eb240⟩ := c4_elim hm240
                        have e240_0 : (node (node (node (node v0 v0) (node p1973 (node (node p1350 (node (node p1973 p1973) p1974)) p1350))) (node (node p2125 p2125) p2126)) (node (node v0 v0) (node p1973 (node (node p1350 (node (node p1973 p1973) p1974)) p1350)))) = v1 := by grind
                        subst e240_0
                        have e240_1 : (node (node v0 v0) (node p1973 (node (node p1350 (node (node p1973 p1973) p1974)) p1350))) = p2124 := by grind
                        subst e240_1
                        rw [op_c4 hn225 hm226 hm232 hm240]
                        show v0 = (op (op p2125 (node (node (node (node v0 v0) (node p1973 (node (node p1350 (node (node p1973 p1973) p1974)) p1350))) (node (node p2125 p2125) p2126)) (node (node v0 v0) (node p1973 (node (node p1350 (node (node p1973 p1973) p1974)) p1350))))) (node (node (node (node v0 v0) (node p1973 (node (node p1350 (node (node p1973 p1973) p1974)) p1350))) (node (node p2125 p2125) p2126)) (node (node v0 v0) (node p1973 (node (node p1350 (node (node p1973 p1973) p1974)) p1350)))))
                        have hn241 : ¬ c1 p2125 (node (node (node (node v0 v0) (node p1973 (node (node p1350 (node (node p1973 p1973) p1974)) p1350))) (node (node p2125 p2125) p2126)) (node (node v0 v0) (node p1973 (node (node p1350 (node (node p1973 p1973) p1974)) p1350)))) := by
                          intro h
                          obtain ⟨p2158, p2159, ea, eb⟩ := c1_elim h
                          have s1 := congrArg sz ea
                          have s2 := congrArg sz eb
                          first
                            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                            | grind [sz]
                        have hn242 : ¬ c2 p2125 (node (node (node (node v0 v0) (node p1973 (node (node p1350 (node (node p1973 p1973) p1974)) p1350))) (node (node p2125 p2125) p2126)) (node (node v0 v0) (node p1973 (node (node p1350 (node (node p1973 p1973) p1974)) p1350)))) := by
                          intro h
                          obtain ⟨p2160, p2161, p2162, p2163, ea, eb⟩ := c2_elim h
                          have s1 := congrArg sz ea
                          have s2 := congrArg sz eb
                          first
                            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                            | grind [sz]
                        have hn243 : ¬ c3 p2125 (node (node (node (node v0 v0) (node p1973 (node (node p1350 (node (node p1973 p1973) p1974)) p1350))) (node (node p2125 p2125) p2126)) (node (node v0 v0) (node p1973 (node (node p1350 (node (node p1973 p1973) p1974)) p1350)))) := by
                          intro h
                          obtain ⟨p2164, p2165, p2166, p2167, ea, eb⟩ := c3_elim h
                          have s1 := congrArg sz ea
                          have s2 := congrArg sz eb
                          first
                            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                            | grind [sz]
                        have hn244 : ¬ c4 p2125 (node (node (node (node v0 v0) (node p1973 (node (node p1350 (node (node p1973 p1973) p1974)) p1350))) (node (node p2125 p2125) p2126)) (node (node v0 v0) (node p1973 (node (node p1350 (node (node p1973 p1973) p1974)) p1350)))) := by
                          intro h
                          obtain ⟨p2168, p2169, p2170, ea, eb⟩ := c4_elim h
                          have s1 := congrArg sz ea
                          have s2 := congrArg sz eb
                          first
                            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                            | grind [sz]
                        rw [op_free hn241 hn242 hn243 hn244]
                        show v0 = (op (node p2125 (node (node (node (node v0 v0) (node p1973 (node (node p1350 (node (node p1973 p1973) p1974)) p1350))) (node (node p2125 p2125) p2126)) (node (node v0 v0) (node p1973 (node (node p1350 (node (node p1973 p1973) p1974)) p1350))))) (node (node (node (node v0 v0) (node p1973 (node (node p1350 (node (node p1973 p1973) p1974)) p1350))) (node (node p2125 p2125) p2126)) (node (node v0 v0) (node p1973 (node (node p1350 (node (node p1973 p1973) p1974)) p1350)))))
                        have hn245 : ¬ c1 (node p2125 (node (node (node (node v0 v0) (node p1973 (node (node p1350 (node (node p1973 p1973) p1974)) p1350))) (node (node p2125 p2125) p2126)) (node (node v0 v0) (node p1973 (node (node p1350 (node (node p1973 p1973) p1974)) p1350))))) (node (node (node (node v0 v0) (node p1973 (node (node p1350 (node (node p1973 p1973) p1974)) p1350))) (node (node p2125 p2125) p2126)) (node (node v0 v0) (node p1973 (node (node p1350 (node (node p1973 p1973) p1974)) p1350)))) := by
                          intro h
                          obtain ⟨p2171, p2172, ea, eb⟩ := c1_elim h
                          have s1 := congrArg sz ea
                          have s2 := congrArg sz eb
                          first
                            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                            | grind [sz]
                        have hy246 : c2 (node p2125 (node (node (node (node v0 v0) (node p1973 (node (node p1350 (node (node p1973 p1973) p1974)) p1350))) (node (node p2125 p2125) p2126)) (node (node v0 v0) (node p1973 (node (node p1350 (node (node p1973 p1973) p1974)) p1350))))) (node (node (node (node v0 v0) (node p1973 (node (node p1350 (node (node p1973 p1973) p1974)) p1350))) (node (node p2125 p2125) p2126)) (node (node v0 v0) (node p1973 (node (node p1350 (node (node p1973 p1973) p1974)) p1350)))) := c2_intro p2125 v0 (node p1973 (node (node p1350 (node (node p1973 p1973) p1974)) p1350)) p2126
                        rw [op_c2 hn245 hy246]
                        show v0 = v0
                        rfl
                      · rw [op_free hn225 hm226 hm232 hm240]
                        show v0 = (op (op (node v1 (node (node v0 v0) (node p1973 (node (node p1350 (node (node p1973 p1973) p1974)) p1350)))) v1) v1)
                        have hn247 : ¬ c1 (node v1 (node (node v0 v0) (node p1973 (node (node p1350 (node (node p1973 p1973) p1974)) p1350)))) v1 := by
                          intro h
                          obtain ⟨p2177, p2178, ea, eb⟩ := c1_elim h
                          have s1 := congrArg sz ea
                          have s2 := congrArg sz eb
                          first
                            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                            | grind [sz]
                        have hn248 : ¬ c2 (node v1 (node (node v0 v0) (node p1973 (node (node p1350 (node (node p1973 p1973) p1974)) p1350)))) v1 := by
                          intro h
                          obtain ⟨p2179, p2180, p2181, p2182, ea, eb⟩ := c2_elim h
                          have s1 := congrArg sz ea
                          have s2 := congrArg sz eb
                          first
                            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                            | grind [sz]
                        have hn249 : ¬ c3 (node v1 (node (node v0 v0) (node p1973 (node (node p1350 (node (node p1973 p1973) p1974)) p1350)))) v1 := by
                          intro h
                          obtain ⟨p2183, p2184, p2185, p2186, ea, eb⟩ := c3_elim h
                          have s1 := congrArg sz ea
                          have s2 := congrArg sz eb
                          first
                            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                            | grind [sz]
                        have hn250 : ¬ c4 (node v1 (node (node v0 v0) (node p1973 (node (node p1350 (node (node p1973 p1973) p1974)) p1350)))) v1 := by
                          intro h
                          obtain ⟨p2187, p2188, p2189, ea, eb⟩ := c4_elim h
                          have s1 := congrArg sz ea
                          have s2 := congrArg sz eb
                          first
                            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                            | grind [sz]
                        rw [op_free hn247 hn248 hn249 hn250]
                        show v0 = (op (node (node v1 (node (node v0 v0) (node p1973 (node (node p1350 (node (node p1973 p1973) p1974)) p1350)))) v1) v1)
                        have hn251 : ¬ c1 (node (node v1 (node (node v0 v0) (node p1973 (node (node p1350 (node (node p1973 p1973) p1974)) p1350)))) v1) v1 := by
                          intro h
                          obtain ⟨p2190, p2191, ea, eb⟩ := c1_elim h
                          have s1 := congrArg sz ea
                          have s2 := congrArg sz eb
                          first
                            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                            | grind [sz]
                        have hn252 : ¬ c2 (node (node v1 (node (node v0 v0) (node p1973 (node (node p1350 (node (node p1973 p1973) p1974)) p1350)))) v1) v1 := by
                          intro h
                          obtain ⟨p2192, p2193, p2194, p2195, ea, eb⟩ := c2_elim h
                          have s1 := congrArg sz ea
                          have s2 := congrArg sz eb
                          first
                            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                            | grind [sz]
                        have hn253 : ¬ c3 (node (node v1 (node (node v0 v0) (node p1973 (node (node p1350 (node (node p1973 p1973) p1974)) p1350)))) v1) v1 := by
                          intro h
                          obtain ⟨p2196, p2197, p2198, p2199, ea, eb⟩ := c3_elim h
                          have s1 := congrArg sz ea
                          have s2 := congrArg sz eb
                          first
                            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                            | grind [sz]
                        have hy254 : c4 (node (node v1 (node (node v0 v0) (node p1973 (node (node p1350 (node (node p1973 p1973) p1974)) p1350)))) v1) v1 := c4_intro v1 v0 (node p1973 (node (node p1350 (node (node p1973 p1973) p1974)) p1350))
                        rw [op_c4 hn251 hn252 hn253 hy254]
                        show v0 = v0
                        rfl
                · rw [op_free hm99 hm138 hm177 hm216]
                  show v0 = (op (op (op v1 (op (node v0 v0) (op (node v2 p1350) v2))) v1) v1)
                  have hn255 : ¬ c1 (node v2 p1350) v2 := by
                    intro h
                    obtain ⟨p2203, p2204, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn256 : ¬ c2 (node v2 p1350) v2 := by
                    intro h
                    obtain ⟨p2205, p2206, p2207, p2208, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn257 : ¬ c3 (node v2 p1350) v2 := by
                    intro h
                    obtain ⟨p2209, p2210, p2211, p2212, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn258 : ¬ c4 (node v2 p1350) v2 := by
                    intro h
                    obtain ⟨p2213, p2214, p2215, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  rw [op_free hn255 hn256 hn257 hn258]
                  show v0 = (op (op (op v1 (op (node v0 v0) (node (node v2 p1350) v2))) v1) v1)
                  have hn259 : ¬ c1 (node v0 v0) (node (node v2 p1350) v2) := by
                    intro h
                    obtain ⟨p2216, p2217, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn260 : ¬ c2 (node v0 v0) (node (node v2 p1350) v2) := by
                    intro h
                    obtain ⟨p2218, p2219, p2220, p2221, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn261 : ¬ c3 (node v0 v0) (node (node v2 p1350) v2) := by
                    intro h
                    obtain ⟨p2222, p2223, p2224, p2225, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn262 : ¬ c4 (node v0 v0) (node (node v2 p1350) v2) := by
                    intro h
                    obtain ⟨p2226, p2227, p2228, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  rw [op_free hn259 hn260 hn261 hn262]
                  show v0 = (op (op (op v1 (node (node v0 v0) (node (node v2 p1350) v2))) v1) v1)
                  by_cases hm263 : c1 v1 (node (node v0 v0) (node (node v2 p1350) v2))
                  · obtain ⟨p2229, p2230, ea263, eb263⟩ := c1_elim hm263
                    have e263_0 : (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p2230) (node (node (node v0 v0) (node v0 v0)) p2230)) (node (node (node v0 v0) (node v0 v0)) p2230)))) = v1 := by grind
                    subst e263_0
                    have e263_1 : (node (node (node v0 v0) (node v0 v0)) p2230) = v2 := by grind
                    subst e263_1
                    have e263_2 : (node (node (node v0 v0) (node v0 v0)) p2230) = p1350 := by grind
                    subst e263_2
                    have e263_3 : (node v0 v0) = p2229 := by grind
                    subst e263_3
                    rw [op_c1 hm263]
                    show v0 = (op (op (node (node (node v0 v0) (node v0 v0)) p2230) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p2230) (node (node (node v0 v0) (node v0 v0)) p2230)) (node (node (node v0 v0) (node v0 v0)) p2230))))) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p2230) (node (node (node v0 v0) (node v0 v0)) p2230)) (node (node (node v0 v0) (node v0 v0)) p2230)))))
                    have hn264 : ¬ c1 (node (node (node v0 v0) (node v0 v0)) p2230) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p2230) (node (node (node v0 v0) (node v0 v0)) p2230)) (node (node (node v0 v0) (node v0 v0)) p2230)))) := by
                      intro h
                      obtain ⟨p2256, p2257, ea, eb⟩ := c1_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn265 : ¬ c2 (node (node (node v0 v0) (node v0 v0)) p2230) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p2230) (node (node (node v0 v0) (node v0 v0)) p2230)) (node (node (node v0 v0) (node v0 v0)) p2230)))) := by
                      intro h
                      obtain ⟨p2258, p2259, p2260, p2261, ea, eb⟩ := c2_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn266 : ¬ c3 (node (node (node v0 v0) (node v0 v0)) p2230) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p2230) (node (node (node v0 v0) (node v0 v0)) p2230)) (node (node (node v0 v0) (node v0 v0)) p2230)))) := by
                      intro h
                      obtain ⟨p2262, p2263, p2264, p2265, ea, eb⟩ := c3_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn267 : ¬ c4 (node (node (node v0 v0) (node v0 v0)) p2230) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p2230) (node (node (node v0 v0) (node v0 v0)) p2230)) (node (node (node v0 v0) (node v0 v0)) p2230)))) := by
                      intro h
                      obtain ⟨p2266, p2267, p2268, ea, eb⟩ := c4_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    rw [op_free hn264 hn265 hn266 hn267]
                    show v0 = (op (node (node (node (node v0 v0) (node v0 v0)) p2230) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p2230) (node (node (node v0 v0) (node v0 v0)) p2230)) (node (node (node v0 v0) (node v0 v0)) p2230))))) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p2230) (node (node (node v0 v0) (node v0 v0)) p2230)) (node (node (node v0 v0) (node v0 v0)) p2230)))))
                    have hn268 : ¬ c1 (node (node (node (node v0 v0) (node v0 v0)) p2230) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p2230) (node (node (node v0 v0) (node v0 v0)) p2230)) (node (node (node v0 v0) (node v0 v0)) p2230))))) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p2230) (node (node (node v0 v0) (node v0 v0)) p2230)) (node (node (node v0 v0) (node v0 v0)) p2230)))) := by
                      intro h
                      obtain ⟨p2269, p2270, ea, eb⟩ := c1_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn269 : ¬ c2 (node (node (node (node v0 v0) (node v0 v0)) p2230) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p2230) (node (node (node v0 v0) (node v0 v0)) p2230)) (node (node (node v0 v0) (node v0 v0)) p2230))))) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p2230) (node (node (node v0 v0) (node v0 v0)) p2230)) (node (node (node v0 v0) (node v0 v0)) p2230)))) := by
                      intro h
                      obtain ⟨p2271, p2272, p2273, p2274, ea, eb⟩ := c2_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hy270 : c3 (node (node (node (node v0 v0) (node v0 v0)) p2230) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p2230) (node (node (node v0 v0) (node v0 v0)) p2230)) (node (node (node v0 v0) (node v0 v0)) p2230))))) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) p2230) (node (node (node v0 v0) (node v0 v0)) p2230)) (node (node (node v0 v0) (node v0 v0)) p2230)))) := c3_intro (node (node (node v0 v0) (node v0 v0)) p2230) (node v0 v0) v0 p2230
                    rw [op_c3 hn268 hn269 hy270]
                    show v0 = v0
                    rfl
                  · by_cases hm271 : c2 v1 (node (node v0 v0) (node (node v2 p1350) v2))
                    · obtain ⟨p2279, p2280, p2281, p2282, ea271, eb271⟩ := c2_elim hm271
                      have e271_0 : (node (node p2279 p2279) p2279) = v0 := by grind
                      subst e271_0
                      have e271_1 : (node p2279 (node (node (node (node p2279 p2279) p2279) (node (node p2279 p2279) p2279)) (node (node p2279 p2279) p2279))) = v1 := by grind
                      subst e271_1
                      have e271_2 : p2279 = v2 := by grind
                      subst e271_2
                      have e271_3 : p2279 = p1350 := by grind
                      subst e271_3
                      have e271_4 : p2279 = p2280 := by grind
                      subst e271_4
                      have e271_5 : p2279 = p2281 := by grind
                      subst e271_5
                      have e271_6 : p2279 = p2282 := by grind
                      subst e271_6
                      rw [op_c2 hm263 hm271]
                      show (node (node p2279 p2279) p2279) = (op (op p2279 (node p2279 (node (node (node (node p2279 p2279) p2279) (node (node p2279 p2279) p2279)) (node (node p2279 p2279) p2279)))) (node p2279 (node (node (node (node p2279 p2279) p2279) (node (node p2279 p2279) p2279)) (node (node p2279 p2279) p2279))))
                      have hn272 : ¬ c1 p2279 (node p2279 (node (node (node (node p2279 p2279) p2279) (node (node p2279 p2279) p2279)) (node (node p2279 p2279) p2279))) := by
                        intro h
                        obtain ⟨p2312, p2313, ea, eb⟩ := c1_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn273 : ¬ c2 p2279 (node p2279 (node (node (node (node p2279 p2279) p2279) (node (node p2279 p2279) p2279)) (node (node p2279 p2279) p2279))) := by
                        intro h
                        obtain ⟨p2314, p2315, p2316, p2317, ea, eb⟩ := c2_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn274 : ¬ c3 p2279 (node p2279 (node (node (node (node p2279 p2279) p2279) (node (node p2279 p2279) p2279)) (node (node p2279 p2279) p2279))) := by
                        intro h
                        obtain ⟨p2318, p2319, p2320, p2321, ea, eb⟩ := c3_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn275 : ¬ c4 p2279 (node p2279 (node (node (node (node p2279 p2279) p2279) (node (node p2279 p2279) p2279)) (node (node p2279 p2279) p2279))) := by
                        intro h
                        obtain ⟨p2322, p2323, p2324, ea, eb⟩ := c4_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      rw [op_free hn272 hn273 hn274 hn275]
                      show (node (node p2279 p2279) p2279) = (op (node p2279 (node p2279 (node (node (node (node p2279 p2279) p2279) (node (node p2279 p2279) p2279)) (node (node p2279 p2279) p2279)))) (node p2279 (node (node (node (node p2279 p2279) p2279) (node (node p2279 p2279) p2279)) (node (node p2279 p2279) p2279))))
                      have hy276 : c1 (node p2279 (node p2279 (node (node (node (node p2279 p2279) p2279) (node (node p2279 p2279) p2279)) (node (node p2279 p2279) p2279)))) (node p2279 (node (node (node (node p2279 p2279) p2279) (node (node p2279 p2279) p2279)) (node (node p2279 p2279) p2279))) := c1_intro p2279 p2279
                      rw [op_c1 hy276]
                      show (node (node p2279 p2279) p2279) = (node (node p2279 p2279) p2279)
                      rfl
                    · by_cases hm277 : c3 v1 (node (node v0 v0) (node (node v2 p1350) v2))
                      · obtain ⟨p2327, p2328, p2329, p2330, ea277, eb277⟩ := c3_elim hm277
                        have e277_0 : (node p2327 (node (node v0 v0) (node (node (node (node p2327 p2327) (node (node (node v0 v0) (node v0 v0)) p2330)) (node (node p2327 p2327) (node (node (node v0 v0) (node v0 v0)) p2330))) (node (node p2327 p2327) (node (node (node v0 v0) (node v0 v0)) p2330))))) = v1 := by grind
                        subst e277_0
                        have e277_1 : (node (node p2327 p2327) (node (node (node v0 v0) (node v0 v0)) p2330)) = v2 := by grind
                        subst e277_1
                        have e277_2 : (node (node p2327 p2327) (node (node (node v0 v0) (node v0 v0)) p2330)) = p1350 := by grind
                        subst e277_2
                        have e277_3 : (node v0 v0) = p2328 := by grind
                        subst e277_3
                        have e277_4 : (node (node p2327 p2327) (node (node (node v0 v0) (node v0 v0)) p2330)) = p2329 := by grind
                        subst e277_4
                        rw [op_c3 hm263 hm271 hm277]
                        show v0 = (op (op (node (node p2327 p2327) (node (node (node v0 v0) (node v0 v0)) p2330)) (node p2327 (node (node v0 v0) (node (node (node (node p2327 p2327) (node (node (node v0 v0) (node v0 v0)) p2330)) (node (node p2327 p2327) (node (node (node v0 v0) (node v0 v0)) p2330))) (node (node p2327 p2327) (node (node (node v0 v0) (node v0 v0)) p2330)))))) (node p2327 (node (node v0 v0) (node (node (node (node p2327 p2327) (node (node (node v0 v0) (node v0 v0)) p2330)) (node (node p2327 p2327) (node (node (node v0 v0) (node v0 v0)) p2330))) (node (node p2327 p2327) (node (node (node v0 v0) (node v0 v0)) p2330))))))
                        have hn278 : ¬ c1 (node (node p2327 p2327) (node (node (node v0 v0) (node v0 v0)) p2330)) (node p2327 (node (node v0 v0) (node (node (node (node p2327 p2327) (node (node (node v0 v0) (node v0 v0)) p2330)) (node (node p2327 p2327) (node (node (node v0 v0) (node v0 v0)) p2330))) (node (node p2327 p2327) (node (node (node v0 v0) (node v0 v0)) p2330))))) := by
                          intro h
                          obtain ⟨p2364, p2365, ea, eb⟩ := c1_elim h
                          have s1 := congrArg sz ea
                          have s2 := congrArg sz eb
                          first
                            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                            | grind [sz]
                        have hn279 : ¬ c2 (node (node p2327 p2327) (node (node (node v0 v0) (node v0 v0)) p2330)) (node p2327 (node (node v0 v0) (node (node (node (node p2327 p2327) (node (node (node v0 v0) (node v0 v0)) p2330)) (node (node p2327 p2327) (node (node (node v0 v0) (node v0 v0)) p2330))) (node (node p2327 p2327) (node (node (node v0 v0) (node v0 v0)) p2330))))) := by
                          intro h
                          obtain ⟨p2366, p2367, p2368, p2369, ea, eb⟩ := c2_elim h
                          have s1 := congrArg sz ea
                          have s2 := congrArg sz eb
                          first
                            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                            | grind [sz]
                        have hn280 : ¬ c3 (node (node p2327 p2327) (node (node (node v0 v0) (node v0 v0)) p2330)) (node p2327 (node (node v0 v0) (node (node (node (node p2327 p2327) (node (node (node v0 v0) (node v0 v0)) p2330)) (node (node p2327 p2327) (node (node (node v0 v0) (node v0 v0)) p2330))) (node (node p2327 p2327) (node (node (node v0 v0) (node v0 v0)) p2330))))) := by
                          intro h
                          obtain ⟨p2370, p2371, p2372, p2373, ea, eb⟩ := c3_elim h
                          have s1 := congrArg sz ea
                          have s2 := congrArg sz eb
                          first
                            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                            | grind [sz]
                        have hn281 : ¬ c4 (node (node p2327 p2327) (node (node (node v0 v0) (node v0 v0)) p2330)) (node p2327 (node (node v0 v0) (node (node (node (node p2327 p2327) (node (node (node v0 v0) (node v0 v0)) p2330)) (node (node p2327 p2327) (node (node (node v0 v0) (node v0 v0)) p2330))) (node (node p2327 p2327) (node (node (node v0 v0) (node v0 v0)) p2330))))) := by
                          intro h
                          obtain ⟨p2374, p2375, p2376, ea, eb⟩ := c4_elim h
                          have s1 := congrArg sz ea
                          have s2 := congrArg sz eb
                          first
                            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                            | grind [sz]
                        rw [op_free hn278 hn279 hn280 hn281]
                        show v0 = (op (node (node (node p2327 p2327) (node (node (node v0 v0) (node v0 v0)) p2330)) (node p2327 (node (node v0 v0) (node (node (node (node p2327 p2327) (node (node (node v0 v0) (node v0 v0)) p2330)) (node (node p2327 p2327) (node (node (node v0 v0) (node v0 v0)) p2330))) (node (node p2327 p2327) (node (node (node v0 v0) (node v0 v0)) p2330)))))) (node p2327 (node (node v0 v0) (node (node (node (node p2327 p2327) (node (node (node v0 v0) (node v0 v0)) p2330)) (node (node p2327 p2327) (node (node (node v0 v0) (node v0 v0)) p2330))) (node (node p2327 p2327) (node (node (node v0 v0) (node v0 v0)) p2330))))))
                        have hn282 : ¬ c1 (node (node (node p2327 p2327) (node (node (node v0 v0) (node v0 v0)) p2330)) (node p2327 (node (node v0 v0) (node (node (node (node p2327 p2327) (node (node (node v0 v0) (node v0 v0)) p2330)) (node (node p2327 p2327) (node (node (node v0 v0) (node v0 v0)) p2330))) (node (node p2327 p2327) (node (node (node v0 v0) (node v0 v0)) p2330)))))) (node p2327 (node (node v0 v0) (node (node (node (node p2327 p2327) (node (node (node v0 v0) (node v0 v0)) p2330)) (node (node p2327 p2327) (node (node (node v0 v0) (node v0 v0)) p2330))) (node (node p2327 p2327) (node (node (node v0 v0) (node v0 v0)) p2330))))) := by
                          intro h
                          obtain ⟨p2377, p2378, ea, eb⟩ := c1_elim h
                          have s1 := congrArg sz ea
                          have s2 := congrArg sz eb
                          first
                            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                            | grind [sz]
                        have hn283 : ¬ c2 (node (node (node p2327 p2327) (node (node (node v0 v0) (node v0 v0)) p2330)) (node p2327 (node (node v0 v0) (node (node (node (node p2327 p2327) (node (node (node v0 v0) (node v0 v0)) p2330)) (node (node p2327 p2327) (node (node (node v0 v0) (node v0 v0)) p2330))) (node (node p2327 p2327) (node (node (node v0 v0) (node v0 v0)) p2330)))))) (node p2327 (node (node v0 v0) (node (node (node (node p2327 p2327) (node (node (node v0 v0) (node v0 v0)) p2330)) (node (node p2327 p2327) (node (node (node v0 v0) (node v0 v0)) p2330))) (node (node p2327 p2327) (node (node (node v0 v0) (node v0 v0)) p2330))))) := by
                          intro h
                          obtain ⟨p2379, p2380, p2381, p2382, ea, eb⟩ := c2_elim h
                          have s1 := congrArg sz ea
                          have s2 := congrArg sz eb
                          first
                            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                            | grind [sz]
                        have hy284 : c3 (node (node (node p2327 p2327) (node (node (node v0 v0) (node v0 v0)) p2330)) (node p2327 (node (node v0 v0) (node (node (node (node p2327 p2327) (node (node (node v0 v0) (node v0 v0)) p2330)) (node (node p2327 p2327) (node (node (node v0 v0) (node v0 v0)) p2330))) (node (node p2327 p2327) (node (node (node v0 v0) (node v0 v0)) p2330)))))) (node p2327 (node (node v0 v0) (node (node (node (node p2327 p2327) (node (node (node v0 v0) (node v0 v0)) p2330)) (node (node p2327 p2327) (node (node (node v0 v0) (node v0 v0)) p2330))) (node (node p2327 p2327) (node (node (node v0 v0) (node v0 v0)) p2330))))) := c3_intro (node (node p2327 p2327) (node (node (node v0 v0) (node v0 v0)) p2330)) p2327 v0 (node (node (node v0 v0) (node v0 v0)) p2330)
                        rw [op_c3 hn282 hn283 hy284]
                        show v0 = v0
                        rfl
                      · by_cases hm285 : c4 v1 (node (node v0 v0) (node (node v2 p1350) v2))
                        · obtain ⟨p2387, p2388, p2389, ea285, eb285⟩ := c4_elim hm285
                          have e285_0 : (node (node (node (node v0 v0) (node (node v2 p1350) v2)) (node (node p2388 p2388) p2389)) (node (node v0 v0) (node (node v2 p1350) v2))) = v1 := by grind
                          subst e285_0
                          have e285_1 : (node (node v0 v0) (node (node v2 p1350) v2)) = p2387 := by grind
                          subst e285_1
                          rw [op_c4 hm263 hm271 hm277 hm285]
                          show v0 = (op (op p2388 (node (node (node (node v0 v0) (node (node v2 p1350) v2)) (node (node p2388 p2388) p2389)) (node (node v0 v0) (node (node v2 p1350) v2)))) (node (node (node (node v0 v0) (node (node v2 p1350) v2)) (node (node p2388 p2388) p2389)) (node (node v0 v0) (node (node v2 p1350) v2))))
                          have hn286 : ¬ c1 p2388 (node (node (node (node v0 v0) (node (node v2 p1350) v2)) (node (node p2388 p2388) p2389)) (node (node v0 v0) (node (node v2 p1350) v2))) := by
                            intro h
                            obtain ⟨p2426, p2427, ea, eb⟩ := c1_elim h
                            have s1 := congrArg sz ea
                            have s2 := congrArg sz eb
                            first
                              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                              | grind [sz]
                          have hn287 : ¬ c2 p2388 (node (node (node (node v0 v0) (node (node v2 p1350) v2)) (node (node p2388 p2388) p2389)) (node (node v0 v0) (node (node v2 p1350) v2))) := by
                            intro h
                            obtain ⟨p2428, p2429, p2430, p2431, ea, eb⟩ := c2_elim h
                            have s1 := congrArg sz ea
                            have s2 := congrArg sz eb
                            first
                              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                              | grind [sz]
                          have hn288 : ¬ c3 p2388 (node (node (node (node v0 v0) (node (node v2 p1350) v2)) (node (node p2388 p2388) p2389)) (node (node v0 v0) (node (node v2 p1350) v2))) := by
                            intro h
                            obtain ⟨p2432, p2433, p2434, p2435, ea, eb⟩ := c3_elim h
                            have s1 := congrArg sz ea
                            have s2 := congrArg sz eb
                            first
                              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                              | grind [sz]
                          have hn289 : ¬ c4 p2388 (node (node (node (node v0 v0) (node (node v2 p1350) v2)) (node (node p2388 p2388) p2389)) (node (node v0 v0) (node (node v2 p1350) v2))) := by
                            intro h
                            obtain ⟨p2436, p2437, p2438, ea, eb⟩ := c4_elim h
                            have s1 := congrArg sz ea
                            have s2 := congrArg sz eb
                            first
                              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                              | grind [sz]
                          rw [op_free hn286 hn287 hn288 hn289]
                          show v0 = (op (node p2388 (node (node (node (node v0 v0) (node (node v2 p1350) v2)) (node (node p2388 p2388) p2389)) (node (node v0 v0) (node (node v2 p1350) v2)))) (node (node (node (node v0 v0) (node (node v2 p1350) v2)) (node (node p2388 p2388) p2389)) (node (node v0 v0) (node (node v2 p1350) v2))))
                          have hn290 : ¬ c1 (node p2388 (node (node (node (node v0 v0) (node (node v2 p1350) v2)) (node (node p2388 p2388) p2389)) (node (node v0 v0) (node (node v2 p1350) v2)))) (node (node (node (node v0 v0) (node (node v2 p1350) v2)) (node (node p2388 p2388) p2389)) (node (node v0 v0) (node (node v2 p1350) v2))) := by
                            intro h
                            obtain ⟨p2439, p2440, ea, eb⟩ := c1_elim h
                            have s1 := congrArg sz ea
                            have s2 := congrArg sz eb
                            first
                              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                              | grind [sz]
                          have hy291 : c2 (node p2388 (node (node (node (node v0 v0) (node (node v2 p1350) v2)) (node (node p2388 p2388) p2389)) (node (node v0 v0) (node (node v2 p1350) v2)))) (node (node (node (node v0 v0) (node (node v2 p1350) v2)) (node (node p2388 p2388) p2389)) (node (node v0 v0) (node (node v2 p1350) v2))) := c2_intro p2388 v0 (node (node v2 p1350) v2) p2389
                          rw [op_c2 hn290 hy291]
                          show v0 = v0
                          rfl
                        · rw [op_free hm263 hm271 hm277 hm285]
                          show v0 = (op (op (node v1 (node (node v0 v0) (node (node v2 p1350) v2))) v1) v1)
                          have hn292 : ¬ c1 (node v1 (node (node v0 v0) (node (node v2 p1350) v2))) v1 := by
                            intro h
                            obtain ⟨p2445, p2446, ea, eb⟩ := c1_elim h
                            have s1 := congrArg sz ea
                            have s2 := congrArg sz eb
                            first
                              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                              | grind [sz]
                          have hn293 : ¬ c2 (node v1 (node (node v0 v0) (node (node v2 p1350) v2))) v1 := by
                            intro h
                            obtain ⟨p2447, p2448, p2449, p2450, ea, eb⟩ := c2_elim h
                            have s1 := congrArg sz ea
                            have s2 := congrArg sz eb
                            first
                              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                              | grind [sz]
                          have hn294 : ¬ c3 (node v1 (node (node v0 v0) (node (node v2 p1350) v2))) v1 := by
                            intro h
                            obtain ⟨p2451, p2452, p2453, p2454, ea, eb⟩ := c3_elim h
                            have s1 := congrArg sz ea
                            have s2 := congrArg sz eb
                            first
                              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                              | grind [sz]
                          have hn295 : ¬ c4 (node v1 (node (node v0 v0) (node (node v2 p1350) v2))) v1 := by
                            intro h
                            obtain ⟨p2455, p2456, p2457, ea, eb⟩ := c4_elim h
                            have s1 := congrArg sz ea
                            have s2 := congrArg sz eb
                            first
                              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                              | grind [sz]
                          rw [op_free hn292 hn293 hn294 hn295]
                          show v0 = (op (node (node v1 (node (node v0 v0) (node (node v2 p1350) v2))) v1) v1)
                          have hn296 : ¬ c1 (node (node v1 (node (node v0 v0) (node (node v2 p1350) v2))) v1) v1 := by
                            intro h
                            obtain ⟨p2458, p2459, ea, eb⟩ := c1_elim h
                            have s1 := congrArg sz ea
                            have s2 := congrArg sz eb
                            first
                              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                              | grind [sz]
                          have hn297 : ¬ c2 (node (node v1 (node (node v0 v0) (node (node v2 p1350) v2))) v1) v1 := by
                            intro h
                            obtain ⟨p2460, p2461, p2462, p2463, ea, eb⟩ := c2_elim h
                            have s1 := congrArg sz ea
                            have s2 := congrArg sz eb
                            first
                              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                              | grind [sz]
                          have hn298 : ¬ c3 (node (node v1 (node (node v0 v0) (node (node v2 p1350) v2))) v1) v1 := by
                            intro h
                            obtain ⟨p2464, p2465, p2466, p2467, ea, eb⟩ := c3_elim h
                            have s1 := congrArg sz ea
                            have s2 := congrArg sz eb
                            first
                              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                              | grind [sz]
                          have hy299 : c4 (node (node v1 (node (node v0 v0) (node (node v2 p1350) v2))) v1) v1 := c4_intro v1 v0 (node (node v2 p1350) v2)
                          rw [op_c4 hn296 hn297 hn298 hy299]
                          show v0 = v0
                          rfl
        · rw [op_free hm5 hm36 hm67 hm98]
          show v0 = (op (op (op v1 (op (node v0 v0) (op (op v2 (node v3 v2)) v2))) v1) v1)
          have hn300 : ¬ c1 v2 (node v3 v2) := by
            intro h
            obtain ⟨p2471, p2472, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn301 : ¬ c2 v2 (node v3 v2) := by
            intro h
            obtain ⟨p2473, p2474, p2475, p2476, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn302 : ¬ c3 v2 (node v3 v2) := by
            intro h
            obtain ⟨p2477, p2478, p2479, p2480, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn303 : ¬ c4 v2 (node v3 v2) := by
            intro h
            obtain ⟨p2481, p2482, p2483, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn300 hn301 hn302 hn303]
          show v0 = (op (op (op v1 (op (node v0 v0) (op (node v2 (node v3 v2)) v2))) v1) v1)
          have hn304 : ¬ c1 (node v2 (node v3 v2)) v2 := by
            intro h
            obtain ⟨p2484, p2485, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn305 : ¬ c2 (node v2 (node v3 v2)) v2 := by
            intro h
            obtain ⟨p2486, p2487, p2488, p2489, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn306 : ¬ c3 (node v2 (node v3 v2)) v2 := by
            intro h
            obtain ⟨p2490, p2491, p2492, p2493, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn307 : ¬ c4 (node v2 (node v3 v2)) v2 := by
            intro h
            obtain ⟨p2494, p2495, p2496, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn304 hn305 hn306 hn307]
          show v0 = (op (op (op v1 (op (node v0 v0) (node (node v2 (node v3 v2)) v2))) v1) v1)
          have hn308 : ¬ c1 (node v0 v0) (node (node v2 (node v3 v2)) v2) := by
            intro h
            obtain ⟨p2497, p2498, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn309 : ¬ c2 (node v0 v0) (node (node v2 (node v3 v2)) v2) := by
            intro h
            obtain ⟨p2499, p2500, p2501, p2502, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn310 : ¬ c3 (node v0 v0) (node (node v2 (node v3 v2)) v2) := by
            intro h
            obtain ⟨p2503, p2504, p2505, p2506, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn311 : ¬ c4 (node v0 v0) (node (node v2 (node v3 v2)) v2) := by
            intro h
            obtain ⟨p2507, p2508, p2509, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn308 hn309 hn310 hn311]
          show v0 = (op (op (op v1 (node (node v0 v0) (node (node v2 (node v3 v2)) v2))) v1) v1)
          have hn312 : ¬ c1 v1 (node (node v0 v0) (node (node v2 (node v3 v2)) v2)) := by
            intro h
            obtain ⟨p2510, p2511, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn313 : ¬ c2 v1 (node (node v0 v0) (node (node v2 (node v3 v2)) v2)) := by
            intro h
            obtain ⟨p2512, p2513, p2514, p2515, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn314 : ¬ c3 v1 (node (node v0 v0) (node (node v2 (node v3 v2)) v2)) := by
            intro h
            obtain ⟨p2516, p2517, p2518, p2519, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          by_cases hm315 : c4 v1 (node (node v0 v0) (node (node v2 (node v3 v2)) v2))
          · obtain ⟨p2520, p2521, p2522, ea315, eb315⟩ := c4_elim hm315
            have e315_0 : (node (node (node (node v0 v0) (node (node v2 (node v3 v2)) v2)) (node (node p2521 p2521) p2522)) (node (node v0 v0) (node (node v2 (node v3 v2)) v2))) = v1 := by grind
            subst e315_0
            have e315_1 : (node (node v0 v0) (node (node v2 (node v3 v2)) v2)) = p2520 := by grind
            subst e315_1
            rw [op_c4 hn312 hn313 hn314 hm315]
            show v0 = (op (op p2521 (node (node (node (node v0 v0) (node (node v2 (node v3 v2)) v2)) (node (node p2521 p2521) p2522)) (node (node v0 v0) (node (node v2 (node v3 v2)) v2)))) (node (node (node (node v0 v0) (node (node v2 (node v3 v2)) v2)) (node (node p2521 p2521) p2522)) (node (node v0 v0) (node (node v2 (node v3 v2)) v2))))
            have hn316 : ¬ c1 p2521 (node (node (node (node v0 v0) (node (node v2 (node v3 v2)) v2)) (node (node p2521 p2521) p2522)) (node (node v0 v0) (node (node v2 (node v3 v2)) v2))) := by
              intro h
              obtain ⟨p2539, p2540, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn317 : ¬ c2 p2521 (node (node (node (node v0 v0) (node (node v2 (node v3 v2)) v2)) (node (node p2521 p2521) p2522)) (node (node v0 v0) (node (node v2 (node v3 v2)) v2))) := by
              intro h
              obtain ⟨p2541, p2542, p2543, p2544, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn318 : ¬ c3 p2521 (node (node (node (node v0 v0) (node (node v2 (node v3 v2)) v2)) (node (node p2521 p2521) p2522)) (node (node v0 v0) (node (node v2 (node v3 v2)) v2))) := by
              intro h
              obtain ⟨p2545, p2546, p2547, p2548, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn319 : ¬ c4 p2521 (node (node (node (node v0 v0) (node (node v2 (node v3 v2)) v2)) (node (node p2521 p2521) p2522)) (node (node v0 v0) (node (node v2 (node v3 v2)) v2))) := by
              intro h
              obtain ⟨p2549, p2550, p2551, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn316 hn317 hn318 hn319]
            show v0 = (op (node p2521 (node (node (node (node v0 v0) (node (node v2 (node v3 v2)) v2)) (node (node p2521 p2521) p2522)) (node (node v0 v0) (node (node v2 (node v3 v2)) v2)))) (node (node (node (node v0 v0) (node (node v2 (node v3 v2)) v2)) (node (node p2521 p2521) p2522)) (node (node v0 v0) (node (node v2 (node v3 v2)) v2))))
            have hn320 : ¬ c1 (node p2521 (node (node (node (node v0 v0) (node (node v2 (node v3 v2)) v2)) (node (node p2521 p2521) p2522)) (node (node v0 v0) (node (node v2 (node v3 v2)) v2)))) (node (node (node (node v0 v0) (node (node v2 (node v3 v2)) v2)) (node (node p2521 p2521) p2522)) (node (node v0 v0) (node (node v2 (node v3 v2)) v2))) := by
              intro h
              obtain ⟨p2552, p2553, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hy321 : c2 (node p2521 (node (node (node (node v0 v0) (node (node v2 (node v3 v2)) v2)) (node (node p2521 p2521) p2522)) (node (node v0 v0) (node (node v2 (node v3 v2)) v2)))) (node (node (node (node v0 v0) (node (node v2 (node v3 v2)) v2)) (node (node p2521 p2521) p2522)) (node (node v0 v0) (node (node v2 (node v3 v2)) v2))) := c2_intro p2521 v0 (node (node v2 (node v3 v2)) v2) p2522
            rw [op_c2 hn320 hy321]
            show v0 = v0
            rfl
          · rw [op_free hn312 hn313 hn314 hm315]
            show v0 = (op (op (node v1 (node (node v0 v0) (node (node v2 (node v3 v2)) v2))) v1) v1)
            have hn322 : ¬ c1 (node v1 (node (node v0 v0) (node (node v2 (node v3 v2)) v2))) v1 := by
              intro h
              obtain ⟨p2558, p2559, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn323 : ¬ c2 (node v1 (node (node v0 v0) (node (node v2 (node v3 v2)) v2))) v1 := by
              intro h
              obtain ⟨p2560, p2561, p2562, p2563, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn324 : ¬ c3 (node v1 (node (node v0 v0) (node (node v2 (node v3 v2)) v2))) v1 := by
              intro h
              obtain ⟨p2564, p2565, p2566, p2567, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn325 : ¬ c4 (node v1 (node (node v0 v0) (node (node v2 (node v3 v2)) v2))) v1 := by
              intro h
              obtain ⟨p2568, p2569, p2570, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn322 hn323 hn324 hn325]
            show v0 = (op (node (node v1 (node (node v0 v0) (node (node v2 (node v3 v2)) v2))) v1) v1)
            have hn326 : ¬ c1 (node (node v1 (node (node v0 v0) (node (node v2 (node v3 v2)) v2))) v1) v1 := by
              intro h
              obtain ⟨p2571, p2572, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn327 : ¬ c2 (node (node v1 (node (node v0 v0) (node (node v2 (node v3 v2)) v2))) v1) v1 := by
              intro h
              obtain ⟨p2573, p2574, p2575, p2576, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn328 : ¬ c3 (node (node v1 (node (node v0 v0) (node (node v2 (node v3 v2)) v2))) v1) v1 := by
              intro h
              obtain ⟨p2577, p2578, p2579, p2580, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hy329 : c4 (node (node v1 (node (node v0 v0) (node (node v2 (node v3 v2)) v2))) v1) v1 := c4_intro v1 v0 (node (node v2 (node v3 v2)) v2)
            rw [op_c4 hn326 hn327 hn328 hy329]
            show v0 = v0
            rfl

end MDLab.TermModel.A2593c9e0cb

#print axioms MDLab.TermModel.A2593c9e0cb.law
