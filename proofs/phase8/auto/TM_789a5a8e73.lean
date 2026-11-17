/-!
# A term model for  x = (y*z)*(x*(z*(z*(z*z))))  (2 rules)

Written by p8/leanmodel9.py from the exact completion (p8/kb9.py) of the law.  Carrier: all binary trees;
product: the first rule whose left side the pair matches, else the node.  Core Lean 4, no imports.
-/

namespace MDLab.TermModel.A789a5a8e73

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

/-- rule 1:  (node X0 X1) * (node X2 (node X1 (node X1 (node X1 X1))))  ->  X2 -/
def c1 (a b : Tr) : Prop := a = (node (l a) (r a)) ∧ b = (node (l b) (node (r a) (node (r a) (node (r a) (r a)))))

instance (a b : Tr) : Decidable (c1 a b) := by unfold c1; exact inferInstance

theorem c1_elim {a b : Tr} (h : c1 a b) : ∃ X0 X1 X2, a = (node X0 X1) ∧ b = (node X2 (node X1 (node X1 (node X1 X1)))) :=
  ⟨(l a), (r a), (l b), h.1, h.2⟩

theorem c1_intro (X0 X1 X2 : Tr) : c1 (node X0 X1) (node X2 (node X1 (node X1 (node X1 X1)))) := by
  simp [c1, l, r]

/-- rule 2:  X0 * (node X1 (node (node X0 (node X2 (node X2 (node X2 X2)))) (node (node X0 (node X2 (node X2 (node X2 X2)))) (node (node X0 (node X2 (node X2 (node X2 X2)))) (node X0 (node X2 (node X2 (node X2 X2))))))))  ->  X1 -/
def c2 (a b : Tr) : Prop := b = (node (l b) (node (node a (node (l (r (l (r b)))) (node (l (r (l (r b)))) (node (l (r (l (r b)))) (l (r (l (r b)))))))) (node (node a (node (l (r (l (r b)))) (node (l (r (l (r b)))) (node (l (r (l (r b)))) (l (r (l (r b)))))))) (node (node a (node (l (r (l (r b)))) (node (l (r (l (r b)))) (node (l (r (l (r b)))) (l (r (l (r b)))))))) (node a (node (l (r (l (r b)))) (node (l (r (l (r b)))) (node (l (r (l (r b)))) (l (r (l (r b))))))))))))

instance (a b : Tr) : Decidable (c2 a b) := by unfold c2; exact inferInstance

theorem c2_elim {a b : Tr} (h : c2 a b) : ∃ X0 X1 X2, a = X0 ∧ b = (node X1 (node (node X0 (node X2 (node X2 (node X2 X2)))) (node (node X0 (node X2 (node X2 (node X2 X2)))) (node (node X0 (node X2 (node X2 (node X2 X2)))) (node X0 (node X2 (node X2 (node X2 X2)))))))) :=
  ⟨a, (l b), (l (r (l (r b)))), rfl, h⟩

theorem c2_intro (X0 X1 X2 : Tr) : c2 X0 (node X1 (node (node X0 (node X2 (node X2 (node X2 X2)))) (node (node X0 (node X2 (node X2 (node X2 X2)))) (node (node X0 (node X2 (node X2 (node X2 X2)))) (node X0 (node X2 (node X2 (node X2 X2)))))))) := by
  simp [c2, l, r]

def op (a b : Tr) : Tr := if c1 a b then (l b) else if c2 a b then (l b) else node a b

theorem op_free {a b : Tr} (h1 : ¬ c1 a b) (h2 : ¬ c2 a b) : op a b = node a b := by
  simp [op, h1, h2]

theorem op_c1 {a b : Tr} (h1 : c1 a b) : op a b = (l b) := by
  simp [op, h1]

theorem op_c2 {a b : Tr} (h1 : ¬ c1 a b) (h2 : c2 a b) : op a b = (l b) := by
  simp [op, h1, h2]

theorem law (v0 v1 v2 : Tr) : v0 = (op (op v1 v2) (op v0 (op v2 (op v2 (op v2 v2))))) := by
  by_cases hm1 : c1 v1 v2
  · obtain ⟨p1000, p1001, p1002, ea1, eb1⟩ := c1_elim hm1
    have e1_0 : (node p1000 p1001) = v1 := by grind
    subst e1_0
    have e1_1 : (node p1002 (node p1001 (node p1001 (node p1001 p1001)))) = v2 := by grind
    subst e1_1
    rw [op_c1 hm1]
    show v0 = (op p1002 (op v0 (op (node p1002 (node p1001 (node p1001 (node p1001 p1001)))) (op (node p1002 (node p1001 (node p1001 (node p1001 p1001)))) (op (node p1002 (node p1001 (node p1001 (node p1001 p1001)))) (node p1002 (node p1001 (node p1001 (node p1001 p1001)))))))))
    have hn2 : ¬ c1 (node p1002 (node p1001 (node p1001 (node p1001 p1001)))) (node p1002 (node p1001 (node p1001 (node p1001 p1001)))) := by
      intro h
      obtain ⟨p1006, p1007, p1008, ea, eb⟩ := c1_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      grind [sz]
    have hn3 : ¬ c2 (node p1002 (node p1001 (node p1001 (node p1001 p1001)))) (node p1002 (node p1001 (node p1001 (node p1001 p1001)))) := by
      intro h
      obtain ⟨p1009, p1010, p1011, ea, eb⟩ := c2_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      grind [sz]
    rw [op_free hn2 hn3]
    show v0 = (op p1002 (op v0 (op (node p1002 (node p1001 (node p1001 (node p1001 p1001)))) (op (node p1002 (node p1001 (node p1001 (node p1001 p1001)))) (node (node p1002 (node p1001 (node p1001 (node p1001 p1001)))) (node p1002 (node p1001 (node p1001 (node p1001 p1001)))))))))
    have hn4 : ¬ c1 (node p1002 (node p1001 (node p1001 (node p1001 p1001)))) (node (node p1002 (node p1001 (node p1001 (node p1001 p1001)))) (node p1002 (node p1001 (node p1001 (node p1001 p1001))))) := by
      intro h
      obtain ⟨p1012, p1013, p1014, ea, eb⟩ := c1_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      grind [sz]
    have hn5 : ¬ c2 (node p1002 (node p1001 (node p1001 (node p1001 p1001)))) (node (node p1002 (node p1001 (node p1001 (node p1001 p1001)))) (node p1002 (node p1001 (node p1001 (node p1001 p1001))))) := by
      intro h
      obtain ⟨p1015, p1016, p1017, ea, eb⟩ := c2_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      grind [sz]
    rw [op_free hn4 hn5]
    show v0 = (op p1002 (op v0 (op (node p1002 (node p1001 (node p1001 (node p1001 p1001)))) (node (node p1002 (node p1001 (node p1001 (node p1001 p1001)))) (node (node p1002 (node p1001 (node p1001 (node p1001 p1001)))) (node p1002 (node p1001 (node p1001 (node p1001 p1001)))))))))
    have hn6 : ¬ c1 (node p1002 (node p1001 (node p1001 (node p1001 p1001)))) (node (node p1002 (node p1001 (node p1001 (node p1001 p1001)))) (node (node p1002 (node p1001 (node p1001 (node p1001 p1001)))) (node p1002 (node p1001 (node p1001 (node p1001 p1001)))))) := by
      intro h
      obtain ⟨p1018, p1019, p1020, ea, eb⟩ := c1_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      grind [sz]
    have hn7 : ¬ c2 (node p1002 (node p1001 (node p1001 (node p1001 p1001)))) (node (node p1002 (node p1001 (node p1001 (node p1001 p1001)))) (node (node p1002 (node p1001 (node p1001 (node p1001 p1001)))) (node p1002 (node p1001 (node p1001 (node p1001 p1001)))))) := by
      intro h
      obtain ⟨p1021, p1022, p1023, ea, eb⟩ := c2_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      grind [sz]
    rw [op_free hn6 hn7]
    show v0 = (op p1002 (op v0 (node (node p1002 (node p1001 (node p1001 (node p1001 p1001)))) (node (node p1002 (node p1001 (node p1001 (node p1001 p1001)))) (node (node p1002 (node p1001 (node p1001 (node p1001 p1001)))) (node p1002 (node p1001 (node p1001 (node p1001 p1001)))))))))
    have hn8 : ¬ c1 v0 (node (node p1002 (node p1001 (node p1001 (node p1001 p1001)))) (node (node p1002 (node p1001 (node p1001 (node p1001 p1001)))) (node (node p1002 (node p1001 (node p1001 (node p1001 p1001)))) (node p1002 (node p1001 (node p1001 (node p1001 p1001))))))) := by
      intro h
      obtain ⟨p1024, p1025, p1026, ea, eb⟩ := c1_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      grind [sz]
    have hn9 : ¬ c2 v0 (node (node p1002 (node p1001 (node p1001 (node p1001 p1001)))) (node (node p1002 (node p1001 (node p1001 (node p1001 p1001)))) (node (node p1002 (node p1001 (node p1001 (node p1001 p1001)))) (node p1002 (node p1001 (node p1001 (node p1001 p1001))))))) := by
      intro h
      obtain ⟨p1027, p1028, p1029, ea, eb⟩ := c2_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      grind [sz]
    rw [op_free hn8 hn9]
    show v0 = (op p1002 (node v0 (node (node p1002 (node p1001 (node p1001 (node p1001 p1001)))) (node (node p1002 (node p1001 (node p1001 (node p1001 p1001)))) (node (node p1002 (node p1001 (node p1001 (node p1001 p1001)))) (node p1002 (node p1001 (node p1001 (node p1001 p1001)))))))))
    have hn10 : ¬ c1 p1002 (node v0 (node (node p1002 (node p1001 (node p1001 (node p1001 p1001)))) (node (node p1002 (node p1001 (node p1001 (node p1001 p1001)))) (node (node p1002 (node p1001 (node p1001 (node p1001 p1001)))) (node p1002 (node p1001 (node p1001 (node p1001 p1001)))))))) := by
      intro h
      obtain ⟨p1030, p1031, p1032, ea, eb⟩ := c1_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      grind [sz]
    have hy11 : c2 p1002 (node v0 (node (node p1002 (node p1001 (node p1001 (node p1001 p1001)))) (node (node p1002 (node p1001 (node p1001 (node p1001 p1001)))) (node (node p1002 (node p1001 (node p1001 (node p1001 p1001)))) (node p1002 (node p1001 (node p1001 (node p1001 p1001)))))))) := c2_intro p1002 v0 p1001
    rw [op_c2 hn10 hy11]
    show v0 = v0
    rfl
  · by_cases hm12 : c2 v1 v2
    · obtain ⟨p1036, p1037, p1038, ea12, eb12⟩ := c2_elim hm12
      have e12_0 : (node p1037 (node (node v1 (node p1038 (node p1038 (node p1038 p1038)))) (node (node v1 (node p1038 (node p1038 (node p1038 p1038)))) (node (node v1 (node p1038 (node p1038 (node p1038 p1038)))) (node v1 (node p1038 (node p1038 (node p1038 p1038)))))))) = v2 := by grind
      subst e12_0
      have e12_1 : v1 = p1036 := by grind
      subst e12_1
      rw [op_c2 hm1 hm12]
      show v0 = (op p1037 (op v0 (op (node p1037 (node (node v1 (node p1038 (node p1038 (node p1038 p1038)))) (node (node v1 (node p1038 (node p1038 (node p1038 p1038)))) (node (node v1 (node p1038 (node p1038 (node p1038 p1038)))) (node v1 (node p1038 (node p1038 (node p1038 p1038)))))))) (op (node p1037 (node (node v1 (node p1038 (node p1038 (node p1038 p1038)))) (node (node v1 (node p1038 (node p1038 (node p1038 p1038)))) (node (node v1 (node p1038 (node p1038 (node p1038 p1038)))) (node v1 (node p1038 (node p1038 (node p1038 p1038)))))))) (op (node p1037 (node (node v1 (node p1038 (node p1038 (node p1038 p1038)))) (node (node v1 (node p1038 (node p1038 (node p1038 p1038)))) (node (node v1 (node p1038 (node p1038 (node p1038 p1038)))) (node v1 (node p1038 (node p1038 (node p1038 p1038)))))))) (node p1037 (node (node v1 (node p1038 (node p1038 (node p1038 p1038)))) (node (node v1 (node p1038 (node p1038 (node p1038 p1038)))) (node (node v1 (node p1038 (node p1038 (node p1038 p1038)))) (node v1 (node p1038 (node p1038 (node p1038 p1038)))))))))))))
      have hn13 : ¬ c1 (node p1037 (node (node v1 (node p1038 (node p1038 (node p1038 p1038)))) (node (node v1 (node p1038 (node p1038 (node p1038 p1038)))) (node (node v1 (node p1038 (node p1038 (node p1038 p1038)))) (node v1 (node p1038 (node p1038 (node p1038 p1038)))))))) (node p1037 (node (node v1 (node p1038 (node p1038 (node p1038 p1038)))) (node (node v1 (node p1038 (node p1038 (node p1038 p1038)))) (node (node v1 (node p1038 (node p1038 (node p1038 p1038)))) (node v1 (node p1038 (node p1038 (node p1038 p1038)))))))) := by
        intro h
        obtain ⟨p1045, p1046, p1047, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        grind [sz]
      have hn14 : ¬ c2 (node p1037 (node (node v1 (node p1038 (node p1038 (node p1038 p1038)))) (node (node v1 (node p1038 (node p1038 (node p1038 p1038)))) (node (node v1 (node p1038 (node p1038 (node p1038 p1038)))) (node v1 (node p1038 (node p1038 (node p1038 p1038)))))))) (node p1037 (node (node v1 (node p1038 (node p1038 (node p1038 p1038)))) (node (node v1 (node p1038 (node p1038 (node p1038 p1038)))) (node (node v1 (node p1038 (node p1038 (node p1038 p1038)))) (node v1 (node p1038 (node p1038 (node p1038 p1038)))))))) := by
        intro h
        obtain ⟨p1048, p1049, p1050, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        grind [sz]
      rw [op_free hn13 hn14]
      show v0 = (op p1037 (op v0 (op (node p1037 (node (node v1 (node p1038 (node p1038 (node p1038 p1038)))) (node (node v1 (node p1038 (node p1038 (node p1038 p1038)))) (node (node v1 (node p1038 (node p1038 (node p1038 p1038)))) (node v1 (node p1038 (node p1038 (node p1038 p1038)))))))) (op (node p1037 (node (node v1 (node p1038 (node p1038 (node p1038 p1038)))) (node (node v1 (node p1038 (node p1038 (node p1038 p1038)))) (node (node v1 (node p1038 (node p1038 (node p1038 p1038)))) (node v1 (node p1038 (node p1038 (node p1038 p1038)))))))) (node (node p1037 (node (node v1 (node p1038 (node p1038 (node p1038 p1038)))) (node (node v1 (node p1038 (node p1038 (node p1038 p1038)))) (node (node v1 (node p1038 (node p1038 (node p1038 p1038)))) (node v1 (node p1038 (node p1038 (node p1038 p1038)))))))) (node p1037 (node (node v1 (node p1038 (node p1038 (node p1038 p1038)))) (node (node v1 (node p1038 (node p1038 (node p1038 p1038)))) (node (node v1 (node p1038 (node p1038 (node p1038 p1038)))) (node v1 (node p1038 (node p1038 (node p1038 p1038)))))))))))))
      have hn15 : ¬ c1 (node p1037 (node (node v1 (node p1038 (node p1038 (node p1038 p1038)))) (node (node v1 (node p1038 (node p1038 (node p1038 p1038)))) (node (node v1 (node p1038 (node p1038 (node p1038 p1038)))) (node v1 (node p1038 (node p1038 (node p1038 p1038)))))))) (node (node p1037 (node (node v1 (node p1038 (node p1038 (node p1038 p1038)))) (node (node v1 (node p1038 (node p1038 (node p1038 p1038)))) (node (node v1 (node p1038 (node p1038 (node p1038 p1038)))) (node v1 (node p1038 (node p1038 (node p1038 p1038)))))))) (node p1037 (node (node v1 (node p1038 (node p1038 (node p1038 p1038)))) (node (node v1 (node p1038 (node p1038 (node p1038 p1038)))) (node (node v1 (node p1038 (node p1038 (node p1038 p1038)))) (node v1 (node p1038 (node p1038 (node p1038 p1038))))))))) := by
        intro h
        obtain ⟨p1051, p1052, p1053, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        grind [sz]
      have hn16 : ¬ c2 (node p1037 (node (node v1 (node p1038 (node p1038 (node p1038 p1038)))) (node (node v1 (node p1038 (node p1038 (node p1038 p1038)))) (node (node v1 (node p1038 (node p1038 (node p1038 p1038)))) (node v1 (node p1038 (node p1038 (node p1038 p1038)))))))) (node (node p1037 (node (node v1 (node p1038 (node p1038 (node p1038 p1038)))) (node (node v1 (node p1038 (node p1038 (node p1038 p1038)))) (node (node v1 (node p1038 (node p1038 (node p1038 p1038)))) (node v1 (node p1038 (node p1038 (node p1038 p1038)))))))) (node p1037 (node (node v1 (node p1038 (node p1038 (node p1038 p1038)))) (node (node v1 (node p1038 (node p1038 (node p1038 p1038)))) (node (node v1 (node p1038 (node p1038 (node p1038 p1038)))) (node v1 (node p1038 (node p1038 (node p1038 p1038))))))))) := by
        intro h
        obtain ⟨p1054, p1055, p1056, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        grind [sz]
      rw [op_free hn15 hn16]
      show v0 = (op p1037 (op v0 (op (node p1037 (node (node v1 (node p1038 (node p1038 (node p1038 p1038)))) (node (node v1 (node p1038 (node p1038 (node p1038 p1038)))) (node (node v1 (node p1038 (node p1038 (node p1038 p1038)))) (node v1 (node p1038 (node p1038 (node p1038 p1038)))))))) (node (node p1037 (node (node v1 (node p1038 (node p1038 (node p1038 p1038)))) (node (node v1 (node p1038 (node p1038 (node p1038 p1038)))) (node (node v1 (node p1038 (node p1038 (node p1038 p1038)))) (node v1 (node p1038 (node p1038 (node p1038 p1038)))))))) (node (node p1037 (node (node v1 (node p1038 (node p1038 (node p1038 p1038)))) (node (node v1 (node p1038 (node p1038 (node p1038 p1038)))) (node (node v1 (node p1038 (node p1038 (node p1038 p1038)))) (node v1 (node p1038 (node p1038 (node p1038 p1038)))))))) (node p1037 (node (node v1 (node p1038 (node p1038 (node p1038 p1038)))) (node (node v1 (node p1038 (node p1038 (node p1038 p1038)))) (node (node v1 (node p1038 (node p1038 (node p1038 p1038)))) (node v1 (node p1038 (node p1038 (node p1038 p1038)))))))))))))
      have hn17 : ¬ c1 (node p1037 (node (node v1 (node p1038 (node p1038 (node p1038 p1038)))) (node (node v1 (node p1038 (node p1038 (node p1038 p1038)))) (node (node v1 (node p1038 (node p1038 (node p1038 p1038)))) (node v1 (node p1038 (node p1038 (node p1038 p1038)))))))) (node (node p1037 (node (node v1 (node p1038 (node p1038 (node p1038 p1038)))) (node (node v1 (node p1038 (node p1038 (node p1038 p1038)))) (node (node v1 (node p1038 (node p1038 (node p1038 p1038)))) (node v1 (node p1038 (node p1038 (node p1038 p1038)))))))) (node (node p1037 (node (node v1 (node p1038 (node p1038 (node p1038 p1038)))) (node (node v1 (node p1038 (node p1038 (node p1038 p1038)))) (node (node v1 (node p1038 (node p1038 (node p1038 p1038)))) (node v1 (node p1038 (node p1038 (node p1038 p1038)))))))) (node p1037 (node (node v1 (node p1038 (node p1038 (node p1038 p1038)))) (node (node v1 (node p1038 (node p1038 (node p1038 p1038)))) (node (node v1 (node p1038 (node p1038 (node p1038 p1038)))) (node v1 (node p1038 (node p1038 (node p1038 p1038)))))))))) := by
        intro h
        obtain ⟨p1057, p1058, p1059, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        grind [sz]
      have hn18 : ¬ c2 (node p1037 (node (node v1 (node p1038 (node p1038 (node p1038 p1038)))) (node (node v1 (node p1038 (node p1038 (node p1038 p1038)))) (node (node v1 (node p1038 (node p1038 (node p1038 p1038)))) (node v1 (node p1038 (node p1038 (node p1038 p1038)))))))) (node (node p1037 (node (node v1 (node p1038 (node p1038 (node p1038 p1038)))) (node (node v1 (node p1038 (node p1038 (node p1038 p1038)))) (node (node v1 (node p1038 (node p1038 (node p1038 p1038)))) (node v1 (node p1038 (node p1038 (node p1038 p1038)))))))) (node (node p1037 (node (node v1 (node p1038 (node p1038 (node p1038 p1038)))) (node (node v1 (node p1038 (node p1038 (node p1038 p1038)))) (node (node v1 (node p1038 (node p1038 (node p1038 p1038)))) (node v1 (node p1038 (node p1038 (node p1038 p1038)))))))) (node p1037 (node (node v1 (node p1038 (node p1038 (node p1038 p1038)))) (node (node v1 (node p1038 (node p1038 (node p1038 p1038)))) (node (node v1 (node p1038 (node p1038 (node p1038 p1038)))) (node v1 (node p1038 (node p1038 (node p1038 p1038)))))))))) := by
        intro h
        obtain ⟨p1060, p1061, p1062, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        grind [sz]
      rw [op_free hn17 hn18]
      show v0 = (op p1037 (op v0 (node (node p1037 (node (node v1 (node p1038 (node p1038 (node p1038 p1038)))) (node (node v1 (node p1038 (node p1038 (node p1038 p1038)))) (node (node v1 (node p1038 (node p1038 (node p1038 p1038)))) (node v1 (node p1038 (node p1038 (node p1038 p1038)))))))) (node (node p1037 (node (node v1 (node p1038 (node p1038 (node p1038 p1038)))) (node (node v1 (node p1038 (node p1038 (node p1038 p1038)))) (node (node v1 (node p1038 (node p1038 (node p1038 p1038)))) (node v1 (node p1038 (node p1038 (node p1038 p1038)))))))) (node (node p1037 (node (node v1 (node p1038 (node p1038 (node p1038 p1038)))) (node (node v1 (node p1038 (node p1038 (node p1038 p1038)))) (node (node v1 (node p1038 (node p1038 (node p1038 p1038)))) (node v1 (node p1038 (node p1038 (node p1038 p1038)))))))) (node p1037 (node (node v1 (node p1038 (node p1038 (node p1038 p1038)))) (node (node v1 (node p1038 (node p1038 (node p1038 p1038)))) (node (node v1 (node p1038 (node p1038 (node p1038 p1038)))) (node v1 (node p1038 (node p1038 (node p1038 p1038)))))))))))))
      have hn19 : ¬ c1 v0 (node (node p1037 (node (node v1 (node p1038 (node p1038 (node p1038 p1038)))) (node (node v1 (node p1038 (node p1038 (node p1038 p1038)))) (node (node v1 (node p1038 (node p1038 (node p1038 p1038)))) (node v1 (node p1038 (node p1038 (node p1038 p1038)))))))) (node (node p1037 (node (node v1 (node p1038 (node p1038 (node p1038 p1038)))) (node (node v1 (node p1038 (node p1038 (node p1038 p1038)))) (node (node v1 (node p1038 (node p1038 (node p1038 p1038)))) (node v1 (node p1038 (node p1038 (node p1038 p1038)))))))) (node (node p1037 (node (node v1 (node p1038 (node p1038 (node p1038 p1038)))) (node (node v1 (node p1038 (node p1038 (node p1038 p1038)))) (node (node v1 (node p1038 (node p1038 (node p1038 p1038)))) (node v1 (node p1038 (node p1038 (node p1038 p1038)))))))) (node p1037 (node (node v1 (node p1038 (node p1038 (node p1038 p1038)))) (node (node v1 (node p1038 (node p1038 (node p1038 p1038)))) (node (node v1 (node p1038 (node p1038 (node p1038 p1038)))) (node v1 (node p1038 (node p1038 (node p1038 p1038))))))))))) := by
        intro h
        obtain ⟨p1063, p1064, p1065, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        grind [sz]
      have hn20 : ¬ c2 v0 (node (node p1037 (node (node v1 (node p1038 (node p1038 (node p1038 p1038)))) (node (node v1 (node p1038 (node p1038 (node p1038 p1038)))) (node (node v1 (node p1038 (node p1038 (node p1038 p1038)))) (node v1 (node p1038 (node p1038 (node p1038 p1038)))))))) (node (node p1037 (node (node v1 (node p1038 (node p1038 (node p1038 p1038)))) (node (node v1 (node p1038 (node p1038 (node p1038 p1038)))) (node (node v1 (node p1038 (node p1038 (node p1038 p1038)))) (node v1 (node p1038 (node p1038 (node p1038 p1038)))))))) (node (node p1037 (node (node v1 (node p1038 (node p1038 (node p1038 p1038)))) (node (node v1 (node p1038 (node p1038 (node p1038 p1038)))) (node (node v1 (node p1038 (node p1038 (node p1038 p1038)))) (node v1 (node p1038 (node p1038 (node p1038 p1038)))))))) (node p1037 (node (node v1 (node p1038 (node p1038 (node p1038 p1038)))) (node (node v1 (node p1038 (node p1038 (node p1038 p1038)))) (node (node v1 (node p1038 (node p1038 (node p1038 p1038)))) (node v1 (node p1038 (node p1038 (node p1038 p1038))))))))))) := by
        intro h
        obtain ⟨p1066, p1067, p1068, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        grind [sz]
      rw [op_free hn19 hn20]
      show v0 = (op p1037 (node v0 (node (node p1037 (node (node v1 (node p1038 (node p1038 (node p1038 p1038)))) (node (node v1 (node p1038 (node p1038 (node p1038 p1038)))) (node (node v1 (node p1038 (node p1038 (node p1038 p1038)))) (node v1 (node p1038 (node p1038 (node p1038 p1038)))))))) (node (node p1037 (node (node v1 (node p1038 (node p1038 (node p1038 p1038)))) (node (node v1 (node p1038 (node p1038 (node p1038 p1038)))) (node (node v1 (node p1038 (node p1038 (node p1038 p1038)))) (node v1 (node p1038 (node p1038 (node p1038 p1038)))))))) (node (node p1037 (node (node v1 (node p1038 (node p1038 (node p1038 p1038)))) (node (node v1 (node p1038 (node p1038 (node p1038 p1038)))) (node (node v1 (node p1038 (node p1038 (node p1038 p1038)))) (node v1 (node p1038 (node p1038 (node p1038 p1038)))))))) (node p1037 (node (node v1 (node p1038 (node p1038 (node p1038 p1038)))) (node (node v1 (node p1038 (node p1038 (node p1038 p1038)))) (node (node v1 (node p1038 (node p1038 (node p1038 p1038)))) (node v1 (node p1038 (node p1038 (node p1038 p1038)))))))))))))
      have hn21 : ¬ c1 p1037 (node v0 (node (node p1037 (node (node v1 (node p1038 (node p1038 (node p1038 p1038)))) (node (node v1 (node p1038 (node p1038 (node p1038 p1038)))) (node (node v1 (node p1038 (node p1038 (node p1038 p1038)))) (node v1 (node p1038 (node p1038 (node p1038 p1038)))))))) (node (node p1037 (node (node v1 (node p1038 (node p1038 (node p1038 p1038)))) (node (node v1 (node p1038 (node p1038 (node p1038 p1038)))) (node (node v1 (node p1038 (node p1038 (node p1038 p1038)))) (node v1 (node p1038 (node p1038 (node p1038 p1038)))))))) (node (node p1037 (node (node v1 (node p1038 (node p1038 (node p1038 p1038)))) (node (node v1 (node p1038 (node p1038 (node p1038 p1038)))) (node (node v1 (node p1038 (node p1038 (node p1038 p1038)))) (node v1 (node p1038 (node p1038 (node p1038 p1038)))))))) (node p1037 (node (node v1 (node p1038 (node p1038 (node p1038 p1038)))) (node (node v1 (node p1038 (node p1038 (node p1038 p1038)))) (node (node v1 (node p1038 (node p1038 (node p1038 p1038)))) (node v1 (node p1038 (node p1038 (node p1038 p1038)))))))))))) := by
        intro h
        obtain ⟨p1069, p1070, p1071, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        grind [sz]
      have hy22 : c2 p1037 (node v0 (node (node p1037 (node (node v1 (node p1038 (node p1038 (node p1038 p1038)))) (node (node v1 (node p1038 (node p1038 (node p1038 p1038)))) (node (node v1 (node p1038 (node p1038 (node p1038 p1038)))) (node v1 (node p1038 (node p1038 (node p1038 p1038)))))))) (node (node p1037 (node (node v1 (node p1038 (node p1038 (node p1038 p1038)))) (node (node v1 (node p1038 (node p1038 (node p1038 p1038)))) (node (node v1 (node p1038 (node p1038 (node p1038 p1038)))) (node v1 (node p1038 (node p1038 (node p1038 p1038)))))))) (node (node p1037 (node (node v1 (node p1038 (node p1038 (node p1038 p1038)))) (node (node v1 (node p1038 (node p1038 (node p1038 p1038)))) (node (node v1 (node p1038 (node p1038 (node p1038 p1038)))) (node v1 (node p1038 (node p1038 (node p1038 p1038)))))))) (node p1037 (node (node v1 (node p1038 (node p1038 (node p1038 p1038)))) (node (node v1 (node p1038 (node p1038 (node p1038 p1038)))) (node (node v1 (node p1038 (node p1038 (node p1038 p1038)))) (node v1 (node p1038 (node p1038 (node p1038 p1038)))))))))))) := c2_intro p1037 v0 (node v1 (node p1038 (node p1038 (node p1038 p1038))))
      rw [op_c2 hn21 hy22]
      show v0 = v0
      rfl
    · rw [op_free hm1 hm12]
      show v0 = (op (node v1 v2) (op v0 (op v2 (op v2 (op v2 v2)))))
      have hn23 : ¬ c1 v2 v2 := by
        intro h
        obtain ⟨p1075, p1076, p1077, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        grind [sz]
      have hn24 : ¬ c2 v2 v2 := by
        intro h
        obtain ⟨p1078, p1079, p1080, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        grind [sz]
      rw [op_free hn23 hn24]
      show v0 = (op (node v1 v2) (op v0 (op v2 (op v2 (node v2 v2)))))
      have hn25 : ¬ c1 v2 (node v2 v2) := by
        intro h
        obtain ⟨p1081, p1082, p1083, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        grind [sz]
      have hn26 : ¬ c2 v2 (node v2 v2) := by
        intro h
        obtain ⟨p1084, p1085, p1086, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        grind [sz]
      rw [op_free hn25 hn26]
      show v0 = (op (node v1 v2) (op v0 (op v2 (node v2 (node v2 v2)))))
      have hn27 : ¬ c1 v2 (node v2 (node v2 v2)) := by
        intro h
        obtain ⟨p1087, p1088, p1089, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        grind [sz]
      have hn28 : ¬ c2 v2 (node v2 (node v2 v2)) := by
        intro h
        obtain ⟨p1090, p1091, p1092, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        grind [sz]
      rw [op_free hn27 hn28]
      show v0 = (op (node v1 v2) (op v0 (node v2 (node v2 (node v2 v2)))))
      have hn29 : ¬ c1 v0 (node v2 (node v2 (node v2 v2))) := by
        intro h
        obtain ⟨p1093, p1094, p1095, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        grind [sz]
      have hn30 : ¬ c2 v0 (node v2 (node v2 (node v2 v2))) := by
        intro h
        obtain ⟨p1096, p1097, p1098, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        grind [sz]
      rw [op_free hn29 hn30]
      show v0 = (op (node v1 v2) (node v0 (node v2 (node v2 (node v2 v2)))))
      have hy31 : c1 (node v1 v2) (node v0 (node v2 (node v2 (node v2 v2)))) := c1_intro v1 v2 v0
      rw [op_c1 hy31]
      show v0 = v0
      rfl

end MDLab.TermModel.A789a5a8e73

#print axioms MDLab.TermModel.A789a5a8e73.law
