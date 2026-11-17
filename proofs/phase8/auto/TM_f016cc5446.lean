/-!
# A term model for  x = (y*(x*x))*(((y*y)*z)*y)  (2 rules)

Written by p8/leanmodel9.py from the exact completion (p8/kb9.py) of the law.  Carrier: all binary trees;
product: the first rule whose left side the pair matches, else the node.  Core Lean 4, no imports.
-/

namespace MDLab.TermModel.Af016cc5446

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

/-- rule 1:  (node X0 (node X1 X1)) * (node (node (node X0 X0) X2) X0)  ->  X1 -/
def c1 (a b : Tr) : Prop := a = (node (l a) (node (l (r a)) (l (r a)))) ∧ b = (node (node (node (l a) (l a)) (r (l b))) (l a))

instance (a b : Tr) : Decidable (c1 a b) := by unfold c1; exact inferInstance

theorem c1_elim {a b : Tr} (h : c1 a b) : ∃ X0 X1 X2, a = (node X0 (node X1 X1)) ∧ b = (node (node (node X0 X0) X2) X0) :=
  ⟨(l a), (l (r a)), (r (l b)), h.1, h.2⟩

theorem c1_intro (X0 X1 X2 : Tr) : c1 (node X0 (node X1 X1)) (node (node (node X0 X0) X2) X0) := by
  simp [c1, l, r]

/-- rule 2:  (node (node X0 X0) (node X1 X1)) * (node X0 (node X0 X0))  ->  X1 -/
def c2 (a b : Tr) : Prop := a = (node (node (l (l a)) (l (l a))) (node (l (r a)) (l (r a)))) ∧ b = (node (l (l a)) (node (l (l a)) (l (l a))))

instance (a b : Tr) : Decidable (c2 a b) := by unfold c2; exact inferInstance

theorem c2_elim {a b : Tr} (h : c2 a b) : ∃ X0 X1, a = (node (node X0 X0) (node X1 X1)) ∧ b = (node X0 (node X0 X0)) :=
  ⟨(l (l a)), (l (r a)), h.1, h.2⟩

theorem c2_intro (X0 X1 : Tr) : c2 (node (node X0 X0) (node X1 X1)) (node X0 (node X0 X0)) := by
  simp [c2, l, r]

def op (a b : Tr) : Tr := if c1 a b then (l (r a)) else if c2 a b then (l (r a)) else node a b

theorem op_free {a b : Tr} (h1 : ¬ c1 a b) (h2 : ¬ c2 a b) : op a b = node a b := by
  simp [op, h1, h2]

theorem op_c1 {a b : Tr} (h1 : c1 a b) : op a b = (l (r a)) := by
  simp [op, h1]

theorem op_c2 {a b : Tr} (h1 : ¬ c1 a b) (h2 : c2 a b) : op a b = (l (r a)) := by
  simp [op, h1, h2]

theorem law (v0 v1 v2 : Tr) : v0 = (op (op v1 (op v0 v0)) (op (op (op v1 v1) v2) v1)) := by
  have hn1 : ¬ c1 v0 v0 := by
    intro h
    obtain ⟨p1000, p1001, p1002, ea, eb⟩ := c1_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    grind [sz]
  have hn2 : ¬ c2 v0 v0 := by
    intro h
    obtain ⟨p1003, p1004, ea, eb⟩ := c2_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    grind [sz]
  rw [op_free hn1 hn2]
  show v0 = (op (op v1 (node v0 v0)) (op (op (op v1 v1) v2) v1))
  have hn3 : ¬ c1 v1 (node v0 v0) := by
    intro h
    obtain ⟨p1005, p1006, p1007, ea, eb⟩ := c1_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    grind [sz]
  have hn4 : ¬ c2 v1 (node v0 v0) := by
    intro h
    obtain ⟨p1008, p1009, ea, eb⟩ := c2_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    grind [sz]
  rw [op_free hn3 hn4]
  show v0 = (op (node v1 (node v0 v0)) (op (op (op v1 v1) v2) v1))
  have hn5 : ¬ c1 v1 v1 := by
    intro h
    obtain ⟨p1010, p1011, p1012, ea, eb⟩ := c1_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    grind [sz]
  have hn6 : ¬ c2 v1 v1 := by
    intro h
    obtain ⟨p1013, p1014, ea, eb⟩ := c2_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    grind [sz]
  rw [op_free hn5 hn6]
  show v0 = (op (node v1 (node v0 v0)) (op (op (node v1 v1) v2) v1))
  by_cases hm7 : c1 (node v1 v1) v2
  · obtain ⟨p1015, p1016, p1017, ea7, eb7⟩ := c1_elim hm7
    have e7_0 : (node p1016 p1016) = v1 := by grind
    subst e7_0
    have e7_1 : (node (node (node (node p1016 p1016) (node p1016 p1016)) p1017) (node p1016 p1016)) = v2 := by grind
    subst e7_1
    have e7_2 : (node p1016 p1016) = p1015 := by grind
    subst e7_2
    rw [op_c1 hm7]
    show v0 = (op (node (node p1016 p1016) (node v0 v0)) (op p1016 (node p1016 p1016)))
    have hn8 : ¬ c1 p1016 (node p1016 p1016) := by
      intro h
      obtain ⟨p1021, p1022, p1023, ea, eb⟩ := c1_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      grind [sz]
    have hn9 : ¬ c2 p1016 (node p1016 p1016) := by
      intro h
      obtain ⟨p1024, p1025, ea, eb⟩ := c2_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      grind [sz]
    rw [op_free hn8 hn9]
    show v0 = (op (node (node p1016 p1016) (node v0 v0)) (node p1016 (node p1016 p1016)))
    have hn10 : ¬ c1 (node (node p1016 p1016) (node v0 v0)) (node p1016 (node p1016 p1016)) := by
      intro h
      obtain ⟨p1026, p1027, p1028, ea, eb⟩ := c1_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      grind [sz]
    have hy11 : c2 (node (node p1016 p1016) (node v0 v0)) (node p1016 (node p1016 p1016)) := c2_intro p1016 v0
    rw [op_c2 hn10 hy11]
    show v0 = v0
    rfl
  · by_cases hm12 : c2 (node v1 v1) v2
    · obtain ⟨p1031, p1032, ea12, eb12⟩ := c2_elim hm12
      have e12_0 : (node p1032 p1032) = v1 := by grind
      subst e12_0
      have e12_1 : (node p1032 (node p1032 p1032)) = v2 := by grind
      subst e12_1
      have e12_2 : p1032 = p1031 := by grind
      subst e12_2
      rw [op_c2 hm7 hm12]
      show v0 = (op (node (node p1032 p1032) (node v0 v0)) (op p1032 (node p1032 p1032)))
      have hn13 : ¬ c1 p1032 (node p1032 p1032) := by
        intro h
        obtain ⟨p1038, p1039, p1040, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        grind [sz]
      have hn14 : ¬ c2 p1032 (node p1032 p1032) := by
        intro h
        obtain ⟨p1041, p1042, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        grind [sz]
      rw [op_free hn13 hn14]
      show v0 = (op (node (node p1032 p1032) (node v0 v0)) (node p1032 (node p1032 p1032)))
      have hn15 : ¬ c1 (node (node p1032 p1032) (node v0 v0)) (node p1032 (node p1032 p1032)) := by
        intro h
        obtain ⟨p1043, p1044, p1045, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        grind [sz]
      have hy16 : c2 (node (node p1032 p1032) (node v0 v0)) (node p1032 (node p1032 p1032)) := c2_intro p1032 v0
      rw [op_c2 hn15 hy16]
      show v0 = v0
      rfl
    · rw [op_free hm7 hm12]
      show v0 = (op (node v1 (node v0 v0)) (op (node (node v1 v1) v2) v1))
      have hn17 : ¬ c1 (node (node v1 v1) v2) v1 := by
        intro h
        obtain ⟨p1048, p1049, p1050, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        grind [sz]
      have hn18 : ¬ c2 (node (node v1 v1) v2) v1 := by
        intro h
        obtain ⟨p1051, p1052, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        grind [sz]
      rw [op_free hn17 hn18]
      show v0 = (op (node v1 (node v0 v0)) (node (node (node v1 v1) v2) v1))
      have hy19 : c1 (node v1 (node v0 v0)) (node (node (node v1 v1) v2) v1) := c1_intro v1 v0 v2
      rw [op_c1 hy19]
      show v0 = v0
      rfl

end MDLab.TermModel.Af016cc5446

#print axioms MDLab.TermModel.Af016cc5446.law
