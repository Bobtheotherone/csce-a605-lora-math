/-!
# A term model for  x = (((y*y)*y)*x)*((y*y)*z)  (2 rules)

Written by p8/leanmodel9.py from the exact completion (p8/kb9.py) of the law.  Carrier: all binary trees;
product: the first rule whose left side the pair matches, else the node.  Core Lean 4, no imports.
-/

namespace MDLab.TermModel.A196884c80f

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

/-- rule 1:  (node (node (node X0 X0) X0) X1) * (node (node X0 X0) X2)  ->  X1 -/
def c1 (a b : Tr) : Prop := a = (node (node (node (l (l (l a))) (l (l (l a)))) (l (l (l a)))) (r a)) ∧ b = (node (node (l (l (l a))) (l (l (l a)))) (r b))

instance (a b : Tr) : Decidable (c1 a b) := by unfold c1; exact inferInstance

theorem c1_elim {a b : Tr} (h : c1 a b) : ∃ X0 X1 X2, a = (node (node (node X0 X0) X0) X1) ∧ b = (node (node X0 X0) X2) :=
  ⟨(l (l (l a))), (r a), (r b), h.1, h.2⟩

theorem c1_intro (X0 X1 X2 : Tr) : c1 (node (node (node X0 X0) X0) X1) (node (node X0 X0) X2) := by
  simp [c1, l, r]

/-- rule 2:  (node (node (node X0 X0) X0) X1) * (node (node (node (node X0 X0) X0) (node (node X0 X0) X0)) X2)  ->  X1 -/
def c2 (a b : Tr) : Prop := a = (node (node (node (l (l (l a))) (l (l (l a)))) (l (l (l a)))) (r a)) ∧ b = (node (node (node (node (l (l (l a))) (l (l (l a)))) (l (l (l a)))) (node (node (l (l (l a))) (l (l (l a)))) (l (l (l a))))) (r b))

instance (a b : Tr) : Decidable (c2 a b) := by unfold c2; exact inferInstance

theorem c2_elim {a b : Tr} (h : c2 a b) : ∃ X0 X1 X2, a = (node (node (node X0 X0) X0) X1) ∧ b = (node (node (node (node X0 X0) X0) (node (node X0 X0) X0)) X2) :=
  ⟨(l (l (l a))), (r a), (r b), h.1, h.2⟩

theorem c2_intro (X0 X1 X2 : Tr) : c2 (node (node (node X0 X0) X0) X1) (node (node (node (node X0 X0) X0) (node (node X0 X0) X0)) X2) := by
  simp [c2, l, r]

def op (a b : Tr) : Tr := if c1 a b then (r a) else if c2 a b then (r a) else node a b

theorem op_free {a b : Tr} (h1 : ¬ c1 a b) (h2 : ¬ c2 a b) : op a b = node a b := by
  simp [op, h1, h2]

theorem op_c1 {a b : Tr} (h1 : c1 a b) : op a b = (r a) := by
  simp [op, h1]

theorem op_c2 {a b : Tr} (h1 : ¬ c1 a b) (h2 : c2 a b) : op a b = (r a) := by
  simp [op, h1, h2]

theorem law (v0 v1 v2 : Tr) : v0 = (op (op (op (op v1 v1) v1) v0) (op (op v1 v1) v2)) := by
  have hn1 : ¬ c1 v1 v1 := by
    intro h
    obtain ⟨p1000, p1001, p1002, ea, eb⟩ := c1_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    grind [sz]
  have hn2 : ¬ c2 v1 v1 := by
    intro h
    obtain ⟨p1003, p1004, p1005, ea, eb⟩ := c2_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    grind [sz]
  rw [op_free hn1 hn2]
  show v0 = (op (op (op (node v1 v1) v1) v0) (op (node v1 v1) v2))
  by_cases hm3 : c1 (node v1 v1) v1
  · obtain ⟨p1006, p1007, p1008, ea3, eb3⟩ := c1_elim hm3
    have e3_0 : (node (node p1008 p1008) p1008) = v1 := by grind
    subst e3_0
    have e3_1 : p1008 = p1006 := by grind
    subst e3_1
    have e3_2 : (node (node p1008 p1008) p1008) = p1007 := by grind
    subst e3_2
    rw [op_c1 hm3]
    show v0 = (op (op (node (node p1008 p1008) p1008) v0) (op (node (node (node p1008 p1008) p1008) (node (node p1008 p1008) p1008)) v2))
    have hn4 : ¬ c1 (node (node p1008 p1008) p1008) v0 := by
      intro h
      obtain ⟨p1012, p1013, p1014, ea, eb⟩ := c1_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      grind [sz]
    have hn5 : ¬ c2 (node (node p1008 p1008) p1008) v0 := by
      intro h
      obtain ⟨p1015, p1016, p1017, ea, eb⟩ := c2_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      grind [sz]
    rw [op_free hn4 hn5]
    show v0 = (op (node (node (node p1008 p1008) p1008) v0) (op (node (node (node p1008 p1008) p1008) (node (node p1008 p1008) p1008)) v2))
    by_cases hm6 : c1 (node (node (node p1008 p1008) p1008) (node (node p1008 p1008) p1008)) v2
    · obtain ⟨p1018, p1019, p1020, ea6, eb6⟩ := c1_elim hm6
      have e6_0 : (node (node p1008 p1008) p1020) = v2 := by grind
      subst e6_0
      have e6_1 : p1008 = p1018 := by grind
      subst e6_1
      have e6_2 : (node (node p1008 p1008) p1008) = p1019 := by grind
      subst e6_2
      rw [op_c1 hm6]
      show v0 = (op (node (node (node p1008 p1008) p1008) v0) (node (node p1008 p1008) p1008))
      have hy7 : c1 (node (node (node p1008 p1008) p1008) v0) (node (node p1008 p1008) p1008) := c1_intro p1008 v0 p1008
      rw [op_c1 hy7]
      show v0 = v0
      rfl
    · by_cases hm8 : c2 (node (node (node p1008 p1008) p1008) (node (node p1008 p1008) p1008)) v2
      · obtain ⟨p1027, p1028, p1029, ea8, eb8⟩ := c2_elim hm8
        have e8_0 : (node (node (node (node p1008 p1008) p1008) (node (node p1008 p1008) p1008)) p1029) = v2 := by grind
        subst e8_0
        have e8_1 : p1008 = p1027 := by grind
        subst e8_1
        have e8_2 : (node (node p1008 p1008) p1008) = p1028 := by grind
        subst e8_2
        rw [op_c2 hm6 hm8]
        show v0 = (op (node (node (node p1008 p1008) p1008) v0) (node (node p1008 p1008) p1008))
        have hy9 : c1 (node (node (node p1008 p1008) p1008) v0) (node (node p1008 p1008) p1008) := c1_intro p1008 v0 p1008
        rw [op_c1 hy9]
        show v0 = v0
        rfl
      · rw [op_free hm6 hm8]
        show v0 = (op (node (node (node p1008 p1008) p1008) v0) (node (node (node (node p1008 p1008) p1008) (node (node p1008 p1008) p1008)) v2))
        have hn10 : ¬ c1 (node (node (node p1008 p1008) p1008) v0) (node (node (node (node p1008 p1008) p1008) (node (node p1008 p1008) p1008)) v2) := by
          intro h
          obtain ⟨p1039, p1040, p1041, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        have hy11 : c2 (node (node (node p1008 p1008) p1008) v0) (node (node (node (node p1008 p1008) p1008) (node (node p1008 p1008) p1008)) v2) := c2_intro p1008 v0 v2
        rw [op_c2 hn10 hy11]
        show v0 = v0
        rfl
  · have hn12 : ¬ c2 (node v1 v1) v1 := by
      intro h
      obtain ⟨p1045, p1046, p1047, ea, eb⟩ := c2_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      grind [sz]
    rw [op_free hm3 hn12]
    show v0 = (op (op (node (node v1 v1) v1) v0) (op (node v1 v1) v2))
    have hn13 : ¬ c1 (node (node v1 v1) v1) v0 := by
      intro h
      obtain ⟨p1048, p1049, p1050, ea, eb⟩ := c1_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      grind [sz]
    have hn14 : ¬ c2 (node (node v1 v1) v1) v0 := by
      intro h
      obtain ⟨p1051, p1052, p1053, ea, eb⟩ := c2_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      grind [sz]
    rw [op_free hn13 hn14]
    show v0 = (op (node (node (node v1 v1) v1) v0) (op (node v1 v1) v2))
    have hn15 : ¬ c1 (node v1 v1) v2 := by
      intro h
      obtain ⟨p1054, p1055, p1056, ea, eb⟩ := c1_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      have w := c1_intro p1054 (node (node p1054 p1054) p1054) p1054
      grind [sz]
    have hn16 : ¬ c2 (node v1 v1) v2 := by
      intro h
      obtain ⟨p1060, p1061, p1062, ea, eb⟩ := c2_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      have w := c1_intro p1060 (node (node p1060 p1060) p1060) p1060
      grind [sz]
    rw [op_free hn15 hn16]
    show v0 = (op (node (node (node v1 v1) v1) v0) (node (node v1 v1) v2))
    have hy17 : c1 (node (node (node v1 v1) v1) v0) (node (node v1 v1) v2) := c1_intro v1 v0 v2
    rw [op_c1 hy17]
    show v0 = v0
    rfl

end MDLab.TermModel.A196884c80f

#print axioms MDLab.TermModel.A196884c80f.law
