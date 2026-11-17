/-!
# A term model for  x = ((((y*y)*y)*y)*x)*(y*z)  (2 rules)

Written by p8/leanmodel9.py from the exact completion (p8/kb9.py) of the law.  Carrier: all binary trees;
product: the first rule whose left side the pair matches, else the node.  Core Lean 4, no imports.
-/

namespace MDLab.TermModel.A0cea054ee5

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

/-- rule 1:  (node (node (node (node X0 X0) X0) X0) X1) * (node X0 X2)  ->  X1 -/
def c1 (a b : Tr) : Prop := a = (node (node (node (node (l (l (l (l a)))) (l (l (l (l a))))) (l (l (l (l a))))) (l (l (l (l a))))) (r a)) ∧ b = (node (l (l (l (l a)))) (r b))

instance (a b : Tr) : Decidable (c1 a b) := by unfold c1; exact inferInstance

theorem c1_elim {a b : Tr} (h : c1 a b) : ∃ X0 X1 X2, a = (node (node (node (node X0 X0) X0) X0) X1) ∧ b = (node X0 X2) :=
  ⟨(l (l (l (l a)))), (r a), (r b), h.1, h.2⟩

theorem c1_intro (X0 X1 X2 : Tr) : c1 (node (node (node (node X0 X0) X0) X0) X1) (node X0 X2) := by
  simp [c1, l, r]

/-- rule 2:  (node (node (node (node (node (node (node (node X0 X0) X0) X0) X1) (node (node (node (node X0 X0) X0) X0) X1)) (node (node (node (node X0 X0) X0) X0) X1)) (node (node (node (node X0 X0) X0) X0) X1)) X2) * X1  ->  X2 -/
def c2 (a b : Tr) : Prop := a = (node (node (node (node (node (node (node (node (l (l (l (l (l (l (l (l a)))))))) (l (l (l (l (l (l (l (l a))))))))) (l (l (l (l (l (l (l (l a))))))))) (l (l (l (l (l (l (l (l a))))))))) (r (l (l (l (l a)))))) (node (node (node (node (l (l (l (l (l (l (l (l a)))))))) (l (l (l (l (l (l (l (l a))))))))) (l (l (l (l (l (l (l (l a))))))))) (l (l (l (l (l (l (l (l a))))))))) (r (l (l (l (l a))))))) (node (node (node (node (l (l (l (l (l (l (l (l a)))))))) (l (l (l (l (l (l (l (l a))))))))) (l (l (l (l (l (l (l (l a))))))))) (l (l (l (l (l (l (l (l a))))))))) (r (l (l (l (l a))))))) (node (node (node (node (l (l (l (l (l (l (l (l a)))))))) (l (l (l (l (l (l (l (l a))))))))) (l (l (l (l (l (l (l (l a))))))))) (l (l (l (l (l (l (l (l a))))))))) (r (l (l (l (l a))))))) (r a))

instance (a b : Tr) : Decidable (c2 a b) := by unfold c2; exact inferInstance

theorem c2_elim {a b : Tr} (h : c2 a b) : ∃ X0 X1 X2, a = (node (node (node (node (node (node (node (node X0 X0) X0) X0) X1) (node (node (node (node X0 X0) X0) X0) X1)) (node (node (node (node X0 X0) X0) X0) X1)) (node (node (node (node X0 X0) X0) X0) X1)) X2) ∧ b = X1 :=
  ⟨(l (l (l (l (l (l (l (l a)))))))), (r (l (l (l (l a))))), (r a), h, rfl⟩

theorem c2_intro (X0 X1 X2 : Tr) : c2 (node (node (node (node (node (node (node (node X0 X0) X0) X0) X1) (node (node (node (node X0 X0) X0) X0) X1)) (node (node (node (node X0 X0) X0) X0) X1)) (node (node (node (node X0 X0) X0) X0) X1)) X2) X1 := by
  simp [c2, l, r]

def op (a b : Tr) : Tr := if c1 a b then (r a) else if c2 a b then (r a) else node a b

theorem op_free {a b : Tr} (h1 : ¬ c1 a b) (h2 : ¬ c2 a b) : op a b = node a b := by
  simp [op, h1, h2]

theorem op_c1 {a b : Tr} (h1 : c1 a b) : op a b = (r a) := by
  simp [op, h1]

theorem op_c2 {a b : Tr} (h1 : ¬ c1 a b) (h2 : c2 a b) : op a b = (r a) := by
  simp [op, h1, h2]

theorem law (v0 v1 v2 : Tr) : v0 = (op (op (op (op (op v1 v1) v1) v1) v0) (op v1 v2)) := by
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
  show v0 = (op (op (op (op (node v1 v1) v1) v1) v0) (op v1 v2))
  have hn3 : ¬ c1 (node v1 v1) v1 := by
    intro h
    obtain ⟨p1006, p1007, p1008, ea, eb⟩ := c1_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    grind [sz]
  have hn4 : ¬ c2 (node v1 v1) v1 := by
    intro h
    obtain ⟨p1009, p1010, p1011, ea, eb⟩ := c2_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    grind [sz]
  rw [op_free hn3 hn4]
  show v0 = (op (op (op (node (node v1 v1) v1) v1) v0) (op v1 v2))
  have hn5 : ¬ c1 (node (node v1 v1) v1) v1 := by
    intro h
    obtain ⟨p1012, p1013, p1014, ea, eb⟩ := c1_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    grind [sz]
  have hn6 : ¬ c2 (node (node v1 v1) v1) v1 := by
    intro h
    obtain ⟨p1015, p1016, p1017, ea, eb⟩ := c2_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    grind [sz]
  rw [op_free hn5 hn6]
  show v0 = (op (op (node (node (node v1 v1) v1) v1) v0) (op v1 v2))
  have hn7 : ¬ c1 (node (node (node v1 v1) v1) v1) v0 := by
    intro h
    obtain ⟨p1018, p1019, p1020, ea, eb⟩ := c1_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    grind [sz]
  have hn8 : ¬ c2 (node (node (node v1 v1) v1) v1) v0 := by
    intro h
    obtain ⟨p1021, p1022, p1023, ea, eb⟩ := c2_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    grind [sz]
  rw [op_free hn7 hn8]
  show v0 = (op (node (node (node (node v1 v1) v1) v1) v0) (op v1 v2))
  by_cases hm9 : c1 v1 v2
  · obtain ⟨p1024, p1025, p1026, ea9, eb9⟩ := c1_elim hm9
    have e9_0 : (node (node (node (node p1024 p1024) p1024) p1024) p1025) = v1 := by grind
    subst e9_0
    have e9_1 : (node p1024 p1026) = v2 := by grind
    subst e9_1
    rw [op_c1 hm9]
    show v0 = (op (node (node (node (node (node (node (node (node p1024 p1024) p1024) p1024) p1025) (node (node (node (node p1024 p1024) p1024) p1024) p1025)) (node (node (node (node p1024 p1024) p1024) p1024) p1025)) (node (node (node (node p1024 p1024) p1024) p1024) p1025)) v0) p1025)
    have hn10 : ¬ c1 (node (node (node (node (node (node (node (node p1024 p1024) p1024) p1024) p1025) (node (node (node (node p1024 p1024) p1024) p1024) p1025)) (node (node (node (node p1024 p1024) p1024) p1024) p1025)) (node (node (node (node p1024 p1024) p1024) p1024) p1025)) v0) p1025 := by
      intro h
      obtain ⟨p1030, p1031, p1032, ea, eb⟩ := c1_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      grind [sz]
    have hy11 : c2 (node (node (node (node (node (node (node (node p1024 p1024) p1024) p1024) p1025) (node (node (node (node p1024 p1024) p1024) p1024) p1025)) (node (node (node (node p1024 p1024) p1024) p1024) p1025)) (node (node (node (node p1024 p1024) p1024) p1024) p1025)) v0) p1025 := c2_intro p1024 p1025 v0
    rw [op_c2 hn10 hy11]
    show v0 = v0
    rfl
  · by_cases hm12 : c2 v1 v2
    · obtain ⟨p1036, p1037, p1038, ea12, eb12⟩ := c2_elim hm12
      have e12_0 : (node (node (node (node (node (node (node (node p1036 p1036) p1036) p1036) v2) (node (node (node (node p1036 p1036) p1036) p1036) v2)) (node (node (node (node p1036 p1036) p1036) p1036) v2)) (node (node (node (node p1036 p1036) p1036) p1036) v2)) p1038) = v1 := by grind
      subst e12_0
      have e12_1 : v2 = p1037 := by grind
      subst e12_1
      rw [op_c2 hm9 hm12]
      show v0 = (op (node (node (node (node (node (node (node (node (node (node (node (node p1036 p1036) p1036) p1036) v2) (node (node (node (node p1036 p1036) p1036) p1036) v2)) (node (node (node (node p1036 p1036) p1036) p1036) v2)) (node (node (node (node p1036 p1036) p1036) p1036) v2)) p1038) (node (node (node (node (node (node (node (node p1036 p1036) p1036) p1036) v2) (node (node (node (node p1036 p1036) p1036) p1036) v2)) (node (node (node (node p1036 p1036) p1036) p1036) v2)) (node (node (node (node p1036 p1036) p1036) p1036) v2)) p1038)) (node (node (node (node (node (node (node (node p1036 p1036) p1036) p1036) v2) (node (node (node (node p1036 p1036) p1036) p1036) v2)) (node (node (node (node p1036 p1036) p1036) p1036) v2)) (node (node (node (node p1036 p1036) p1036) p1036) v2)) p1038)) (node (node (node (node (node (node (node (node p1036 p1036) p1036) p1036) v2) (node (node (node (node p1036 p1036) p1036) p1036) v2)) (node (node (node (node p1036 p1036) p1036) p1036) v2)) (node (node (node (node p1036 p1036) p1036) p1036) v2)) p1038)) v0) p1038)
      have hn13 : ¬ c1 (node (node (node (node (node (node (node (node (node (node (node (node p1036 p1036) p1036) p1036) v2) (node (node (node (node p1036 p1036) p1036) p1036) v2)) (node (node (node (node p1036 p1036) p1036) p1036) v2)) (node (node (node (node p1036 p1036) p1036) p1036) v2)) p1038) (node (node (node (node (node (node (node (node p1036 p1036) p1036) p1036) v2) (node (node (node (node p1036 p1036) p1036) p1036) v2)) (node (node (node (node p1036 p1036) p1036) p1036) v2)) (node (node (node (node p1036 p1036) p1036) p1036) v2)) p1038)) (node (node (node (node (node (node (node (node p1036 p1036) p1036) p1036) v2) (node (node (node (node p1036 p1036) p1036) p1036) v2)) (node (node (node (node p1036 p1036) p1036) p1036) v2)) (node (node (node (node p1036 p1036) p1036) p1036) v2)) p1038)) (node (node (node (node (node (node (node (node p1036 p1036) p1036) p1036) v2) (node (node (node (node p1036 p1036) p1036) p1036) v2)) (node (node (node (node p1036 p1036) p1036) p1036) v2)) (node (node (node (node p1036 p1036) p1036) p1036) v2)) p1038)) v0) p1038 := by
        intro h
        obtain ⟨p1045, p1046, p1047, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        grind [sz]
      have hy14 : c2 (node (node (node (node (node (node (node (node (node (node (node (node p1036 p1036) p1036) p1036) v2) (node (node (node (node p1036 p1036) p1036) p1036) v2)) (node (node (node (node p1036 p1036) p1036) p1036) v2)) (node (node (node (node p1036 p1036) p1036) p1036) v2)) p1038) (node (node (node (node (node (node (node (node p1036 p1036) p1036) p1036) v2) (node (node (node (node p1036 p1036) p1036) p1036) v2)) (node (node (node (node p1036 p1036) p1036) p1036) v2)) (node (node (node (node p1036 p1036) p1036) p1036) v2)) p1038)) (node (node (node (node (node (node (node (node p1036 p1036) p1036) p1036) v2) (node (node (node (node p1036 p1036) p1036) p1036) v2)) (node (node (node (node p1036 p1036) p1036) p1036) v2)) (node (node (node (node p1036 p1036) p1036) p1036) v2)) p1038)) (node (node (node (node (node (node (node (node p1036 p1036) p1036) p1036) v2) (node (node (node (node p1036 p1036) p1036) p1036) v2)) (node (node (node (node p1036 p1036) p1036) p1036) v2)) (node (node (node (node p1036 p1036) p1036) p1036) v2)) p1038)) v0) p1038 := c2_intro (node (node (node (node p1036 p1036) p1036) p1036) v2) p1038 v0
      rw [op_c2 hn13 hy14]
      show v0 = v0
      rfl
    · rw [op_free hm9 hm12]
      show v0 = (op (node (node (node (node v1 v1) v1) v1) v0) (node v1 v2))
      have hy15 : c1 (node (node (node (node v1 v1) v1) v1) v0) (node v1 v2) := c1_intro v1 v0 v2
      rw [op_c1 hy15]
      show v0 = v0
      rfl

end MDLab.TermModel.A0cea054ee5

#print axioms MDLab.TermModel.A0cea054ee5.law
