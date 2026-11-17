/-!
# A term model for  x = (((y*y)*y)*x)*(y*(z*y))  (4 rules)

Written by p8/leanmodel9.py from the exact completion (p8/kb9.py) of the law.  Carrier: all binary trees;
product: the first rule whose left side the pair matches, else the node.  Core Lean 4, no imports.
-/

namespace MDLab.TermModel.A5323c890ee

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

/-- rule 1:  (node (node (node X0 X0) X0) X1) * (node X0 (node X2 X0))  ->  X1 -/
def c1 (a b : Tr) : Prop := a = (node (node (node (l (l (l a))) (l (l (l a)))) (l (l (l a)))) (r a)) ∧ b = (node (l (l (l a))) (node (l (r b)) (l (l (l a)))))

instance (a b : Tr) : Decidable (c1 a b) := by unfold c1; exact inferInstance

theorem c1_elim {a b : Tr} (h : c1 a b) : ∃ X0 X1 X2, a = (node (node (node X0 X0) X0) X1) ∧ b = (node X0 (node X2 X0)) :=
  ⟨(l (l (l a))), (r a), (l (r b)), h.1, h.2⟩

theorem c1_intro (X0 X1 X2 : Tr) : c1 (node (node (node X0 X0) X0) X1) (node X0 (node X2 X0)) := by
  simp [c1, l, r]

/-- rule 2:  (node (node (node (node (node (node X0 X0) X0) X0) (node (node (node X0 X0) X0) X0)) (node (node (node X0 X0) X0) X0)) X1) * X0  ->  X1 -/
def c2 (a b : Tr) : Prop := a = (node (node (node (node (node (node (l (l (l (l (l (l a)))))) (l (l (l (l (l (l a))))))) (l (l (l (l (l (l a))))))) (l (l (l (l (l (l a))))))) (node (node (node (l (l (l (l (l (l a)))))) (l (l (l (l (l (l a))))))) (l (l (l (l (l (l a))))))) (l (l (l (l (l (l a)))))))) (node (node (node (l (l (l (l (l (l a)))))) (l (l (l (l (l (l a))))))) (l (l (l (l (l (l a))))))) (l (l (l (l (l (l a)))))))) (r a))

instance (a b : Tr) : Decidable (c2 a b) := by unfold c2; exact inferInstance

theorem c2_elim {a b : Tr} (h : c2 a b) : ∃ X0 X1, a = (node (node (node (node (node (node X0 X0) X0) X0) (node (node (node X0 X0) X0) X0)) (node (node (node X0 X0) X0) X0)) X1) ∧ b = X0 :=
  ⟨(l (l (l (l (l (l a)))))), (r a), h, rfl⟩

theorem c2_intro (X0 X1 : Tr) : c2 (node (node (node (node (node (node X0 X0) X0) X0) (node (node (node X0 X0) X0) X0)) (node (node (node X0 X0) X0) X0)) X1) X0 := by
  simp [c2, l, r]

/-- rule 3:  (node (node (node X0 X0) X0) X1) * (node X0 X2)  ->  X1 -/
def c3 (a b : Tr) : Prop := a = (node (node (node (l (l (l a))) (l (l (l a)))) (l (l (l a)))) (r a)) ∧ b = (node (l (l (l a))) (r b))

instance (a b : Tr) : Decidable (c3 a b) := by unfold c3; exact inferInstance

theorem c3_elim {a b : Tr} (h : c3 a b) : ∃ X0 X1 X2, a = (node (node (node X0 X0) X0) X1) ∧ b = (node X0 X2) :=
  ⟨(l (l (l a))), (r a), (r b), h.1, h.2⟩

theorem c3_intro (X0 X1 X2 : Tr) : c3 (node (node (node X0 X0) X0) X1) (node X0 X2) := by
  simp [c3, l, r]

/-- rule 4:  (node (node (node (node (node (node X0 X0) X0) X1) (node (node (node X0 X0) X0) X1)) (node (node (node X0 X0) X0) X1)) X2) * X1  ->  X2 -/
def c4 (a b : Tr) : Prop := a = (node (node (node (node (node (node (l (l (l (l (l (l a)))))) (l (l (l (l (l (l a))))))) (l (l (l (l (l (l a))))))) (r (l (l (l a))))) (node (node (node (l (l (l (l (l (l a)))))) (l (l (l (l (l (l a))))))) (l (l (l (l (l (l a))))))) (r (l (l (l a)))))) (node (node (node (l (l (l (l (l (l a)))))) (l (l (l (l (l (l a))))))) (l (l (l (l (l (l a))))))) (r (l (l (l a)))))) (r a))

instance (a b : Tr) : Decidable (c4 a b) := by unfold c4; exact inferInstance

theorem c4_elim {a b : Tr} (h : c4 a b) : ∃ X0 X1 X2, a = (node (node (node (node (node (node X0 X0) X0) X1) (node (node (node X0 X0) X0) X1)) (node (node (node X0 X0) X0) X1)) X2) ∧ b = X1 :=
  ⟨(l (l (l (l (l (l a)))))), (r (l (l (l a)))), (r a), h, rfl⟩

theorem c4_intro (X0 X1 X2 : Tr) : c4 (node (node (node (node (node (node X0 X0) X0) X1) (node (node (node X0 X0) X0) X1)) (node (node (node X0 X0) X0) X1)) X2) X1 := by
  simp [c4, l, r]

def op (a b : Tr) : Tr := if c1 a b then (r a) else if c2 a b then (r a) else if c3 a b then (r a) else if c4 a b then (r a) else node a b

theorem op_free {a b : Tr} (h1 : ¬ c1 a b) (h2 : ¬ c2 a b) (h3 : ¬ c3 a b) (h4 : ¬ c4 a b) : op a b = node a b := by
  simp [op, h1, h2, h3, h4]

theorem op_c1 {a b : Tr} (h1 : c1 a b) : op a b = (r a) := by
  simp [op, h1]

theorem op_c2 {a b : Tr} (h1 : ¬ c1 a b) (h2 : c2 a b) : op a b = (r a) := by
  simp [op, h1, h2]

theorem op_c3 {a b : Tr} (h1 : ¬ c1 a b) (h2 : ¬ c2 a b) (h3 : c3 a b) : op a b = (r a) := by
  simp [op, h1, h2, h3]

theorem op_c4 {a b : Tr} (h1 : ¬ c1 a b) (h2 : ¬ c2 a b) (h3 : ¬ c3 a b) (h4 : c4 a b) : op a b = (r a) := by
  simp [op, h1, h2, h3, h4]

theorem law (v0 v1 v2 : Tr) : v0 = (op (op (op (op v1 v1) v1) v0) (op v1 (op v2 v1))) := by
  have hn1 : ¬ c1 v1 v1 := by
    intro h
    obtain ⟨p1000, p1001, p1002, ea, eb⟩ := c1_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    grind [sz]
  have hn2 : ¬ c2 v1 v1 := by
    intro h
    obtain ⟨p1003, p1004, ea, eb⟩ := c2_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    grind [sz]
  have hn3 : ¬ c3 v1 v1 := by
    intro h
    obtain ⟨p1005, p1006, p1007, ea, eb⟩ := c3_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    grind [sz]
  have hn4 : ¬ c4 v1 v1 := by
    intro h
    obtain ⟨p1008, p1009, p1010, ea, eb⟩ := c4_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    grind [sz]
  rw [op_free hn1 hn2 hn3 hn4]
  show v0 = (op (op (op (node v1 v1) v1) v0) (op v1 (op v2 v1)))
  have hn5 : ¬ c1 (node v1 v1) v1 := by
    intro h
    obtain ⟨p1011, p1012, p1013, ea, eb⟩ := c1_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    grind [sz]
  have hn6 : ¬ c2 (node v1 v1) v1 := by
    intro h
    obtain ⟨p1014, p1015, ea, eb⟩ := c2_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    grind [sz]
  have hn7 : ¬ c3 (node v1 v1) v1 := by
    intro h
    obtain ⟨p1016, p1017, p1018, ea, eb⟩ := c3_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    grind [sz]
  have hn8 : ¬ c4 (node v1 v1) v1 := by
    intro h
    obtain ⟨p1019, p1020, p1021, ea, eb⟩ := c4_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    grind [sz]
  rw [op_free hn5 hn6 hn7 hn8]
  show v0 = (op (op (node (node v1 v1) v1) v0) (op v1 (op v2 v1)))
  have hn9 : ¬ c1 (node (node v1 v1) v1) v0 := by
    intro h
    obtain ⟨p1022, p1023, p1024, ea, eb⟩ := c1_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    grind [sz]
  have hn10 : ¬ c2 (node (node v1 v1) v1) v0 := by
    intro h
    obtain ⟨p1025, p1026, ea, eb⟩ := c2_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    grind [sz]
  have hn11 : ¬ c3 (node (node v1 v1) v1) v0 := by
    intro h
    obtain ⟨p1027, p1028, p1029, ea, eb⟩ := c3_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    grind [sz]
  have hn12 : ¬ c4 (node (node v1 v1) v1) v0 := by
    intro h
    obtain ⟨p1030, p1031, p1032, ea, eb⟩ := c4_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    grind [sz]
  rw [op_free hn9 hn10 hn11 hn12]
  show v0 = (op (node (node (node v1 v1) v1) v0) (op v1 (op v2 v1)))
  by_cases hm13 : c1 v2 v1
  · obtain ⟨p1033, p1034, p1035, ea13, eb13⟩ := c1_elim hm13
    have e13_0 : (node p1033 (node p1035 p1033)) = v1 := by grind
    subst e13_0
    have e13_1 : (node (node (node p1033 p1033) p1033) p1034) = v2 := by grind
    subst e13_1
    rw [op_c1 hm13]
    show v0 = (op (node (node (node (node p1033 (node p1035 p1033)) (node p1033 (node p1035 p1033))) (node p1033 (node p1035 p1033))) v0) (op (node p1033 (node p1035 p1033)) p1034))
    by_cases hm14 : c1 (node p1033 (node p1035 p1033)) p1034
    · obtain ⟨p1039, p1040, p1041, ea14, eb14⟩ := c1_elim hm14
      have e14_0 : (node (node p1039 p1039) p1039) = p1033 := by grind
      subst e14_0
      have e14_1 : (node p1039 (node p1041 p1039)) = p1034 := by grind
      subst e14_1
      have e14_2 : (node p1035 (node (node p1039 p1039) p1039)) = p1040 := by grind
      subst e14_2
      rw [op_c1 hm14]
      show v0 = (op (node (node (node (node (node (node p1039 p1039) p1039) (node p1035 (node (node p1039 p1039) p1039))) (node (node (node p1039 p1039) p1039) (node p1035 (node (node p1039 p1039) p1039)))) (node (node (node p1039 p1039) p1039) (node p1035 (node (node p1039 p1039) p1039)))) v0) (node p1035 (node (node p1039 p1039) p1039)))
      have hn15 : ¬ c1 (node (node (node (node (node (node p1039 p1039) p1039) (node p1035 (node (node p1039 p1039) p1039))) (node (node (node p1039 p1039) p1039) (node p1035 (node (node p1039 p1039) p1039)))) (node (node (node p1039 p1039) p1039) (node p1035 (node (node p1039 p1039) p1039)))) v0) (node p1035 (node (node p1039 p1039) p1039)) := by
        intro h
        obtain ⟨p1045, p1046, p1047, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        grind [sz]
      have hn16 : ¬ c2 (node (node (node (node (node (node p1039 p1039) p1039) (node p1035 (node (node p1039 p1039) p1039))) (node (node (node p1039 p1039) p1039) (node p1035 (node (node p1039 p1039) p1039)))) (node (node (node p1039 p1039) p1039) (node p1035 (node (node p1039 p1039) p1039)))) v0) (node p1035 (node (node p1039 p1039) p1039)) := by
        intro h
        obtain ⟨p1048, p1049, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        grind [sz]
      have hn17 : ¬ c3 (node (node (node (node (node (node p1039 p1039) p1039) (node p1035 (node (node p1039 p1039) p1039))) (node (node (node p1039 p1039) p1039) (node p1035 (node (node p1039 p1039) p1039)))) (node (node (node p1039 p1039) p1039) (node p1035 (node (node p1039 p1039) p1039)))) v0) (node p1035 (node (node p1039 p1039) p1039)) := by
        intro h
        obtain ⟨p1050, p1051, p1052, ea, eb⟩ := c3_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        grind [sz]
      have hy18 : c4 (node (node (node (node (node (node p1039 p1039) p1039) (node p1035 (node (node p1039 p1039) p1039))) (node (node (node p1039 p1039) p1039) (node p1035 (node (node p1039 p1039) p1039)))) (node (node (node p1039 p1039) p1039) (node p1035 (node (node p1039 p1039) p1039)))) v0) (node p1035 (node (node p1039 p1039) p1039)) := c4_intro p1039 (node p1035 (node (node p1039 p1039) p1039)) v0
      rw [op_c4 hn15 hn16 hn17 hy18]
      show v0 = v0
      rfl
    · by_cases hm19 : c2 (node p1033 (node p1035 p1033)) p1034
      · obtain ⟨p1056, p1057, ea19, eb19⟩ := c2_elim hm19
        have e19_0 : (node (node (node (node (node p1034 p1034) p1034) p1034) (node (node (node p1034 p1034) p1034) p1034)) (node (node (node p1034 p1034) p1034) p1034)) = p1033 := by grind
        subst e19_0
        have e19_1 : p1034 = p1056 := by grind
        subst e19_1
        have e19_2 : (node p1035 (node (node (node (node (node p1034 p1034) p1034) p1034) (node (node (node p1034 p1034) p1034) p1034)) (node (node (node p1034 p1034) p1034) p1034))) = p1057 := by grind
        subst e19_2
        rw [op_c2 hm14 hm19]
        show v0 = (op (node (node (node (node (node (node (node (node (node p1034 p1034) p1034) p1034) (node (node (node p1034 p1034) p1034) p1034)) (node (node (node p1034 p1034) p1034) p1034)) (node p1035 (node (node (node (node (node p1034 p1034) p1034) p1034) (node (node (node p1034 p1034) p1034) p1034)) (node (node (node p1034 p1034) p1034) p1034)))) (node (node (node (node (node (node p1034 p1034) p1034) p1034) (node (node (node p1034 p1034) p1034) p1034)) (node (node (node p1034 p1034) p1034) p1034)) (node p1035 (node (node (node (node (node p1034 p1034) p1034) p1034) (node (node (node p1034 p1034) p1034) p1034)) (node (node (node p1034 p1034) p1034) p1034))))) (node (node (node (node (node (node p1034 p1034) p1034) p1034) (node (node (node p1034 p1034) p1034) p1034)) (node (node (node p1034 p1034) p1034) p1034)) (node p1035 (node (node (node (node (node p1034 p1034) p1034) p1034) (node (node (node p1034 p1034) p1034) p1034)) (node (node (node p1034 p1034) p1034) p1034))))) v0) (node p1035 (node (node (node (node (node p1034 p1034) p1034) p1034) (node (node (node p1034 p1034) p1034) p1034)) (node (node (node p1034 p1034) p1034) p1034))))
        have hn20 : ¬ c1 (node (node (node (node (node (node (node (node (node p1034 p1034) p1034) p1034) (node (node (node p1034 p1034) p1034) p1034)) (node (node (node p1034 p1034) p1034) p1034)) (node p1035 (node (node (node (node (node p1034 p1034) p1034) p1034) (node (node (node p1034 p1034) p1034) p1034)) (node (node (node p1034 p1034) p1034) p1034)))) (node (node (node (node (node (node p1034 p1034) p1034) p1034) (node (node (node p1034 p1034) p1034) p1034)) (node (node (node p1034 p1034) p1034) p1034)) (node p1035 (node (node (node (node (node p1034 p1034) p1034) p1034) (node (node (node p1034 p1034) p1034) p1034)) (node (node (node p1034 p1034) p1034) p1034))))) (node (node (node (node (node (node p1034 p1034) p1034) p1034) (node (node (node p1034 p1034) p1034) p1034)) (node (node (node p1034 p1034) p1034) p1034)) (node p1035 (node (node (node (node (node p1034 p1034) p1034) p1034) (node (node (node p1034 p1034) p1034) p1034)) (node (node (node p1034 p1034) p1034) p1034))))) v0) (node p1035 (node (node (node (node (node p1034 p1034) p1034) p1034) (node (node (node p1034 p1034) p1034) p1034)) (node (node (node p1034 p1034) p1034) p1034))) := by
          intro h
          obtain ⟨p1063, p1064, p1065, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        have hn21 : ¬ c2 (node (node (node (node (node (node (node (node (node p1034 p1034) p1034) p1034) (node (node (node p1034 p1034) p1034) p1034)) (node (node (node p1034 p1034) p1034) p1034)) (node p1035 (node (node (node (node (node p1034 p1034) p1034) p1034) (node (node (node p1034 p1034) p1034) p1034)) (node (node (node p1034 p1034) p1034) p1034)))) (node (node (node (node (node (node p1034 p1034) p1034) p1034) (node (node (node p1034 p1034) p1034) p1034)) (node (node (node p1034 p1034) p1034) p1034)) (node p1035 (node (node (node (node (node p1034 p1034) p1034) p1034) (node (node (node p1034 p1034) p1034) p1034)) (node (node (node p1034 p1034) p1034) p1034))))) (node (node (node (node (node (node p1034 p1034) p1034) p1034) (node (node (node p1034 p1034) p1034) p1034)) (node (node (node p1034 p1034) p1034) p1034)) (node p1035 (node (node (node (node (node p1034 p1034) p1034) p1034) (node (node (node p1034 p1034) p1034) p1034)) (node (node (node p1034 p1034) p1034) p1034))))) v0) (node p1035 (node (node (node (node (node p1034 p1034) p1034) p1034) (node (node (node p1034 p1034) p1034) p1034)) (node (node (node p1034 p1034) p1034) p1034))) := by
          intro h
          obtain ⟨p1066, p1067, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        have hn22 : ¬ c3 (node (node (node (node (node (node (node (node (node p1034 p1034) p1034) p1034) (node (node (node p1034 p1034) p1034) p1034)) (node (node (node p1034 p1034) p1034) p1034)) (node p1035 (node (node (node (node (node p1034 p1034) p1034) p1034) (node (node (node p1034 p1034) p1034) p1034)) (node (node (node p1034 p1034) p1034) p1034)))) (node (node (node (node (node (node p1034 p1034) p1034) p1034) (node (node (node p1034 p1034) p1034) p1034)) (node (node (node p1034 p1034) p1034) p1034)) (node p1035 (node (node (node (node (node p1034 p1034) p1034) p1034) (node (node (node p1034 p1034) p1034) p1034)) (node (node (node p1034 p1034) p1034) p1034))))) (node (node (node (node (node (node p1034 p1034) p1034) p1034) (node (node (node p1034 p1034) p1034) p1034)) (node (node (node p1034 p1034) p1034) p1034)) (node p1035 (node (node (node (node (node p1034 p1034) p1034) p1034) (node (node (node p1034 p1034) p1034) p1034)) (node (node (node p1034 p1034) p1034) p1034))))) v0) (node p1035 (node (node (node (node (node p1034 p1034) p1034) p1034) (node (node (node p1034 p1034) p1034) p1034)) (node (node (node p1034 p1034) p1034) p1034))) := by
          intro h
          obtain ⟨p1068, p1069, p1070, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        have hy23 : c4 (node (node (node (node (node (node (node (node (node p1034 p1034) p1034) p1034) (node (node (node p1034 p1034) p1034) p1034)) (node (node (node p1034 p1034) p1034) p1034)) (node p1035 (node (node (node (node (node p1034 p1034) p1034) p1034) (node (node (node p1034 p1034) p1034) p1034)) (node (node (node p1034 p1034) p1034) p1034)))) (node (node (node (node (node (node p1034 p1034) p1034) p1034) (node (node (node p1034 p1034) p1034) p1034)) (node (node (node p1034 p1034) p1034) p1034)) (node p1035 (node (node (node (node (node p1034 p1034) p1034) p1034) (node (node (node p1034 p1034) p1034) p1034)) (node (node (node p1034 p1034) p1034) p1034))))) (node (node (node (node (node (node p1034 p1034) p1034) p1034) (node (node (node p1034 p1034) p1034) p1034)) (node (node (node p1034 p1034) p1034) p1034)) (node p1035 (node (node (node (node (node p1034 p1034) p1034) p1034) (node (node (node p1034 p1034) p1034) p1034)) (node (node (node p1034 p1034) p1034) p1034))))) v0) (node p1035 (node (node (node (node (node p1034 p1034) p1034) p1034) (node (node (node p1034 p1034) p1034) p1034)) (node (node (node p1034 p1034) p1034) p1034))) := c4_intro (node (node (node p1034 p1034) p1034) p1034) (node p1035 (node (node (node (node (node p1034 p1034) p1034) p1034) (node (node (node p1034 p1034) p1034) p1034)) (node (node (node p1034 p1034) p1034) p1034))) v0
        rw [op_c4 hn20 hn21 hn22 hy23]
        show v0 = v0
        rfl
      · by_cases hm24 : c3 (node p1033 (node p1035 p1033)) p1034
        · obtain ⟨p1074, p1075, p1076, ea24, eb24⟩ := c3_elim hm24
          have e24_0 : (node (node p1074 p1074) p1074) = p1033 := by grind
          subst e24_0
          have e24_1 : (node p1074 p1076) = p1034 := by grind
          subst e24_1
          have e24_2 : (node p1035 (node (node p1074 p1074) p1074)) = p1075 := by grind
          subst e24_2
          rw [op_c3 hm14 hm19 hm24]
          show v0 = (op (node (node (node (node (node (node p1074 p1074) p1074) (node p1035 (node (node p1074 p1074) p1074))) (node (node (node p1074 p1074) p1074) (node p1035 (node (node p1074 p1074) p1074)))) (node (node (node p1074 p1074) p1074) (node p1035 (node (node p1074 p1074) p1074)))) v0) (node p1035 (node (node p1074 p1074) p1074)))
          have hn25 : ¬ c1 (node (node (node (node (node (node p1074 p1074) p1074) (node p1035 (node (node p1074 p1074) p1074))) (node (node (node p1074 p1074) p1074) (node p1035 (node (node p1074 p1074) p1074)))) (node (node (node p1074 p1074) p1074) (node p1035 (node (node p1074 p1074) p1074)))) v0) (node p1035 (node (node p1074 p1074) p1074)) := by
            intro h
            obtain ⟨p1085, p1086, p1087, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn26 : ¬ c2 (node (node (node (node (node (node p1074 p1074) p1074) (node p1035 (node (node p1074 p1074) p1074))) (node (node (node p1074 p1074) p1074) (node p1035 (node (node p1074 p1074) p1074)))) (node (node (node p1074 p1074) p1074) (node p1035 (node (node p1074 p1074) p1074)))) v0) (node p1035 (node (node p1074 p1074) p1074)) := by
            intro h
            obtain ⟨p1088, p1089, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn27 : ¬ c3 (node (node (node (node (node (node p1074 p1074) p1074) (node p1035 (node (node p1074 p1074) p1074))) (node (node (node p1074 p1074) p1074) (node p1035 (node (node p1074 p1074) p1074)))) (node (node (node p1074 p1074) p1074) (node p1035 (node (node p1074 p1074) p1074)))) v0) (node p1035 (node (node p1074 p1074) p1074)) := by
            intro h
            obtain ⟨p1090, p1091, p1092, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hy28 : c4 (node (node (node (node (node (node p1074 p1074) p1074) (node p1035 (node (node p1074 p1074) p1074))) (node (node (node p1074 p1074) p1074) (node p1035 (node (node p1074 p1074) p1074)))) (node (node (node p1074 p1074) p1074) (node p1035 (node (node p1074 p1074) p1074)))) v0) (node p1035 (node (node p1074 p1074) p1074)) := c4_intro p1074 (node p1035 (node (node p1074 p1074) p1074)) v0
          rw [op_c4 hn25 hn26 hn27 hy28]
          show v0 = v0
          rfl
        · by_cases hm29 : c4 (node p1033 (node p1035 p1033)) p1034
          · obtain ⟨p1096, p1097, p1098, ea29, eb29⟩ := c4_elim hm29
            have e29_0 : (node (node (node (node (node p1096 p1096) p1096) p1034) (node (node (node p1096 p1096) p1096) p1034)) (node (node (node p1096 p1096) p1096) p1034)) = p1033 := by grind
            subst e29_0
            have e29_1 : p1034 = p1097 := by grind
            subst e29_1
            have e29_2 : (node p1035 (node (node (node (node (node p1096 p1096) p1096) p1034) (node (node (node p1096 p1096) p1096) p1034)) (node (node (node p1096 p1096) p1096) p1034))) = p1098 := by grind
            subst e29_2
            rw [op_c4 hm14 hm19 hm24 hm29]
            show v0 = (op (node (node (node (node (node (node (node (node (node p1096 p1096) p1096) p1034) (node (node (node p1096 p1096) p1096) p1034)) (node (node (node p1096 p1096) p1096) p1034)) (node p1035 (node (node (node (node (node p1096 p1096) p1096) p1034) (node (node (node p1096 p1096) p1096) p1034)) (node (node (node p1096 p1096) p1096) p1034)))) (node (node (node (node (node (node p1096 p1096) p1096) p1034) (node (node (node p1096 p1096) p1096) p1034)) (node (node (node p1096 p1096) p1096) p1034)) (node p1035 (node (node (node (node (node p1096 p1096) p1096) p1034) (node (node (node p1096 p1096) p1096) p1034)) (node (node (node p1096 p1096) p1096) p1034))))) (node (node (node (node (node (node p1096 p1096) p1096) p1034) (node (node (node p1096 p1096) p1096) p1034)) (node (node (node p1096 p1096) p1096) p1034)) (node p1035 (node (node (node (node (node p1096 p1096) p1096) p1034) (node (node (node p1096 p1096) p1096) p1034)) (node (node (node p1096 p1096) p1096) p1034))))) v0) (node p1035 (node (node (node (node (node p1096 p1096) p1096) p1034) (node (node (node p1096 p1096) p1096) p1034)) (node (node (node p1096 p1096) p1096) p1034))))
            have hn30 : ¬ c1 (node (node (node (node (node (node (node (node (node p1096 p1096) p1096) p1034) (node (node (node p1096 p1096) p1096) p1034)) (node (node (node p1096 p1096) p1096) p1034)) (node p1035 (node (node (node (node (node p1096 p1096) p1096) p1034) (node (node (node p1096 p1096) p1096) p1034)) (node (node (node p1096 p1096) p1096) p1034)))) (node (node (node (node (node (node p1096 p1096) p1096) p1034) (node (node (node p1096 p1096) p1096) p1034)) (node (node (node p1096 p1096) p1096) p1034)) (node p1035 (node (node (node (node (node p1096 p1096) p1096) p1034) (node (node (node p1096 p1096) p1096) p1034)) (node (node (node p1096 p1096) p1096) p1034))))) (node (node (node (node (node (node p1096 p1096) p1096) p1034) (node (node (node p1096 p1096) p1096) p1034)) (node (node (node p1096 p1096) p1096) p1034)) (node p1035 (node (node (node (node (node p1096 p1096) p1096) p1034) (node (node (node p1096 p1096) p1096) p1034)) (node (node (node p1096 p1096) p1096) p1034))))) v0) (node p1035 (node (node (node (node (node p1096 p1096) p1096) p1034) (node (node (node p1096 p1096) p1096) p1034)) (node (node (node p1096 p1096) p1096) p1034))) := by
              intro h
              obtain ⟨p1110, p1111, p1112, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn31 : ¬ c2 (node (node (node (node (node (node (node (node (node p1096 p1096) p1096) p1034) (node (node (node p1096 p1096) p1096) p1034)) (node (node (node p1096 p1096) p1096) p1034)) (node p1035 (node (node (node (node (node p1096 p1096) p1096) p1034) (node (node (node p1096 p1096) p1096) p1034)) (node (node (node p1096 p1096) p1096) p1034)))) (node (node (node (node (node (node p1096 p1096) p1096) p1034) (node (node (node p1096 p1096) p1096) p1034)) (node (node (node p1096 p1096) p1096) p1034)) (node p1035 (node (node (node (node (node p1096 p1096) p1096) p1034) (node (node (node p1096 p1096) p1096) p1034)) (node (node (node p1096 p1096) p1096) p1034))))) (node (node (node (node (node (node p1096 p1096) p1096) p1034) (node (node (node p1096 p1096) p1096) p1034)) (node (node (node p1096 p1096) p1096) p1034)) (node p1035 (node (node (node (node (node p1096 p1096) p1096) p1034) (node (node (node p1096 p1096) p1096) p1034)) (node (node (node p1096 p1096) p1096) p1034))))) v0) (node p1035 (node (node (node (node (node p1096 p1096) p1096) p1034) (node (node (node p1096 p1096) p1096) p1034)) (node (node (node p1096 p1096) p1096) p1034))) := by
              intro h
              obtain ⟨p1113, p1114, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn32 : ¬ c3 (node (node (node (node (node (node (node (node (node p1096 p1096) p1096) p1034) (node (node (node p1096 p1096) p1096) p1034)) (node (node (node p1096 p1096) p1096) p1034)) (node p1035 (node (node (node (node (node p1096 p1096) p1096) p1034) (node (node (node p1096 p1096) p1096) p1034)) (node (node (node p1096 p1096) p1096) p1034)))) (node (node (node (node (node (node p1096 p1096) p1096) p1034) (node (node (node p1096 p1096) p1096) p1034)) (node (node (node p1096 p1096) p1096) p1034)) (node p1035 (node (node (node (node (node p1096 p1096) p1096) p1034) (node (node (node p1096 p1096) p1096) p1034)) (node (node (node p1096 p1096) p1096) p1034))))) (node (node (node (node (node (node p1096 p1096) p1096) p1034) (node (node (node p1096 p1096) p1096) p1034)) (node (node (node p1096 p1096) p1096) p1034)) (node p1035 (node (node (node (node (node p1096 p1096) p1096) p1034) (node (node (node p1096 p1096) p1096) p1034)) (node (node (node p1096 p1096) p1096) p1034))))) v0) (node p1035 (node (node (node (node (node p1096 p1096) p1096) p1034) (node (node (node p1096 p1096) p1096) p1034)) (node (node (node p1096 p1096) p1096) p1034))) := by
              intro h
              obtain ⟨p1115, p1116, p1117, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hy33 : c4 (node (node (node (node (node (node (node (node (node p1096 p1096) p1096) p1034) (node (node (node p1096 p1096) p1096) p1034)) (node (node (node p1096 p1096) p1096) p1034)) (node p1035 (node (node (node (node (node p1096 p1096) p1096) p1034) (node (node (node p1096 p1096) p1096) p1034)) (node (node (node p1096 p1096) p1096) p1034)))) (node (node (node (node (node (node p1096 p1096) p1096) p1034) (node (node (node p1096 p1096) p1096) p1034)) (node (node (node p1096 p1096) p1096) p1034)) (node p1035 (node (node (node (node (node p1096 p1096) p1096) p1034) (node (node (node p1096 p1096) p1096) p1034)) (node (node (node p1096 p1096) p1096) p1034))))) (node (node (node (node (node (node p1096 p1096) p1096) p1034) (node (node (node p1096 p1096) p1096) p1034)) (node (node (node p1096 p1096) p1096) p1034)) (node p1035 (node (node (node (node (node p1096 p1096) p1096) p1034) (node (node (node p1096 p1096) p1096) p1034)) (node (node (node p1096 p1096) p1096) p1034))))) v0) (node p1035 (node (node (node (node (node p1096 p1096) p1096) p1034) (node (node (node p1096 p1096) p1096) p1034)) (node (node (node p1096 p1096) p1096) p1034))) := c4_intro (node (node (node p1096 p1096) p1096) p1034) (node p1035 (node (node (node (node (node p1096 p1096) p1096) p1034) (node (node (node p1096 p1096) p1096) p1034)) (node (node (node p1096 p1096) p1096) p1034))) v0
            rw [op_c4 hn30 hn31 hn32 hy33]
            show v0 = v0
            rfl
          · rw [op_free hm14 hm19 hm24 hm29]
            show v0 = (op (node (node (node (node p1033 (node p1035 p1033)) (node p1033 (node p1035 p1033))) (node p1033 (node p1035 p1033))) v0) (node (node p1033 (node p1035 p1033)) p1034))
            by_cases hm34 : c1 (node (node (node (node p1033 (node p1035 p1033)) (node p1033 (node p1035 p1033))) (node p1033 (node p1035 p1033))) v0) (node (node p1033 (node p1035 p1033)) p1034)
            · obtain ⟨p1121, p1122, p1123, ea34, eb34⟩ := c1_elim hm34
              have e34_0 : (node p1123 (node p1033 (node p1035 p1033))) = p1034 := by grind
              subst e34_0
              have e34_1 : (node p1033 (node p1035 p1033)) = p1121 := by grind
              subst e34_1
              have e34_2 : v0 = p1122 := by grind
              subst e34_2
              rw [op_c1 hm34]
              show v0 = v0
              rfl
            · have hn35 : ¬ c2 (node (node (node (node p1033 (node p1035 p1033)) (node p1033 (node p1035 p1033))) (node p1033 (node p1035 p1033))) v0) (node (node p1033 (node p1035 p1033)) p1034) := by
                intro h
                obtain ⟨p1138, p1139, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hy36 : c3 (node (node (node (node p1033 (node p1035 p1033)) (node p1033 (node p1035 p1033))) (node p1033 (node p1035 p1033))) v0) (node (node p1033 (node p1035 p1033)) p1034) := c3_intro (node p1033 (node p1035 p1033)) v0 p1034
              rw [op_c3 hm34 hn35 hy36]
              show v0 = v0
              rfl
  · by_cases hm37 : c2 v2 v1
    · obtain ⟨p1143, p1144, ea37, eb37⟩ := c2_elim hm37
      have e37_0 : (node (node (node (node (node (node v1 v1) v1) v1) (node (node (node v1 v1) v1) v1)) (node (node (node v1 v1) v1) v1)) p1144) = v2 := by grind
      subst e37_0
      have e37_1 : v1 = p1143 := by grind
      subst e37_1
      rw [op_c2 hm13 hm37]
      show v0 = (op (node (node (node v1 v1) v1) v0) (op v1 p1144))
      by_cases hm38 : c1 v1 p1144
      · obtain ⟨p1150, p1151, p1152, ea38, eb38⟩ := c1_elim hm38
        have e38_0 : (node (node (node p1150 p1150) p1150) p1151) = v1 := by grind
        subst e38_0
        have e38_1 : (node p1150 (node p1152 p1150)) = p1144 := by grind
        subst e38_1
        rw [op_c1 hm38]
        show v0 = (op (node (node (node (node (node (node p1150 p1150) p1150) p1151) (node (node (node p1150 p1150) p1150) p1151)) (node (node (node p1150 p1150) p1150) p1151)) v0) p1151)
        have hn39 : ¬ c1 (node (node (node (node (node (node p1150 p1150) p1150) p1151) (node (node (node p1150 p1150) p1150) p1151)) (node (node (node p1150 p1150) p1150) p1151)) v0) p1151 := by
          intro h
          obtain ⟨p1159, p1160, p1161, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        by_cases hm40 : c2 (node (node (node (node (node (node p1150 p1150) p1150) p1151) (node (node (node p1150 p1150) p1150) p1151)) (node (node (node p1150 p1150) p1150) p1151)) v0) p1151
        · obtain ⟨p1162, p1163, ea40, eb40⟩ := c2_elim hm40
          have e40_0 : p1150 = p1151 := by grind
          subst e40_0
          have e40_1 : p1150 = p1162 := by grind
          subst e40_1
          have e40_2 : v0 = p1163 := by grind
          subst e40_2
          rw [op_c2 hn39 hm40]
          show v0 = v0
          rfl
        · have hn41 : ¬ c3 (node (node (node (node (node (node p1150 p1150) p1150) p1151) (node (node (node p1150 p1150) p1150) p1151)) (node (node (node p1150 p1150) p1150) p1151)) v0) p1151 := by
            intro h
            obtain ⟨p1169, p1170, p1171, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hy42 : c4 (node (node (node (node (node (node p1150 p1150) p1150) p1151) (node (node (node p1150 p1150) p1150) p1151)) (node (node (node p1150 p1150) p1150) p1151)) v0) p1151 := c4_intro p1150 p1151 v0
          rw [op_c4 hn39 hm40 hn41 hy42]
          show v0 = v0
          rfl
      · by_cases hm43 : c2 v1 p1144
        · obtain ⟨p1175, p1176, ea43, eb43⟩ := c2_elim hm43
          have e43_0 : (node (node (node (node (node (node p1144 p1144) p1144) p1144) (node (node (node p1144 p1144) p1144) p1144)) (node (node (node p1144 p1144) p1144) p1144)) p1176) = v1 := by grind
          subst e43_0
          have e43_1 : p1144 = p1175 := by grind
          subst e43_1
          rw [op_c2 hm38 hm43]
          show v0 = (op (node (node (node (node (node (node (node (node (node p1144 p1144) p1144) p1144) (node (node (node p1144 p1144) p1144) p1144)) (node (node (node p1144 p1144) p1144) p1144)) p1176) (node (node (node (node (node (node p1144 p1144) p1144) p1144) (node (node (node p1144 p1144) p1144) p1144)) (node (node (node p1144 p1144) p1144) p1144)) p1176)) (node (node (node (node (node (node p1144 p1144) p1144) p1144) (node (node (node p1144 p1144) p1144) p1144)) (node (node (node p1144 p1144) p1144) p1144)) p1176)) v0) p1176)
          have hn44 : ¬ c1 (node (node (node (node (node (node (node (node (node p1144 p1144) p1144) p1144) (node (node (node p1144 p1144) p1144) p1144)) (node (node (node p1144 p1144) p1144) p1144)) p1176) (node (node (node (node (node (node p1144 p1144) p1144) p1144) (node (node (node p1144 p1144) p1144) p1144)) (node (node (node p1144 p1144) p1144) p1144)) p1176)) (node (node (node (node (node (node p1144 p1144) p1144) p1144) (node (node (node p1144 p1144) p1144) p1144)) (node (node (node p1144 p1144) p1144) p1144)) p1176)) v0) p1176 := by
            intro h
            obtain ⟨p1185, p1186, p1187, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          by_cases hm45 : c2 (node (node (node (node (node (node (node (node (node p1144 p1144) p1144) p1144) (node (node (node p1144 p1144) p1144) p1144)) (node (node (node p1144 p1144) p1144) p1144)) p1176) (node (node (node (node (node (node p1144 p1144) p1144) p1144) (node (node (node p1144 p1144) p1144) p1144)) (node (node (node p1144 p1144) p1144) p1144)) p1176)) (node (node (node (node (node (node p1144 p1144) p1144) p1144) (node (node (node p1144 p1144) p1144) p1144)) (node (node (node p1144 p1144) p1144) p1144)) p1176)) v0) p1176
          · obtain ⟨p1188, p1189, ea45, eb45⟩ := c2_elim hm45
            have e45_0 : (node (node (node p1144 p1144) p1144) p1144) = p1176 := by grind
            subst e45_0
            have e45_1 : (node (node (node p1144 p1144) p1144) p1144) = p1188 := by grind
            subst e45_1
            have e45_2 : v0 = p1189 := by grind
            subst e45_2
            rw [op_c2 hn44 hm45]
            show v0 = v0
            rfl
          · have hn46 : ¬ c3 (node (node (node (node (node (node (node (node (node p1144 p1144) p1144) p1144) (node (node (node p1144 p1144) p1144) p1144)) (node (node (node p1144 p1144) p1144) p1144)) p1176) (node (node (node (node (node (node p1144 p1144) p1144) p1144) (node (node (node p1144 p1144) p1144) p1144)) (node (node (node p1144 p1144) p1144) p1144)) p1176)) (node (node (node (node (node (node p1144 p1144) p1144) p1144) (node (node (node p1144 p1144) p1144) p1144)) (node (node (node p1144 p1144) p1144) p1144)) p1176)) v0) p1176 := by
              intro h
              obtain ⟨p1198, p1199, p1200, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hy47 : c4 (node (node (node (node (node (node (node (node (node p1144 p1144) p1144) p1144) (node (node (node p1144 p1144) p1144) p1144)) (node (node (node p1144 p1144) p1144) p1144)) p1176) (node (node (node (node (node (node p1144 p1144) p1144) p1144) (node (node (node p1144 p1144) p1144) p1144)) (node (node (node p1144 p1144) p1144) p1144)) p1176)) (node (node (node (node (node (node p1144 p1144) p1144) p1144) (node (node (node p1144 p1144) p1144) p1144)) (node (node (node p1144 p1144) p1144) p1144)) p1176)) v0) p1176 := c4_intro (node (node (node p1144 p1144) p1144) p1144) p1176 v0
            rw [op_c4 hn44 hm45 hn46 hy47]
            show v0 = v0
            rfl
        · by_cases hm48 : c3 v1 p1144
          · obtain ⟨p1204, p1205, p1206, ea48, eb48⟩ := c3_elim hm48
            have e48_0 : (node (node (node p1204 p1204) p1204) p1205) = v1 := by grind
            subst e48_0
            have e48_1 : (node p1204 p1206) = p1144 := by grind
            subst e48_1
            rw [op_c3 hm38 hm43 hm48]
            show v0 = (op (node (node (node (node (node (node p1204 p1204) p1204) p1205) (node (node (node p1204 p1204) p1204) p1205)) (node (node (node p1204 p1204) p1204) p1205)) v0) p1205)
            have hn49 : ¬ c1 (node (node (node (node (node (node p1204 p1204) p1204) p1205) (node (node (node p1204 p1204) p1204) p1205)) (node (node (node p1204 p1204) p1204) p1205)) v0) p1205 := by
              intro h
              obtain ⟨p1218, p1219, p1220, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            by_cases hm50 : c2 (node (node (node (node (node (node p1204 p1204) p1204) p1205) (node (node (node p1204 p1204) p1204) p1205)) (node (node (node p1204 p1204) p1204) p1205)) v0) p1205
            · obtain ⟨p1221, p1222, ea50, eb50⟩ := c2_elim hm50
              have e50_0 : p1204 = p1205 := by grind
              subst e50_0
              have e50_1 : p1204 = p1221 := by grind
              subst e50_1
              have e50_2 : v0 = p1222 := by grind
              subst e50_2
              rw [op_c2 hn49 hm50]
              show v0 = v0
              rfl
            · have hn51 : ¬ c3 (node (node (node (node (node (node p1204 p1204) p1204) p1205) (node (node (node p1204 p1204) p1204) p1205)) (node (node (node p1204 p1204) p1204) p1205)) v0) p1205 := by
                intro h
                obtain ⟨p1233, p1234, p1235, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hy52 : c4 (node (node (node (node (node (node p1204 p1204) p1204) p1205) (node (node (node p1204 p1204) p1204) p1205)) (node (node (node p1204 p1204) p1204) p1205)) v0) p1205 := c4_intro p1204 p1205 v0
              rw [op_c4 hn49 hm50 hn51 hy52]
              show v0 = v0
              rfl
          · by_cases hm53 : c4 v1 p1144
            · obtain ⟨p1239, p1240, p1241, ea53, eb53⟩ := c4_elim hm53
              have e53_0 : (node (node (node (node (node (node p1239 p1239) p1239) p1144) (node (node (node p1239 p1239) p1239) p1144)) (node (node (node p1239 p1239) p1239) p1144)) p1241) = v1 := by grind
              subst e53_0
              have e53_1 : p1144 = p1240 := by grind
              subst e53_1
              rw [op_c4 hm38 hm43 hm48 hm53]
              show v0 = (op (node (node (node (node (node (node (node (node (node p1239 p1239) p1239) p1144) (node (node (node p1239 p1239) p1239) p1144)) (node (node (node p1239 p1239) p1239) p1144)) p1241) (node (node (node (node (node (node p1239 p1239) p1239) p1144) (node (node (node p1239 p1239) p1239) p1144)) (node (node (node p1239 p1239) p1239) p1144)) p1241)) (node (node (node (node (node (node p1239 p1239) p1239) p1144) (node (node (node p1239 p1239) p1239) p1144)) (node (node (node p1239 p1239) p1239) p1144)) p1241)) v0) p1241)
              have hn54 : ¬ c1 (node (node (node (node (node (node (node (node (node p1239 p1239) p1239) p1144) (node (node (node p1239 p1239) p1239) p1144)) (node (node (node p1239 p1239) p1239) p1144)) p1241) (node (node (node (node (node (node p1239 p1239) p1239) p1144) (node (node (node p1239 p1239) p1239) p1144)) (node (node (node p1239 p1239) p1239) p1144)) p1241)) (node (node (node (node (node (node p1239 p1239) p1239) p1144) (node (node (node p1239 p1239) p1239) p1144)) (node (node (node p1239 p1239) p1239) p1144)) p1241)) v0) p1241 := by
                intro h
                obtain ⟨p1256, p1257, p1258, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              by_cases hm55 : c2 (node (node (node (node (node (node (node (node (node p1239 p1239) p1239) p1144) (node (node (node p1239 p1239) p1239) p1144)) (node (node (node p1239 p1239) p1239) p1144)) p1241) (node (node (node (node (node (node p1239 p1239) p1239) p1144) (node (node (node p1239 p1239) p1239) p1144)) (node (node (node p1239 p1239) p1239) p1144)) p1241)) (node (node (node (node (node (node p1239 p1239) p1239) p1144) (node (node (node p1239 p1239) p1239) p1144)) (node (node (node p1239 p1239) p1239) p1144)) p1241)) v0) p1241
              · obtain ⟨p1259, p1260, ea55, eb55⟩ := c2_elim hm55
                have e55_0 : (node (node (node p1239 p1239) p1239) p1144) = p1241 := by grind
                subst e55_0
                have e55_1 : (node (node (node p1239 p1239) p1239) p1144) = p1259 := by grind
                subst e55_1
                have e55_2 : v0 = p1260 := by grind
                subst e55_2
                rw [op_c2 hn54 hm55]
                show v0 = v0
                rfl
              · have hn56 : ¬ c3 (node (node (node (node (node (node (node (node (node p1239 p1239) p1239) p1144) (node (node (node p1239 p1239) p1239) p1144)) (node (node (node p1239 p1239) p1239) p1144)) p1241) (node (node (node (node (node (node p1239 p1239) p1239) p1144) (node (node (node p1239 p1239) p1239) p1144)) (node (node (node p1239 p1239) p1239) p1144)) p1241)) (node (node (node (node (node (node p1239 p1239) p1239) p1144) (node (node (node p1239 p1239) p1239) p1144)) (node (node (node p1239 p1239) p1239) p1144)) p1241)) v0) p1241 := by
                  intro h
                  obtain ⟨p1274, p1275, p1276, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hy57 : c4 (node (node (node (node (node (node (node (node (node p1239 p1239) p1239) p1144) (node (node (node p1239 p1239) p1239) p1144)) (node (node (node p1239 p1239) p1239) p1144)) p1241) (node (node (node (node (node (node p1239 p1239) p1239) p1144) (node (node (node p1239 p1239) p1239) p1144)) (node (node (node p1239 p1239) p1239) p1144)) p1241)) (node (node (node (node (node (node p1239 p1239) p1239) p1144) (node (node (node p1239 p1239) p1239) p1144)) (node (node (node p1239 p1239) p1239) p1144)) p1241)) v0) p1241 := c4_intro (node (node (node p1239 p1239) p1239) p1144) p1241 v0
                rw [op_c4 hn54 hm55 hn56 hy57]
                show v0 = v0
                rfl
            · rw [op_free hm38 hm43 hm48 hm53]
              show v0 = (op (node (node (node v1 v1) v1) v0) (node v1 p1144))
              by_cases hm58 : c1 (node (node (node v1 v1) v1) v0) (node v1 p1144)
              · obtain ⟨p1280, p1281, p1282, ea58, eb58⟩ := c1_elim hm58
                have e58_0 : (node p1282 v1) = p1144 := by grind
                subst e58_0
                have e58_1 : v1 = p1280 := by grind
                subst e58_1
                have e58_2 : v0 = p1281 := by grind
                subst e58_2
                rw [op_c1 hm58]
                show v0 = v0
                rfl
              · have hn59 : ¬ c2 (node (node (node v1 v1) v1) v0) (node v1 p1144) := by
                  intro h
                  obtain ⟨p1300, p1301, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hy60 : c3 (node (node (node v1 v1) v1) v0) (node v1 p1144) := c3_intro v1 v0 p1144
                rw [op_c3 hm58 hn59 hy60]
                show v0 = v0
                rfl
    · by_cases hm61 : c3 v2 v1
      · obtain ⟨p1305, p1306, p1307, ea61, eb61⟩ := c3_elim hm61
        have e61_0 : (node p1305 p1307) = v1 := by grind
        subst e61_0
        have e61_1 : (node (node (node p1305 p1305) p1305) p1306) = v2 := by grind
        subst e61_1
        rw [op_c3 hm13 hm37 hm61]
        show v0 = (op (node (node (node (node p1305 p1307) (node p1305 p1307)) (node p1305 p1307)) v0) (op (node p1305 p1307) p1306))
        by_cases hm62 : c1 (node p1305 p1307) p1306
        · obtain ⟨p1316, p1317, p1318, ea62, eb62⟩ := c1_elim hm62
          have e62_0 : (node (node p1316 p1316) p1316) = p1305 := by grind
          subst e62_0
          have e62_1 : (node p1316 (node p1318 p1316)) = p1306 := by grind
          subst e62_1
          have e62_2 : p1307 = p1317 := by grind
          subst e62_2
          rw [op_c1 hm62]
          show v0 = (op (node (node (node (node (node (node p1316 p1316) p1316) p1307) (node (node (node p1316 p1316) p1316) p1307)) (node (node (node p1316 p1316) p1316) p1307)) v0) p1307)
          have hn63 : ¬ c1 (node (node (node (node (node (node p1316 p1316) p1316) p1307) (node (node (node p1316 p1316) p1316) p1307)) (node (node (node p1316 p1316) p1316) p1307)) v0) p1307 := by
            intro h
            obtain ⟨p1327, p1328, p1329, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          by_cases hm64 : c2 (node (node (node (node (node (node p1316 p1316) p1316) p1307) (node (node (node p1316 p1316) p1316) p1307)) (node (node (node p1316 p1316) p1316) p1307)) v0) p1307
          · obtain ⟨p1330, p1331, ea64, eb64⟩ := c2_elim hm64
            have e64_0 : p1316 = p1307 := by grind
            subst e64_0
            have e64_1 : p1316 = p1330 := by grind
            subst e64_1
            have e64_2 : v0 = p1331 := by grind
            subst e64_2
            rw [op_c2 hn63 hm64]
            show v0 = v0
            rfl
          · have hn65 : ¬ c3 (node (node (node (node (node (node p1316 p1316) p1316) p1307) (node (node (node p1316 p1316) p1316) p1307)) (node (node (node p1316 p1316) p1316) p1307)) v0) p1307 := by
              intro h
              obtain ⟨p1339, p1340, p1341, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hy66 : c4 (node (node (node (node (node (node p1316 p1316) p1316) p1307) (node (node (node p1316 p1316) p1316) p1307)) (node (node (node p1316 p1316) p1316) p1307)) v0) p1307 := c4_intro p1316 p1307 v0
            rw [op_c4 hn63 hm64 hn65 hy66]
            show v0 = v0
            rfl
        · by_cases hm67 : c2 (node p1305 p1307) p1306
          · obtain ⟨p1345, p1346, ea67, eb67⟩ := c2_elim hm67
            have e67_0 : (node (node (node (node (node p1306 p1306) p1306) p1306) (node (node (node p1306 p1306) p1306) p1306)) (node (node (node p1306 p1306) p1306) p1306)) = p1305 := by grind
            subst e67_0
            have e67_1 : p1306 = p1345 := by grind
            subst e67_1
            have e67_2 : p1307 = p1346 := by grind
            subst e67_2
            rw [op_c2 hm62 hm67]
            show v0 = (op (node (node (node (node (node (node (node (node (node p1306 p1306) p1306) p1306) (node (node (node p1306 p1306) p1306) p1306)) (node (node (node p1306 p1306) p1306) p1306)) p1307) (node (node (node (node (node (node p1306 p1306) p1306) p1306) (node (node (node p1306 p1306) p1306) p1306)) (node (node (node p1306 p1306) p1306) p1306)) p1307)) (node (node (node (node (node (node p1306 p1306) p1306) p1306) (node (node (node p1306 p1306) p1306) p1306)) (node (node (node p1306 p1306) p1306) p1306)) p1307)) v0) p1307)
            have hn68 : ¬ c1 (node (node (node (node (node (node (node (node (node p1306 p1306) p1306) p1306) (node (node (node p1306 p1306) p1306) p1306)) (node (node (node p1306 p1306) p1306) p1306)) p1307) (node (node (node (node (node (node p1306 p1306) p1306) p1306) (node (node (node p1306 p1306) p1306) p1306)) (node (node (node p1306 p1306) p1306) p1306)) p1307)) (node (node (node (node (node (node p1306 p1306) p1306) p1306) (node (node (node p1306 p1306) p1306) p1306)) (node (node (node p1306 p1306) p1306) p1306)) p1307)) v0) p1307 := by
              intro h
              obtain ⟨p1357, p1358, p1359, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            by_cases hm69 : c2 (node (node (node (node (node (node (node (node (node p1306 p1306) p1306) p1306) (node (node (node p1306 p1306) p1306) p1306)) (node (node (node p1306 p1306) p1306) p1306)) p1307) (node (node (node (node (node (node p1306 p1306) p1306) p1306) (node (node (node p1306 p1306) p1306) p1306)) (node (node (node p1306 p1306) p1306) p1306)) p1307)) (node (node (node (node (node (node p1306 p1306) p1306) p1306) (node (node (node p1306 p1306) p1306) p1306)) (node (node (node p1306 p1306) p1306) p1306)) p1307)) v0) p1307
            · obtain ⟨p1360, p1361, ea69, eb69⟩ := c2_elim hm69
              have e69_0 : (node (node (node p1306 p1306) p1306) p1306) = p1307 := by grind
              subst e69_0
              have e69_1 : (node (node (node p1306 p1306) p1306) p1306) = p1360 := by grind
              subst e69_1
              have e69_2 : v0 = p1361 := by grind
              subst e69_2
              rw [op_c2 hn68 hm69]
              show v0 = v0
              rfl
            · have hn70 : ¬ c3 (node (node (node (node (node (node (node (node (node p1306 p1306) p1306) p1306) (node (node (node p1306 p1306) p1306) p1306)) (node (node (node p1306 p1306) p1306) p1306)) p1307) (node (node (node (node (node (node p1306 p1306) p1306) p1306) (node (node (node p1306 p1306) p1306) p1306)) (node (node (node p1306 p1306) p1306) p1306)) p1307)) (node (node (node (node (node (node p1306 p1306) p1306) p1306) (node (node (node p1306 p1306) p1306) p1306)) (node (node (node p1306 p1306) p1306) p1306)) p1307)) v0) p1307 := by
                intro h
                obtain ⟨p1372, p1373, p1374, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hy71 : c4 (node (node (node (node (node (node (node (node (node p1306 p1306) p1306) p1306) (node (node (node p1306 p1306) p1306) p1306)) (node (node (node p1306 p1306) p1306) p1306)) p1307) (node (node (node (node (node (node p1306 p1306) p1306) p1306) (node (node (node p1306 p1306) p1306) p1306)) (node (node (node p1306 p1306) p1306) p1306)) p1307)) (node (node (node (node (node (node p1306 p1306) p1306) p1306) (node (node (node p1306 p1306) p1306) p1306)) (node (node (node p1306 p1306) p1306) p1306)) p1307)) v0) p1307 := c4_intro (node (node (node p1306 p1306) p1306) p1306) p1307 v0
              rw [op_c4 hn68 hm69 hn70 hy71]
              show v0 = v0
              rfl
          · by_cases hm72 : c3 (node p1305 p1307) p1306
            · obtain ⟨p1378, p1379, p1380, ea72, eb72⟩ := c3_elim hm72
              have e72_0 : (node (node p1378 p1378) p1378) = p1305 := by grind
              subst e72_0
              have e72_1 : (node p1378 p1380) = p1306 := by grind
              subst e72_1
              have e72_2 : p1307 = p1379 := by grind
              subst e72_2
              rw [op_c3 hm62 hm67 hm72]
              show v0 = (op (node (node (node (node (node (node p1378 p1378) p1378) p1307) (node (node (node p1378 p1378) p1378) p1307)) (node (node (node p1378 p1378) p1378) p1307)) v0) p1307)
              have hn73 : ¬ c1 (node (node (node (node (node (node p1378 p1378) p1378) p1307) (node (node (node p1378 p1378) p1378) p1307)) (node (node (node p1378 p1378) p1378) p1307)) v0) p1307 := by
                intro h
                obtain ⟨p1394, p1395, p1396, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              by_cases hm74 : c2 (node (node (node (node (node (node p1378 p1378) p1378) p1307) (node (node (node p1378 p1378) p1378) p1307)) (node (node (node p1378 p1378) p1378) p1307)) v0) p1307
              · obtain ⟨p1397, p1398, ea74, eb74⟩ := c2_elim hm74
                have e74_0 : p1378 = p1307 := by grind
                subst e74_0
                have e74_1 : p1378 = p1397 := by grind
                subst e74_1
                have e74_2 : v0 = p1398 := by grind
                subst e74_2
                rw [op_c2 hn73 hm74]
                show v0 = v0
                rfl
              · have hn75 : ¬ c3 (node (node (node (node (node (node p1378 p1378) p1378) p1307) (node (node (node p1378 p1378) p1378) p1307)) (node (node (node p1378 p1378) p1378) p1307)) v0) p1307 := by
                  intro h
                  obtain ⟨p1411, p1412, p1413, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hy76 : c4 (node (node (node (node (node (node p1378 p1378) p1378) p1307) (node (node (node p1378 p1378) p1378) p1307)) (node (node (node p1378 p1378) p1378) p1307)) v0) p1307 := c4_intro p1378 p1307 v0
                rw [op_c4 hn73 hm74 hn75 hy76]
                show v0 = v0
                rfl
            · by_cases hm77 : c4 (node p1305 p1307) p1306
              · obtain ⟨p1417, p1418, p1419, ea77, eb77⟩ := c4_elim hm77
                have e77_0 : (node (node (node (node (node p1417 p1417) p1417) p1306) (node (node (node p1417 p1417) p1417) p1306)) (node (node (node p1417 p1417) p1417) p1306)) = p1305 := by grind
                subst e77_0
                have e77_1 : p1306 = p1418 := by grind
                subst e77_1
                have e77_2 : p1307 = p1419 := by grind
                subst e77_2
                rw [op_c4 hm62 hm67 hm72 hm77]
                show v0 = (op (node (node (node (node (node (node (node (node (node p1417 p1417) p1417) p1306) (node (node (node p1417 p1417) p1417) p1306)) (node (node (node p1417 p1417) p1417) p1306)) p1307) (node (node (node (node (node (node p1417 p1417) p1417) p1306) (node (node (node p1417 p1417) p1417) p1306)) (node (node (node p1417 p1417) p1417) p1306)) p1307)) (node (node (node (node (node (node p1417 p1417) p1417) p1306) (node (node (node p1417 p1417) p1417) p1306)) (node (node (node p1417 p1417) p1417) p1306)) p1307)) v0) p1307)
                have hn78 : ¬ c1 (node (node (node (node (node (node (node (node (node p1417 p1417) p1417) p1306) (node (node (node p1417 p1417) p1417) p1306)) (node (node (node p1417 p1417) p1417) p1306)) p1307) (node (node (node (node (node (node p1417 p1417) p1417) p1306) (node (node (node p1417 p1417) p1417) p1306)) (node (node (node p1417 p1417) p1417) p1306)) p1307)) (node (node (node (node (node (node p1417 p1417) p1417) p1306) (node (node (node p1417 p1417) p1417) p1306)) (node (node (node p1417 p1417) p1417) p1306)) p1307)) v0) p1307 := by
                  intro h
                  obtain ⟨p1436, p1437, p1438, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                by_cases hm79 : c2 (node (node (node (node (node (node (node (node (node p1417 p1417) p1417) p1306) (node (node (node p1417 p1417) p1417) p1306)) (node (node (node p1417 p1417) p1417) p1306)) p1307) (node (node (node (node (node (node p1417 p1417) p1417) p1306) (node (node (node p1417 p1417) p1417) p1306)) (node (node (node p1417 p1417) p1417) p1306)) p1307)) (node (node (node (node (node (node p1417 p1417) p1417) p1306) (node (node (node p1417 p1417) p1417) p1306)) (node (node (node p1417 p1417) p1417) p1306)) p1307)) v0) p1307
                · obtain ⟨p1439, p1440, ea79, eb79⟩ := c2_elim hm79
                  have e79_0 : (node (node (node p1417 p1417) p1417) p1306) = p1307 := by grind
                  subst e79_0
                  have e79_1 : (node (node (node p1417 p1417) p1417) p1306) = p1439 := by grind
                  subst e79_1
                  have e79_2 : v0 = p1440 := by grind
                  subst e79_2
                  rw [op_c2 hn78 hm79]
                  show v0 = v0
                  rfl
                · have hn80 : ¬ c3 (node (node (node (node (node (node (node (node (node p1417 p1417) p1417) p1306) (node (node (node p1417 p1417) p1417) p1306)) (node (node (node p1417 p1417) p1417) p1306)) p1307) (node (node (node (node (node (node p1417 p1417) p1417) p1306) (node (node (node p1417 p1417) p1417) p1306)) (node (node (node p1417 p1417) p1417) p1306)) p1307)) (node (node (node (node (node (node p1417 p1417) p1417) p1306) (node (node (node p1417 p1417) p1417) p1306)) (node (node (node p1417 p1417) p1417) p1306)) p1307)) v0) p1307 := by
                    intro h
                    obtain ⟨p1456, p1457, p1458, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hy81 : c4 (node (node (node (node (node (node (node (node (node p1417 p1417) p1417) p1306) (node (node (node p1417 p1417) p1417) p1306)) (node (node (node p1417 p1417) p1417) p1306)) p1307) (node (node (node (node (node (node p1417 p1417) p1417) p1306) (node (node (node p1417 p1417) p1417) p1306)) (node (node (node p1417 p1417) p1417) p1306)) p1307)) (node (node (node (node (node (node p1417 p1417) p1417) p1306) (node (node (node p1417 p1417) p1417) p1306)) (node (node (node p1417 p1417) p1417) p1306)) p1307)) v0) p1307 := c4_intro (node (node (node p1417 p1417) p1417) p1306) p1307 v0
                  rw [op_c4 hn78 hm79 hn80 hy81]
                  show v0 = v0
                  rfl
              · rw [op_free hm62 hm67 hm72 hm77]
                show v0 = (op (node (node (node (node p1305 p1307) (node p1305 p1307)) (node p1305 p1307)) v0) (node (node p1305 p1307) p1306))
                by_cases hm82 : c1 (node (node (node (node p1305 p1307) (node p1305 p1307)) (node p1305 p1307)) v0) (node (node p1305 p1307) p1306)
                · obtain ⟨p1462, p1463, p1464, ea82, eb82⟩ := c1_elim hm82
                  have e82_0 : (node p1464 (node p1305 p1307)) = p1306 := by grind
                  subst e82_0
                  have e82_1 : (node p1305 p1307) = p1462 := by grind
                  subst e82_1
                  have e82_2 : v0 = p1463 := by grind
                  subst e82_2
                  rw [op_c1 hm82]
                  show v0 = v0
                  rfl
                · have hn83 : ¬ c2 (node (node (node (node p1305 p1307) (node p1305 p1307)) (node p1305 p1307)) v0) (node (node p1305 p1307) p1306) := by
                    intro h
                    obtain ⟨p1484, p1485, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hy84 : c3 (node (node (node (node p1305 p1307) (node p1305 p1307)) (node p1305 p1307)) v0) (node (node p1305 p1307) p1306) := c3_intro (node p1305 p1307) v0 p1306
                  rw [op_c3 hm82 hn83 hy84]
                  show v0 = v0
                  rfl
      · by_cases hm85 : c4 v2 v1
        · obtain ⟨p1489, p1490, p1491, ea85, eb85⟩ := c4_elim hm85
          have e85_0 : (node (node (node (node (node (node p1489 p1489) p1489) v1) (node (node (node p1489 p1489) p1489) v1)) (node (node (node p1489 p1489) p1489) v1)) p1491) = v2 := by grind
          subst e85_0
          have e85_1 : v1 = p1490 := by grind
          subst e85_1
          rw [op_c4 hm13 hm37 hm61 hm85]
          show v0 = (op (node (node (node v1 v1) v1) v0) (op v1 p1491))
          by_cases hm86 : c1 v1 p1491
          · obtain ⟨p1503, p1504, p1505, ea86, eb86⟩ := c1_elim hm86
            have e86_0 : (node (node (node p1503 p1503) p1503) p1504) = v1 := by grind
            subst e86_0
            have e86_1 : (node p1503 (node p1505 p1503)) = p1491 := by grind
            subst e86_1
            rw [op_c1 hm86]
            show v0 = (op (node (node (node (node (node (node p1503 p1503) p1503) p1504) (node (node (node p1503 p1503) p1503) p1504)) (node (node (node p1503 p1503) p1503) p1504)) v0) p1504)
            have hn87 : ¬ c1 (node (node (node (node (node (node p1503 p1503) p1503) p1504) (node (node (node p1503 p1503) p1503) p1504)) (node (node (node p1503 p1503) p1503) p1504)) v0) p1504 := by
              intro h
              obtain ⟨p1517, p1518, p1519, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            by_cases hm88 : c2 (node (node (node (node (node (node p1503 p1503) p1503) p1504) (node (node (node p1503 p1503) p1503) p1504)) (node (node (node p1503 p1503) p1503) p1504)) v0) p1504
            · obtain ⟨p1520, p1521, ea88, eb88⟩ := c2_elim hm88
              have e88_0 : p1503 = p1504 := by grind
              subst e88_0
              have e88_1 : p1503 = p1520 := by grind
              subst e88_1
              have e88_2 : v0 = p1521 := by grind
              subst e88_2
              rw [op_c2 hn87 hm88]
              show v0 = v0
              rfl
            · have hn89 : ¬ c3 (node (node (node (node (node (node p1503 p1503) p1503) p1504) (node (node (node p1503 p1503) p1503) p1504)) (node (node (node p1503 p1503) p1503) p1504)) v0) p1504 := by
                intro h
                obtain ⟨p1532, p1533, p1534, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hy90 : c4 (node (node (node (node (node (node p1503 p1503) p1503) p1504) (node (node (node p1503 p1503) p1503) p1504)) (node (node (node p1503 p1503) p1503) p1504)) v0) p1504 := c4_intro p1503 p1504 v0
              rw [op_c4 hn87 hm88 hn89 hy90]
              show v0 = v0
              rfl
          · by_cases hm91 : c2 v1 p1491
            · obtain ⟨p1538, p1539, ea91, eb91⟩ := c2_elim hm91
              have e91_0 : (node (node (node (node (node (node p1491 p1491) p1491) p1491) (node (node (node p1491 p1491) p1491) p1491)) (node (node (node p1491 p1491) p1491) p1491)) p1539) = v1 := by grind
              subst e91_0
              have e91_1 : p1491 = p1538 := by grind
              subst e91_1
              rw [op_c2 hm86 hm91]
              show v0 = (op (node (node (node (node (node (node (node (node (node p1491 p1491) p1491) p1491) (node (node (node p1491 p1491) p1491) p1491)) (node (node (node p1491 p1491) p1491) p1491)) p1539) (node (node (node (node (node (node p1491 p1491) p1491) p1491) (node (node (node p1491 p1491) p1491) p1491)) (node (node (node p1491 p1491) p1491) p1491)) p1539)) (node (node (node (node (node (node p1491 p1491) p1491) p1491) (node (node (node p1491 p1491) p1491) p1491)) (node (node (node p1491 p1491) p1491) p1491)) p1539)) v0) p1539)
              have hn92 : ¬ c1 (node (node (node (node (node (node (node (node (node p1491 p1491) p1491) p1491) (node (node (node p1491 p1491) p1491) p1491)) (node (node (node p1491 p1491) p1491) p1491)) p1539) (node (node (node (node (node (node p1491 p1491) p1491) p1491) (node (node (node p1491 p1491) p1491) p1491)) (node (node (node p1491 p1491) p1491) p1491)) p1539)) (node (node (node (node (node (node p1491 p1491) p1491) p1491) (node (node (node p1491 p1491) p1491) p1491)) (node (node (node p1491 p1491) p1491) p1491)) p1539)) v0) p1539 := by
                intro h
                obtain ⟨p1553, p1554, p1555, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              by_cases hm93 : c2 (node (node (node (node (node (node (node (node (node p1491 p1491) p1491) p1491) (node (node (node p1491 p1491) p1491) p1491)) (node (node (node p1491 p1491) p1491) p1491)) p1539) (node (node (node (node (node (node p1491 p1491) p1491) p1491) (node (node (node p1491 p1491) p1491) p1491)) (node (node (node p1491 p1491) p1491) p1491)) p1539)) (node (node (node (node (node (node p1491 p1491) p1491) p1491) (node (node (node p1491 p1491) p1491) p1491)) (node (node (node p1491 p1491) p1491) p1491)) p1539)) v0) p1539
              · obtain ⟨p1556, p1557, ea93, eb93⟩ := c2_elim hm93
                have e93_0 : (node (node (node p1491 p1491) p1491) p1491) = p1539 := by grind
                subst e93_0
                have e93_1 : (node (node (node p1491 p1491) p1491) p1491) = p1556 := by grind
                subst e93_1
                have e93_2 : v0 = p1557 := by grind
                subst e93_2
                rw [op_c2 hn92 hm93]
                show v0 = v0
                rfl
              · have hn94 : ¬ c3 (node (node (node (node (node (node (node (node (node p1491 p1491) p1491) p1491) (node (node (node p1491 p1491) p1491) p1491)) (node (node (node p1491 p1491) p1491) p1491)) p1539) (node (node (node (node (node (node p1491 p1491) p1491) p1491) (node (node (node p1491 p1491) p1491) p1491)) (node (node (node p1491 p1491) p1491) p1491)) p1539)) (node (node (node (node (node (node p1491 p1491) p1491) p1491) (node (node (node p1491 p1491) p1491) p1491)) (node (node (node p1491 p1491) p1491) p1491)) p1539)) v0) p1539 := by
                  intro h
                  obtain ⟨p1571, p1572, p1573, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hy95 : c4 (node (node (node (node (node (node (node (node (node p1491 p1491) p1491) p1491) (node (node (node p1491 p1491) p1491) p1491)) (node (node (node p1491 p1491) p1491) p1491)) p1539) (node (node (node (node (node (node p1491 p1491) p1491) p1491) (node (node (node p1491 p1491) p1491) p1491)) (node (node (node p1491 p1491) p1491) p1491)) p1539)) (node (node (node (node (node (node p1491 p1491) p1491) p1491) (node (node (node p1491 p1491) p1491) p1491)) (node (node (node p1491 p1491) p1491) p1491)) p1539)) v0) p1539 := c4_intro (node (node (node p1491 p1491) p1491) p1491) p1539 v0
                rw [op_c4 hn92 hm93 hn94 hy95]
                show v0 = v0
                rfl
            · by_cases hm96 : c3 v1 p1491
              · obtain ⟨p1577, p1578, p1579, ea96, eb96⟩ := c3_elim hm96
                have e96_0 : (node (node (node p1577 p1577) p1577) p1578) = v1 := by grind
                subst e96_0
                have e96_1 : (node p1577 p1579) = p1491 := by grind
                subst e96_1
                rw [op_c3 hm86 hm91 hm96]
                show v0 = (op (node (node (node (node (node (node p1577 p1577) p1577) p1578) (node (node (node p1577 p1577) p1577) p1578)) (node (node (node p1577 p1577) p1577) p1578)) v0) p1578)
                have hn97 : ¬ c1 (node (node (node (node (node (node p1577 p1577) p1577) p1578) (node (node (node p1577 p1577) p1577) p1578)) (node (node (node p1577 p1577) p1577) p1578)) v0) p1578 := by
                  intro h
                  obtain ⟨p1596, p1597, p1598, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                by_cases hm98 : c2 (node (node (node (node (node (node p1577 p1577) p1577) p1578) (node (node (node p1577 p1577) p1577) p1578)) (node (node (node p1577 p1577) p1577) p1578)) v0) p1578
                · obtain ⟨p1599, p1600, ea98, eb98⟩ := c2_elim hm98
                  have e98_0 : p1577 = p1578 := by grind
                  subst e98_0
                  have e98_1 : p1577 = p1599 := by grind
                  subst e98_1
                  have e98_2 : v0 = p1600 := by grind
                  subst e98_2
                  rw [op_c2 hn97 hm98]
                  show v0 = v0
                  rfl
                · have hn99 : ¬ c3 (node (node (node (node (node (node p1577 p1577) p1577) p1578) (node (node (node p1577 p1577) p1577) p1578)) (node (node (node p1577 p1577) p1577) p1578)) v0) p1578 := by
                    intro h
                    obtain ⟨p1616, p1617, p1618, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hy100 : c4 (node (node (node (node (node (node p1577 p1577) p1577) p1578) (node (node (node p1577 p1577) p1577) p1578)) (node (node (node p1577 p1577) p1577) p1578)) v0) p1578 := c4_intro p1577 p1578 v0
                  rw [op_c4 hn97 hm98 hn99 hy100]
                  show v0 = v0
                  rfl
              · by_cases hm101 : c4 v1 p1491
                · obtain ⟨p1622, p1623, p1624, ea101, eb101⟩ := c4_elim hm101
                  have e101_0 : (node (node (node (node (node (node p1622 p1622) p1622) p1491) (node (node (node p1622 p1622) p1622) p1491)) (node (node (node p1622 p1622) p1622) p1491)) p1624) = v1 := by grind
                  subst e101_0
                  have e101_1 : p1491 = p1623 := by grind
                  subst e101_1
                  rw [op_c4 hm86 hm91 hm96 hm101]
                  show v0 = (op (node (node (node (node (node (node (node (node (node p1622 p1622) p1622) p1491) (node (node (node p1622 p1622) p1622) p1491)) (node (node (node p1622 p1622) p1622) p1491)) p1624) (node (node (node (node (node (node p1622 p1622) p1622) p1491) (node (node (node p1622 p1622) p1622) p1491)) (node (node (node p1622 p1622) p1622) p1491)) p1624)) (node (node (node (node (node (node p1622 p1622) p1622) p1491) (node (node (node p1622 p1622) p1622) p1491)) (node (node (node p1622 p1622) p1622) p1491)) p1624)) v0) p1624)
                  have hn102 : ¬ c1 (node (node (node (node (node (node (node (node (node p1622 p1622) p1622) p1491) (node (node (node p1622 p1622) p1622) p1491)) (node (node (node p1622 p1622) p1622) p1491)) p1624) (node (node (node (node (node (node p1622 p1622) p1622) p1491) (node (node (node p1622 p1622) p1622) p1491)) (node (node (node p1622 p1622) p1622) p1491)) p1624)) (node (node (node (node (node (node p1622 p1622) p1622) p1491) (node (node (node p1622 p1622) p1622) p1491)) (node (node (node p1622 p1622) p1622) p1491)) p1624)) v0) p1624 := by
                    intro h
                    obtain ⟨p1644, p1645, p1646, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  by_cases hm103 : c2 (node (node (node (node (node (node (node (node (node p1622 p1622) p1622) p1491) (node (node (node p1622 p1622) p1622) p1491)) (node (node (node p1622 p1622) p1622) p1491)) p1624) (node (node (node (node (node (node p1622 p1622) p1622) p1491) (node (node (node p1622 p1622) p1622) p1491)) (node (node (node p1622 p1622) p1622) p1491)) p1624)) (node (node (node (node (node (node p1622 p1622) p1622) p1491) (node (node (node p1622 p1622) p1622) p1491)) (node (node (node p1622 p1622) p1622) p1491)) p1624)) v0) p1624
                  · obtain ⟨p1647, p1648, ea103, eb103⟩ := c2_elim hm103
                    have e103_0 : (node (node (node p1622 p1622) p1622) p1491) = p1624 := by grind
                    subst e103_0
                    have e103_1 : (node (node (node p1622 p1622) p1622) p1491) = p1647 := by grind
                    subst e103_1
                    have e103_2 : v0 = p1648 := by grind
                    subst e103_2
                    rw [op_c2 hn102 hm103]
                    show v0 = v0
                    rfl
                  · have hn104 : ¬ c3 (node (node (node (node (node (node (node (node (node p1622 p1622) p1622) p1491) (node (node (node p1622 p1622) p1622) p1491)) (node (node (node p1622 p1622) p1622) p1491)) p1624) (node (node (node (node (node (node p1622 p1622) p1622) p1491) (node (node (node p1622 p1622) p1622) p1491)) (node (node (node p1622 p1622) p1622) p1491)) p1624)) (node (node (node (node (node (node p1622 p1622) p1622) p1491) (node (node (node p1622 p1622) p1622) p1491)) (node (node (node p1622 p1622) p1622) p1491)) p1624)) v0) p1624 := by
                      intro h
                      obtain ⟨p1667, p1668, p1669, ea, eb⟩ := c3_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      grind [sz]
                    have hy105 : c4 (node (node (node (node (node (node (node (node (node p1622 p1622) p1622) p1491) (node (node (node p1622 p1622) p1622) p1491)) (node (node (node p1622 p1622) p1622) p1491)) p1624) (node (node (node (node (node (node p1622 p1622) p1622) p1491) (node (node (node p1622 p1622) p1622) p1491)) (node (node (node p1622 p1622) p1622) p1491)) p1624)) (node (node (node (node (node (node p1622 p1622) p1622) p1491) (node (node (node p1622 p1622) p1622) p1491)) (node (node (node p1622 p1622) p1622) p1491)) p1624)) v0) p1624 := c4_intro (node (node (node p1622 p1622) p1622) p1491) p1624 v0
                    rw [op_c4 hn102 hm103 hn104 hy105]
                    show v0 = v0
                    rfl
                · rw [op_free hm86 hm91 hm96 hm101]
                  show v0 = (op (node (node (node v1 v1) v1) v0) (node v1 p1491))
                  by_cases hm106 : c1 (node (node (node v1 v1) v1) v0) (node v1 p1491)
                  · obtain ⟨p1673, p1674, p1675, ea106, eb106⟩ := c1_elim hm106
                    have e106_0 : (node p1675 v1) = p1491 := by grind
                    subst e106_0
                    have e106_1 : v1 = p1673 := by grind
                    subst e106_1
                    have e106_2 : v0 = p1674 := by grind
                    subst e106_2
                    rw [op_c1 hm106]
                    show v0 = v0
                    rfl
                  · have hn107 : ¬ c2 (node (node (node v1 v1) v1) v0) (node v1 p1491) := by
                      intro h
                      obtain ⟨p1698, p1699, ea, eb⟩ := c2_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      grind [sz]
                    have hy108 : c3 (node (node (node v1 v1) v1) v0) (node v1 p1491) := c3_intro v1 v0 p1491
                    rw [op_c3 hm106 hn107 hy108]
                    show v0 = v0
                    rfl
        · rw [op_free hm13 hm37 hm61 hm85]
          show v0 = (op (node (node (node v1 v1) v1) v0) (op v1 (node v2 v1)))
          by_cases hm109 : c1 v1 (node v2 v1)
          · obtain ⟨p1703, p1704, p1705, ea109, eb109⟩ := c1_elim hm109
            have e109_0 : (node (node (node v2 v2) v2) v2) = v1 := by grind
            subst e109_0
            have e109_1 : v2 = p1703 := by grind
            subst e109_1
            have e109_2 : v2 = p1704 := by grind
            subst e109_2
            have e109_3 : (node (node v2 v2) v2) = p1705 := by grind
            subst e109_3
            rw [op_c1 hm109]
            show v0 = (op (node (node (node (node (node (node v2 v2) v2) v2) (node (node (node v2 v2) v2) v2)) (node (node (node v2 v2) v2) v2)) v0) v2)
            have hn110 : ¬ c1 (node (node (node (node (node (node v2 v2) v2) v2) (node (node (node v2 v2) v2) v2)) (node (node (node v2 v2) v2) v2)) v0) v2 := by
              intro h
              obtain ⟨p1720, p1721, p1722, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hy111 : c2 (node (node (node (node (node (node v2 v2) v2) v2) (node (node (node v2 v2) v2) v2)) (node (node (node v2 v2) v2) v2)) v0) v2 := c2_intro v2 v0
            rw [op_c2 hn110 hy111]
            show v0 = v0
            rfl
          · have hn112 : ¬ c2 v1 (node v2 v1) := by
              intro h
              obtain ⟨p1725, p1726, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            by_cases hm113 : c3 v1 (node v2 v1)
            · obtain ⟨p1727, p1728, p1729, ea113, eb113⟩ := c3_elim hm113
              have e113_0 : (node (node (node v2 v2) v2) p1728) = v1 := by grind
              subst e113_0
              have e113_1 : v2 = p1727 := by grind
              subst e113_1
              have e113_2 : (node (node (node v2 v2) v2) p1728) = p1729 := by grind
              subst e113_2
              rw [op_c3 hm109 hn112 hm113]
              show v0 = (op (node (node (node (node (node (node v2 v2) v2) p1728) (node (node (node v2 v2) v2) p1728)) (node (node (node v2 v2) v2) p1728)) v0) p1728)
              have hn114 : ¬ c1 (node (node (node (node (node (node v2 v2) v2) p1728) (node (node (node v2 v2) v2) p1728)) (node (node (node v2 v2) v2) p1728)) v0) p1728 := by
                intro h
                obtain ⟨p1747, p1748, p1749, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn115 : ¬ c2 (node (node (node (node (node (node v2 v2) v2) p1728) (node (node (node v2 v2) v2) p1728)) (node (node (node v2 v2) v2) p1728)) v0) p1728 := by
                intro h
                obtain ⟨p1750, p1751, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                have w := c1_intro v2 v2 (node (node v2 v2) v2)
                grind [sz]
              have hn116 : ¬ c3 (node (node (node (node (node (node v2 v2) v2) p1728) (node (node (node v2 v2) v2) p1728)) (node (node (node v2 v2) v2) p1728)) v0) p1728 := by
                intro h
                obtain ⟨p1766, p1767, p1768, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hy117 : c4 (node (node (node (node (node (node v2 v2) v2) p1728) (node (node (node v2 v2) v2) p1728)) (node (node (node v2 v2) v2) p1728)) v0) p1728 := c4_intro v2 p1728 v0
              rw [op_c4 hn114 hn115 hn116 hy117]
              show v0 = v0
              rfl
            · have hn118 : ¬ c4 v1 (node v2 v1) := by
                intro h
                obtain ⟨p1772, p1773, p1774, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              rw [op_free hm109 hn112 hm113 hn118]
              show v0 = (op (node (node (node v1 v1) v1) v0) (node v1 (node v2 v1)))
              have hy119 : c1 (node (node (node v1 v1) v1) v0) (node v1 (node v2 v1)) := c1_intro v1 v0 v2
              rw [op_c1 hy119]
              show v0 = v0
              rfl

end MDLab.TermModel.A5323c890ee

#print axioms MDLab.TermModel.A5323c890ee.law
