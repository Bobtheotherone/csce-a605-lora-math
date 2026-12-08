/-!
# A term model for  x = ((((y*y)*x)*y)*(x*(z*y)))*y  (3 rules)

Written by p8/leanmodel9.py from the exact completion (p8/kb9.py) of the law.  Carrier: all binary trees;
product: the first rule whose left side the pair matches, else the node.  Core Lean 4, no imports.
-/

namespace MDLab.TermModel.A09b0998004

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

/-- rule 1:  (node (node (node (node X0 X0) (node (node (node (node X1 X1) X2) X1) X3)) X0) X2) * X0  ->  (node (node (node (node X1 X1) X2) X1) X3) -/
def c1 (a b : Tr) : Prop := a = (node (node (node (node (l (l (l (l a)))) (l (l (l (l a))))) (node (node (node (node (l (l (l (l (r (l (l a))))))) (l (l (l (l (r (l (l a)))))))) (r (l (l (r (l (l a))))))) (l (l (l (l (r (l (l a)))))))) (r (r (l (l a)))))) (l (l (l (l a))))) (r (l (l (r (l (l a))))))) ∧ b = (l (l (l (l a))))

instance (a b : Tr) : Decidable (c1 a b) := by unfold c1; exact inferInstance

theorem c1_elim {a b : Tr} (h : c1 a b) : ∃ X0 X1 X2 X3, a = (node (node (node (node X0 X0) (node (node (node (node X1 X1) X2) X1) X3)) X0) X2) ∧ b = X0 :=
  ⟨(l (l (l (l a)))), (l (l (l (l (r (l (l a))))))), (r (l (l (r (l (l a)))))), (r (r (l (l a)))), h.1, h.2⟩

theorem c1_intro (X0 X1 X2 X3 : Tr) : c1 (node (node (node (node X0 X0) (node (node (node (node X1 X1) X2) X1) X3)) X0) X2) X0 := by
  simp [c1, l, r]

/-- rule 2:  (node (node (node (node X0 X0) X1) X0) (node X1 X2)) * X0  ->  X1 -/
def c2 (a b : Tr) : Prop := a = (node (node (node (node (l (l (l (l a)))) (l (l (l (l a))))) (r (l (l a)))) (l (l (l (l a))))) (node (r (l (l a))) (r (r a)))) ∧ b = (l (l (l (l a))))

instance (a b : Tr) : Decidable (c2 a b) := by unfold c2; exact inferInstance

theorem c2_elim {a b : Tr} (h : c2 a b) : ∃ X0 X1 X2, a = (node (node (node (node X0 X0) X1) X0) (node X1 X2)) ∧ b = X0 :=
  ⟨(l (l (l (l a)))), (r (l (l a))), (r (r a)), h.1, h.2⟩

theorem c2_intro (X0 X1 X2 : Tr) : c2 (node (node (node (node X0 X0) X1) X0) (node X1 X2)) X0 := by
  simp [c2, l, r]

/-- rule 3:  (node (node (node (node X0 X0) X1) X0) (node X1 (node X2 X0))) * X0  ->  X1 -/
def c3 (a b : Tr) : Prop := a = (node (node (node (node (l (l (l (l a)))) (l (l (l (l a))))) (r (l (l a)))) (l (l (l (l a))))) (node (r (l (l a))) (node (l (r (r a))) (l (l (l (l a))))))) ∧ b = (l (l (l (l a))))

instance (a b : Tr) : Decidable (c3 a b) := by unfold c3; exact inferInstance

theorem c3_elim {a b : Tr} (h : c3 a b) : ∃ X0 X1 X2, a = (node (node (node (node X0 X0) X1) X0) (node X1 (node X2 X0))) ∧ b = X0 :=
  ⟨(l (l (l (l a)))), (r (l (l a))), (l (r (r a))), h.1, h.2⟩

theorem c3_intro (X0 X1 X2 : Tr) : c3 (node (node (node (node X0 X0) X1) X0) (node X1 (node X2 X0))) X0 := by
  simp [c3, l, r]

def op (a b : Tr) : Tr := if c1 a b then (node (node (node (node (l (l (l (l (r (l (l a))))))) (l (l (l (l (r (l (l a)))))))) (r (l (l (r (l (l a))))))) (l (l (l (l (r (l (l a)))))))) (r (r (l (l a))))) else if c2 a b then (r (l (l a))) else if c3 a b then (r (l (l a))) else node a b

theorem op_free {a b : Tr} (h1 : ¬ c1 a b) (h2 : ¬ c2 a b) (h3 : ¬ c3 a b) : op a b = node a b := by
  simp [op, h1, h2, h3]

theorem op_c1 {a b : Tr} (h1 : c1 a b) : op a b = (node (node (node (node (l (l (l (l (r (l (l a))))))) (l (l (l (l (r (l (l a)))))))) (r (l (l (r (l (l a))))))) (l (l (l (l (r (l (l a)))))))) (r (r (l (l a))))) := by
  simp [op, h1]

theorem op_c2 {a b : Tr} (h1 : ¬ c1 a b) (h2 : c2 a b) : op a b = (r (l (l a))) := by
  simp [op, h1, h2]

theorem op_c3 {a b : Tr} (h1 : ¬ c1 a b) (h2 : ¬ c2 a b) (h3 : c3 a b) : op a b = (r (l (l a))) := by
  simp [op, h1, h2, h3]

theorem law (v0 v1 v2 : Tr) : v0 = (op (op (op (op (op v1 v1) v0) v1) (op v0 (op v2 v1))) v1) := by
  have hn1 : ¬ c1 v1 v1 := by
    intro h
    obtain ⟨p1000, p1001, p1002, p1003, ea, eb⟩ := c1_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  have hn2 : ¬ c2 v1 v1 := by
    intro h
    obtain ⟨p1004, p1005, p1006, ea, eb⟩ := c2_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  have hn3 : ¬ c3 v1 v1 := by
    intro h
    obtain ⟨p1007, p1008, p1009, ea, eb⟩ := c3_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  rw [op_free hn1 hn2 hn3]
  show v0 = (op (op (op (op (node v1 v1) v0) v1) (op v0 (op v2 v1))) v1)
  have hn4 : ¬ c1 (node v1 v1) v0 := by
    intro h
    obtain ⟨p1010, p1011, p1012, p1013, ea, eb⟩ := c1_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  have hn5 : ¬ c2 (node v1 v1) v0 := by
    intro h
    obtain ⟨p1014, p1015, p1016, ea, eb⟩ := c2_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  have hn6 : ¬ c3 (node v1 v1) v0 := by
    intro h
    obtain ⟨p1017, p1018, p1019, ea, eb⟩ := c3_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  rw [op_free hn4 hn5 hn6]
  show v0 = (op (op (op (node (node v1 v1) v0) v1) (op v0 (op v2 v1))) v1)
  have hn7 : ¬ c1 (node (node v1 v1) v0) v1 := by
    intro h
    obtain ⟨p1020, p1021, p1022, p1023, ea, eb⟩ := c1_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  have hn8 : ¬ c2 (node (node v1 v1) v0) v1 := by
    intro h
    obtain ⟨p1024, p1025, p1026, ea, eb⟩ := c2_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  have hn9 : ¬ c3 (node (node v1 v1) v0) v1 := by
    intro h
    obtain ⟨p1027, p1028, p1029, ea, eb⟩ := c3_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  rw [op_free hn7 hn8 hn9]
  show v0 = (op (op (node (node (node v1 v1) v0) v1) (op v0 (op v2 v1))) v1)
  by_cases hm10 : c1 v2 v1
  · obtain ⟨p1030, p1031, p1032, p1033, ea10, eb10⟩ := c1_elim hm10
    have e10_0 : (node (node (node (node v1 v1) (node (node (node (node p1031 p1031) p1032) p1031) p1033)) v1) p1032) = v2 := by grind
    subst e10_0
    have e10_1 : v1 = p1030 := by grind
    subst e10_1
    rw [op_c1 hm10]
    show v0 = (op (op (node (node (node v1 v1) v0) v1) (op v0 (node (node (node (node p1031 p1031) p1032) p1031) p1033))) v1)
    by_cases hm11 : c1 v0 (node (node (node (node p1031 p1031) p1032) p1031) p1033)
    · obtain ⟨p1038, p1039, p1040, p1041, ea11, eb11⟩ := c1_elim hm11
      have e11_0 : (node (node (node (node (node (node (node (node p1031 p1031) p1032) p1031) p1033) (node (node (node (node p1031 p1031) p1032) p1031) p1033)) (node (node (node (node p1039 p1039) p1040) p1039) p1041)) (node (node (node (node p1031 p1031) p1032) p1031) p1033)) p1040) = v0 := by grind
      subst e11_0
      have e11_1 : (node (node (node (node p1031 p1031) p1032) p1031) p1033) = p1038 := by grind
      subst e11_1
      rw [op_c1 hm11]
      show (node (node (node (node (node (node (node (node p1031 p1031) p1032) p1031) p1033) (node (node (node (node p1031 p1031) p1032) p1031) p1033)) (node (node (node (node p1039 p1039) p1040) p1039) p1041)) (node (node (node (node p1031 p1031) p1032) p1031) p1033)) p1040) = (op (op (node (node (node v1 v1) (node (node (node (node (node (node (node (node p1031 p1031) p1032) p1031) p1033) (node (node (node (node p1031 p1031) p1032) p1031) p1033)) (node (node (node (node p1039 p1039) p1040) p1039) p1041)) (node (node (node (node p1031 p1031) p1032) p1031) p1033)) p1040)) v1) (node (node (node (node p1039 p1039) p1040) p1039) p1041)) v1)
      have hn12 : ¬ c1 (node (node (node v1 v1) (node (node (node (node (node (node (node (node p1031 p1031) p1032) p1031) p1033) (node (node (node (node p1031 p1031) p1032) p1031) p1033)) (node (node (node (node p1039 p1039) p1040) p1039) p1041)) (node (node (node (node p1031 p1031) p1032) p1031) p1033)) p1040)) v1) (node (node (node (node p1039 p1039) p1040) p1039) p1041) := by
        intro h
        obtain ⟨p1046, p1047, p1048, p1049, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn13 : ¬ c2 (node (node (node v1 v1) (node (node (node (node (node (node (node (node p1031 p1031) p1032) p1031) p1033) (node (node (node (node p1031 p1031) p1032) p1031) p1033)) (node (node (node (node p1039 p1039) p1040) p1039) p1041)) (node (node (node (node p1031 p1031) p1032) p1031) p1033)) p1040)) v1) (node (node (node (node p1039 p1039) p1040) p1039) p1041) := by
        intro h
        obtain ⟨p1050, p1051, p1052, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn14 : ¬ c3 (node (node (node v1 v1) (node (node (node (node (node (node (node (node p1031 p1031) p1032) p1031) p1033) (node (node (node (node p1031 p1031) p1032) p1031) p1033)) (node (node (node (node p1039 p1039) p1040) p1039) p1041)) (node (node (node (node p1031 p1031) p1032) p1031) p1033)) p1040)) v1) (node (node (node (node p1039 p1039) p1040) p1039) p1041) := by
        intro h
        obtain ⟨p1053, p1054, p1055, ea, eb⟩ := c3_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      rw [op_free hn12 hn13 hn14]
      show (node (node (node (node (node (node (node (node p1031 p1031) p1032) p1031) p1033) (node (node (node (node p1031 p1031) p1032) p1031) p1033)) (node (node (node (node p1039 p1039) p1040) p1039) p1041)) (node (node (node (node p1031 p1031) p1032) p1031) p1033)) p1040) = (op (node (node (node (node v1 v1) (node (node (node (node (node (node (node (node p1031 p1031) p1032) p1031) p1033) (node (node (node (node p1031 p1031) p1032) p1031) p1033)) (node (node (node (node p1039 p1039) p1040) p1039) p1041)) (node (node (node (node p1031 p1031) p1032) p1031) p1033)) p1040)) v1) (node (node (node (node p1039 p1039) p1040) p1039) p1041)) v1)
      have hy15 : c1 (node (node (node (node v1 v1) (node (node (node (node (node (node (node (node p1031 p1031) p1032) p1031) p1033) (node (node (node (node p1031 p1031) p1032) p1031) p1033)) (node (node (node (node p1039 p1039) p1040) p1039) p1041)) (node (node (node (node p1031 p1031) p1032) p1031) p1033)) p1040)) v1) (node (node (node (node p1039 p1039) p1040) p1039) p1041)) v1 := c1_intro v1 (node (node (node (node p1031 p1031) p1032) p1031) p1033) (node (node (node (node p1039 p1039) p1040) p1039) p1041) p1040
      rw [op_c1 hy15]
      show (node (node (node (node (node (node (node (node p1031 p1031) p1032) p1031) p1033) (node (node (node (node p1031 p1031) p1032) p1031) p1033)) (node (node (node (node p1039 p1039) p1040) p1039) p1041)) (node (node (node (node p1031 p1031) p1032) p1031) p1033)) p1040) = (node (node (node (node (node (node (node (node p1031 p1031) p1032) p1031) p1033) (node (node (node (node p1031 p1031) p1032) p1031) p1033)) (node (node (node (node p1039 p1039) p1040) p1039) p1041)) (node (node (node (node p1031 p1031) p1032) p1031) p1033)) p1040)
      rfl
    · by_cases hm16 : c2 v0 (node (node (node (node p1031 p1031) p1032) p1031) p1033)
      · obtain ⟨p1060, p1061, p1062, ea16, eb16⟩ := c2_elim hm16
        have e16_0 : (node (node (node (node (node (node (node (node p1031 p1031) p1032) p1031) p1033) (node (node (node (node p1031 p1031) p1032) p1031) p1033)) p1061) (node (node (node (node p1031 p1031) p1032) p1031) p1033)) (node p1061 p1062)) = v0 := by grind
        subst e16_0
        have e16_1 : (node (node (node (node p1031 p1031) p1032) p1031) p1033) = p1060 := by grind
        subst e16_1
        rw [op_c2 hm11 hm16]
        show (node (node (node (node (node (node (node (node p1031 p1031) p1032) p1031) p1033) (node (node (node (node p1031 p1031) p1032) p1031) p1033)) p1061) (node (node (node (node p1031 p1031) p1032) p1031) p1033)) (node p1061 p1062)) = (op (op (node (node (node v1 v1) (node (node (node (node (node (node (node (node p1031 p1031) p1032) p1031) p1033) (node (node (node (node p1031 p1031) p1032) p1031) p1033)) p1061) (node (node (node (node p1031 p1031) p1032) p1031) p1033)) (node p1061 p1062))) v1) p1061) v1)
        have hn17 : ¬ c1 (node (node (node v1 v1) (node (node (node (node (node (node (node (node p1031 p1031) p1032) p1031) p1033) (node (node (node (node p1031 p1031) p1032) p1031) p1033)) p1061) (node (node (node (node p1031 p1031) p1032) p1031) p1033)) (node p1061 p1062))) v1) p1061 := by
          intro h
          obtain ⟨p1070, p1071, p1072, p1073, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn18 : ¬ c2 (node (node (node v1 v1) (node (node (node (node (node (node (node (node p1031 p1031) p1032) p1031) p1033) (node (node (node (node p1031 p1031) p1032) p1031) p1033)) p1061) (node (node (node (node p1031 p1031) p1032) p1031) p1033)) (node p1061 p1062))) v1) p1061 := by
          intro h
          obtain ⟨p1074, p1075, p1076, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn19 : ¬ c3 (node (node (node v1 v1) (node (node (node (node (node (node (node (node p1031 p1031) p1032) p1031) p1033) (node (node (node (node p1031 p1031) p1032) p1031) p1033)) p1061) (node (node (node (node p1031 p1031) p1032) p1031) p1033)) (node p1061 p1062))) v1) p1061 := by
          intro h
          obtain ⟨p1077, p1078, p1079, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn17 hn18 hn19]
        show (node (node (node (node (node (node (node (node p1031 p1031) p1032) p1031) p1033) (node (node (node (node p1031 p1031) p1032) p1031) p1033)) p1061) (node (node (node (node p1031 p1031) p1032) p1031) p1033)) (node p1061 p1062)) = (op (node (node (node (node v1 v1) (node (node (node (node (node (node (node (node p1031 p1031) p1032) p1031) p1033) (node (node (node (node p1031 p1031) p1032) p1031) p1033)) p1061) (node (node (node (node p1031 p1031) p1032) p1031) p1033)) (node p1061 p1062))) v1) p1061) v1)
        have hy20 : c1 (node (node (node (node v1 v1) (node (node (node (node (node (node (node (node p1031 p1031) p1032) p1031) p1033) (node (node (node (node p1031 p1031) p1032) p1031) p1033)) p1061) (node (node (node (node p1031 p1031) p1032) p1031) p1033)) (node p1061 p1062))) v1) p1061) v1 := c1_intro v1 (node (node (node (node p1031 p1031) p1032) p1031) p1033) p1061 (node p1061 p1062)
        rw [op_c1 hy20]
        show (node (node (node (node (node (node (node (node p1031 p1031) p1032) p1031) p1033) (node (node (node (node p1031 p1031) p1032) p1031) p1033)) p1061) (node (node (node (node p1031 p1031) p1032) p1031) p1033)) (node p1061 p1062)) = (node (node (node (node (node (node (node (node p1031 p1031) p1032) p1031) p1033) (node (node (node (node p1031 p1031) p1032) p1031) p1033)) p1061) (node (node (node (node p1031 p1031) p1032) p1031) p1033)) (node p1061 p1062))
        rfl
      · have hn21 : ¬ c3 v0 (node (node (node (node p1031 p1031) p1032) p1031) p1033) := by
          intro h
          obtain ⟨p1084, p1085, p1086, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          have w := c2_intro (node (node (node (node p1031 p1031) p1032) p1031) p1033) p1085 (node p1086 (node (node (node (node p1031 p1031) p1032) p1031) p1033))
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hm11 hm16 hn21]
        show v0 = (op (op (node (node (node v1 v1) v0) v1) (node v0 (node (node (node (node p1031 p1031) p1032) p1031) p1033))) v1)
        have hn22 : ¬ c1 (node (node (node v1 v1) v0) v1) (node v0 (node (node (node (node p1031 p1031) p1032) p1031) p1033)) := by
          intro h
          obtain ⟨p1094, p1095, p1096, p1097, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn23 : ¬ c2 (node (node (node v1 v1) v0) v1) (node v0 (node (node (node (node p1031 p1031) p1032) p1031) p1033)) := by
          intro h
          obtain ⟨p1098, p1099, p1100, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn24 : ¬ c3 (node (node (node v1 v1) v0) v1) (node v0 (node (node (node (node p1031 p1031) p1032) p1031) p1033)) := by
          intro h
          obtain ⟨p1101, p1102, p1103, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn22 hn23 hn24]
        show v0 = (op (node (node (node (node v1 v1) v0) v1) (node v0 (node (node (node (node p1031 p1031) p1032) p1031) p1033))) v1)
        have hn25 : ¬ c1 (node (node (node (node v1 v1) v0) v1) (node v0 (node (node (node (node p1031 p1031) p1032) p1031) p1033))) v1 := by
          intro h
          obtain ⟨p1104, p1105, p1106, p1107, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hy26 : c2 (node (node (node (node v1 v1) v0) v1) (node v0 (node (node (node (node p1031 p1031) p1032) p1031) p1033))) v1 := c2_intro v1 v0 (node (node (node (node p1031 p1031) p1032) p1031) p1033)
        rw [op_c2 hn25 hy26]
        show v0 = v0
        rfl
  · by_cases hm27 : c2 v2 v1
    · obtain ⟨p1111, p1112, p1113, ea27, eb27⟩ := c2_elim hm27
      have e27_0 : (node (node (node (node v1 v1) p1112) v1) (node p1112 p1113)) = v2 := by grind
      subst e27_0
      have e27_1 : v1 = p1111 := by grind
      subst e27_1
      rw [op_c2 hm10 hm27]
      show v0 = (op (op (node (node (node v1 v1) v0) v1) (op v0 p1112)) v1)
      by_cases hm28 : c1 v0 p1112
      · obtain ⟨p1121, p1122, p1123, p1124, ea28, eb28⟩ := c1_elim hm28
        have e28_0 : (node (node (node (node p1112 p1112) (node (node (node (node p1122 p1122) p1123) p1122) p1124)) p1112) p1123) = v0 := by grind
        subst e28_0
        have e28_1 : p1112 = p1121 := by grind
        subst e28_1
        rw [op_c1 hm28]
        show (node (node (node (node p1112 p1112) (node (node (node (node p1122 p1122) p1123) p1122) p1124)) p1112) p1123) = (op (op (node (node (node v1 v1) (node (node (node (node p1112 p1112) (node (node (node (node p1122 p1122) p1123) p1122) p1124)) p1112) p1123)) v1) (node (node (node (node p1122 p1122) p1123) p1122) p1124)) v1)
        have hn29 : ¬ c1 (node (node (node v1 v1) (node (node (node (node p1112 p1112) (node (node (node (node p1122 p1122) p1123) p1122) p1124)) p1112) p1123)) v1) (node (node (node (node p1122 p1122) p1123) p1122) p1124) := by
          intro h
          obtain ⟨p1133, p1134, p1135, p1136, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn30 : ¬ c2 (node (node (node v1 v1) (node (node (node (node p1112 p1112) (node (node (node (node p1122 p1122) p1123) p1122) p1124)) p1112) p1123)) v1) (node (node (node (node p1122 p1122) p1123) p1122) p1124) := by
          intro h
          obtain ⟨p1137, p1138, p1139, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn31 : ¬ c3 (node (node (node v1 v1) (node (node (node (node p1112 p1112) (node (node (node (node p1122 p1122) p1123) p1122) p1124)) p1112) p1123)) v1) (node (node (node (node p1122 p1122) p1123) p1122) p1124) := by
          intro h
          obtain ⟨p1140, p1141, p1142, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn29 hn30 hn31]
        show (node (node (node (node p1112 p1112) (node (node (node (node p1122 p1122) p1123) p1122) p1124)) p1112) p1123) = (op (node (node (node (node v1 v1) (node (node (node (node p1112 p1112) (node (node (node (node p1122 p1122) p1123) p1122) p1124)) p1112) p1123)) v1) (node (node (node (node p1122 p1122) p1123) p1122) p1124)) v1)
        have hy32 : c1 (node (node (node (node v1 v1) (node (node (node (node p1112 p1112) (node (node (node (node p1122 p1122) p1123) p1122) p1124)) p1112) p1123)) v1) (node (node (node (node p1122 p1122) p1123) p1122) p1124)) v1 := c1_intro v1 p1112 (node (node (node (node p1122 p1122) p1123) p1122) p1124) p1123
        rw [op_c1 hy32]
        show (node (node (node (node p1112 p1112) (node (node (node (node p1122 p1122) p1123) p1122) p1124)) p1112) p1123) = (node (node (node (node p1112 p1112) (node (node (node (node p1122 p1122) p1123) p1122) p1124)) p1112) p1123)
        rfl
      · by_cases hm33 : c2 v0 p1112
        · obtain ⟨p1147, p1148, p1149, ea33, eb33⟩ := c2_elim hm33
          have e33_0 : (node (node (node (node p1112 p1112) p1148) p1112) (node p1148 p1149)) = v0 := by grind
          subst e33_0
          have e33_1 : p1112 = p1147 := by grind
          subst e33_1
          rw [op_c2 hm28 hm33]
          show (node (node (node (node p1112 p1112) p1148) p1112) (node p1148 p1149)) = (op (op (node (node (node v1 v1) (node (node (node (node p1112 p1112) p1148) p1112) (node p1148 p1149))) v1) p1148) v1)
          have hn34 : ¬ c1 (node (node (node v1 v1) (node (node (node (node p1112 p1112) p1148) p1112) (node p1148 p1149))) v1) p1148 := by
            intro h
            obtain ⟨p1161, p1162, p1163, p1164, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn35 : ¬ c2 (node (node (node v1 v1) (node (node (node (node p1112 p1112) p1148) p1112) (node p1148 p1149))) v1) p1148 := by
            intro h
            obtain ⟨p1165, p1166, p1167, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn36 : ¬ c3 (node (node (node v1 v1) (node (node (node (node p1112 p1112) p1148) p1112) (node p1148 p1149))) v1) p1148 := by
            intro h
            obtain ⟨p1168, p1169, p1170, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn34 hn35 hn36]
          show (node (node (node (node p1112 p1112) p1148) p1112) (node p1148 p1149)) = (op (node (node (node (node v1 v1) (node (node (node (node p1112 p1112) p1148) p1112) (node p1148 p1149))) v1) p1148) v1)
          have hy37 : c1 (node (node (node (node v1 v1) (node (node (node (node p1112 p1112) p1148) p1112) (node p1148 p1149))) v1) p1148) v1 := c1_intro v1 p1112 p1148 (node p1148 p1149)
          rw [op_c1 hy37]
          show (node (node (node (node p1112 p1112) p1148) p1112) (node p1148 p1149)) = (node (node (node (node p1112 p1112) p1148) p1112) (node p1148 p1149))
          rfl
        · have hn38 : ¬ c3 v0 p1112 := by
            intro h
            obtain ⟨p1175, p1176, p1177, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            have w := c2_intro p1112 p1176 (node p1177 p1112)
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hm28 hm33 hn38]
          show v0 = (op (op (node (node (node v1 v1) v0) v1) (node v0 p1112)) v1)
          have hn39 : ¬ c1 (node (node (node v1 v1) v0) v1) (node v0 p1112) := by
            intro h
            obtain ⟨p1189, p1190, p1191, p1192, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn40 : ¬ c2 (node (node (node v1 v1) v0) v1) (node v0 p1112) := by
            intro h
            obtain ⟨p1193, p1194, p1195, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn41 : ¬ c3 (node (node (node v1 v1) v0) v1) (node v0 p1112) := by
            intro h
            obtain ⟨p1196, p1197, p1198, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn39 hn40 hn41]
          show v0 = (op (node (node (node (node v1 v1) v0) v1) (node v0 p1112)) v1)
          have hn42 : ¬ c1 (node (node (node (node v1 v1) v0) v1) (node v0 p1112)) v1 := by
            intro h
            obtain ⟨p1199, p1200, p1201, p1202, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hy43 : c2 (node (node (node (node v1 v1) v0) v1) (node v0 p1112)) v1 := c2_intro v1 v0 p1112
          rw [op_c2 hn42 hy43]
          show v0 = v0
          rfl
    · have hn44 : ¬ c3 v2 v1 := by
        intro h
        obtain ⟨p1206, p1207, p1208, ea, eb⟩ := c3_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        have w := c2_intro v1 p1207 (node p1208 v1)
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      rw [op_free hm10 hm27 hn44]
      show v0 = (op (op (node (node (node v1 v1) v0) v1) (op v0 (node v2 v1))) v1)
      by_cases hm45 : c1 v0 (node v2 v1)
      · obtain ⟨p1216, p1217, p1218, p1219, ea45, eb45⟩ := c1_elim hm45
        have e45_0 : (node (node (node (node (node v2 v1) (node v2 v1)) (node (node (node (node p1217 p1217) p1218) p1217) p1219)) (node v2 v1)) p1218) = v0 := by grind
        subst e45_0
        have e45_1 : (node v2 v1) = p1216 := by grind
        subst e45_1
        rw [op_c1 hm45]
        show (node (node (node (node (node v2 v1) (node v2 v1)) (node (node (node (node p1217 p1217) p1218) p1217) p1219)) (node v2 v1)) p1218) = (op (op (node (node (node v1 v1) (node (node (node (node (node v2 v1) (node v2 v1)) (node (node (node (node p1217 p1217) p1218) p1217) p1219)) (node v2 v1)) p1218)) v1) (node (node (node (node p1217 p1217) p1218) p1217) p1219)) v1)
        have hn46 : ¬ c1 (node (node (node v1 v1) (node (node (node (node (node v2 v1) (node v2 v1)) (node (node (node (node p1217 p1217) p1218) p1217) p1219)) (node v2 v1)) p1218)) v1) (node (node (node (node p1217 p1217) p1218) p1217) p1219) := by
          intro h
          obtain ⟨p1231, p1232, p1233, p1234, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn47 : ¬ c2 (node (node (node v1 v1) (node (node (node (node (node v2 v1) (node v2 v1)) (node (node (node (node p1217 p1217) p1218) p1217) p1219)) (node v2 v1)) p1218)) v1) (node (node (node (node p1217 p1217) p1218) p1217) p1219) := by
          intro h
          obtain ⟨p1235, p1236, p1237, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn48 : ¬ c3 (node (node (node v1 v1) (node (node (node (node (node v2 v1) (node v2 v1)) (node (node (node (node p1217 p1217) p1218) p1217) p1219)) (node v2 v1)) p1218)) v1) (node (node (node (node p1217 p1217) p1218) p1217) p1219) := by
          intro h
          obtain ⟨p1238, p1239, p1240, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn46 hn47 hn48]
        show (node (node (node (node (node v2 v1) (node v2 v1)) (node (node (node (node p1217 p1217) p1218) p1217) p1219)) (node v2 v1)) p1218) = (op (node (node (node (node v1 v1) (node (node (node (node (node v2 v1) (node v2 v1)) (node (node (node (node p1217 p1217) p1218) p1217) p1219)) (node v2 v1)) p1218)) v1) (node (node (node (node p1217 p1217) p1218) p1217) p1219)) v1)
        have hy49 : c1 (node (node (node (node v1 v1) (node (node (node (node (node v2 v1) (node v2 v1)) (node (node (node (node p1217 p1217) p1218) p1217) p1219)) (node v2 v1)) p1218)) v1) (node (node (node (node p1217 p1217) p1218) p1217) p1219)) v1 := c1_intro v1 (node v2 v1) (node (node (node (node p1217 p1217) p1218) p1217) p1219) p1218
        rw [op_c1 hy49]
        show (node (node (node (node (node v2 v1) (node v2 v1)) (node (node (node (node p1217 p1217) p1218) p1217) p1219)) (node v2 v1)) p1218) = (node (node (node (node (node v2 v1) (node v2 v1)) (node (node (node (node p1217 p1217) p1218) p1217) p1219)) (node v2 v1)) p1218)
        rfl
      · by_cases hm50 : c2 v0 (node v2 v1)
        · obtain ⟨p1245, p1246, p1247, ea50, eb50⟩ := c2_elim hm50
          have e50_0 : (node (node (node (node (node v2 v1) (node v2 v1)) p1246) (node v2 v1)) (node p1246 p1247)) = v0 := by grind
          subst e50_0
          have e50_1 : (node v2 v1) = p1245 := by grind
          subst e50_1
          rw [op_c2 hm45 hm50]
          show (node (node (node (node (node v2 v1) (node v2 v1)) p1246) (node v2 v1)) (node p1246 p1247)) = (op (op (node (node (node v1 v1) (node (node (node (node (node v2 v1) (node v2 v1)) p1246) (node v2 v1)) (node p1246 p1247))) v1) p1246) v1)
          have hn51 : ¬ c1 (node (node (node v1 v1) (node (node (node (node (node v2 v1) (node v2 v1)) p1246) (node v2 v1)) (node p1246 p1247))) v1) p1246 := by
            intro h
            obtain ⟨p1262, p1263, p1264, p1265, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn52 : ¬ c2 (node (node (node v1 v1) (node (node (node (node (node v2 v1) (node v2 v1)) p1246) (node v2 v1)) (node p1246 p1247))) v1) p1246 := by
            intro h
            obtain ⟨p1266, p1267, p1268, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn53 : ¬ c3 (node (node (node v1 v1) (node (node (node (node (node v2 v1) (node v2 v1)) p1246) (node v2 v1)) (node p1246 p1247))) v1) p1246 := by
            intro h
            obtain ⟨p1269, p1270, p1271, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn51 hn52 hn53]
          show (node (node (node (node (node v2 v1) (node v2 v1)) p1246) (node v2 v1)) (node p1246 p1247)) = (op (node (node (node (node v1 v1) (node (node (node (node (node v2 v1) (node v2 v1)) p1246) (node v2 v1)) (node p1246 p1247))) v1) p1246) v1)
          have hy54 : c1 (node (node (node (node v1 v1) (node (node (node (node (node v2 v1) (node v2 v1)) p1246) (node v2 v1)) (node p1246 p1247))) v1) p1246) v1 := c1_intro v1 (node v2 v1) p1246 (node p1246 p1247)
          rw [op_c1 hy54]
          show (node (node (node (node (node v2 v1) (node v2 v1)) p1246) (node v2 v1)) (node p1246 p1247)) = (node (node (node (node (node v2 v1) (node v2 v1)) p1246) (node v2 v1)) (node p1246 p1247))
          rfl
        · have hn55 : ¬ c3 v0 (node v2 v1) := by
            intro h
            obtain ⟨p1276, p1277, p1278, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            have w := c2_intro (node v2 v1) p1277 (node p1278 (node v2 v1))
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hm45 hm50 hn55]
          show v0 = (op (op (node (node (node v1 v1) v0) v1) (node v0 (node v2 v1))) v1)
          have hn56 : ¬ c1 (node (node (node v1 v1) v0) v1) (node v0 (node v2 v1)) := by
            intro h
            obtain ⟨p1293, p1294, p1295, p1296, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn57 : ¬ c2 (node (node (node v1 v1) v0) v1) (node v0 (node v2 v1)) := by
            intro h
            obtain ⟨p1297, p1298, p1299, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn58 : ¬ c3 (node (node (node v1 v1) v0) v1) (node v0 (node v2 v1)) := by
            intro h
            obtain ⟨p1300, p1301, p1302, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn56 hn57 hn58]
          show v0 = (op (node (node (node (node v1 v1) v0) v1) (node v0 (node v2 v1))) v1)
          have hn59 : ¬ c1 (node (node (node (node v1 v1) v0) v1) (node v0 (node v2 v1))) v1 := by
            intro h
            obtain ⟨p1303, p1304, p1305, p1306, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hy60 : c2 (node (node (node (node v1 v1) v0) v1) (node v0 (node v2 v1))) v1 := c2_intro v1 v0 (node v2 v1)
          rw [op_c2 hn59 hy60]
          show v0 = v0
          rfl

end MDLab.TermModel.A09b0998004

#print axioms MDLab.TermModel.A09b0998004.law
