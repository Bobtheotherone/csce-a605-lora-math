/-!
# A term model for  x = y*(y*(((x*z)*(x*x))*y))  (5 rules)

Written by p8/leanmodel9.py from the exact completion (p8/kb9.py) of the law.  Carrier: all binary trees;
product: the first rule whose left side the pair matches, else the node.  Core Lean 4, no imports.
-/

namespace MDLab.TermModel.A500dff6ecc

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

/-- rule 1:  X0 * (node X0 (node (node X1 (node X2 X2)) X0))  ->  X2 -/
def c1 (a b : Tr) : Prop := b = (node a (node (node (l (l (r b))) (node (l (r (l (r b)))) (l (r (l (r b)))))) a))

instance (a b : Tr) : Decidable (c1 a b) := by unfold c1; exact inferInstance

theorem c1_elim {a b : Tr} (h : c1 a b) : ∃ X0 X1 X2, a = X0 ∧ b = (node X0 (node (node X1 (node X2 X2)) X0)) :=
  ⟨a, (l (l (r b))), (l (r (l (r b)))), rfl, h⟩

theorem c1_intro (X0 X1 X2 : Tr) : c1 X0 (node X0 (node (node X1 (node X2 X2)) X0)) := by
  simp [c1, l, r]

/-- rule 2:  X0 * (node X0 (node (node (node X1 X2) (node X1 X1)) X0))  ->  X1 -/
def c2 (a b : Tr) : Prop := b = (node a (node (node (node (l (l (l (r b)))) (r (l (l (r b))))) (node (l (l (l (r b)))) (l (l (l (r b)))))) a))

instance (a b : Tr) : Decidable (c2 a b) := by unfold c2; exact inferInstance

theorem c2_elim {a b : Tr} (h : c2 a b) : ∃ X0 X1 X2, a = X0 ∧ b = (node X0 (node (node (node X1 X2) (node X1 X1)) X0)) :=
  ⟨a, (l (l (l (r b)))), (r (l (l (r b)))), rfl, h⟩

theorem c2_intro (X0 X1 X2 : Tr) : c2 X0 (node X0 (node (node (node X1 X2) (node X1 X1)) X0)) := by
  simp [c2, l, r]

/-- rule 3:  (node (node (node (node X0 (node X1 X1)) (node X2 X2)) (node X3 X3)) X1) * (node (node (node (node (node X0 (node X1 X1)) (node X2 X2)) (node X3 X3)) X1) X2)  ->  X3 -/
def c3 (a b : Tr) : Prop := a = (node (node (node (node (l (l (l (l a)))) (node (l (r (l (l (l a))))) (l (r (l (l (l a))))))) (node (l (r (l (l a)))) (l (r (l (l a)))))) (node (l (r (l a))) (l (r (l a))))) (l (r (l (l (l a)))))) ∧ b = (node (node (node (node (node (l (l (l (l a)))) (node (l (r (l (l (l a))))) (l (r (l (l (l a))))))) (node (l (r (l (l a)))) (l (r (l (l a)))))) (node (l (r (l a))) (l (r (l a))))) (l (r (l (l (l a)))))) (l (r (l (l a)))))

instance (a b : Tr) : Decidable (c3 a b) := by unfold c3; exact inferInstance

theorem c3_elim {a b : Tr} (h : c3 a b) : ∃ X0 X1 X2 X3, a = (node (node (node (node X0 (node X1 X1)) (node X2 X2)) (node X3 X3)) X1) ∧ b = (node (node (node (node (node X0 (node X1 X1)) (node X2 X2)) (node X3 X3)) X1) X2) :=
  ⟨(l (l (l (l a)))), (l (r (l (l (l a))))), (l (r (l (l a)))), (l (r (l a))), h.1, h.2⟩

theorem c3_intro (X0 X1 X2 X3 : Tr) : c3 (node (node (node (node X0 (node X1 X1)) (node X2 X2)) (node X3 X3)) X1) (node (node (node (node (node X0 (node X1 X1)) (node X2 X2)) (node X3 X3)) X1) X2) := by
  simp [c3, l, r]

/-- rule 4:  (node (node X0 (node X1 X1)) (node (node X2 (node X3 X3)) (node X0 (node X1 X1)))) * (node (node (node X0 (node X1 X1)) (node (node X2 (node X3 X3)) (node X0 (node X1 X1)))) X3)  ->  X1 -/
def c4 (a b : Tr) : Prop := a = (node (node (l (l a)) (node (l (r (l a))) (l (r (l a))))) (node (node (l (l (r a))) (node (l (r (l (r a)))) (l (r (l (r a)))))) (node (l (l a)) (node (l (r (l a))) (l (r (l a))))))) ∧ b = (node (node (node (l (l a)) (node (l (r (l a))) (l (r (l a))))) (node (node (l (l (r a))) (node (l (r (l (r a)))) (l (r (l (r a)))))) (node (l (l a)) (node (l (r (l a))) (l (r (l a))))))) (l (r (l (r a)))))

instance (a b : Tr) : Decidable (c4 a b) := by unfold c4; exact inferInstance

theorem c4_elim {a b : Tr} (h : c4 a b) : ∃ X0 X1 X2 X3, a = (node (node X0 (node X1 X1)) (node (node X2 (node X3 X3)) (node X0 (node X1 X1)))) ∧ b = (node (node (node X0 (node X1 X1)) (node (node X2 (node X3 X3)) (node X0 (node X1 X1)))) X3) :=
  ⟨(l (l a)), (l (r (l a))), (l (l (r a))), (l (r (l (r a)))), h.1, h.2⟩

theorem c4_intro (X0 X1 X2 X3 : Tr) : c4 (node (node X0 (node X1 X1)) (node (node X2 (node X3 X3)) (node X0 (node X1 X1)))) (node (node (node X0 (node X1 X1)) (node (node X2 (node X3 X3)) (node X0 (node X1 X1)))) X3) := by
  simp [c4, l, r]

/-- rule 5:  (node (node (node X0 (node X1 X1)) (node (node X0 (node X1 X1)) (node X0 (node X1 X1)))) X1) * (node (node (node (node X0 (node X1 X1)) (node (node X0 (node X1 X1)) (node X0 (node X1 X1)))) X1) X1)  ->  (node X0 (node X1 X1)) -/
def c5 (a b : Tr) : Prop := a = (node (node (node (l (l (l a))) (node (l (r (l (l a)))) (l (r (l (l a)))))) (node (node (l (l (l a))) (node (l (r (l (l a)))) (l (r (l (l a)))))) (node (l (l (l a))) (node (l (r (l (l a)))) (l (r (l (l a)))))))) (l (r (l (l a))))) ∧ b = (node (node (node (node (l (l (l a))) (node (l (r (l (l a)))) (l (r (l (l a)))))) (node (node (l (l (l a))) (node (l (r (l (l a)))) (l (r (l (l a)))))) (node (l (l (l a))) (node (l (r (l (l a)))) (l (r (l (l a)))))))) (l (r (l (l a))))) (l (r (l (l a)))))

instance (a b : Tr) : Decidable (c5 a b) := by unfold c5; exact inferInstance

theorem c5_elim {a b : Tr} (h : c5 a b) : ∃ X0 X1, a = (node (node (node X0 (node X1 X1)) (node (node X0 (node X1 X1)) (node X0 (node X1 X1)))) X1) ∧ b = (node (node (node (node X0 (node X1 X1)) (node (node X0 (node X1 X1)) (node X0 (node X1 X1)))) X1) X1) :=
  ⟨(l (l (l a))), (l (r (l (l a)))), h.1, h.2⟩

theorem c5_intro (X0 X1 : Tr) : c5 (node (node (node X0 (node X1 X1)) (node (node X0 (node X1 X1)) (node X0 (node X1 X1)))) X1) (node (node (node (node X0 (node X1 X1)) (node (node X0 (node X1 X1)) (node X0 (node X1 X1)))) X1) X1) := by
  simp [c5, l, r]

def op (a b : Tr) : Tr := if c1 a b then (l (r (l (r b)))) else if c2 a b then (l (l (l (r b)))) else if c3 a b then (l (r (l a))) else if c4 a b then (l (r (l a))) else if c5 a b then (node (l (l (l a))) (node (l (r (l (l a)))) (l (r (l (l a)))))) else node a b

theorem op_free {a b : Tr} (h1 : ¬ c1 a b) (h2 : ¬ c2 a b) (h3 : ¬ c3 a b) (h4 : ¬ c4 a b) (h5 : ¬ c5 a b) : op a b = node a b := by
  simp [op, h1, h2, h3, h4, h5]

theorem op_c1 {a b : Tr} (h1 : c1 a b) : op a b = (l (r (l (r b)))) := by
  simp [op, h1]

theorem op_c2 {a b : Tr} (h1 : ¬ c1 a b) (h2 : c2 a b) : op a b = (l (l (l (r b)))) := by
  simp [op, h1, h2]

theorem op_c3 {a b : Tr} (h1 : ¬ c1 a b) (h2 : ¬ c2 a b) (h3 : c3 a b) : op a b = (l (r (l a))) := by
  simp [op, h1, h2, h3]

theorem op_c4 {a b : Tr} (h1 : ¬ c1 a b) (h2 : ¬ c2 a b) (h3 : ¬ c3 a b) (h4 : c4 a b) : op a b = (l (r (l a))) := by
  simp [op, h1, h2, h3, h4]

theorem op_c5 {a b : Tr} (h1 : ¬ c1 a b) (h2 : ¬ c2 a b) (h3 : ¬ c3 a b) (h4 : ¬ c4 a b) (h5 : c5 a b) : op a b = (node (l (l (l a))) (node (l (r (l (l a)))) (l (r (l (l a)))))) := by
  simp [op, h1, h2, h3, h4, h5]

theorem law (v0 v1 v2 : Tr) : v0 = (op v1 (op v1 (op (op (op v0 v2) (op v0 v0)) v1))) := by
  by_cases hm1 : c1 v0 v2
  · obtain ⟨p1000, p1001, p1002, ea1, eb1⟩ := c1_elim hm1
    have e1_0 : (node v0 (node (node p1001 (node p1002 p1002)) v0)) = v2 := by grind
    subst e1_0
    have e1_1 : v0 = p1000 := by grind
    subst e1_1
    rw [op_c1 hm1]
    show v0 = (op v1 (op v1 (op (op p1002 (op v0 v0)) v1)))
    have hn2 : ¬ c1 v0 v0 := by
      intro h
      obtain ⟨p1006, p1007, p1008, ea, eb⟩ := c1_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    have hn3 : ¬ c2 v0 v0 := by
      intro h
      obtain ⟨p1009, p1010, p1011, ea, eb⟩ := c2_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    have hn4 : ¬ c3 v0 v0 := by
      intro h
      obtain ⟨p1012, p1013, p1014, p1015, ea, eb⟩ := c3_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    have hn5 : ¬ c4 v0 v0 := by
      intro h
      obtain ⟨p1016, p1017, p1018, p1019, ea, eb⟩ := c4_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    have hn6 : ¬ c5 v0 v0 := by
      intro h
      obtain ⟨p1020, p1021, ea, eb⟩ := c5_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    rw [op_free hn2 hn3 hn4 hn5 hn6]
    show v0 = (op v1 (op v1 (op (op p1002 (node v0 v0)) v1)))
    have hn7 : ¬ c1 p1002 (node v0 v0) := by
      intro h
      obtain ⟨p1022, p1023, p1024, ea, eb⟩ := c1_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    have hn8 : ¬ c2 p1002 (node v0 v0) := by
      intro h
      obtain ⟨p1025, p1026, p1027, ea, eb⟩ := c2_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    have hn9 : ¬ c3 p1002 (node v0 v0) := by
      intro h
      obtain ⟨p1028, p1029, p1030, p1031, ea, eb⟩ := c3_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    have hn10 : ¬ c4 p1002 (node v0 v0) := by
      intro h
      obtain ⟨p1032, p1033, p1034, p1035, ea, eb⟩ := c4_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    have hn11 : ¬ c5 p1002 (node v0 v0) := by
      intro h
      obtain ⟨p1036, p1037, ea, eb⟩ := c5_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    rw [op_free hn7 hn8 hn9 hn10 hn11]
    show v0 = (op v1 (op v1 (op (node p1002 (node v0 v0)) v1)))
    by_cases hm12 : c1 (node p1002 (node v0 v0)) v1
    · obtain ⟨p1038, p1039, p1040, ea12, eb12⟩ := c1_elim hm12
      have e12_0 : (node (node p1002 (node v0 v0)) (node (node p1039 (node p1040 p1040)) (node p1002 (node v0 v0)))) = v1 := by grind
      subst e12_0
      have e12_1 : (node p1002 (node v0 v0)) = p1038 := by grind
      subst e12_1
      rw [op_c1 hm12]
      show v0 = (op (node (node p1002 (node v0 v0)) (node (node p1039 (node p1040 p1040)) (node p1002 (node v0 v0)))) (op (node (node p1002 (node v0 v0)) (node (node p1039 (node p1040 p1040)) (node p1002 (node v0 v0)))) p1040))
      have hn13 : ¬ c1 (node (node p1002 (node v0 v0)) (node (node p1039 (node p1040 p1040)) (node p1002 (node v0 v0)))) p1040 := by
        intro h
        obtain ⟨p1044, p1045, p1046, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn14 : ¬ c2 (node (node p1002 (node v0 v0)) (node (node p1039 (node p1040 p1040)) (node p1002 (node v0 v0)))) p1040 := by
        intro h
        obtain ⟨p1047, p1048, p1049, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn15 : ¬ c3 (node (node p1002 (node v0 v0)) (node (node p1039 (node p1040 p1040)) (node p1002 (node v0 v0)))) p1040 := by
        intro h
        obtain ⟨p1050, p1051, p1052, p1053, ea, eb⟩ := c3_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn16 : ¬ c4 (node (node p1002 (node v0 v0)) (node (node p1039 (node p1040 p1040)) (node p1002 (node v0 v0)))) p1040 := by
        intro h
        obtain ⟨p1054, p1055, p1056, p1057, ea, eb⟩ := c4_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn17 : ¬ c5 (node (node p1002 (node v0 v0)) (node (node p1039 (node p1040 p1040)) (node p1002 (node v0 v0)))) p1040 := by
        intro h
        obtain ⟨p1058, p1059, ea, eb⟩ := c5_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      rw [op_free hn13 hn14 hn15 hn16 hn17]
      show v0 = (op (node (node p1002 (node v0 v0)) (node (node p1039 (node p1040 p1040)) (node p1002 (node v0 v0)))) (node (node (node p1002 (node v0 v0)) (node (node p1039 (node p1040 p1040)) (node p1002 (node v0 v0)))) p1040))
      have hn18 : ¬ c1 (node (node p1002 (node v0 v0)) (node (node p1039 (node p1040 p1040)) (node p1002 (node v0 v0)))) (node (node (node p1002 (node v0 v0)) (node (node p1039 (node p1040 p1040)) (node p1002 (node v0 v0)))) p1040) := by
        intro h
        obtain ⟨p1060, p1061, p1062, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn19 : ¬ c2 (node (node p1002 (node v0 v0)) (node (node p1039 (node p1040 p1040)) (node p1002 (node v0 v0)))) (node (node (node p1002 (node v0 v0)) (node (node p1039 (node p1040 p1040)) (node p1002 (node v0 v0)))) p1040) := by
        intro h
        obtain ⟨p1063, p1064, p1065, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn20 : ¬ c3 (node (node p1002 (node v0 v0)) (node (node p1039 (node p1040 p1040)) (node p1002 (node v0 v0)))) (node (node (node p1002 (node v0 v0)) (node (node p1039 (node p1040 p1040)) (node p1002 (node v0 v0)))) p1040) := by
        intro h
        obtain ⟨p1066, p1067, p1068, p1069, ea, eb⟩ := c3_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hy21 : c4 (node (node p1002 (node v0 v0)) (node (node p1039 (node p1040 p1040)) (node p1002 (node v0 v0)))) (node (node (node p1002 (node v0 v0)) (node (node p1039 (node p1040 p1040)) (node p1002 (node v0 v0)))) p1040) := c4_intro p1002 v0 p1039 p1040
      rw [op_c4 hn18 hn19 hn20 hy21]
      show v0 = v0
      rfl
    · have hn22 : ¬ c2 (node p1002 (node v0 v0)) v1 := by
        intro h
        obtain ⟨p1074, p1075, p1076, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        have w := c1_intro (node p1002 (node v0 v0)) (node p1075 p1076) p1075
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      by_cases hm23 : c3 (node p1002 (node v0 v0)) v1
      · obtain ⟨p1080, p1081, p1082, p1083, ea23, eb23⟩ := c3_elim hm23
        have e23_0 : (node (node (node (node (node p1080 (node (node v0 v0) (node v0 v0))) (node p1082 p1082)) (node p1083 p1083)) (node v0 v0)) p1082) = v1 := by grind
        subst e23_0
        have e23_1 : (node (node (node p1080 (node (node v0 v0) (node v0 v0))) (node p1082 p1082)) (node p1083 p1083)) = p1002 := by grind
        subst e23_1
        have e23_2 : (node v0 v0) = p1081 := by grind
        subst e23_2
        rw [op_c3 hm12 hn22 hm23]
        show v0 = (op (node (node (node (node (node p1080 (node (node v0 v0) (node v0 v0))) (node p1082 p1082)) (node p1083 p1083)) (node v0 v0)) p1082) (op (node (node (node (node (node p1080 (node (node v0 v0) (node v0 v0))) (node p1082 p1082)) (node p1083 p1083)) (node v0 v0)) p1082) p1083))
        have hn24 : ¬ c1 (node (node (node (node (node p1080 (node (node v0 v0) (node v0 v0))) (node p1082 p1082)) (node p1083 p1083)) (node v0 v0)) p1082) p1083 := by
          intro h
          obtain ⟨p1091, p1092, p1093, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn25 : ¬ c2 (node (node (node (node (node p1080 (node (node v0 v0) (node v0 v0))) (node p1082 p1082)) (node p1083 p1083)) (node v0 v0)) p1082) p1083 := by
          intro h
          obtain ⟨p1094, p1095, p1096, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn26 : ¬ c3 (node (node (node (node (node p1080 (node (node v0 v0) (node v0 v0))) (node p1082 p1082)) (node p1083 p1083)) (node v0 v0)) p1082) p1083 := by
          intro h
          obtain ⟨p1097, p1098, p1099, p1100, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn27 : ¬ c4 (node (node (node (node (node p1080 (node (node v0 v0) (node v0 v0))) (node p1082 p1082)) (node p1083 p1083)) (node v0 v0)) p1082) p1083 := by
          intro h
          obtain ⟨p1101, p1102, p1103, p1104, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn28 : ¬ c5 (node (node (node (node (node p1080 (node (node v0 v0) (node v0 v0))) (node p1082 p1082)) (node p1083 p1083)) (node v0 v0)) p1082) p1083 := by
          intro h
          obtain ⟨p1105, p1106, ea, eb⟩ := c5_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn24 hn25 hn26 hn27 hn28]
        show v0 = (op (node (node (node (node (node p1080 (node (node v0 v0) (node v0 v0))) (node p1082 p1082)) (node p1083 p1083)) (node v0 v0)) p1082) (node (node (node (node (node (node p1080 (node (node v0 v0) (node v0 v0))) (node p1082 p1082)) (node p1083 p1083)) (node v0 v0)) p1082) p1083))
        have hn29 : ¬ c1 (node (node (node (node (node p1080 (node (node v0 v0) (node v0 v0))) (node p1082 p1082)) (node p1083 p1083)) (node v0 v0)) p1082) (node (node (node (node (node (node p1080 (node (node v0 v0) (node v0 v0))) (node p1082 p1082)) (node p1083 p1083)) (node v0 v0)) p1082) p1083) := by
          intro h
          obtain ⟨p1107, p1108, p1109, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn30 : ¬ c2 (node (node (node (node (node p1080 (node (node v0 v0) (node v0 v0))) (node p1082 p1082)) (node p1083 p1083)) (node v0 v0)) p1082) (node (node (node (node (node (node p1080 (node (node v0 v0) (node v0 v0))) (node p1082 p1082)) (node p1083 p1083)) (node v0 v0)) p1082) p1083) := by
          intro h
          obtain ⟨p1110, p1111, p1112, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hy31 : c3 (node (node (node (node (node p1080 (node (node v0 v0) (node v0 v0))) (node p1082 p1082)) (node p1083 p1083)) (node v0 v0)) p1082) (node (node (node (node (node (node p1080 (node (node v0 v0) (node v0 v0))) (node p1082 p1082)) (node p1083 p1083)) (node v0 v0)) p1082) p1083) := c3_intro (node p1080 (node (node v0 v0) (node v0 v0))) p1082 p1083 v0
        rw [op_c3 hn29 hn30 hy31]
        show v0 = v0
        rfl
      · by_cases hm32 : c4 (node p1002 (node v0 v0)) v1
        · obtain ⟨p1117, p1118, p1119, p1120, ea32, eb32⟩ := c4_elim hm32
          have e32_0 : (node p1117 (node p1118 p1118)) = v0 := by grind
          subst e32_0
          have e32_1 : (node (node (node p1117 (node p1118 p1118)) (node (node p1117 (node p1118 p1118)) (node p1117 (node p1118 p1118)))) p1118) = v1 := by grind
          subst e32_1
          have e32_2 : (node p1117 (node p1118 p1118)) = p1002 := by grind
          subst e32_2
          have e32_3 : p1117 = p1119 := by grind
          subst e32_3
          have e32_4 : p1118 = p1120 := by grind
          subst e32_4
          rw [op_c4 hm12 hn22 hm23 hm32]
          show (node p1117 (node p1118 p1118)) = (op (node (node (node p1117 (node p1118 p1118)) (node (node p1117 (node p1118 p1118)) (node p1117 (node p1118 p1118)))) p1118) (op (node (node (node p1117 (node p1118 p1118)) (node (node p1117 (node p1118 p1118)) (node p1117 (node p1118 p1118)))) p1118) p1118))
          have hn33 : ¬ c1 (node (node (node p1117 (node p1118 p1118)) (node (node p1117 (node p1118 p1118)) (node p1117 (node p1118 p1118)))) p1118) p1118 := by
            intro h
            obtain ⟨p1132, p1133, p1134, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn34 : ¬ c2 (node (node (node p1117 (node p1118 p1118)) (node (node p1117 (node p1118 p1118)) (node p1117 (node p1118 p1118)))) p1118) p1118 := by
            intro h
            obtain ⟨p1135, p1136, p1137, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn35 : ¬ c3 (node (node (node p1117 (node p1118 p1118)) (node (node p1117 (node p1118 p1118)) (node p1117 (node p1118 p1118)))) p1118) p1118 := by
            intro h
            obtain ⟨p1138, p1139, p1140, p1141, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn36 : ¬ c4 (node (node (node p1117 (node p1118 p1118)) (node (node p1117 (node p1118 p1118)) (node p1117 (node p1118 p1118)))) p1118) p1118 := by
            intro h
            obtain ⟨p1142, p1143, p1144, p1145, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn37 : ¬ c5 (node (node (node p1117 (node p1118 p1118)) (node (node p1117 (node p1118 p1118)) (node p1117 (node p1118 p1118)))) p1118) p1118 := by
            intro h
            obtain ⟨p1146, p1147, ea, eb⟩ := c5_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn33 hn34 hn35 hn36 hn37]
          show (node p1117 (node p1118 p1118)) = (op (node (node (node p1117 (node p1118 p1118)) (node (node p1117 (node p1118 p1118)) (node p1117 (node p1118 p1118)))) p1118) (node (node (node (node p1117 (node p1118 p1118)) (node (node p1117 (node p1118 p1118)) (node p1117 (node p1118 p1118)))) p1118) p1118))
          have hn38 : ¬ c1 (node (node (node p1117 (node p1118 p1118)) (node (node p1117 (node p1118 p1118)) (node p1117 (node p1118 p1118)))) p1118) (node (node (node (node p1117 (node p1118 p1118)) (node (node p1117 (node p1118 p1118)) (node p1117 (node p1118 p1118)))) p1118) p1118) := by
            intro h
            obtain ⟨p1148, p1149, p1150, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn39 : ¬ c2 (node (node (node p1117 (node p1118 p1118)) (node (node p1117 (node p1118 p1118)) (node p1117 (node p1118 p1118)))) p1118) (node (node (node (node p1117 (node p1118 p1118)) (node (node p1117 (node p1118 p1118)) (node p1117 (node p1118 p1118)))) p1118) p1118) := by
            intro h
            obtain ⟨p1151, p1152, p1153, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          by_cases hm40 : c3 (node (node (node p1117 (node p1118 p1118)) (node (node p1117 (node p1118 p1118)) (node p1117 (node p1118 p1118)))) p1118) (node (node (node (node p1117 (node p1118 p1118)) (node (node p1117 (node p1118 p1118)) (node p1117 (node p1118 p1118)))) p1118) p1118)
          · obtain ⟨p1154, p1155, p1156, p1157, ea40, eb40⟩ := c3_elim hm40
            have e40_0 : (node p1154 (node p1118 p1118)) = p1117 := by grind
            subst e40_0
            have e40_1 : p1118 = p1155 := by grind
            subst e40_1
            have e40_2 : p1118 = p1156 := by grind
            subst e40_2
            have e40_3 : (node (node p1154 (node p1118 p1118)) (node p1118 p1118)) = p1157 := by grind
            subst e40_3
            rw [op_c3 hn38 hn39 hm40]
            show (node (node p1154 (node p1118 p1118)) (node p1118 p1118)) = (node (node p1154 (node p1118 p1118)) (node p1118 p1118))
            rfl
          · have hn41 : ¬ c4 (node (node (node p1117 (node p1118 p1118)) (node (node p1117 (node p1118 p1118)) (node p1117 (node p1118 p1118)))) p1118) (node (node (node (node p1117 (node p1118 p1118)) (node (node p1117 (node p1118 p1118)) (node p1117 (node p1118 p1118)))) p1118) p1118) := by
              intro h
              obtain ⟨p1169, p1170, p1171, p1172, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hy42 : c5 (node (node (node p1117 (node p1118 p1118)) (node (node p1117 (node p1118 p1118)) (node p1117 (node p1118 p1118)))) p1118) (node (node (node (node p1117 (node p1118 p1118)) (node (node p1117 (node p1118 p1118)) (node p1117 (node p1118 p1118)))) p1118) p1118) := c5_intro p1117 p1118
            rw [op_c5 hn38 hn39 hm40 hn41 hy42]
            show (node p1117 (node p1118 p1118)) = (node p1117 (node p1118 p1118))
            rfl
        · by_cases hm43 : c5 (node p1002 (node v0 v0)) v1
          · obtain ⟨p1175, p1176, ea43, eb43⟩ := c5_elim hm43
            have e43_0 : (node (node (node (node p1175 (node (node v0 v0) (node v0 v0))) (node (node p1175 (node (node v0 v0) (node v0 v0))) (node p1175 (node (node v0 v0) (node v0 v0))))) (node v0 v0)) (node v0 v0)) = v1 := by grind
            subst e43_0
            have e43_1 : (node (node p1175 (node (node v0 v0) (node v0 v0))) (node (node p1175 (node (node v0 v0) (node v0 v0))) (node p1175 (node (node v0 v0) (node v0 v0))))) = p1002 := by grind
            subst e43_1
            have e43_2 : (node v0 v0) = p1176 := by grind
            subst e43_2
            rw [op_c5 hm12 hn22 hm23 hm32 hm43]
            show v0 = (op (node (node (node (node p1175 (node (node v0 v0) (node v0 v0))) (node (node p1175 (node (node v0 v0) (node v0 v0))) (node p1175 (node (node v0 v0) (node v0 v0))))) (node v0 v0)) (node v0 v0)) (op (node (node (node (node p1175 (node (node v0 v0) (node v0 v0))) (node (node p1175 (node (node v0 v0) (node v0 v0))) (node p1175 (node (node v0 v0) (node v0 v0))))) (node v0 v0)) (node v0 v0)) (node p1175 (node (node v0 v0) (node v0 v0)))))
            have hn44 : ¬ c1 (node (node (node (node p1175 (node (node v0 v0) (node v0 v0))) (node (node p1175 (node (node v0 v0) (node v0 v0))) (node p1175 (node (node v0 v0) (node v0 v0))))) (node v0 v0)) (node v0 v0)) (node p1175 (node (node v0 v0) (node v0 v0))) := by
              intro h
              obtain ⟨p1190, p1191, p1192, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn45 : ¬ c2 (node (node (node (node p1175 (node (node v0 v0) (node v0 v0))) (node (node p1175 (node (node v0 v0) (node v0 v0))) (node p1175 (node (node v0 v0) (node v0 v0))))) (node v0 v0)) (node v0 v0)) (node p1175 (node (node v0 v0) (node v0 v0))) := by
              intro h
              obtain ⟨p1193, p1194, p1195, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn46 : ¬ c3 (node (node (node (node p1175 (node (node v0 v0) (node v0 v0))) (node (node p1175 (node (node v0 v0) (node v0 v0))) (node p1175 (node (node v0 v0) (node v0 v0))))) (node v0 v0)) (node v0 v0)) (node p1175 (node (node v0 v0) (node v0 v0))) := by
              intro h
              obtain ⟨p1196, p1197, p1198, p1199, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn47 : ¬ c4 (node (node (node (node p1175 (node (node v0 v0) (node v0 v0))) (node (node p1175 (node (node v0 v0) (node v0 v0))) (node p1175 (node (node v0 v0) (node v0 v0))))) (node v0 v0)) (node v0 v0)) (node p1175 (node (node v0 v0) (node v0 v0))) := by
              intro h
              obtain ⟨p1200, p1201, p1202, p1203, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn48 : ¬ c5 (node (node (node (node p1175 (node (node v0 v0) (node v0 v0))) (node (node p1175 (node (node v0 v0) (node v0 v0))) (node p1175 (node (node v0 v0) (node v0 v0))))) (node v0 v0)) (node v0 v0)) (node p1175 (node (node v0 v0) (node v0 v0))) := by
              intro h
              obtain ⟨p1204, p1205, ea, eb⟩ := c5_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn44 hn45 hn46 hn47 hn48]
            show v0 = (op (node (node (node (node p1175 (node (node v0 v0) (node v0 v0))) (node (node p1175 (node (node v0 v0) (node v0 v0))) (node p1175 (node (node v0 v0) (node v0 v0))))) (node v0 v0)) (node v0 v0)) (node (node (node (node (node p1175 (node (node v0 v0) (node v0 v0))) (node (node p1175 (node (node v0 v0) (node v0 v0))) (node p1175 (node (node v0 v0) (node v0 v0))))) (node v0 v0)) (node v0 v0)) (node p1175 (node (node v0 v0) (node v0 v0)))))
            have hn49 : ¬ c1 (node (node (node (node p1175 (node (node v0 v0) (node v0 v0))) (node (node p1175 (node (node v0 v0) (node v0 v0))) (node p1175 (node (node v0 v0) (node v0 v0))))) (node v0 v0)) (node v0 v0)) (node (node (node (node (node p1175 (node (node v0 v0) (node v0 v0))) (node (node p1175 (node (node v0 v0) (node v0 v0))) (node p1175 (node (node v0 v0) (node v0 v0))))) (node v0 v0)) (node v0 v0)) (node p1175 (node (node v0 v0) (node v0 v0)))) := by
              intro h
              obtain ⟨p1206, p1207, p1208, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn50 : ¬ c2 (node (node (node (node p1175 (node (node v0 v0) (node v0 v0))) (node (node p1175 (node (node v0 v0) (node v0 v0))) (node p1175 (node (node v0 v0) (node v0 v0))))) (node v0 v0)) (node v0 v0)) (node (node (node (node (node p1175 (node (node v0 v0) (node v0 v0))) (node (node p1175 (node (node v0 v0) (node v0 v0))) (node p1175 (node (node v0 v0) (node v0 v0))))) (node v0 v0)) (node v0 v0)) (node p1175 (node (node v0 v0) (node v0 v0)))) := by
              intro h
              obtain ⟨p1209, p1210, p1211, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hy51 : c3 (node (node (node (node p1175 (node (node v0 v0) (node v0 v0))) (node (node p1175 (node (node v0 v0) (node v0 v0))) (node p1175 (node (node v0 v0) (node v0 v0))))) (node v0 v0)) (node v0 v0)) (node (node (node (node (node p1175 (node (node v0 v0) (node v0 v0))) (node (node p1175 (node (node v0 v0) (node v0 v0))) (node p1175 (node (node v0 v0) (node v0 v0))))) (node v0 v0)) (node v0 v0)) (node p1175 (node (node v0 v0) (node v0 v0)))) := c3_intro p1175 (node v0 v0) (node p1175 (node (node v0 v0) (node v0 v0))) v0
            rw [op_c3 hn49 hn50 hy51]
            show v0 = v0
            rfl
          · rw [op_free hm12 hn22 hm23 hm32 hm43]
            show v0 = (op v1 (op v1 (node (node p1002 (node v0 v0)) v1)))
            have hn52 : ¬ c1 v1 (node (node p1002 (node v0 v0)) v1) := by
              intro h
              obtain ⟨p1216, p1217, p1218, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn53 : ¬ c2 v1 (node (node p1002 (node v0 v0)) v1) := by
              intro h
              obtain ⟨p1219, p1220, p1221, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn54 : ¬ c3 v1 (node (node p1002 (node v0 v0)) v1) := by
              intro h
              obtain ⟨p1222, p1223, p1224, p1225, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn55 : ¬ c4 v1 (node (node p1002 (node v0 v0)) v1) := by
              intro h
              obtain ⟨p1226, p1227, p1228, p1229, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn56 : ¬ c5 v1 (node (node p1002 (node v0 v0)) v1) := by
              intro h
              obtain ⟨p1230, p1231, ea, eb⟩ := c5_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn52 hn53 hn54 hn55 hn56]
            show v0 = (op v1 (node v1 (node (node p1002 (node v0 v0)) v1)))
            have hy57 : c1 v1 (node v1 (node (node p1002 (node v0 v0)) v1)) := c1_intro v1 p1002 v0
            rw [op_c1 hy57]
            show v0 = v0
            rfl
  · have hn58 : ¬ c2 v0 v2 := by
      intro h
      obtain ⟨p1235, p1236, p1237, ea, eb⟩ := c2_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      have w := c1_intro v0 (node p1236 p1237) p1236
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    by_cases hm59 : c3 v0 v2
    · obtain ⟨p1241, p1242, p1243, p1244, ea59, eb59⟩ := c3_elim hm59
      have e59_0 : (node (node (node (node p1241 (node p1242 p1242)) (node p1243 p1243)) (node p1244 p1244)) p1242) = v0 := by grind
      subst e59_0
      have e59_1 : (node (node (node (node (node p1241 (node p1242 p1242)) (node p1243 p1243)) (node p1244 p1244)) p1242) p1243) = v2 := by grind
      subst e59_1
      rw [op_c3 hm1 hn58 hm59]
      show (node (node (node (node p1241 (node p1242 p1242)) (node p1243 p1243)) (node p1244 p1244)) p1242) = (op v1 (op v1 (op (op p1244 (op (node (node (node (node p1241 (node p1242 p1242)) (node p1243 p1243)) (node p1244 p1244)) p1242) (node (node (node (node p1241 (node p1242 p1242)) (node p1243 p1243)) (node p1244 p1244)) p1242))) v1)))
      have hn60 : ¬ c1 (node (node (node (node p1241 (node p1242 p1242)) (node p1243 p1243)) (node p1244 p1244)) p1242) (node (node (node (node p1241 (node p1242 p1242)) (node p1243 p1243)) (node p1244 p1244)) p1242) := by
        intro h
        obtain ⟨p1252, p1253, p1254, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn61 : ¬ c2 (node (node (node (node p1241 (node p1242 p1242)) (node p1243 p1243)) (node p1244 p1244)) p1242) (node (node (node (node p1241 (node p1242 p1242)) (node p1243 p1243)) (node p1244 p1244)) p1242) := by
        intro h
        obtain ⟨p1255, p1256, p1257, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn62 : ¬ c3 (node (node (node (node p1241 (node p1242 p1242)) (node p1243 p1243)) (node p1244 p1244)) p1242) (node (node (node (node p1241 (node p1242 p1242)) (node p1243 p1243)) (node p1244 p1244)) p1242) := by
        intro h
        obtain ⟨p1258, p1259, p1260, p1261, ea, eb⟩ := c3_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn63 : ¬ c4 (node (node (node (node p1241 (node p1242 p1242)) (node p1243 p1243)) (node p1244 p1244)) p1242) (node (node (node (node p1241 (node p1242 p1242)) (node p1243 p1243)) (node p1244 p1244)) p1242) := by
        intro h
        obtain ⟨p1262, p1263, p1264, p1265, ea, eb⟩ := c4_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn64 : ¬ c5 (node (node (node (node p1241 (node p1242 p1242)) (node p1243 p1243)) (node p1244 p1244)) p1242) (node (node (node (node p1241 (node p1242 p1242)) (node p1243 p1243)) (node p1244 p1244)) p1242) := by
        intro h
        obtain ⟨p1266, p1267, ea, eb⟩ := c5_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      rw [op_free hn60 hn61 hn62 hn63 hn64]
      show (node (node (node (node p1241 (node p1242 p1242)) (node p1243 p1243)) (node p1244 p1244)) p1242) = (op v1 (op v1 (op (op p1244 (node (node (node (node (node p1241 (node p1242 p1242)) (node p1243 p1243)) (node p1244 p1244)) p1242) (node (node (node (node p1241 (node p1242 p1242)) (node p1243 p1243)) (node p1244 p1244)) p1242))) v1)))
      have hn65 : ¬ c1 p1244 (node (node (node (node (node p1241 (node p1242 p1242)) (node p1243 p1243)) (node p1244 p1244)) p1242) (node (node (node (node p1241 (node p1242 p1242)) (node p1243 p1243)) (node p1244 p1244)) p1242)) := by
        intro h
        obtain ⟨p1268, p1269, p1270, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn66 : ¬ c2 p1244 (node (node (node (node (node p1241 (node p1242 p1242)) (node p1243 p1243)) (node p1244 p1244)) p1242) (node (node (node (node p1241 (node p1242 p1242)) (node p1243 p1243)) (node p1244 p1244)) p1242)) := by
        intro h
        obtain ⟨p1271, p1272, p1273, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn67 : ¬ c3 p1244 (node (node (node (node (node p1241 (node p1242 p1242)) (node p1243 p1243)) (node p1244 p1244)) p1242) (node (node (node (node p1241 (node p1242 p1242)) (node p1243 p1243)) (node p1244 p1244)) p1242)) := by
        intro h
        obtain ⟨p1274, p1275, p1276, p1277, ea, eb⟩ := c3_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn68 : ¬ c4 p1244 (node (node (node (node (node p1241 (node p1242 p1242)) (node p1243 p1243)) (node p1244 p1244)) p1242) (node (node (node (node p1241 (node p1242 p1242)) (node p1243 p1243)) (node p1244 p1244)) p1242)) := by
        intro h
        obtain ⟨p1278, p1279, p1280, p1281, ea, eb⟩ := c4_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn69 : ¬ c5 p1244 (node (node (node (node (node p1241 (node p1242 p1242)) (node p1243 p1243)) (node p1244 p1244)) p1242) (node (node (node (node p1241 (node p1242 p1242)) (node p1243 p1243)) (node p1244 p1244)) p1242)) := by
        intro h
        obtain ⟨p1282, p1283, ea, eb⟩ := c5_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      rw [op_free hn65 hn66 hn67 hn68 hn69]
      show (node (node (node (node p1241 (node p1242 p1242)) (node p1243 p1243)) (node p1244 p1244)) p1242) = (op v1 (op v1 (op (node p1244 (node (node (node (node (node p1241 (node p1242 p1242)) (node p1243 p1243)) (node p1244 p1244)) p1242) (node (node (node (node p1241 (node p1242 p1242)) (node p1243 p1243)) (node p1244 p1244)) p1242))) v1)))
      by_cases hm70 : c1 (node p1244 (node (node (node (node (node p1241 (node p1242 p1242)) (node p1243 p1243)) (node p1244 p1244)) p1242) (node (node (node (node p1241 (node p1242 p1242)) (node p1243 p1243)) (node p1244 p1244)) p1242))) v1
      · obtain ⟨p1284, p1285, p1286, ea70, eb70⟩ := c1_elim hm70
        have e70_0 : (node (node p1244 (node (node (node (node (node p1241 (node p1242 p1242)) (node p1243 p1243)) (node p1244 p1244)) p1242) (node (node (node (node p1241 (node p1242 p1242)) (node p1243 p1243)) (node p1244 p1244)) p1242))) (node (node p1285 (node p1286 p1286)) (node p1244 (node (node (node (node (node p1241 (node p1242 p1242)) (node p1243 p1243)) (node p1244 p1244)) p1242) (node (node (node (node p1241 (node p1242 p1242)) (node p1243 p1243)) (node p1244 p1244)) p1242))))) = v1 := by grind
        subst e70_0
        have e70_1 : (node p1244 (node (node (node (node (node p1241 (node p1242 p1242)) (node p1243 p1243)) (node p1244 p1244)) p1242) (node (node (node (node p1241 (node p1242 p1242)) (node p1243 p1243)) (node p1244 p1244)) p1242))) = p1284 := by grind
        subst e70_1
        rw [op_c1 hm70]
        show (node (node (node (node p1241 (node p1242 p1242)) (node p1243 p1243)) (node p1244 p1244)) p1242) = (op (node (node p1244 (node (node (node (node (node p1241 (node p1242 p1242)) (node p1243 p1243)) (node p1244 p1244)) p1242) (node (node (node (node p1241 (node p1242 p1242)) (node p1243 p1243)) (node p1244 p1244)) p1242))) (node (node p1285 (node p1286 p1286)) (node p1244 (node (node (node (node (node p1241 (node p1242 p1242)) (node p1243 p1243)) (node p1244 p1244)) p1242) (node (node (node (node p1241 (node p1242 p1242)) (node p1243 p1243)) (node p1244 p1244)) p1242))))) (op (node (node p1244 (node (node (node (node (node p1241 (node p1242 p1242)) (node p1243 p1243)) (node p1244 p1244)) p1242) (node (node (node (node p1241 (node p1242 p1242)) (node p1243 p1243)) (node p1244 p1244)) p1242))) (node (node p1285 (node p1286 p1286)) (node p1244 (node (node (node (node (node p1241 (node p1242 p1242)) (node p1243 p1243)) (node p1244 p1244)) p1242) (node (node (node (node p1241 (node p1242 p1242)) (node p1243 p1243)) (node p1244 p1244)) p1242))))) p1286))
        have hn71 : ¬ c1 (node (node p1244 (node (node (node (node (node p1241 (node p1242 p1242)) (node p1243 p1243)) (node p1244 p1244)) p1242) (node (node (node (node p1241 (node p1242 p1242)) (node p1243 p1243)) (node p1244 p1244)) p1242))) (node (node p1285 (node p1286 p1286)) (node p1244 (node (node (node (node (node p1241 (node p1242 p1242)) (node p1243 p1243)) (node p1244 p1244)) p1242) (node (node (node (node p1241 (node p1242 p1242)) (node p1243 p1243)) (node p1244 p1244)) p1242))))) p1286 := by
          intro h
          obtain ⟨p1293, p1294, p1295, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn72 : ¬ c2 (node (node p1244 (node (node (node (node (node p1241 (node p1242 p1242)) (node p1243 p1243)) (node p1244 p1244)) p1242) (node (node (node (node p1241 (node p1242 p1242)) (node p1243 p1243)) (node p1244 p1244)) p1242))) (node (node p1285 (node p1286 p1286)) (node p1244 (node (node (node (node (node p1241 (node p1242 p1242)) (node p1243 p1243)) (node p1244 p1244)) p1242) (node (node (node (node p1241 (node p1242 p1242)) (node p1243 p1243)) (node p1244 p1244)) p1242))))) p1286 := by
          intro h
          obtain ⟨p1296, p1297, p1298, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn73 : ¬ c3 (node (node p1244 (node (node (node (node (node p1241 (node p1242 p1242)) (node p1243 p1243)) (node p1244 p1244)) p1242) (node (node (node (node p1241 (node p1242 p1242)) (node p1243 p1243)) (node p1244 p1244)) p1242))) (node (node p1285 (node p1286 p1286)) (node p1244 (node (node (node (node (node p1241 (node p1242 p1242)) (node p1243 p1243)) (node p1244 p1244)) p1242) (node (node (node (node p1241 (node p1242 p1242)) (node p1243 p1243)) (node p1244 p1244)) p1242))))) p1286 := by
          intro h
          obtain ⟨p1299, p1300, p1301, p1302, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn74 : ¬ c4 (node (node p1244 (node (node (node (node (node p1241 (node p1242 p1242)) (node p1243 p1243)) (node p1244 p1244)) p1242) (node (node (node (node p1241 (node p1242 p1242)) (node p1243 p1243)) (node p1244 p1244)) p1242))) (node (node p1285 (node p1286 p1286)) (node p1244 (node (node (node (node (node p1241 (node p1242 p1242)) (node p1243 p1243)) (node p1244 p1244)) p1242) (node (node (node (node p1241 (node p1242 p1242)) (node p1243 p1243)) (node p1244 p1244)) p1242))))) p1286 := by
          intro h
          obtain ⟨p1303, p1304, p1305, p1306, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn75 : ¬ c5 (node (node p1244 (node (node (node (node (node p1241 (node p1242 p1242)) (node p1243 p1243)) (node p1244 p1244)) p1242) (node (node (node (node p1241 (node p1242 p1242)) (node p1243 p1243)) (node p1244 p1244)) p1242))) (node (node p1285 (node p1286 p1286)) (node p1244 (node (node (node (node (node p1241 (node p1242 p1242)) (node p1243 p1243)) (node p1244 p1244)) p1242) (node (node (node (node p1241 (node p1242 p1242)) (node p1243 p1243)) (node p1244 p1244)) p1242))))) p1286 := by
          intro h
          obtain ⟨p1307, p1308, ea, eb⟩ := c5_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn71 hn72 hn73 hn74 hn75]
        show (node (node (node (node p1241 (node p1242 p1242)) (node p1243 p1243)) (node p1244 p1244)) p1242) = (op (node (node p1244 (node (node (node (node (node p1241 (node p1242 p1242)) (node p1243 p1243)) (node p1244 p1244)) p1242) (node (node (node (node p1241 (node p1242 p1242)) (node p1243 p1243)) (node p1244 p1244)) p1242))) (node (node p1285 (node p1286 p1286)) (node p1244 (node (node (node (node (node p1241 (node p1242 p1242)) (node p1243 p1243)) (node p1244 p1244)) p1242) (node (node (node (node p1241 (node p1242 p1242)) (node p1243 p1243)) (node p1244 p1244)) p1242))))) (node (node (node p1244 (node (node (node (node (node p1241 (node p1242 p1242)) (node p1243 p1243)) (node p1244 p1244)) p1242) (node (node (node (node p1241 (node p1242 p1242)) (node p1243 p1243)) (node p1244 p1244)) p1242))) (node (node p1285 (node p1286 p1286)) (node p1244 (node (node (node (node (node p1241 (node p1242 p1242)) (node p1243 p1243)) (node p1244 p1244)) p1242) (node (node (node (node p1241 (node p1242 p1242)) (node p1243 p1243)) (node p1244 p1244)) p1242))))) p1286))
        have hn76 : ¬ c1 (node (node p1244 (node (node (node (node (node p1241 (node p1242 p1242)) (node p1243 p1243)) (node p1244 p1244)) p1242) (node (node (node (node p1241 (node p1242 p1242)) (node p1243 p1243)) (node p1244 p1244)) p1242))) (node (node p1285 (node p1286 p1286)) (node p1244 (node (node (node (node (node p1241 (node p1242 p1242)) (node p1243 p1243)) (node p1244 p1244)) p1242) (node (node (node (node p1241 (node p1242 p1242)) (node p1243 p1243)) (node p1244 p1244)) p1242))))) (node (node (node p1244 (node (node (node (node (node p1241 (node p1242 p1242)) (node p1243 p1243)) (node p1244 p1244)) p1242) (node (node (node (node p1241 (node p1242 p1242)) (node p1243 p1243)) (node p1244 p1244)) p1242))) (node (node p1285 (node p1286 p1286)) (node p1244 (node (node (node (node (node p1241 (node p1242 p1242)) (node p1243 p1243)) (node p1244 p1244)) p1242) (node (node (node (node p1241 (node p1242 p1242)) (node p1243 p1243)) (node p1244 p1244)) p1242))))) p1286) := by
          intro h
          obtain ⟨p1309, p1310, p1311, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn77 : ¬ c2 (node (node p1244 (node (node (node (node (node p1241 (node p1242 p1242)) (node p1243 p1243)) (node p1244 p1244)) p1242) (node (node (node (node p1241 (node p1242 p1242)) (node p1243 p1243)) (node p1244 p1244)) p1242))) (node (node p1285 (node p1286 p1286)) (node p1244 (node (node (node (node (node p1241 (node p1242 p1242)) (node p1243 p1243)) (node p1244 p1244)) p1242) (node (node (node (node p1241 (node p1242 p1242)) (node p1243 p1243)) (node p1244 p1244)) p1242))))) (node (node (node p1244 (node (node (node (node (node p1241 (node p1242 p1242)) (node p1243 p1243)) (node p1244 p1244)) p1242) (node (node (node (node p1241 (node p1242 p1242)) (node p1243 p1243)) (node p1244 p1244)) p1242))) (node (node p1285 (node p1286 p1286)) (node p1244 (node (node (node (node (node p1241 (node p1242 p1242)) (node p1243 p1243)) (node p1244 p1244)) p1242) (node (node (node (node p1241 (node p1242 p1242)) (node p1243 p1243)) (node p1244 p1244)) p1242))))) p1286) := by
          intro h
          obtain ⟨p1312, p1313, p1314, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn78 : ¬ c3 (node (node p1244 (node (node (node (node (node p1241 (node p1242 p1242)) (node p1243 p1243)) (node p1244 p1244)) p1242) (node (node (node (node p1241 (node p1242 p1242)) (node p1243 p1243)) (node p1244 p1244)) p1242))) (node (node p1285 (node p1286 p1286)) (node p1244 (node (node (node (node (node p1241 (node p1242 p1242)) (node p1243 p1243)) (node p1244 p1244)) p1242) (node (node (node (node p1241 (node p1242 p1242)) (node p1243 p1243)) (node p1244 p1244)) p1242))))) (node (node (node p1244 (node (node (node (node (node p1241 (node p1242 p1242)) (node p1243 p1243)) (node p1244 p1244)) p1242) (node (node (node (node p1241 (node p1242 p1242)) (node p1243 p1243)) (node p1244 p1244)) p1242))) (node (node p1285 (node p1286 p1286)) (node p1244 (node (node (node (node (node p1241 (node p1242 p1242)) (node p1243 p1243)) (node p1244 p1244)) p1242) (node (node (node (node p1241 (node p1242 p1242)) (node p1243 p1243)) (node p1244 p1244)) p1242))))) p1286) := by
          intro h
          obtain ⟨p1315, p1316, p1317, p1318, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hy79 : c4 (node (node p1244 (node (node (node (node (node p1241 (node p1242 p1242)) (node p1243 p1243)) (node p1244 p1244)) p1242) (node (node (node (node p1241 (node p1242 p1242)) (node p1243 p1243)) (node p1244 p1244)) p1242))) (node (node p1285 (node p1286 p1286)) (node p1244 (node (node (node (node (node p1241 (node p1242 p1242)) (node p1243 p1243)) (node p1244 p1244)) p1242) (node (node (node (node p1241 (node p1242 p1242)) (node p1243 p1243)) (node p1244 p1244)) p1242))))) (node (node (node p1244 (node (node (node (node (node p1241 (node p1242 p1242)) (node p1243 p1243)) (node p1244 p1244)) p1242) (node (node (node (node p1241 (node p1242 p1242)) (node p1243 p1243)) (node p1244 p1244)) p1242))) (node (node p1285 (node p1286 p1286)) (node p1244 (node (node (node (node (node p1241 (node p1242 p1242)) (node p1243 p1243)) (node p1244 p1244)) p1242) (node (node (node (node p1241 (node p1242 p1242)) (node p1243 p1243)) (node p1244 p1244)) p1242))))) p1286) := c4_intro p1244 (node (node (node (node p1241 (node p1242 p1242)) (node p1243 p1243)) (node p1244 p1244)) p1242) p1285 p1286
        rw [op_c4 hn76 hn77 hn78 hy79]
        show (node (node (node (node p1241 (node p1242 p1242)) (node p1243 p1243)) (node p1244 p1244)) p1242) = (node (node (node (node p1241 (node p1242 p1242)) (node p1243 p1243)) (node p1244 p1244)) p1242)
        rfl
      · have hn80 : ¬ c2 (node p1244 (node (node (node (node (node p1241 (node p1242 p1242)) (node p1243 p1243)) (node p1244 p1244)) p1242) (node (node (node (node p1241 (node p1242 p1242)) (node p1243 p1243)) (node p1244 p1244)) p1242))) v1 := by
          intro h
          obtain ⟨p1323, p1324, p1325, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          have w := c1_intro (node p1244 (node (node (node (node (node p1241 (node p1242 p1242)) (node p1243 p1243)) (node p1244 p1244)) p1242) (node (node (node (node p1241 (node p1242 p1242)) (node p1243 p1243)) (node p1244 p1244)) p1242))) (node p1324 p1325) p1324
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn81 : ¬ c3 (node p1244 (node (node (node (node (node p1241 (node p1242 p1242)) (node p1243 p1243)) (node p1244 p1244)) p1242) (node (node (node (node p1241 (node p1242 p1242)) (node p1243 p1243)) (node p1244 p1244)) p1242))) v1 := by
          intro h
          obtain ⟨p1332, p1333, p1334, p1335, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn82 : ¬ c4 (node p1244 (node (node (node (node (node p1241 (node p1242 p1242)) (node p1243 p1243)) (node p1244 p1244)) p1242) (node (node (node (node p1241 (node p1242 p1242)) (node p1243 p1243)) (node p1244 p1244)) p1242))) v1 := by
          intro h
          obtain ⟨p1336, p1337, p1338, p1339, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn83 : ¬ c5 (node p1244 (node (node (node (node (node p1241 (node p1242 p1242)) (node p1243 p1243)) (node p1244 p1244)) p1242) (node (node (node (node p1241 (node p1242 p1242)) (node p1243 p1243)) (node p1244 p1244)) p1242))) v1 := by
          intro h
          obtain ⟨p1340, p1341, ea, eb⟩ := c5_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hm70 hn80 hn81 hn82 hn83]
        show (node (node (node (node p1241 (node p1242 p1242)) (node p1243 p1243)) (node p1244 p1244)) p1242) = (op v1 (op v1 (node (node p1244 (node (node (node (node (node p1241 (node p1242 p1242)) (node p1243 p1243)) (node p1244 p1244)) p1242) (node (node (node (node p1241 (node p1242 p1242)) (node p1243 p1243)) (node p1244 p1244)) p1242))) v1)))
        have hn84 : ¬ c1 v1 (node (node p1244 (node (node (node (node (node p1241 (node p1242 p1242)) (node p1243 p1243)) (node p1244 p1244)) p1242) (node (node (node (node p1241 (node p1242 p1242)) (node p1243 p1243)) (node p1244 p1244)) p1242))) v1) := by
          intro h
          obtain ⟨p1342, p1343, p1344, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn85 : ¬ c2 v1 (node (node p1244 (node (node (node (node (node p1241 (node p1242 p1242)) (node p1243 p1243)) (node p1244 p1244)) p1242) (node (node (node (node p1241 (node p1242 p1242)) (node p1243 p1243)) (node p1244 p1244)) p1242))) v1) := by
          intro h
          obtain ⟨p1345, p1346, p1347, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn86 : ¬ c3 v1 (node (node p1244 (node (node (node (node (node p1241 (node p1242 p1242)) (node p1243 p1243)) (node p1244 p1244)) p1242) (node (node (node (node p1241 (node p1242 p1242)) (node p1243 p1243)) (node p1244 p1244)) p1242))) v1) := by
          intro h
          obtain ⟨p1348, p1349, p1350, p1351, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn87 : ¬ c4 v1 (node (node p1244 (node (node (node (node (node p1241 (node p1242 p1242)) (node p1243 p1243)) (node p1244 p1244)) p1242) (node (node (node (node p1241 (node p1242 p1242)) (node p1243 p1243)) (node p1244 p1244)) p1242))) v1) := by
          intro h
          obtain ⟨p1352, p1353, p1354, p1355, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn88 : ¬ c5 v1 (node (node p1244 (node (node (node (node (node p1241 (node p1242 p1242)) (node p1243 p1243)) (node p1244 p1244)) p1242) (node (node (node (node p1241 (node p1242 p1242)) (node p1243 p1243)) (node p1244 p1244)) p1242))) v1) := by
          intro h
          obtain ⟨p1356, p1357, ea, eb⟩ := c5_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn84 hn85 hn86 hn87 hn88]
        show (node (node (node (node p1241 (node p1242 p1242)) (node p1243 p1243)) (node p1244 p1244)) p1242) = (op v1 (node v1 (node (node p1244 (node (node (node (node (node p1241 (node p1242 p1242)) (node p1243 p1243)) (node p1244 p1244)) p1242) (node (node (node (node p1241 (node p1242 p1242)) (node p1243 p1243)) (node p1244 p1244)) p1242))) v1)))
        have hy89 : c1 v1 (node v1 (node (node p1244 (node (node (node (node (node p1241 (node p1242 p1242)) (node p1243 p1243)) (node p1244 p1244)) p1242) (node (node (node (node p1241 (node p1242 p1242)) (node p1243 p1243)) (node p1244 p1244)) p1242))) v1)) := c1_intro v1 p1244 (node (node (node (node p1241 (node p1242 p1242)) (node p1243 p1243)) (node p1244 p1244)) p1242)
        rw [op_c1 hy89]
        show (node (node (node (node p1241 (node p1242 p1242)) (node p1243 p1243)) (node p1244 p1244)) p1242) = (node (node (node (node p1241 (node p1242 p1242)) (node p1243 p1243)) (node p1244 p1244)) p1242)
        rfl
    · by_cases hm90 : c4 v0 v2
      · obtain ⟨p1361, p1362, p1363, p1364, ea90, eb90⟩ := c4_elim hm90
        have e90_0 : (node (node p1361 (node p1362 p1362)) (node (node p1363 (node p1364 p1364)) (node p1361 (node p1362 p1362)))) = v0 := by grind
        subst e90_0
        have e90_1 : (node (node (node p1361 (node p1362 p1362)) (node (node p1363 (node p1364 p1364)) (node p1361 (node p1362 p1362)))) p1364) = v2 := by grind
        subst e90_1
        rw [op_c4 hm1 hn58 hm59 hm90]
        show (node (node p1361 (node p1362 p1362)) (node (node p1363 (node p1364 p1364)) (node p1361 (node p1362 p1362)))) = (op v1 (op v1 (op (op p1362 (op (node (node p1361 (node p1362 p1362)) (node (node p1363 (node p1364 p1364)) (node p1361 (node p1362 p1362)))) (node (node p1361 (node p1362 p1362)) (node (node p1363 (node p1364 p1364)) (node p1361 (node p1362 p1362)))))) v1)))
        have hn91 : ¬ c1 (node (node p1361 (node p1362 p1362)) (node (node p1363 (node p1364 p1364)) (node p1361 (node p1362 p1362)))) (node (node p1361 (node p1362 p1362)) (node (node p1363 (node p1364 p1364)) (node p1361 (node p1362 p1362)))) := by
          intro h
          obtain ⟨p1376, p1377, p1378, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn92 : ¬ c2 (node (node p1361 (node p1362 p1362)) (node (node p1363 (node p1364 p1364)) (node p1361 (node p1362 p1362)))) (node (node p1361 (node p1362 p1362)) (node (node p1363 (node p1364 p1364)) (node p1361 (node p1362 p1362)))) := by
          intro h
          obtain ⟨p1379, p1380, p1381, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn93 : ¬ c3 (node (node p1361 (node p1362 p1362)) (node (node p1363 (node p1364 p1364)) (node p1361 (node p1362 p1362)))) (node (node p1361 (node p1362 p1362)) (node (node p1363 (node p1364 p1364)) (node p1361 (node p1362 p1362)))) := by
          intro h
          obtain ⟨p1382, p1383, p1384, p1385, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn94 : ¬ c4 (node (node p1361 (node p1362 p1362)) (node (node p1363 (node p1364 p1364)) (node p1361 (node p1362 p1362)))) (node (node p1361 (node p1362 p1362)) (node (node p1363 (node p1364 p1364)) (node p1361 (node p1362 p1362)))) := by
          intro h
          obtain ⟨p1386, p1387, p1388, p1389, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn95 : ¬ c5 (node (node p1361 (node p1362 p1362)) (node (node p1363 (node p1364 p1364)) (node p1361 (node p1362 p1362)))) (node (node p1361 (node p1362 p1362)) (node (node p1363 (node p1364 p1364)) (node p1361 (node p1362 p1362)))) := by
          intro h
          obtain ⟨p1390, p1391, ea, eb⟩ := c5_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn91 hn92 hn93 hn94 hn95]
        show (node (node p1361 (node p1362 p1362)) (node (node p1363 (node p1364 p1364)) (node p1361 (node p1362 p1362)))) = (op v1 (op v1 (op (op p1362 (node (node (node p1361 (node p1362 p1362)) (node (node p1363 (node p1364 p1364)) (node p1361 (node p1362 p1362)))) (node (node p1361 (node p1362 p1362)) (node (node p1363 (node p1364 p1364)) (node p1361 (node p1362 p1362)))))) v1)))
        have hn96 : ¬ c1 p1362 (node (node (node p1361 (node p1362 p1362)) (node (node p1363 (node p1364 p1364)) (node p1361 (node p1362 p1362)))) (node (node p1361 (node p1362 p1362)) (node (node p1363 (node p1364 p1364)) (node p1361 (node p1362 p1362))))) := by
          intro h
          obtain ⟨p1392, p1393, p1394, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn97 : ¬ c2 p1362 (node (node (node p1361 (node p1362 p1362)) (node (node p1363 (node p1364 p1364)) (node p1361 (node p1362 p1362)))) (node (node p1361 (node p1362 p1362)) (node (node p1363 (node p1364 p1364)) (node p1361 (node p1362 p1362))))) := by
          intro h
          obtain ⟨p1395, p1396, p1397, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn98 : ¬ c3 p1362 (node (node (node p1361 (node p1362 p1362)) (node (node p1363 (node p1364 p1364)) (node p1361 (node p1362 p1362)))) (node (node p1361 (node p1362 p1362)) (node (node p1363 (node p1364 p1364)) (node p1361 (node p1362 p1362))))) := by
          intro h
          obtain ⟨p1398, p1399, p1400, p1401, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn99 : ¬ c4 p1362 (node (node (node p1361 (node p1362 p1362)) (node (node p1363 (node p1364 p1364)) (node p1361 (node p1362 p1362)))) (node (node p1361 (node p1362 p1362)) (node (node p1363 (node p1364 p1364)) (node p1361 (node p1362 p1362))))) := by
          intro h
          obtain ⟨p1402, p1403, p1404, p1405, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn100 : ¬ c5 p1362 (node (node (node p1361 (node p1362 p1362)) (node (node p1363 (node p1364 p1364)) (node p1361 (node p1362 p1362)))) (node (node p1361 (node p1362 p1362)) (node (node p1363 (node p1364 p1364)) (node p1361 (node p1362 p1362))))) := by
          intro h
          obtain ⟨p1406, p1407, ea, eb⟩ := c5_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn96 hn97 hn98 hn99 hn100]
        show (node (node p1361 (node p1362 p1362)) (node (node p1363 (node p1364 p1364)) (node p1361 (node p1362 p1362)))) = (op v1 (op v1 (op (node p1362 (node (node (node p1361 (node p1362 p1362)) (node (node p1363 (node p1364 p1364)) (node p1361 (node p1362 p1362)))) (node (node p1361 (node p1362 p1362)) (node (node p1363 (node p1364 p1364)) (node p1361 (node p1362 p1362)))))) v1)))
        by_cases hm101 : c1 (node p1362 (node (node (node p1361 (node p1362 p1362)) (node (node p1363 (node p1364 p1364)) (node p1361 (node p1362 p1362)))) (node (node p1361 (node p1362 p1362)) (node (node p1363 (node p1364 p1364)) (node p1361 (node p1362 p1362)))))) v1
        · obtain ⟨p1408, p1409, p1410, ea101, eb101⟩ := c1_elim hm101
          have e101_0 : (node (node p1362 (node (node (node p1361 (node p1362 p1362)) (node (node p1363 (node p1364 p1364)) (node p1361 (node p1362 p1362)))) (node (node p1361 (node p1362 p1362)) (node (node p1363 (node p1364 p1364)) (node p1361 (node p1362 p1362)))))) (node (node p1409 (node p1410 p1410)) (node p1362 (node (node (node p1361 (node p1362 p1362)) (node (node p1363 (node p1364 p1364)) (node p1361 (node p1362 p1362)))) (node (node p1361 (node p1362 p1362)) (node (node p1363 (node p1364 p1364)) (node p1361 (node p1362 p1362)))))))) = v1 := by grind
          subst e101_0
          have e101_1 : (node p1362 (node (node (node p1361 (node p1362 p1362)) (node (node p1363 (node p1364 p1364)) (node p1361 (node p1362 p1362)))) (node (node p1361 (node p1362 p1362)) (node (node p1363 (node p1364 p1364)) (node p1361 (node p1362 p1362)))))) = p1408 := by grind
          subst e101_1
          rw [op_c1 hm101]
          show (node (node p1361 (node p1362 p1362)) (node (node p1363 (node p1364 p1364)) (node p1361 (node p1362 p1362)))) = (op (node (node p1362 (node (node (node p1361 (node p1362 p1362)) (node (node p1363 (node p1364 p1364)) (node p1361 (node p1362 p1362)))) (node (node p1361 (node p1362 p1362)) (node (node p1363 (node p1364 p1364)) (node p1361 (node p1362 p1362)))))) (node (node p1409 (node p1410 p1410)) (node p1362 (node (node (node p1361 (node p1362 p1362)) (node (node p1363 (node p1364 p1364)) (node p1361 (node p1362 p1362)))) (node (node p1361 (node p1362 p1362)) (node (node p1363 (node p1364 p1364)) (node p1361 (node p1362 p1362)))))))) (op (node (node p1362 (node (node (node p1361 (node p1362 p1362)) (node (node p1363 (node p1364 p1364)) (node p1361 (node p1362 p1362)))) (node (node p1361 (node p1362 p1362)) (node (node p1363 (node p1364 p1364)) (node p1361 (node p1362 p1362)))))) (node (node p1409 (node p1410 p1410)) (node p1362 (node (node (node p1361 (node p1362 p1362)) (node (node p1363 (node p1364 p1364)) (node p1361 (node p1362 p1362)))) (node (node p1361 (node p1362 p1362)) (node (node p1363 (node p1364 p1364)) (node p1361 (node p1362 p1362)))))))) p1410))
          have hn102 : ¬ c1 (node (node p1362 (node (node (node p1361 (node p1362 p1362)) (node (node p1363 (node p1364 p1364)) (node p1361 (node p1362 p1362)))) (node (node p1361 (node p1362 p1362)) (node (node p1363 (node p1364 p1364)) (node p1361 (node p1362 p1362)))))) (node (node p1409 (node p1410 p1410)) (node p1362 (node (node (node p1361 (node p1362 p1362)) (node (node p1363 (node p1364 p1364)) (node p1361 (node p1362 p1362)))) (node (node p1361 (node p1362 p1362)) (node (node p1363 (node p1364 p1364)) (node p1361 (node p1362 p1362)))))))) p1410 := by
            intro h
            obtain ⟨p1421, p1422, p1423, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn103 : ¬ c2 (node (node p1362 (node (node (node p1361 (node p1362 p1362)) (node (node p1363 (node p1364 p1364)) (node p1361 (node p1362 p1362)))) (node (node p1361 (node p1362 p1362)) (node (node p1363 (node p1364 p1364)) (node p1361 (node p1362 p1362)))))) (node (node p1409 (node p1410 p1410)) (node p1362 (node (node (node p1361 (node p1362 p1362)) (node (node p1363 (node p1364 p1364)) (node p1361 (node p1362 p1362)))) (node (node p1361 (node p1362 p1362)) (node (node p1363 (node p1364 p1364)) (node p1361 (node p1362 p1362)))))))) p1410 := by
            intro h
            obtain ⟨p1424, p1425, p1426, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn104 : ¬ c3 (node (node p1362 (node (node (node p1361 (node p1362 p1362)) (node (node p1363 (node p1364 p1364)) (node p1361 (node p1362 p1362)))) (node (node p1361 (node p1362 p1362)) (node (node p1363 (node p1364 p1364)) (node p1361 (node p1362 p1362)))))) (node (node p1409 (node p1410 p1410)) (node p1362 (node (node (node p1361 (node p1362 p1362)) (node (node p1363 (node p1364 p1364)) (node p1361 (node p1362 p1362)))) (node (node p1361 (node p1362 p1362)) (node (node p1363 (node p1364 p1364)) (node p1361 (node p1362 p1362)))))))) p1410 := by
            intro h
            obtain ⟨p1427, p1428, p1429, p1430, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn105 : ¬ c4 (node (node p1362 (node (node (node p1361 (node p1362 p1362)) (node (node p1363 (node p1364 p1364)) (node p1361 (node p1362 p1362)))) (node (node p1361 (node p1362 p1362)) (node (node p1363 (node p1364 p1364)) (node p1361 (node p1362 p1362)))))) (node (node p1409 (node p1410 p1410)) (node p1362 (node (node (node p1361 (node p1362 p1362)) (node (node p1363 (node p1364 p1364)) (node p1361 (node p1362 p1362)))) (node (node p1361 (node p1362 p1362)) (node (node p1363 (node p1364 p1364)) (node p1361 (node p1362 p1362)))))))) p1410 := by
            intro h
            obtain ⟨p1431, p1432, p1433, p1434, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn106 : ¬ c5 (node (node p1362 (node (node (node p1361 (node p1362 p1362)) (node (node p1363 (node p1364 p1364)) (node p1361 (node p1362 p1362)))) (node (node p1361 (node p1362 p1362)) (node (node p1363 (node p1364 p1364)) (node p1361 (node p1362 p1362)))))) (node (node p1409 (node p1410 p1410)) (node p1362 (node (node (node p1361 (node p1362 p1362)) (node (node p1363 (node p1364 p1364)) (node p1361 (node p1362 p1362)))) (node (node p1361 (node p1362 p1362)) (node (node p1363 (node p1364 p1364)) (node p1361 (node p1362 p1362)))))))) p1410 := by
            intro h
            obtain ⟨p1435, p1436, ea, eb⟩ := c5_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn102 hn103 hn104 hn105 hn106]
          show (node (node p1361 (node p1362 p1362)) (node (node p1363 (node p1364 p1364)) (node p1361 (node p1362 p1362)))) = (op (node (node p1362 (node (node (node p1361 (node p1362 p1362)) (node (node p1363 (node p1364 p1364)) (node p1361 (node p1362 p1362)))) (node (node p1361 (node p1362 p1362)) (node (node p1363 (node p1364 p1364)) (node p1361 (node p1362 p1362)))))) (node (node p1409 (node p1410 p1410)) (node p1362 (node (node (node p1361 (node p1362 p1362)) (node (node p1363 (node p1364 p1364)) (node p1361 (node p1362 p1362)))) (node (node p1361 (node p1362 p1362)) (node (node p1363 (node p1364 p1364)) (node p1361 (node p1362 p1362)))))))) (node (node (node p1362 (node (node (node p1361 (node p1362 p1362)) (node (node p1363 (node p1364 p1364)) (node p1361 (node p1362 p1362)))) (node (node p1361 (node p1362 p1362)) (node (node p1363 (node p1364 p1364)) (node p1361 (node p1362 p1362)))))) (node (node p1409 (node p1410 p1410)) (node p1362 (node (node (node p1361 (node p1362 p1362)) (node (node p1363 (node p1364 p1364)) (node p1361 (node p1362 p1362)))) (node (node p1361 (node p1362 p1362)) (node (node p1363 (node p1364 p1364)) (node p1361 (node p1362 p1362)))))))) p1410))
          have hn107 : ¬ c1 (node (node p1362 (node (node (node p1361 (node p1362 p1362)) (node (node p1363 (node p1364 p1364)) (node p1361 (node p1362 p1362)))) (node (node p1361 (node p1362 p1362)) (node (node p1363 (node p1364 p1364)) (node p1361 (node p1362 p1362)))))) (node (node p1409 (node p1410 p1410)) (node p1362 (node (node (node p1361 (node p1362 p1362)) (node (node p1363 (node p1364 p1364)) (node p1361 (node p1362 p1362)))) (node (node p1361 (node p1362 p1362)) (node (node p1363 (node p1364 p1364)) (node p1361 (node p1362 p1362)))))))) (node (node (node p1362 (node (node (node p1361 (node p1362 p1362)) (node (node p1363 (node p1364 p1364)) (node p1361 (node p1362 p1362)))) (node (node p1361 (node p1362 p1362)) (node (node p1363 (node p1364 p1364)) (node p1361 (node p1362 p1362)))))) (node (node p1409 (node p1410 p1410)) (node p1362 (node (node (node p1361 (node p1362 p1362)) (node (node p1363 (node p1364 p1364)) (node p1361 (node p1362 p1362)))) (node (node p1361 (node p1362 p1362)) (node (node p1363 (node p1364 p1364)) (node p1361 (node p1362 p1362)))))))) p1410) := by
            intro h
            obtain ⟨p1437, p1438, p1439, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn108 : ¬ c2 (node (node p1362 (node (node (node p1361 (node p1362 p1362)) (node (node p1363 (node p1364 p1364)) (node p1361 (node p1362 p1362)))) (node (node p1361 (node p1362 p1362)) (node (node p1363 (node p1364 p1364)) (node p1361 (node p1362 p1362)))))) (node (node p1409 (node p1410 p1410)) (node p1362 (node (node (node p1361 (node p1362 p1362)) (node (node p1363 (node p1364 p1364)) (node p1361 (node p1362 p1362)))) (node (node p1361 (node p1362 p1362)) (node (node p1363 (node p1364 p1364)) (node p1361 (node p1362 p1362)))))))) (node (node (node p1362 (node (node (node p1361 (node p1362 p1362)) (node (node p1363 (node p1364 p1364)) (node p1361 (node p1362 p1362)))) (node (node p1361 (node p1362 p1362)) (node (node p1363 (node p1364 p1364)) (node p1361 (node p1362 p1362)))))) (node (node p1409 (node p1410 p1410)) (node p1362 (node (node (node p1361 (node p1362 p1362)) (node (node p1363 (node p1364 p1364)) (node p1361 (node p1362 p1362)))) (node (node p1361 (node p1362 p1362)) (node (node p1363 (node p1364 p1364)) (node p1361 (node p1362 p1362)))))))) p1410) := by
            intro h
            obtain ⟨p1440, p1441, p1442, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn109 : ¬ c3 (node (node p1362 (node (node (node p1361 (node p1362 p1362)) (node (node p1363 (node p1364 p1364)) (node p1361 (node p1362 p1362)))) (node (node p1361 (node p1362 p1362)) (node (node p1363 (node p1364 p1364)) (node p1361 (node p1362 p1362)))))) (node (node p1409 (node p1410 p1410)) (node p1362 (node (node (node p1361 (node p1362 p1362)) (node (node p1363 (node p1364 p1364)) (node p1361 (node p1362 p1362)))) (node (node p1361 (node p1362 p1362)) (node (node p1363 (node p1364 p1364)) (node p1361 (node p1362 p1362)))))))) (node (node (node p1362 (node (node (node p1361 (node p1362 p1362)) (node (node p1363 (node p1364 p1364)) (node p1361 (node p1362 p1362)))) (node (node p1361 (node p1362 p1362)) (node (node p1363 (node p1364 p1364)) (node p1361 (node p1362 p1362)))))) (node (node p1409 (node p1410 p1410)) (node p1362 (node (node (node p1361 (node p1362 p1362)) (node (node p1363 (node p1364 p1364)) (node p1361 (node p1362 p1362)))) (node (node p1361 (node p1362 p1362)) (node (node p1363 (node p1364 p1364)) (node p1361 (node p1362 p1362)))))))) p1410) := by
            intro h
            obtain ⟨p1443, p1444, p1445, p1446, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hy110 : c4 (node (node p1362 (node (node (node p1361 (node p1362 p1362)) (node (node p1363 (node p1364 p1364)) (node p1361 (node p1362 p1362)))) (node (node p1361 (node p1362 p1362)) (node (node p1363 (node p1364 p1364)) (node p1361 (node p1362 p1362)))))) (node (node p1409 (node p1410 p1410)) (node p1362 (node (node (node p1361 (node p1362 p1362)) (node (node p1363 (node p1364 p1364)) (node p1361 (node p1362 p1362)))) (node (node p1361 (node p1362 p1362)) (node (node p1363 (node p1364 p1364)) (node p1361 (node p1362 p1362)))))))) (node (node (node p1362 (node (node (node p1361 (node p1362 p1362)) (node (node p1363 (node p1364 p1364)) (node p1361 (node p1362 p1362)))) (node (node p1361 (node p1362 p1362)) (node (node p1363 (node p1364 p1364)) (node p1361 (node p1362 p1362)))))) (node (node p1409 (node p1410 p1410)) (node p1362 (node (node (node p1361 (node p1362 p1362)) (node (node p1363 (node p1364 p1364)) (node p1361 (node p1362 p1362)))) (node (node p1361 (node p1362 p1362)) (node (node p1363 (node p1364 p1364)) (node p1361 (node p1362 p1362)))))))) p1410) := c4_intro p1362 (node (node p1361 (node p1362 p1362)) (node (node p1363 (node p1364 p1364)) (node p1361 (node p1362 p1362)))) p1409 p1410
          rw [op_c4 hn107 hn108 hn109 hy110]
          show (node (node p1361 (node p1362 p1362)) (node (node p1363 (node p1364 p1364)) (node p1361 (node p1362 p1362)))) = (node (node p1361 (node p1362 p1362)) (node (node p1363 (node p1364 p1364)) (node p1361 (node p1362 p1362))))
          rfl
        · have hn111 : ¬ c2 (node p1362 (node (node (node p1361 (node p1362 p1362)) (node (node p1363 (node p1364 p1364)) (node p1361 (node p1362 p1362)))) (node (node p1361 (node p1362 p1362)) (node (node p1363 (node p1364 p1364)) (node p1361 (node p1362 p1362)))))) v1 := by
            intro h
            obtain ⟨p1451, p1452, p1453, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            have w := c1_intro (node p1362 (node (node (node p1361 (node p1362 p1362)) (node (node p1363 (node p1364 p1364)) (node p1361 (node p1362 p1362)))) (node (node p1361 (node p1362 p1362)) (node (node p1363 (node p1364 p1364)) (node p1361 (node p1362 p1362)))))) (node p1452 p1453) p1452
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn112 : ¬ c3 (node p1362 (node (node (node p1361 (node p1362 p1362)) (node (node p1363 (node p1364 p1364)) (node p1361 (node p1362 p1362)))) (node (node p1361 (node p1362 p1362)) (node (node p1363 (node p1364 p1364)) (node p1361 (node p1362 p1362)))))) v1 := by
            intro h
            obtain ⟨p1464, p1465, p1466, p1467, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn113 : ¬ c4 (node p1362 (node (node (node p1361 (node p1362 p1362)) (node (node p1363 (node p1364 p1364)) (node p1361 (node p1362 p1362)))) (node (node p1361 (node p1362 p1362)) (node (node p1363 (node p1364 p1364)) (node p1361 (node p1362 p1362)))))) v1 := by
            intro h
            obtain ⟨p1468, p1469, p1470, p1471, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn114 : ¬ c5 (node p1362 (node (node (node p1361 (node p1362 p1362)) (node (node p1363 (node p1364 p1364)) (node p1361 (node p1362 p1362)))) (node (node p1361 (node p1362 p1362)) (node (node p1363 (node p1364 p1364)) (node p1361 (node p1362 p1362)))))) v1 := by
            intro h
            obtain ⟨p1472, p1473, ea, eb⟩ := c5_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hm101 hn111 hn112 hn113 hn114]
          show (node (node p1361 (node p1362 p1362)) (node (node p1363 (node p1364 p1364)) (node p1361 (node p1362 p1362)))) = (op v1 (op v1 (node (node p1362 (node (node (node p1361 (node p1362 p1362)) (node (node p1363 (node p1364 p1364)) (node p1361 (node p1362 p1362)))) (node (node p1361 (node p1362 p1362)) (node (node p1363 (node p1364 p1364)) (node p1361 (node p1362 p1362)))))) v1)))
          have hn115 : ¬ c1 v1 (node (node p1362 (node (node (node p1361 (node p1362 p1362)) (node (node p1363 (node p1364 p1364)) (node p1361 (node p1362 p1362)))) (node (node p1361 (node p1362 p1362)) (node (node p1363 (node p1364 p1364)) (node p1361 (node p1362 p1362)))))) v1) := by
            intro h
            obtain ⟨p1474, p1475, p1476, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn116 : ¬ c2 v1 (node (node p1362 (node (node (node p1361 (node p1362 p1362)) (node (node p1363 (node p1364 p1364)) (node p1361 (node p1362 p1362)))) (node (node p1361 (node p1362 p1362)) (node (node p1363 (node p1364 p1364)) (node p1361 (node p1362 p1362)))))) v1) := by
            intro h
            obtain ⟨p1477, p1478, p1479, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn117 : ¬ c3 v1 (node (node p1362 (node (node (node p1361 (node p1362 p1362)) (node (node p1363 (node p1364 p1364)) (node p1361 (node p1362 p1362)))) (node (node p1361 (node p1362 p1362)) (node (node p1363 (node p1364 p1364)) (node p1361 (node p1362 p1362)))))) v1) := by
            intro h
            obtain ⟨p1480, p1481, p1482, p1483, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn118 : ¬ c4 v1 (node (node p1362 (node (node (node p1361 (node p1362 p1362)) (node (node p1363 (node p1364 p1364)) (node p1361 (node p1362 p1362)))) (node (node p1361 (node p1362 p1362)) (node (node p1363 (node p1364 p1364)) (node p1361 (node p1362 p1362)))))) v1) := by
            intro h
            obtain ⟨p1484, p1485, p1486, p1487, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn119 : ¬ c5 v1 (node (node p1362 (node (node (node p1361 (node p1362 p1362)) (node (node p1363 (node p1364 p1364)) (node p1361 (node p1362 p1362)))) (node (node p1361 (node p1362 p1362)) (node (node p1363 (node p1364 p1364)) (node p1361 (node p1362 p1362)))))) v1) := by
            intro h
            obtain ⟨p1488, p1489, ea, eb⟩ := c5_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn115 hn116 hn117 hn118 hn119]
          show (node (node p1361 (node p1362 p1362)) (node (node p1363 (node p1364 p1364)) (node p1361 (node p1362 p1362)))) = (op v1 (node v1 (node (node p1362 (node (node (node p1361 (node p1362 p1362)) (node (node p1363 (node p1364 p1364)) (node p1361 (node p1362 p1362)))) (node (node p1361 (node p1362 p1362)) (node (node p1363 (node p1364 p1364)) (node p1361 (node p1362 p1362)))))) v1)))
          have hy120 : c1 v1 (node v1 (node (node p1362 (node (node (node p1361 (node p1362 p1362)) (node (node p1363 (node p1364 p1364)) (node p1361 (node p1362 p1362)))) (node (node p1361 (node p1362 p1362)) (node (node p1363 (node p1364 p1364)) (node p1361 (node p1362 p1362)))))) v1)) := c1_intro v1 p1362 (node (node p1361 (node p1362 p1362)) (node (node p1363 (node p1364 p1364)) (node p1361 (node p1362 p1362))))
          rw [op_c1 hy120]
          show (node (node p1361 (node p1362 p1362)) (node (node p1363 (node p1364 p1364)) (node p1361 (node p1362 p1362)))) = (node (node p1361 (node p1362 p1362)) (node (node p1363 (node p1364 p1364)) (node p1361 (node p1362 p1362))))
          rfl
      · by_cases hm121 : c5 v0 v2
        · obtain ⟨p1493, p1494, ea121, eb121⟩ := c5_elim hm121
          have e121_0 : (node (node (node p1493 (node p1494 p1494)) (node (node p1493 (node p1494 p1494)) (node p1493 (node p1494 p1494)))) p1494) = v0 := by grind
          subst e121_0
          have e121_1 : (node (node (node (node p1493 (node p1494 p1494)) (node (node p1493 (node p1494 p1494)) (node p1493 (node p1494 p1494)))) p1494) p1494) = v2 := by grind
          subst e121_1
          rw [op_c5 hm1 hn58 hm59 hm90 hm121]
          show (node (node (node p1493 (node p1494 p1494)) (node (node p1493 (node p1494 p1494)) (node p1493 (node p1494 p1494)))) p1494) = (op v1 (op v1 (op (op (node p1493 (node p1494 p1494)) (op (node (node (node p1493 (node p1494 p1494)) (node (node p1493 (node p1494 p1494)) (node p1493 (node p1494 p1494)))) p1494) (node (node (node p1493 (node p1494 p1494)) (node (node p1493 (node p1494 p1494)) (node p1493 (node p1494 p1494)))) p1494))) v1)))
          have hn122 : ¬ c1 (node (node (node p1493 (node p1494 p1494)) (node (node p1493 (node p1494 p1494)) (node p1493 (node p1494 p1494)))) p1494) (node (node (node p1493 (node p1494 p1494)) (node (node p1493 (node p1494 p1494)) (node p1493 (node p1494 p1494)))) p1494) := by
            intro h
            obtain ⟨p1508, p1509, p1510, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn123 : ¬ c2 (node (node (node p1493 (node p1494 p1494)) (node (node p1493 (node p1494 p1494)) (node p1493 (node p1494 p1494)))) p1494) (node (node (node p1493 (node p1494 p1494)) (node (node p1493 (node p1494 p1494)) (node p1493 (node p1494 p1494)))) p1494) := by
            intro h
            obtain ⟨p1511, p1512, p1513, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn124 : ¬ c3 (node (node (node p1493 (node p1494 p1494)) (node (node p1493 (node p1494 p1494)) (node p1493 (node p1494 p1494)))) p1494) (node (node (node p1493 (node p1494 p1494)) (node (node p1493 (node p1494 p1494)) (node p1493 (node p1494 p1494)))) p1494) := by
            intro h
            obtain ⟨p1514, p1515, p1516, p1517, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn125 : ¬ c4 (node (node (node p1493 (node p1494 p1494)) (node (node p1493 (node p1494 p1494)) (node p1493 (node p1494 p1494)))) p1494) (node (node (node p1493 (node p1494 p1494)) (node (node p1493 (node p1494 p1494)) (node p1493 (node p1494 p1494)))) p1494) := by
            intro h
            obtain ⟨p1518, p1519, p1520, p1521, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn126 : ¬ c5 (node (node (node p1493 (node p1494 p1494)) (node (node p1493 (node p1494 p1494)) (node p1493 (node p1494 p1494)))) p1494) (node (node (node p1493 (node p1494 p1494)) (node (node p1493 (node p1494 p1494)) (node p1493 (node p1494 p1494)))) p1494) := by
            intro h
            obtain ⟨p1522, p1523, ea, eb⟩ := c5_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn122 hn123 hn124 hn125 hn126]
          show (node (node (node p1493 (node p1494 p1494)) (node (node p1493 (node p1494 p1494)) (node p1493 (node p1494 p1494)))) p1494) = (op v1 (op v1 (op (op (node p1493 (node p1494 p1494)) (node (node (node (node p1493 (node p1494 p1494)) (node (node p1493 (node p1494 p1494)) (node p1493 (node p1494 p1494)))) p1494) (node (node (node p1493 (node p1494 p1494)) (node (node p1493 (node p1494 p1494)) (node p1493 (node p1494 p1494)))) p1494))) v1)))
          have hn127 : ¬ c1 (node p1493 (node p1494 p1494)) (node (node (node (node p1493 (node p1494 p1494)) (node (node p1493 (node p1494 p1494)) (node p1493 (node p1494 p1494)))) p1494) (node (node (node p1493 (node p1494 p1494)) (node (node p1493 (node p1494 p1494)) (node p1493 (node p1494 p1494)))) p1494)) := by
            intro h
            obtain ⟨p1524, p1525, p1526, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn128 : ¬ c2 (node p1493 (node p1494 p1494)) (node (node (node (node p1493 (node p1494 p1494)) (node (node p1493 (node p1494 p1494)) (node p1493 (node p1494 p1494)))) p1494) (node (node (node p1493 (node p1494 p1494)) (node (node p1493 (node p1494 p1494)) (node p1493 (node p1494 p1494)))) p1494)) := by
            intro h
            obtain ⟨p1527, p1528, p1529, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn129 : ¬ c3 (node p1493 (node p1494 p1494)) (node (node (node (node p1493 (node p1494 p1494)) (node (node p1493 (node p1494 p1494)) (node p1493 (node p1494 p1494)))) p1494) (node (node (node p1493 (node p1494 p1494)) (node (node p1493 (node p1494 p1494)) (node p1493 (node p1494 p1494)))) p1494)) := by
            intro h
            obtain ⟨p1530, p1531, p1532, p1533, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn130 : ¬ c4 (node p1493 (node p1494 p1494)) (node (node (node (node p1493 (node p1494 p1494)) (node (node p1493 (node p1494 p1494)) (node p1493 (node p1494 p1494)))) p1494) (node (node (node p1493 (node p1494 p1494)) (node (node p1493 (node p1494 p1494)) (node p1493 (node p1494 p1494)))) p1494)) := by
            intro h
            obtain ⟨p1534, p1535, p1536, p1537, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn131 : ¬ c5 (node p1493 (node p1494 p1494)) (node (node (node (node p1493 (node p1494 p1494)) (node (node p1493 (node p1494 p1494)) (node p1493 (node p1494 p1494)))) p1494) (node (node (node p1493 (node p1494 p1494)) (node (node p1493 (node p1494 p1494)) (node p1493 (node p1494 p1494)))) p1494)) := by
            intro h
            obtain ⟨p1538, p1539, ea, eb⟩ := c5_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn127 hn128 hn129 hn130 hn131]
          show (node (node (node p1493 (node p1494 p1494)) (node (node p1493 (node p1494 p1494)) (node p1493 (node p1494 p1494)))) p1494) = (op v1 (op v1 (op (node (node p1493 (node p1494 p1494)) (node (node (node (node p1493 (node p1494 p1494)) (node (node p1493 (node p1494 p1494)) (node p1493 (node p1494 p1494)))) p1494) (node (node (node p1493 (node p1494 p1494)) (node (node p1493 (node p1494 p1494)) (node p1493 (node p1494 p1494)))) p1494))) v1)))
          by_cases hm132 : c1 (node (node p1493 (node p1494 p1494)) (node (node (node (node p1493 (node p1494 p1494)) (node (node p1493 (node p1494 p1494)) (node p1493 (node p1494 p1494)))) p1494) (node (node (node p1493 (node p1494 p1494)) (node (node p1493 (node p1494 p1494)) (node p1493 (node p1494 p1494)))) p1494))) v1
          · obtain ⟨p1540, p1541, p1542, ea132, eb132⟩ := c1_elim hm132
            have e132_0 : (node (node (node p1493 (node p1494 p1494)) (node (node (node (node p1493 (node p1494 p1494)) (node (node p1493 (node p1494 p1494)) (node p1493 (node p1494 p1494)))) p1494) (node (node (node p1493 (node p1494 p1494)) (node (node p1493 (node p1494 p1494)) (node p1493 (node p1494 p1494)))) p1494))) (node (node p1541 (node p1542 p1542)) (node (node p1493 (node p1494 p1494)) (node (node (node (node p1493 (node p1494 p1494)) (node (node p1493 (node p1494 p1494)) (node p1493 (node p1494 p1494)))) p1494) (node (node (node p1493 (node p1494 p1494)) (node (node p1493 (node p1494 p1494)) (node p1493 (node p1494 p1494)))) p1494))))) = v1 := by grind
            subst e132_0
            have e132_1 : (node (node p1493 (node p1494 p1494)) (node (node (node (node p1493 (node p1494 p1494)) (node (node p1493 (node p1494 p1494)) (node p1493 (node p1494 p1494)))) p1494) (node (node (node p1493 (node p1494 p1494)) (node (node p1493 (node p1494 p1494)) (node p1493 (node p1494 p1494)))) p1494))) = p1540 := by grind
            subst e132_1
            rw [op_c1 hm132]
            show (node (node (node p1493 (node p1494 p1494)) (node (node p1493 (node p1494 p1494)) (node p1493 (node p1494 p1494)))) p1494) = (op (node (node (node p1493 (node p1494 p1494)) (node (node (node (node p1493 (node p1494 p1494)) (node (node p1493 (node p1494 p1494)) (node p1493 (node p1494 p1494)))) p1494) (node (node (node p1493 (node p1494 p1494)) (node (node p1493 (node p1494 p1494)) (node p1493 (node p1494 p1494)))) p1494))) (node (node p1541 (node p1542 p1542)) (node (node p1493 (node p1494 p1494)) (node (node (node (node p1493 (node p1494 p1494)) (node (node p1493 (node p1494 p1494)) (node p1493 (node p1494 p1494)))) p1494) (node (node (node p1493 (node p1494 p1494)) (node (node p1493 (node p1494 p1494)) (node p1493 (node p1494 p1494)))) p1494))))) (op (node (node (node p1493 (node p1494 p1494)) (node (node (node (node p1493 (node p1494 p1494)) (node (node p1493 (node p1494 p1494)) (node p1493 (node p1494 p1494)))) p1494) (node (node (node p1493 (node p1494 p1494)) (node (node p1493 (node p1494 p1494)) (node p1493 (node p1494 p1494)))) p1494))) (node (node p1541 (node p1542 p1542)) (node (node p1493 (node p1494 p1494)) (node (node (node (node p1493 (node p1494 p1494)) (node (node p1493 (node p1494 p1494)) (node p1493 (node p1494 p1494)))) p1494) (node (node (node p1493 (node p1494 p1494)) (node (node p1493 (node p1494 p1494)) (node p1493 (node p1494 p1494)))) p1494))))) p1542))
            have hn133 : ¬ c1 (node (node (node p1493 (node p1494 p1494)) (node (node (node (node p1493 (node p1494 p1494)) (node (node p1493 (node p1494 p1494)) (node p1493 (node p1494 p1494)))) p1494) (node (node (node p1493 (node p1494 p1494)) (node (node p1493 (node p1494 p1494)) (node p1493 (node p1494 p1494)))) p1494))) (node (node p1541 (node p1542 p1542)) (node (node p1493 (node p1494 p1494)) (node (node (node (node p1493 (node p1494 p1494)) (node (node p1493 (node p1494 p1494)) (node p1493 (node p1494 p1494)))) p1494) (node (node (node p1493 (node p1494 p1494)) (node (node p1493 (node p1494 p1494)) (node p1493 (node p1494 p1494)))) p1494))))) p1542 := by
              intro h
              obtain ⟨p1557, p1558, p1559, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn134 : ¬ c2 (node (node (node p1493 (node p1494 p1494)) (node (node (node (node p1493 (node p1494 p1494)) (node (node p1493 (node p1494 p1494)) (node p1493 (node p1494 p1494)))) p1494) (node (node (node p1493 (node p1494 p1494)) (node (node p1493 (node p1494 p1494)) (node p1493 (node p1494 p1494)))) p1494))) (node (node p1541 (node p1542 p1542)) (node (node p1493 (node p1494 p1494)) (node (node (node (node p1493 (node p1494 p1494)) (node (node p1493 (node p1494 p1494)) (node p1493 (node p1494 p1494)))) p1494) (node (node (node p1493 (node p1494 p1494)) (node (node p1493 (node p1494 p1494)) (node p1493 (node p1494 p1494)))) p1494))))) p1542 := by
              intro h
              obtain ⟨p1560, p1561, p1562, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn135 : ¬ c3 (node (node (node p1493 (node p1494 p1494)) (node (node (node (node p1493 (node p1494 p1494)) (node (node p1493 (node p1494 p1494)) (node p1493 (node p1494 p1494)))) p1494) (node (node (node p1493 (node p1494 p1494)) (node (node p1493 (node p1494 p1494)) (node p1493 (node p1494 p1494)))) p1494))) (node (node p1541 (node p1542 p1542)) (node (node p1493 (node p1494 p1494)) (node (node (node (node p1493 (node p1494 p1494)) (node (node p1493 (node p1494 p1494)) (node p1493 (node p1494 p1494)))) p1494) (node (node (node p1493 (node p1494 p1494)) (node (node p1493 (node p1494 p1494)) (node p1493 (node p1494 p1494)))) p1494))))) p1542 := by
              intro h
              obtain ⟨p1563, p1564, p1565, p1566, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn136 : ¬ c4 (node (node (node p1493 (node p1494 p1494)) (node (node (node (node p1493 (node p1494 p1494)) (node (node p1493 (node p1494 p1494)) (node p1493 (node p1494 p1494)))) p1494) (node (node (node p1493 (node p1494 p1494)) (node (node p1493 (node p1494 p1494)) (node p1493 (node p1494 p1494)))) p1494))) (node (node p1541 (node p1542 p1542)) (node (node p1493 (node p1494 p1494)) (node (node (node (node p1493 (node p1494 p1494)) (node (node p1493 (node p1494 p1494)) (node p1493 (node p1494 p1494)))) p1494) (node (node (node p1493 (node p1494 p1494)) (node (node p1493 (node p1494 p1494)) (node p1493 (node p1494 p1494)))) p1494))))) p1542 := by
              intro h
              obtain ⟨p1567, p1568, p1569, p1570, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn137 : ¬ c5 (node (node (node p1493 (node p1494 p1494)) (node (node (node (node p1493 (node p1494 p1494)) (node (node p1493 (node p1494 p1494)) (node p1493 (node p1494 p1494)))) p1494) (node (node (node p1493 (node p1494 p1494)) (node (node p1493 (node p1494 p1494)) (node p1493 (node p1494 p1494)))) p1494))) (node (node p1541 (node p1542 p1542)) (node (node p1493 (node p1494 p1494)) (node (node (node (node p1493 (node p1494 p1494)) (node (node p1493 (node p1494 p1494)) (node p1493 (node p1494 p1494)))) p1494) (node (node (node p1493 (node p1494 p1494)) (node (node p1493 (node p1494 p1494)) (node p1493 (node p1494 p1494)))) p1494))))) p1542 := by
              intro h
              obtain ⟨p1571, p1572, ea, eb⟩ := c5_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn133 hn134 hn135 hn136 hn137]
            show (node (node (node p1493 (node p1494 p1494)) (node (node p1493 (node p1494 p1494)) (node p1493 (node p1494 p1494)))) p1494) = (op (node (node (node p1493 (node p1494 p1494)) (node (node (node (node p1493 (node p1494 p1494)) (node (node p1493 (node p1494 p1494)) (node p1493 (node p1494 p1494)))) p1494) (node (node (node p1493 (node p1494 p1494)) (node (node p1493 (node p1494 p1494)) (node p1493 (node p1494 p1494)))) p1494))) (node (node p1541 (node p1542 p1542)) (node (node p1493 (node p1494 p1494)) (node (node (node (node p1493 (node p1494 p1494)) (node (node p1493 (node p1494 p1494)) (node p1493 (node p1494 p1494)))) p1494) (node (node (node p1493 (node p1494 p1494)) (node (node p1493 (node p1494 p1494)) (node p1493 (node p1494 p1494)))) p1494))))) (node (node (node (node p1493 (node p1494 p1494)) (node (node (node (node p1493 (node p1494 p1494)) (node (node p1493 (node p1494 p1494)) (node p1493 (node p1494 p1494)))) p1494) (node (node (node p1493 (node p1494 p1494)) (node (node p1493 (node p1494 p1494)) (node p1493 (node p1494 p1494)))) p1494))) (node (node p1541 (node p1542 p1542)) (node (node p1493 (node p1494 p1494)) (node (node (node (node p1493 (node p1494 p1494)) (node (node p1493 (node p1494 p1494)) (node p1493 (node p1494 p1494)))) p1494) (node (node (node p1493 (node p1494 p1494)) (node (node p1493 (node p1494 p1494)) (node p1493 (node p1494 p1494)))) p1494))))) p1542))
            have hn138 : ¬ c1 (node (node (node p1493 (node p1494 p1494)) (node (node (node (node p1493 (node p1494 p1494)) (node (node p1493 (node p1494 p1494)) (node p1493 (node p1494 p1494)))) p1494) (node (node (node p1493 (node p1494 p1494)) (node (node p1493 (node p1494 p1494)) (node p1493 (node p1494 p1494)))) p1494))) (node (node p1541 (node p1542 p1542)) (node (node p1493 (node p1494 p1494)) (node (node (node (node p1493 (node p1494 p1494)) (node (node p1493 (node p1494 p1494)) (node p1493 (node p1494 p1494)))) p1494) (node (node (node p1493 (node p1494 p1494)) (node (node p1493 (node p1494 p1494)) (node p1493 (node p1494 p1494)))) p1494))))) (node (node (node (node p1493 (node p1494 p1494)) (node (node (node (node p1493 (node p1494 p1494)) (node (node p1493 (node p1494 p1494)) (node p1493 (node p1494 p1494)))) p1494) (node (node (node p1493 (node p1494 p1494)) (node (node p1493 (node p1494 p1494)) (node p1493 (node p1494 p1494)))) p1494))) (node (node p1541 (node p1542 p1542)) (node (node p1493 (node p1494 p1494)) (node (node (node (node p1493 (node p1494 p1494)) (node (node p1493 (node p1494 p1494)) (node p1493 (node p1494 p1494)))) p1494) (node (node (node p1493 (node p1494 p1494)) (node (node p1493 (node p1494 p1494)) (node p1493 (node p1494 p1494)))) p1494))))) p1542) := by
              intro h
              obtain ⟨p1573, p1574, p1575, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn139 : ¬ c2 (node (node (node p1493 (node p1494 p1494)) (node (node (node (node p1493 (node p1494 p1494)) (node (node p1493 (node p1494 p1494)) (node p1493 (node p1494 p1494)))) p1494) (node (node (node p1493 (node p1494 p1494)) (node (node p1493 (node p1494 p1494)) (node p1493 (node p1494 p1494)))) p1494))) (node (node p1541 (node p1542 p1542)) (node (node p1493 (node p1494 p1494)) (node (node (node (node p1493 (node p1494 p1494)) (node (node p1493 (node p1494 p1494)) (node p1493 (node p1494 p1494)))) p1494) (node (node (node p1493 (node p1494 p1494)) (node (node p1493 (node p1494 p1494)) (node p1493 (node p1494 p1494)))) p1494))))) (node (node (node (node p1493 (node p1494 p1494)) (node (node (node (node p1493 (node p1494 p1494)) (node (node p1493 (node p1494 p1494)) (node p1493 (node p1494 p1494)))) p1494) (node (node (node p1493 (node p1494 p1494)) (node (node p1493 (node p1494 p1494)) (node p1493 (node p1494 p1494)))) p1494))) (node (node p1541 (node p1542 p1542)) (node (node p1493 (node p1494 p1494)) (node (node (node (node p1493 (node p1494 p1494)) (node (node p1493 (node p1494 p1494)) (node p1493 (node p1494 p1494)))) p1494) (node (node (node p1493 (node p1494 p1494)) (node (node p1493 (node p1494 p1494)) (node p1493 (node p1494 p1494)))) p1494))))) p1542) := by
              intro h
              obtain ⟨p1576, p1577, p1578, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn140 : ¬ c3 (node (node (node p1493 (node p1494 p1494)) (node (node (node (node p1493 (node p1494 p1494)) (node (node p1493 (node p1494 p1494)) (node p1493 (node p1494 p1494)))) p1494) (node (node (node p1493 (node p1494 p1494)) (node (node p1493 (node p1494 p1494)) (node p1493 (node p1494 p1494)))) p1494))) (node (node p1541 (node p1542 p1542)) (node (node p1493 (node p1494 p1494)) (node (node (node (node p1493 (node p1494 p1494)) (node (node p1493 (node p1494 p1494)) (node p1493 (node p1494 p1494)))) p1494) (node (node (node p1493 (node p1494 p1494)) (node (node p1493 (node p1494 p1494)) (node p1493 (node p1494 p1494)))) p1494))))) (node (node (node (node p1493 (node p1494 p1494)) (node (node (node (node p1493 (node p1494 p1494)) (node (node p1493 (node p1494 p1494)) (node p1493 (node p1494 p1494)))) p1494) (node (node (node p1493 (node p1494 p1494)) (node (node p1493 (node p1494 p1494)) (node p1493 (node p1494 p1494)))) p1494))) (node (node p1541 (node p1542 p1542)) (node (node p1493 (node p1494 p1494)) (node (node (node (node p1493 (node p1494 p1494)) (node (node p1493 (node p1494 p1494)) (node p1493 (node p1494 p1494)))) p1494) (node (node (node p1493 (node p1494 p1494)) (node (node p1493 (node p1494 p1494)) (node p1493 (node p1494 p1494)))) p1494))))) p1542) := by
              intro h
              obtain ⟨p1579, p1580, p1581, p1582, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hy141 : c4 (node (node (node p1493 (node p1494 p1494)) (node (node (node (node p1493 (node p1494 p1494)) (node (node p1493 (node p1494 p1494)) (node p1493 (node p1494 p1494)))) p1494) (node (node (node p1493 (node p1494 p1494)) (node (node p1493 (node p1494 p1494)) (node p1493 (node p1494 p1494)))) p1494))) (node (node p1541 (node p1542 p1542)) (node (node p1493 (node p1494 p1494)) (node (node (node (node p1493 (node p1494 p1494)) (node (node p1493 (node p1494 p1494)) (node p1493 (node p1494 p1494)))) p1494) (node (node (node p1493 (node p1494 p1494)) (node (node p1493 (node p1494 p1494)) (node p1493 (node p1494 p1494)))) p1494))))) (node (node (node (node p1493 (node p1494 p1494)) (node (node (node (node p1493 (node p1494 p1494)) (node (node p1493 (node p1494 p1494)) (node p1493 (node p1494 p1494)))) p1494) (node (node (node p1493 (node p1494 p1494)) (node (node p1493 (node p1494 p1494)) (node p1493 (node p1494 p1494)))) p1494))) (node (node p1541 (node p1542 p1542)) (node (node p1493 (node p1494 p1494)) (node (node (node (node p1493 (node p1494 p1494)) (node (node p1493 (node p1494 p1494)) (node p1493 (node p1494 p1494)))) p1494) (node (node (node p1493 (node p1494 p1494)) (node (node p1493 (node p1494 p1494)) (node p1493 (node p1494 p1494)))) p1494))))) p1542) := c4_intro (node p1493 (node p1494 p1494)) (node (node (node p1493 (node p1494 p1494)) (node (node p1493 (node p1494 p1494)) (node p1493 (node p1494 p1494)))) p1494) p1541 p1542
            rw [op_c4 hn138 hn139 hn140 hy141]
            show (node (node (node p1493 (node p1494 p1494)) (node (node p1493 (node p1494 p1494)) (node p1493 (node p1494 p1494)))) p1494) = (node (node (node p1493 (node p1494 p1494)) (node (node p1493 (node p1494 p1494)) (node p1493 (node p1494 p1494)))) p1494)
            rfl
          · have hn142 : ¬ c2 (node (node p1493 (node p1494 p1494)) (node (node (node (node p1493 (node p1494 p1494)) (node (node p1493 (node p1494 p1494)) (node p1493 (node p1494 p1494)))) p1494) (node (node (node p1493 (node p1494 p1494)) (node (node p1493 (node p1494 p1494)) (node p1493 (node p1494 p1494)))) p1494))) v1 := by
              intro h
              obtain ⟨p1587, p1588, p1589, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              have w := c1_intro (node (node p1493 (node p1494 p1494)) (node (node (node (node p1493 (node p1494 p1494)) (node (node p1493 (node p1494 p1494)) (node p1493 (node p1494 p1494)))) p1494) (node (node (node p1493 (node p1494 p1494)) (node (node p1493 (node p1494 p1494)) (node p1493 (node p1494 p1494)))) p1494))) (node p1588 p1589) p1588
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn143 : ¬ c3 (node (node p1493 (node p1494 p1494)) (node (node (node (node p1493 (node p1494 p1494)) (node (node p1493 (node p1494 p1494)) (node p1493 (node p1494 p1494)))) p1494) (node (node (node p1493 (node p1494 p1494)) (node (node p1493 (node p1494 p1494)) (node p1493 (node p1494 p1494)))) p1494))) v1 := by
              intro h
              obtain ⟨p1604, p1605, p1606, p1607, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn144 : ¬ c4 (node (node p1493 (node p1494 p1494)) (node (node (node (node p1493 (node p1494 p1494)) (node (node p1493 (node p1494 p1494)) (node p1493 (node p1494 p1494)))) p1494) (node (node (node p1493 (node p1494 p1494)) (node (node p1493 (node p1494 p1494)) (node p1493 (node p1494 p1494)))) p1494))) v1 := by
              intro h
              obtain ⟨p1608, p1609, p1610, p1611, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn145 : ¬ c5 (node (node p1493 (node p1494 p1494)) (node (node (node (node p1493 (node p1494 p1494)) (node (node p1493 (node p1494 p1494)) (node p1493 (node p1494 p1494)))) p1494) (node (node (node p1493 (node p1494 p1494)) (node (node p1493 (node p1494 p1494)) (node p1493 (node p1494 p1494)))) p1494))) v1 := by
              intro h
              obtain ⟨p1612, p1613, ea, eb⟩ := c5_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hm132 hn142 hn143 hn144 hn145]
            show (node (node (node p1493 (node p1494 p1494)) (node (node p1493 (node p1494 p1494)) (node p1493 (node p1494 p1494)))) p1494) = (op v1 (op v1 (node (node (node p1493 (node p1494 p1494)) (node (node (node (node p1493 (node p1494 p1494)) (node (node p1493 (node p1494 p1494)) (node p1493 (node p1494 p1494)))) p1494) (node (node (node p1493 (node p1494 p1494)) (node (node p1493 (node p1494 p1494)) (node p1493 (node p1494 p1494)))) p1494))) v1)))
            have hn146 : ¬ c1 v1 (node (node (node p1493 (node p1494 p1494)) (node (node (node (node p1493 (node p1494 p1494)) (node (node p1493 (node p1494 p1494)) (node p1493 (node p1494 p1494)))) p1494) (node (node (node p1493 (node p1494 p1494)) (node (node p1493 (node p1494 p1494)) (node p1493 (node p1494 p1494)))) p1494))) v1) := by
              intro h
              obtain ⟨p1614, p1615, p1616, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn147 : ¬ c2 v1 (node (node (node p1493 (node p1494 p1494)) (node (node (node (node p1493 (node p1494 p1494)) (node (node p1493 (node p1494 p1494)) (node p1493 (node p1494 p1494)))) p1494) (node (node (node p1493 (node p1494 p1494)) (node (node p1493 (node p1494 p1494)) (node p1493 (node p1494 p1494)))) p1494))) v1) := by
              intro h
              obtain ⟨p1617, p1618, p1619, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn148 : ¬ c3 v1 (node (node (node p1493 (node p1494 p1494)) (node (node (node (node p1493 (node p1494 p1494)) (node (node p1493 (node p1494 p1494)) (node p1493 (node p1494 p1494)))) p1494) (node (node (node p1493 (node p1494 p1494)) (node (node p1493 (node p1494 p1494)) (node p1493 (node p1494 p1494)))) p1494))) v1) := by
              intro h
              obtain ⟨p1620, p1621, p1622, p1623, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn149 : ¬ c4 v1 (node (node (node p1493 (node p1494 p1494)) (node (node (node (node p1493 (node p1494 p1494)) (node (node p1493 (node p1494 p1494)) (node p1493 (node p1494 p1494)))) p1494) (node (node (node p1493 (node p1494 p1494)) (node (node p1493 (node p1494 p1494)) (node p1493 (node p1494 p1494)))) p1494))) v1) := by
              intro h
              obtain ⟨p1624, p1625, p1626, p1627, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn150 : ¬ c5 v1 (node (node (node p1493 (node p1494 p1494)) (node (node (node (node p1493 (node p1494 p1494)) (node (node p1493 (node p1494 p1494)) (node p1493 (node p1494 p1494)))) p1494) (node (node (node p1493 (node p1494 p1494)) (node (node p1493 (node p1494 p1494)) (node p1493 (node p1494 p1494)))) p1494))) v1) := by
              intro h
              obtain ⟨p1628, p1629, ea, eb⟩ := c5_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn146 hn147 hn148 hn149 hn150]
            show (node (node (node p1493 (node p1494 p1494)) (node (node p1493 (node p1494 p1494)) (node p1493 (node p1494 p1494)))) p1494) = (op v1 (node v1 (node (node (node p1493 (node p1494 p1494)) (node (node (node (node p1493 (node p1494 p1494)) (node (node p1493 (node p1494 p1494)) (node p1493 (node p1494 p1494)))) p1494) (node (node (node p1493 (node p1494 p1494)) (node (node p1493 (node p1494 p1494)) (node p1493 (node p1494 p1494)))) p1494))) v1)))
            have hy151 : c1 v1 (node v1 (node (node (node p1493 (node p1494 p1494)) (node (node (node (node p1493 (node p1494 p1494)) (node (node p1493 (node p1494 p1494)) (node p1493 (node p1494 p1494)))) p1494) (node (node (node p1493 (node p1494 p1494)) (node (node p1493 (node p1494 p1494)) (node p1493 (node p1494 p1494)))) p1494))) v1)) := c1_intro v1 (node p1493 (node p1494 p1494)) (node (node (node p1493 (node p1494 p1494)) (node (node p1493 (node p1494 p1494)) (node p1493 (node p1494 p1494)))) p1494)
            rw [op_c1 hy151]
            show (node (node (node p1493 (node p1494 p1494)) (node (node p1493 (node p1494 p1494)) (node p1493 (node p1494 p1494)))) p1494) = (node (node (node p1493 (node p1494 p1494)) (node (node p1493 (node p1494 p1494)) (node p1493 (node p1494 p1494)))) p1494)
            rfl
        · rw [op_free hm1 hn58 hm59 hm90 hm121]
          show v0 = (op v1 (op v1 (op (op (node v0 v2) (op v0 v0)) v1)))
          have hn152 : ¬ c1 v0 v0 := by
            intro h
            obtain ⟨p1633, p1634, p1635, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn153 : ¬ c2 v0 v0 := by
            intro h
            obtain ⟨p1636, p1637, p1638, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn154 : ¬ c3 v0 v0 := by
            intro h
            obtain ⟨p1639, p1640, p1641, p1642, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn155 : ¬ c4 v0 v0 := by
            intro h
            obtain ⟨p1643, p1644, p1645, p1646, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn156 : ¬ c5 v0 v0 := by
            intro h
            obtain ⟨p1647, p1648, ea, eb⟩ := c5_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn152 hn153 hn154 hn155 hn156]
          show v0 = (op v1 (op v1 (op (op (node v0 v2) (node v0 v0)) v1)))
          have hn157 : ¬ c1 (node v0 v2) (node v0 v0) := by
            intro h
            obtain ⟨p1649, p1650, p1651, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn158 : ¬ c2 (node v0 v2) (node v0 v0) := by
            intro h
            obtain ⟨p1652, p1653, p1654, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn159 : ¬ c3 (node v0 v2) (node v0 v0) := by
            intro h
            obtain ⟨p1655, p1656, p1657, p1658, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn160 : ¬ c4 (node v0 v2) (node v0 v0) := by
            intro h
            obtain ⟨p1659, p1660, p1661, p1662, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn161 : ¬ c5 (node v0 v2) (node v0 v0) := by
            intro h
            obtain ⟨p1663, p1664, ea, eb⟩ := c5_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn157 hn158 hn159 hn160 hn161]
          show v0 = (op v1 (op v1 (op (node (node v0 v2) (node v0 v0)) v1)))
          by_cases hm162 : c1 (node (node v0 v2) (node v0 v0)) v1
          · obtain ⟨p1665, p1666, p1667, ea162, eb162⟩ := c1_elim hm162
            have e162_0 : (node (node (node v0 v2) (node v0 v0)) (node (node p1666 (node p1667 p1667)) (node (node v0 v2) (node v0 v0)))) = v1 := by grind
            subst e162_0
            have e162_1 : (node (node v0 v2) (node v0 v0)) = p1665 := by grind
            subst e162_1
            rw [op_c1 hm162]
            show v0 = (op (node (node (node v0 v2) (node v0 v0)) (node (node p1666 (node p1667 p1667)) (node (node v0 v2) (node v0 v0)))) (op (node (node (node v0 v2) (node v0 v0)) (node (node p1666 (node p1667 p1667)) (node (node v0 v2) (node v0 v0)))) p1667))
            have hn163 : ¬ c1 (node (node (node v0 v2) (node v0 v0)) (node (node p1666 (node p1667 p1667)) (node (node v0 v2) (node v0 v0)))) p1667 := by
              intro h
              obtain ⟨p1684, p1685, p1686, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn164 : ¬ c2 (node (node (node v0 v2) (node v0 v0)) (node (node p1666 (node p1667 p1667)) (node (node v0 v2) (node v0 v0)))) p1667 := by
              intro h
              obtain ⟨p1687, p1688, p1689, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn165 : ¬ c3 (node (node (node v0 v2) (node v0 v0)) (node (node p1666 (node p1667 p1667)) (node (node v0 v2) (node v0 v0)))) p1667 := by
              intro h
              obtain ⟨p1690, p1691, p1692, p1693, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn166 : ¬ c4 (node (node (node v0 v2) (node v0 v0)) (node (node p1666 (node p1667 p1667)) (node (node v0 v2) (node v0 v0)))) p1667 := by
              intro h
              obtain ⟨p1694, p1695, p1696, p1697, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn167 : ¬ c5 (node (node (node v0 v2) (node v0 v0)) (node (node p1666 (node p1667 p1667)) (node (node v0 v2) (node v0 v0)))) p1667 := by
              intro h
              obtain ⟨p1698, p1699, ea, eb⟩ := c5_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn163 hn164 hn165 hn166 hn167]
            show v0 = (op (node (node (node v0 v2) (node v0 v0)) (node (node p1666 (node p1667 p1667)) (node (node v0 v2) (node v0 v0)))) (node (node (node (node v0 v2) (node v0 v0)) (node (node p1666 (node p1667 p1667)) (node (node v0 v2) (node v0 v0)))) p1667))
            have hn168 : ¬ c1 (node (node (node v0 v2) (node v0 v0)) (node (node p1666 (node p1667 p1667)) (node (node v0 v2) (node v0 v0)))) (node (node (node (node v0 v2) (node v0 v0)) (node (node p1666 (node p1667 p1667)) (node (node v0 v2) (node v0 v0)))) p1667) := by
              intro h
              obtain ⟨p1700, p1701, p1702, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn169 : ¬ c2 (node (node (node v0 v2) (node v0 v0)) (node (node p1666 (node p1667 p1667)) (node (node v0 v2) (node v0 v0)))) (node (node (node (node v0 v2) (node v0 v0)) (node (node p1666 (node p1667 p1667)) (node (node v0 v2) (node v0 v0)))) p1667) := by
              intro h
              obtain ⟨p1703, p1704, p1705, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn170 : ¬ c3 (node (node (node v0 v2) (node v0 v0)) (node (node p1666 (node p1667 p1667)) (node (node v0 v2) (node v0 v0)))) (node (node (node (node v0 v2) (node v0 v0)) (node (node p1666 (node p1667 p1667)) (node (node v0 v2) (node v0 v0)))) p1667) := by
              intro h
              obtain ⟨p1706, p1707, p1708, p1709, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hy171 : c4 (node (node (node v0 v2) (node v0 v0)) (node (node p1666 (node p1667 p1667)) (node (node v0 v2) (node v0 v0)))) (node (node (node (node v0 v2) (node v0 v0)) (node (node p1666 (node p1667 p1667)) (node (node v0 v2) (node v0 v0)))) p1667) := c4_intro (node v0 v2) v0 p1666 p1667
            rw [op_c4 hn168 hn169 hn170 hy171]
            show v0 = v0
            rfl
          · have hn172 : ¬ c2 (node (node v0 v2) (node v0 v0)) v1 := by
              intro h
              obtain ⟨p1714, p1715, p1716, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              have w := c1_intro (node (node v0 v2) (node v0 v0)) (node p1715 p1716) p1715
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn173 : ¬ c3 (node (node v0 v2) (node v0 v0)) v1 := by
              intro h
              obtain ⟨p1733, p1734, p1735, p1736, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn174 : ¬ c4 (node (node v0 v2) (node v0 v0)) v1 := by
              intro h
              obtain ⟨p1737, p1738, p1739, p1740, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn175 : ¬ c5 (node (node v0 v2) (node v0 v0)) v1 := by
              intro h
              obtain ⟨p1741, p1742, ea, eb⟩ := c5_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hm162 hn172 hn173 hn174 hn175]
            show v0 = (op v1 (op v1 (node (node (node v0 v2) (node v0 v0)) v1)))
            have hn176 : ¬ c1 v1 (node (node (node v0 v2) (node v0 v0)) v1) := by
              intro h
              obtain ⟨p1743, p1744, p1745, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn177 : ¬ c2 v1 (node (node (node v0 v2) (node v0 v0)) v1) := by
              intro h
              obtain ⟨p1746, p1747, p1748, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn178 : ¬ c3 v1 (node (node (node v0 v2) (node v0 v0)) v1) := by
              intro h
              obtain ⟨p1749, p1750, p1751, p1752, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn179 : ¬ c4 v1 (node (node (node v0 v2) (node v0 v0)) v1) := by
              intro h
              obtain ⟨p1753, p1754, p1755, p1756, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn180 : ¬ c5 v1 (node (node (node v0 v2) (node v0 v0)) v1) := by
              intro h
              obtain ⟨p1757, p1758, ea, eb⟩ := c5_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn176 hn177 hn178 hn179 hn180]
            show v0 = (op v1 (node v1 (node (node (node v0 v2) (node v0 v0)) v1)))
            have hy181 : c1 v1 (node v1 (node (node (node v0 v2) (node v0 v0)) v1)) := c1_intro v1 (node v0 v2) v0
            rw [op_c1 hy181]
            show v0 = v0
            rfl

end MDLab.TermModel.A500dff6ecc

#print axioms MDLab.TermModel.A500dff6ecc.law
