/-!
# A term model for  x = y*(y*(((z*w)*(x*x))*y))  (5 rules)

Written by p8/leanmodel9.py from the exact completion (p8/kb9.py) of the law.  Carrier: all binary trees;
product: the first rule whose left side the pair matches, else the node.  Core Lean 4, no imports.
-/

namespace MDLab.TermModel.Adc6676888d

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

/-- rule 2:  X0 * (node X0 (node (node (node X1 X2) (node X3 X3)) X0))  ->  X3 -/
def c2 (a b : Tr) : Prop := b = (node a (node (node (node (l (l (l (r b)))) (r (l (l (r b))))) (node (l (r (l (r b)))) (l (r (l (r b)))))) a))

instance (a b : Tr) : Decidable (c2 a b) := by unfold c2; exact inferInstance

theorem c2_elim {a b : Tr} (h : c2 a b) : ∃ X0 X1 X2 X3, a = X0 ∧ b = (node X0 (node (node (node X1 X2) (node X3 X3)) X0)) :=
  ⟨a, (l (l (l (r b)))), (r (l (l (r b)))), (l (r (l (r b)))), rfl, h⟩

theorem c2_intro (X0 X1 X2 X3 : Tr) : c2 X0 (node X0 (node (node (node X1 X2) (node X3 X3)) X0)) := by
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

def op (a b : Tr) : Tr := if c1 a b then (l (r (l (r b)))) else if c2 a b then (l (r (l (r b)))) else if c3 a b then (l (r (l a))) else if c4 a b then (l (r (l a))) else if c5 a b then (node (l (l (l a))) (node (l (r (l (l a)))) (l (r (l (l a)))))) else node a b

theorem op_free {a b : Tr} (h1 : ¬ c1 a b) (h2 : ¬ c2 a b) (h3 : ¬ c3 a b) (h4 : ¬ c4 a b) (h5 : ¬ c5 a b) : op a b = node a b := by
  simp [op, h1, h2, h3, h4, h5]

theorem op_c1 {a b : Tr} (h1 : c1 a b) : op a b = (l (r (l (r b)))) := by
  simp [op, h1]

theorem op_c2 {a b : Tr} (h1 : ¬ c1 a b) (h2 : c2 a b) : op a b = (l (r (l (r b)))) := by
  simp [op, h1, h2]

theorem op_c3 {a b : Tr} (h1 : ¬ c1 a b) (h2 : ¬ c2 a b) (h3 : c3 a b) : op a b = (l (r (l a))) := by
  simp [op, h1, h2, h3]

theorem op_c4 {a b : Tr} (h1 : ¬ c1 a b) (h2 : ¬ c2 a b) (h3 : ¬ c3 a b) (h4 : c4 a b) : op a b = (l (r (l a))) := by
  simp [op, h1, h2, h3, h4]

theorem op_c5 {a b : Tr} (h1 : ¬ c1 a b) (h2 : ¬ c2 a b) (h3 : ¬ c3 a b) (h4 : ¬ c4 a b) (h5 : c5 a b) : op a b = (node (l (l (l a))) (node (l (r (l (l a)))) (l (r (l (l a)))))) := by
  simp [op, h1, h2, h3, h4, h5]

theorem law (v0 v1 v2 v3 : Tr) : v0 = (op v1 (op v1 (op (op (op v2 v3) (op v0 v0)) v1))) := by
  by_cases hm1 : c1 v2 v3
  · obtain ⟨p1000, p1001, p1002, ea1, eb1⟩ := c1_elim hm1
    have e1_0 : (node v2 (node (node p1001 (node p1002 p1002)) v2)) = v3 := by grind
    subst e1_0
    have e1_1 : v2 = p1000 := by grind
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
      obtain ⟨p1009, p1010, p1011, p1012, ea, eb⟩ := c2_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    have hn4 : ¬ c3 v0 v0 := by
      intro h
      obtain ⟨p1013, p1014, p1015, p1016, ea, eb⟩ := c3_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    have hn5 : ¬ c4 v0 v0 := by
      intro h
      obtain ⟨p1017, p1018, p1019, p1020, ea, eb⟩ := c4_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    have hn6 : ¬ c5 v0 v0 := by
      intro h
      obtain ⟨p1021, p1022, ea, eb⟩ := c5_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    rw [op_free hn2 hn3 hn4 hn5 hn6]
    show v0 = (op v1 (op v1 (op (op p1002 (node v0 v0)) v1)))
    have hn7 : ¬ c1 p1002 (node v0 v0) := by
      intro h
      obtain ⟨p1023, p1024, p1025, ea, eb⟩ := c1_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    have hn8 : ¬ c2 p1002 (node v0 v0) := by
      intro h
      obtain ⟨p1026, p1027, p1028, p1029, ea, eb⟩ := c2_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    have hn9 : ¬ c3 p1002 (node v0 v0) := by
      intro h
      obtain ⟨p1030, p1031, p1032, p1033, ea, eb⟩ := c3_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    have hn10 : ¬ c4 p1002 (node v0 v0) := by
      intro h
      obtain ⟨p1034, p1035, p1036, p1037, ea, eb⟩ := c4_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    have hn11 : ¬ c5 p1002 (node v0 v0) := by
      intro h
      obtain ⟨p1038, p1039, ea, eb⟩ := c5_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    rw [op_free hn7 hn8 hn9 hn10 hn11]
    show v0 = (op v1 (op v1 (op (node p1002 (node v0 v0)) v1)))
    by_cases hm12 : c1 (node p1002 (node v0 v0)) v1
    · obtain ⟨p1040, p1041, p1042, ea12, eb12⟩ := c1_elim hm12
      have e12_0 : (node (node p1002 (node v0 v0)) (node (node p1041 (node p1042 p1042)) (node p1002 (node v0 v0)))) = v1 := by grind
      subst e12_0
      have e12_1 : (node p1002 (node v0 v0)) = p1040 := by grind
      subst e12_1
      rw [op_c1 hm12]
      show v0 = (op (node (node p1002 (node v0 v0)) (node (node p1041 (node p1042 p1042)) (node p1002 (node v0 v0)))) (op (node (node p1002 (node v0 v0)) (node (node p1041 (node p1042 p1042)) (node p1002 (node v0 v0)))) p1042))
      have hn13 : ¬ c1 (node (node p1002 (node v0 v0)) (node (node p1041 (node p1042 p1042)) (node p1002 (node v0 v0)))) p1042 := by
        intro h
        obtain ⟨p1046, p1047, p1048, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn14 : ¬ c2 (node (node p1002 (node v0 v0)) (node (node p1041 (node p1042 p1042)) (node p1002 (node v0 v0)))) p1042 := by
        intro h
        obtain ⟨p1049, p1050, p1051, p1052, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn15 : ¬ c3 (node (node p1002 (node v0 v0)) (node (node p1041 (node p1042 p1042)) (node p1002 (node v0 v0)))) p1042 := by
        intro h
        obtain ⟨p1053, p1054, p1055, p1056, ea, eb⟩ := c3_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn16 : ¬ c4 (node (node p1002 (node v0 v0)) (node (node p1041 (node p1042 p1042)) (node p1002 (node v0 v0)))) p1042 := by
        intro h
        obtain ⟨p1057, p1058, p1059, p1060, ea, eb⟩ := c4_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn17 : ¬ c5 (node (node p1002 (node v0 v0)) (node (node p1041 (node p1042 p1042)) (node p1002 (node v0 v0)))) p1042 := by
        intro h
        obtain ⟨p1061, p1062, ea, eb⟩ := c5_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      rw [op_free hn13 hn14 hn15 hn16 hn17]
      show v0 = (op (node (node p1002 (node v0 v0)) (node (node p1041 (node p1042 p1042)) (node p1002 (node v0 v0)))) (node (node (node p1002 (node v0 v0)) (node (node p1041 (node p1042 p1042)) (node p1002 (node v0 v0)))) p1042))
      have hn18 : ¬ c1 (node (node p1002 (node v0 v0)) (node (node p1041 (node p1042 p1042)) (node p1002 (node v0 v0)))) (node (node (node p1002 (node v0 v0)) (node (node p1041 (node p1042 p1042)) (node p1002 (node v0 v0)))) p1042) := by
        intro h
        obtain ⟨p1063, p1064, p1065, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn19 : ¬ c2 (node (node p1002 (node v0 v0)) (node (node p1041 (node p1042 p1042)) (node p1002 (node v0 v0)))) (node (node (node p1002 (node v0 v0)) (node (node p1041 (node p1042 p1042)) (node p1002 (node v0 v0)))) p1042) := by
        intro h
        obtain ⟨p1066, p1067, p1068, p1069, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn20 : ¬ c3 (node (node p1002 (node v0 v0)) (node (node p1041 (node p1042 p1042)) (node p1002 (node v0 v0)))) (node (node (node p1002 (node v0 v0)) (node (node p1041 (node p1042 p1042)) (node p1002 (node v0 v0)))) p1042) := by
        intro h
        obtain ⟨p1070, p1071, p1072, p1073, ea, eb⟩ := c3_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hy21 : c4 (node (node p1002 (node v0 v0)) (node (node p1041 (node p1042 p1042)) (node p1002 (node v0 v0)))) (node (node (node p1002 (node v0 v0)) (node (node p1041 (node p1042 p1042)) (node p1002 (node v0 v0)))) p1042) := c4_intro p1002 v0 p1041 p1042
      rw [op_c4 hn18 hn19 hn20 hy21]
      show v0 = v0
      rfl
    · have hn22 : ¬ c2 (node p1002 (node v0 v0)) v1 := by
        intro h
        obtain ⟨p1078, p1079, p1080, p1081, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        have w := c1_intro (node p1002 (node v0 v0)) (node p1079 p1080) p1081
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      by_cases hm23 : c3 (node p1002 (node v0 v0)) v1
      · obtain ⟨p1085, p1086, p1087, p1088, ea23, eb23⟩ := c3_elim hm23
        have e23_0 : (node (node (node (node (node p1085 (node (node v0 v0) (node v0 v0))) (node p1087 p1087)) (node p1088 p1088)) (node v0 v0)) p1087) = v1 := by grind
        subst e23_0
        have e23_1 : (node (node (node p1085 (node (node v0 v0) (node v0 v0))) (node p1087 p1087)) (node p1088 p1088)) = p1002 := by grind
        subst e23_1
        have e23_2 : (node v0 v0) = p1086 := by grind
        subst e23_2
        rw [op_c3 hm12 hn22 hm23]
        show v0 = (op (node (node (node (node (node p1085 (node (node v0 v0) (node v0 v0))) (node p1087 p1087)) (node p1088 p1088)) (node v0 v0)) p1087) (op (node (node (node (node (node p1085 (node (node v0 v0) (node v0 v0))) (node p1087 p1087)) (node p1088 p1088)) (node v0 v0)) p1087) p1088))
        have hn24 : ¬ c1 (node (node (node (node (node p1085 (node (node v0 v0) (node v0 v0))) (node p1087 p1087)) (node p1088 p1088)) (node v0 v0)) p1087) p1088 := by
          intro h
          obtain ⟨p1096, p1097, p1098, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn25 : ¬ c2 (node (node (node (node (node p1085 (node (node v0 v0) (node v0 v0))) (node p1087 p1087)) (node p1088 p1088)) (node v0 v0)) p1087) p1088 := by
          intro h
          obtain ⟨p1099, p1100, p1101, p1102, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn26 : ¬ c3 (node (node (node (node (node p1085 (node (node v0 v0) (node v0 v0))) (node p1087 p1087)) (node p1088 p1088)) (node v0 v0)) p1087) p1088 := by
          intro h
          obtain ⟨p1103, p1104, p1105, p1106, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn27 : ¬ c4 (node (node (node (node (node p1085 (node (node v0 v0) (node v0 v0))) (node p1087 p1087)) (node p1088 p1088)) (node v0 v0)) p1087) p1088 := by
          intro h
          obtain ⟨p1107, p1108, p1109, p1110, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn28 : ¬ c5 (node (node (node (node (node p1085 (node (node v0 v0) (node v0 v0))) (node p1087 p1087)) (node p1088 p1088)) (node v0 v0)) p1087) p1088 := by
          intro h
          obtain ⟨p1111, p1112, ea, eb⟩ := c5_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn24 hn25 hn26 hn27 hn28]
        show v0 = (op (node (node (node (node (node p1085 (node (node v0 v0) (node v0 v0))) (node p1087 p1087)) (node p1088 p1088)) (node v0 v0)) p1087) (node (node (node (node (node (node p1085 (node (node v0 v0) (node v0 v0))) (node p1087 p1087)) (node p1088 p1088)) (node v0 v0)) p1087) p1088))
        have hn29 : ¬ c1 (node (node (node (node (node p1085 (node (node v0 v0) (node v0 v0))) (node p1087 p1087)) (node p1088 p1088)) (node v0 v0)) p1087) (node (node (node (node (node (node p1085 (node (node v0 v0) (node v0 v0))) (node p1087 p1087)) (node p1088 p1088)) (node v0 v0)) p1087) p1088) := by
          intro h
          obtain ⟨p1113, p1114, p1115, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn30 : ¬ c2 (node (node (node (node (node p1085 (node (node v0 v0) (node v0 v0))) (node p1087 p1087)) (node p1088 p1088)) (node v0 v0)) p1087) (node (node (node (node (node (node p1085 (node (node v0 v0) (node v0 v0))) (node p1087 p1087)) (node p1088 p1088)) (node v0 v0)) p1087) p1088) := by
          intro h
          obtain ⟨p1116, p1117, p1118, p1119, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hy31 : c3 (node (node (node (node (node p1085 (node (node v0 v0) (node v0 v0))) (node p1087 p1087)) (node p1088 p1088)) (node v0 v0)) p1087) (node (node (node (node (node (node p1085 (node (node v0 v0) (node v0 v0))) (node p1087 p1087)) (node p1088 p1088)) (node v0 v0)) p1087) p1088) := c3_intro (node p1085 (node (node v0 v0) (node v0 v0))) p1087 p1088 v0
        rw [op_c3 hn29 hn30 hy31]
        show v0 = v0
        rfl
      · by_cases hm32 : c4 (node p1002 (node v0 v0)) v1
        · obtain ⟨p1124, p1125, p1126, p1127, ea32, eb32⟩ := c4_elim hm32
          have e32_0 : (node p1124 (node p1125 p1125)) = v0 := by grind
          subst e32_0
          have e32_1 : (node (node (node p1124 (node p1125 p1125)) (node (node p1124 (node p1125 p1125)) (node p1124 (node p1125 p1125)))) p1125) = v1 := by grind
          subst e32_1
          have e32_2 : (node p1124 (node p1125 p1125)) = p1002 := by grind
          subst e32_2
          have e32_3 : p1124 = p1126 := by grind
          subst e32_3
          have e32_4 : p1125 = p1127 := by grind
          subst e32_4
          rw [op_c4 hm12 hn22 hm23 hm32]
          show (node p1124 (node p1125 p1125)) = (op (node (node (node p1124 (node p1125 p1125)) (node (node p1124 (node p1125 p1125)) (node p1124 (node p1125 p1125)))) p1125) (op (node (node (node p1124 (node p1125 p1125)) (node (node p1124 (node p1125 p1125)) (node p1124 (node p1125 p1125)))) p1125) p1125))
          have hn33 : ¬ c1 (node (node (node p1124 (node p1125 p1125)) (node (node p1124 (node p1125 p1125)) (node p1124 (node p1125 p1125)))) p1125) p1125 := by
            intro h
            obtain ⟨p1139, p1140, p1141, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn34 : ¬ c2 (node (node (node p1124 (node p1125 p1125)) (node (node p1124 (node p1125 p1125)) (node p1124 (node p1125 p1125)))) p1125) p1125 := by
            intro h
            obtain ⟨p1142, p1143, p1144, p1145, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn35 : ¬ c3 (node (node (node p1124 (node p1125 p1125)) (node (node p1124 (node p1125 p1125)) (node p1124 (node p1125 p1125)))) p1125) p1125 := by
            intro h
            obtain ⟨p1146, p1147, p1148, p1149, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn36 : ¬ c4 (node (node (node p1124 (node p1125 p1125)) (node (node p1124 (node p1125 p1125)) (node p1124 (node p1125 p1125)))) p1125) p1125 := by
            intro h
            obtain ⟨p1150, p1151, p1152, p1153, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn37 : ¬ c5 (node (node (node p1124 (node p1125 p1125)) (node (node p1124 (node p1125 p1125)) (node p1124 (node p1125 p1125)))) p1125) p1125 := by
            intro h
            obtain ⟨p1154, p1155, ea, eb⟩ := c5_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn33 hn34 hn35 hn36 hn37]
          show (node p1124 (node p1125 p1125)) = (op (node (node (node p1124 (node p1125 p1125)) (node (node p1124 (node p1125 p1125)) (node p1124 (node p1125 p1125)))) p1125) (node (node (node (node p1124 (node p1125 p1125)) (node (node p1124 (node p1125 p1125)) (node p1124 (node p1125 p1125)))) p1125) p1125))
          have hn38 : ¬ c1 (node (node (node p1124 (node p1125 p1125)) (node (node p1124 (node p1125 p1125)) (node p1124 (node p1125 p1125)))) p1125) (node (node (node (node p1124 (node p1125 p1125)) (node (node p1124 (node p1125 p1125)) (node p1124 (node p1125 p1125)))) p1125) p1125) := by
            intro h
            obtain ⟨p1156, p1157, p1158, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn39 : ¬ c2 (node (node (node p1124 (node p1125 p1125)) (node (node p1124 (node p1125 p1125)) (node p1124 (node p1125 p1125)))) p1125) (node (node (node (node p1124 (node p1125 p1125)) (node (node p1124 (node p1125 p1125)) (node p1124 (node p1125 p1125)))) p1125) p1125) := by
            intro h
            obtain ⟨p1159, p1160, p1161, p1162, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          by_cases hm40 : c3 (node (node (node p1124 (node p1125 p1125)) (node (node p1124 (node p1125 p1125)) (node p1124 (node p1125 p1125)))) p1125) (node (node (node (node p1124 (node p1125 p1125)) (node (node p1124 (node p1125 p1125)) (node p1124 (node p1125 p1125)))) p1125) p1125)
          · obtain ⟨p1163, p1164, p1165, p1166, ea40, eb40⟩ := c3_elim hm40
            have e40_0 : (node p1163 (node p1125 p1125)) = p1124 := by grind
            subst e40_0
            have e40_1 : p1125 = p1164 := by grind
            subst e40_1
            have e40_2 : p1125 = p1165 := by grind
            subst e40_2
            have e40_3 : (node (node p1163 (node p1125 p1125)) (node p1125 p1125)) = p1166 := by grind
            subst e40_3
            rw [op_c3 hn38 hn39 hm40]
            show (node (node p1163 (node p1125 p1125)) (node p1125 p1125)) = (node (node p1163 (node p1125 p1125)) (node p1125 p1125))
            rfl
          · have hn41 : ¬ c4 (node (node (node p1124 (node p1125 p1125)) (node (node p1124 (node p1125 p1125)) (node p1124 (node p1125 p1125)))) p1125) (node (node (node (node p1124 (node p1125 p1125)) (node (node p1124 (node p1125 p1125)) (node p1124 (node p1125 p1125)))) p1125) p1125) := by
              intro h
              obtain ⟨p1178, p1179, p1180, p1181, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hy42 : c5 (node (node (node p1124 (node p1125 p1125)) (node (node p1124 (node p1125 p1125)) (node p1124 (node p1125 p1125)))) p1125) (node (node (node (node p1124 (node p1125 p1125)) (node (node p1124 (node p1125 p1125)) (node p1124 (node p1125 p1125)))) p1125) p1125) := c5_intro p1124 p1125
            rw [op_c5 hn38 hn39 hm40 hn41 hy42]
            show (node p1124 (node p1125 p1125)) = (node p1124 (node p1125 p1125))
            rfl
        · by_cases hm43 : c5 (node p1002 (node v0 v0)) v1
          · obtain ⟨p1184, p1185, ea43, eb43⟩ := c5_elim hm43
            have e43_0 : (node (node (node (node p1184 (node (node v0 v0) (node v0 v0))) (node (node p1184 (node (node v0 v0) (node v0 v0))) (node p1184 (node (node v0 v0) (node v0 v0))))) (node v0 v0)) (node v0 v0)) = v1 := by grind
            subst e43_0
            have e43_1 : (node (node p1184 (node (node v0 v0) (node v0 v0))) (node (node p1184 (node (node v0 v0) (node v0 v0))) (node p1184 (node (node v0 v0) (node v0 v0))))) = p1002 := by grind
            subst e43_1
            have e43_2 : (node v0 v0) = p1185 := by grind
            subst e43_2
            rw [op_c5 hm12 hn22 hm23 hm32 hm43]
            show v0 = (op (node (node (node (node p1184 (node (node v0 v0) (node v0 v0))) (node (node p1184 (node (node v0 v0) (node v0 v0))) (node p1184 (node (node v0 v0) (node v0 v0))))) (node v0 v0)) (node v0 v0)) (op (node (node (node (node p1184 (node (node v0 v0) (node v0 v0))) (node (node p1184 (node (node v0 v0) (node v0 v0))) (node p1184 (node (node v0 v0) (node v0 v0))))) (node v0 v0)) (node v0 v0)) (node p1184 (node (node v0 v0) (node v0 v0)))))
            have hn44 : ¬ c1 (node (node (node (node p1184 (node (node v0 v0) (node v0 v0))) (node (node p1184 (node (node v0 v0) (node v0 v0))) (node p1184 (node (node v0 v0) (node v0 v0))))) (node v0 v0)) (node v0 v0)) (node p1184 (node (node v0 v0) (node v0 v0))) := by
              intro h
              obtain ⟨p1199, p1200, p1201, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn45 : ¬ c2 (node (node (node (node p1184 (node (node v0 v0) (node v0 v0))) (node (node p1184 (node (node v0 v0) (node v0 v0))) (node p1184 (node (node v0 v0) (node v0 v0))))) (node v0 v0)) (node v0 v0)) (node p1184 (node (node v0 v0) (node v0 v0))) := by
              intro h
              obtain ⟨p1202, p1203, p1204, p1205, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn46 : ¬ c3 (node (node (node (node p1184 (node (node v0 v0) (node v0 v0))) (node (node p1184 (node (node v0 v0) (node v0 v0))) (node p1184 (node (node v0 v0) (node v0 v0))))) (node v0 v0)) (node v0 v0)) (node p1184 (node (node v0 v0) (node v0 v0))) := by
              intro h
              obtain ⟨p1206, p1207, p1208, p1209, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn47 : ¬ c4 (node (node (node (node p1184 (node (node v0 v0) (node v0 v0))) (node (node p1184 (node (node v0 v0) (node v0 v0))) (node p1184 (node (node v0 v0) (node v0 v0))))) (node v0 v0)) (node v0 v0)) (node p1184 (node (node v0 v0) (node v0 v0))) := by
              intro h
              obtain ⟨p1210, p1211, p1212, p1213, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn48 : ¬ c5 (node (node (node (node p1184 (node (node v0 v0) (node v0 v0))) (node (node p1184 (node (node v0 v0) (node v0 v0))) (node p1184 (node (node v0 v0) (node v0 v0))))) (node v0 v0)) (node v0 v0)) (node p1184 (node (node v0 v0) (node v0 v0))) := by
              intro h
              obtain ⟨p1214, p1215, ea, eb⟩ := c5_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn44 hn45 hn46 hn47 hn48]
            show v0 = (op (node (node (node (node p1184 (node (node v0 v0) (node v0 v0))) (node (node p1184 (node (node v0 v0) (node v0 v0))) (node p1184 (node (node v0 v0) (node v0 v0))))) (node v0 v0)) (node v0 v0)) (node (node (node (node (node p1184 (node (node v0 v0) (node v0 v0))) (node (node p1184 (node (node v0 v0) (node v0 v0))) (node p1184 (node (node v0 v0) (node v0 v0))))) (node v0 v0)) (node v0 v0)) (node p1184 (node (node v0 v0) (node v0 v0)))))
            have hn49 : ¬ c1 (node (node (node (node p1184 (node (node v0 v0) (node v0 v0))) (node (node p1184 (node (node v0 v0) (node v0 v0))) (node p1184 (node (node v0 v0) (node v0 v0))))) (node v0 v0)) (node v0 v0)) (node (node (node (node (node p1184 (node (node v0 v0) (node v0 v0))) (node (node p1184 (node (node v0 v0) (node v0 v0))) (node p1184 (node (node v0 v0) (node v0 v0))))) (node v0 v0)) (node v0 v0)) (node p1184 (node (node v0 v0) (node v0 v0)))) := by
              intro h
              obtain ⟨p1216, p1217, p1218, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn50 : ¬ c2 (node (node (node (node p1184 (node (node v0 v0) (node v0 v0))) (node (node p1184 (node (node v0 v0) (node v0 v0))) (node p1184 (node (node v0 v0) (node v0 v0))))) (node v0 v0)) (node v0 v0)) (node (node (node (node (node p1184 (node (node v0 v0) (node v0 v0))) (node (node p1184 (node (node v0 v0) (node v0 v0))) (node p1184 (node (node v0 v0) (node v0 v0))))) (node v0 v0)) (node v0 v0)) (node p1184 (node (node v0 v0) (node v0 v0)))) := by
              intro h
              obtain ⟨p1219, p1220, p1221, p1222, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hy51 : c3 (node (node (node (node p1184 (node (node v0 v0) (node v0 v0))) (node (node p1184 (node (node v0 v0) (node v0 v0))) (node p1184 (node (node v0 v0) (node v0 v0))))) (node v0 v0)) (node v0 v0)) (node (node (node (node (node p1184 (node (node v0 v0) (node v0 v0))) (node (node p1184 (node (node v0 v0) (node v0 v0))) (node p1184 (node (node v0 v0) (node v0 v0))))) (node v0 v0)) (node v0 v0)) (node p1184 (node (node v0 v0) (node v0 v0)))) := c3_intro p1184 (node v0 v0) (node p1184 (node (node v0 v0) (node v0 v0))) v0
            rw [op_c3 hn49 hn50 hy51]
            show v0 = v0
            rfl
          · rw [op_free hm12 hn22 hm23 hm32 hm43]
            show v0 = (op v1 (op v1 (node (node p1002 (node v0 v0)) v1)))
            have hn52 : ¬ c1 v1 (node (node p1002 (node v0 v0)) v1) := by
              intro h
              obtain ⟨p1227, p1228, p1229, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn53 : ¬ c2 v1 (node (node p1002 (node v0 v0)) v1) := by
              intro h
              obtain ⟨p1230, p1231, p1232, p1233, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn54 : ¬ c3 v1 (node (node p1002 (node v0 v0)) v1) := by
              intro h
              obtain ⟨p1234, p1235, p1236, p1237, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn55 : ¬ c4 v1 (node (node p1002 (node v0 v0)) v1) := by
              intro h
              obtain ⟨p1238, p1239, p1240, p1241, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn56 : ¬ c5 v1 (node (node p1002 (node v0 v0)) v1) := by
              intro h
              obtain ⟨p1242, p1243, ea, eb⟩ := c5_elim h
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
  · have hn58 : ¬ c2 v2 v3 := by
      intro h
      obtain ⟨p1247, p1248, p1249, p1250, ea, eb⟩ := c2_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      have w := c1_intro v2 (node p1248 p1249) p1250
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    by_cases hm59 : c3 v2 v3
    · obtain ⟨p1254, p1255, p1256, p1257, ea59, eb59⟩ := c3_elim hm59
      have e59_0 : (node (node (node (node p1254 (node p1255 p1255)) (node p1256 p1256)) (node p1257 p1257)) p1255) = v2 := by grind
      subst e59_0
      have e59_1 : (node (node (node (node (node p1254 (node p1255 p1255)) (node p1256 p1256)) (node p1257 p1257)) p1255) p1256) = v3 := by grind
      subst e59_1
      rw [op_c3 hm1 hn58 hm59]
      show v0 = (op v1 (op v1 (op (op p1257 (op v0 v0)) v1)))
      have hn60 : ¬ c1 v0 v0 := by
        intro h
        obtain ⟨p1265, p1266, p1267, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn61 : ¬ c2 v0 v0 := by
        intro h
        obtain ⟨p1268, p1269, p1270, p1271, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn62 : ¬ c3 v0 v0 := by
        intro h
        obtain ⟨p1272, p1273, p1274, p1275, ea, eb⟩ := c3_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn63 : ¬ c4 v0 v0 := by
        intro h
        obtain ⟨p1276, p1277, p1278, p1279, ea, eb⟩ := c4_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn64 : ¬ c5 v0 v0 := by
        intro h
        obtain ⟨p1280, p1281, ea, eb⟩ := c5_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      rw [op_free hn60 hn61 hn62 hn63 hn64]
      show v0 = (op v1 (op v1 (op (op p1257 (node v0 v0)) v1)))
      have hn65 : ¬ c1 p1257 (node v0 v0) := by
        intro h
        obtain ⟨p1282, p1283, p1284, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn66 : ¬ c2 p1257 (node v0 v0) := by
        intro h
        obtain ⟨p1285, p1286, p1287, p1288, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn67 : ¬ c3 p1257 (node v0 v0) := by
        intro h
        obtain ⟨p1289, p1290, p1291, p1292, ea, eb⟩ := c3_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn68 : ¬ c4 p1257 (node v0 v0) := by
        intro h
        obtain ⟨p1293, p1294, p1295, p1296, ea, eb⟩ := c4_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn69 : ¬ c5 p1257 (node v0 v0) := by
        intro h
        obtain ⟨p1297, p1298, ea, eb⟩ := c5_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      rw [op_free hn65 hn66 hn67 hn68 hn69]
      show v0 = (op v1 (op v1 (op (node p1257 (node v0 v0)) v1)))
      by_cases hm70 : c1 (node p1257 (node v0 v0)) v1
      · obtain ⟨p1299, p1300, p1301, ea70, eb70⟩ := c1_elim hm70
        have e70_0 : (node (node p1257 (node v0 v0)) (node (node p1300 (node p1301 p1301)) (node p1257 (node v0 v0)))) = v1 := by grind
        subst e70_0
        have e70_1 : (node p1257 (node v0 v0)) = p1299 := by grind
        subst e70_1
        rw [op_c1 hm70]
        show v0 = (op (node (node p1257 (node v0 v0)) (node (node p1300 (node p1301 p1301)) (node p1257 (node v0 v0)))) (op (node (node p1257 (node v0 v0)) (node (node p1300 (node p1301 p1301)) (node p1257 (node v0 v0)))) p1301))
        have hn71 : ¬ c1 (node (node p1257 (node v0 v0)) (node (node p1300 (node p1301 p1301)) (node p1257 (node v0 v0)))) p1301 := by
          intro h
          obtain ⟨p1308, p1309, p1310, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn72 : ¬ c2 (node (node p1257 (node v0 v0)) (node (node p1300 (node p1301 p1301)) (node p1257 (node v0 v0)))) p1301 := by
          intro h
          obtain ⟨p1311, p1312, p1313, p1314, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn73 : ¬ c3 (node (node p1257 (node v0 v0)) (node (node p1300 (node p1301 p1301)) (node p1257 (node v0 v0)))) p1301 := by
          intro h
          obtain ⟨p1315, p1316, p1317, p1318, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn74 : ¬ c4 (node (node p1257 (node v0 v0)) (node (node p1300 (node p1301 p1301)) (node p1257 (node v0 v0)))) p1301 := by
          intro h
          obtain ⟨p1319, p1320, p1321, p1322, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn75 : ¬ c5 (node (node p1257 (node v0 v0)) (node (node p1300 (node p1301 p1301)) (node p1257 (node v0 v0)))) p1301 := by
          intro h
          obtain ⟨p1323, p1324, ea, eb⟩ := c5_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn71 hn72 hn73 hn74 hn75]
        show v0 = (op (node (node p1257 (node v0 v0)) (node (node p1300 (node p1301 p1301)) (node p1257 (node v0 v0)))) (node (node (node p1257 (node v0 v0)) (node (node p1300 (node p1301 p1301)) (node p1257 (node v0 v0)))) p1301))
        have hn76 : ¬ c1 (node (node p1257 (node v0 v0)) (node (node p1300 (node p1301 p1301)) (node p1257 (node v0 v0)))) (node (node (node p1257 (node v0 v0)) (node (node p1300 (node p1301 p1301)) (node p1257 (node v0 v0)))) p1301) := by
          intro h
          obtain ⟨p1325, p1326, p1327, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn77 : ¬ c2 (node (node p1257 (node v0 v0)) (node (node p1300 (node p1301 p1301)) (node p1257 (node v0 v0)))) (node (node (node p1257 (node v0 v0)) (node (node p1300 (node p1301 p1301)) (node p1257 (node v0 v0)))) p1301) := by
          intro h
          obtain ⟨p1328, p1329, p1330, p1331, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn78 : ¬ c3 (node (node p1257 (node v0 v0)) (node (node p1300 (node p1301 p1301)) (node p1257 (node v0 v0)))) (node (node (node p1257 (node v0 v0)) (node (node p1300 (node p1301 p1301)) (node p1257 (node v0 v0)))) p1301) := by
          intro h
          obtain ⟨p1332, p1333, p1334, p1335, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hy79 : c4 (node (node p1257 (node v0 v0)) (node (node p1300 (node p1301 p1301)) (node p1257 (node v0 v0)))) (node (node (node p1257 (node v0 v0)) (node (node p1300 (node p1301 p1301)) (node p1257 (node v0 v0)))) p1301) := c4_intro p1257 v0 p1300 p1301
        rw [op_c4 hn76 hn77 hn78 hy79]
        show v0 = v0
        rfl
      · have hn80 : ¬ c2 (node p1257 (node v0 v0)) v1 := by
          intro h
          obtain ⟨p1340, p1341, p1342, p1343, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          have w := c1_intro (node p1257 (node v0 v0)) (node p1341 p1342) p1343
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        by_cases hm81 : c3 (node p1257 (node v0 v0)) v1
        · obtain ⟨p1350, p1351, p1352, p1353, ea81, eb81⟩ := c3_elim hm81
          have e81_0 : (node (node (node (node (node p1350 (node (node v0 v0) (node v0 v0))) (node p1352 p1352)) (node p1353 p1353)) (node v0 v0)) p1352) = v1 := by grind
          subst e81_0
          have e81_1 : (node (node (node p1350 (node (node v0 v0) (node v0 v0))) (node p1352 p1352)) (node p1353 p1353)) = p1257 := by grind
          subst e81_1
          have e81_2 : (node v0 v0) = p1351 := by grind
          subst e81_2
          rw [op_c3 hm70 hn80 hm81]
          show v0 = (op (node (node (node (node (node p1350 (node (node v0 v0) (node v0 v0))) (node p1352 p1352)) (node p1353 p1353)) (node v0 v0)) p1352) (op (node (node (node (node (node p1350 (node (node v0 v0) (node v0 v0))) (node p1352 p1352)) (node p1353 p1353)) (node v0 v0)) p1352) p1353))
          have hn82 : ¬ c1 (node (node (node (node (node p1350 (node (node v0 v0) (node v0 v0))) (node p1352 p1352)) (node p1353 p1353)) (node v0 v0)) p1352) p1353 := by
            intro h
            obtain ⟨p1364, p1365, p1366, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn83 : ¬ c2 (node (node (node (node (node p1350 (node (node v0 v0) (node v0 v0))) (node p1352 p1352)) (node p1353 p1353)) (node v0 v0)) p1352) p1353 := by
            intro h
            obtain ⟨p1367, p1368, p1369, p1370, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn84 : ¬ c3 (node (node (node (node (node p1350 (node (node v0 v0) (node v0 v0))) (node p1352 p1352)) (node p1353 p1353)) (node v0 v0)) p1352) p1353 := by
            intro h
            obtain ⟨p1371, p1372, p1373, p1374, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn85 : ¬ c4 (node (node (node (node (node p1350 (node (node v0 v0) (node v0 v0))) (node p1352 p1352)) (node p1353 p1353)) (node v0 v0)) p1352) p1353 := by
            intro h
            obtain ⟨p1375, p1376, p1377, p1378, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn86 : ¬ c5 (node (node (node (node (node p1350 (node (node v0 v0) (node v0 v0))) (node p1352 p1352)) (node p1353 p1353)) (node v0 v0)) p1352) p1353 := by
            intro h
            obtain ⟨p1379, p1380, ea, eb⟩ := c5_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn82 hn83 hn84 hn85 hn86]
          show v0 = (op (node (node (node (node (node p1350 (node (node v0 v0) (node v0 v0))) (node p1352 p1352)) (node p1353 p1353)) (node v0 v0)) p1352) (node (node (node (node (node (node p1350 (node (node v0 v0) (node v0 v0))) (node p1352 p1352)) (node p1353 p1353)) (node v0 v0)) p1352) p1353))
          have hn87 : ¬ c1 (node (node (node (node (node p1350 (node (node v0 v0) (node v0 v0))) (node p1352 p1352)) (node p1353 p1353)) (node v0 v0)) p1352) (node (node (node (node (node (node p1350 (node (node v0 v0) (node v0 v0))) (node p1352 p1352)) (node p1353 p1353)) (node v0 v0)) p1352) p1353) := by
            intro h
            obtain ⟨p1381, p1382, p1383, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn88 : ¬ c2 (node (node (node (node (node p1350 (node (node v0 v0) (node v0 v0))) (node p1352 p1352)) (node p1353 p1353)) (node v0 v0)) p1352) (node (node (node (node (node (node p1350 (node (node v0 v0) (node v0 v0))) (node p1352 p1352)) (node p1353 p1353)) (node v0 v0)) p1352) p1353) := by
            intro h
            obtain ⟨p1384, p1385, p1386, p1387, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hy89 : c3 (node (node (node (node (node p1350 (node (node v0 v0) (node v0 v0))) (node p1352 p1352)) (node p1353 p1353)) (node v0 v0)) p1352) (node (node (node (node (node (node p1350 (node (node v0 v0) (node v0 v0))) (node p1352 p1352)) (node p1353 p1353)) (node v0 v0)) p1352) p1353) := c3_intro (node p1350 (node (node v0 v0) (node v0 v0))) p1352 p1353 v0
          rw [op_c3 hn87 hn88 hy89]
          show v0 = v0
          rfl
        · by_cases hm90 : c4 (node p1257 (node v0 v0)) v1
          · obtain ⟨p1392, p1393, p1394, p1395, ea90, eb90⟩ := c4_elim hm90
            have e90_0 : (node p1392 (node p1393 p1393)) = v0 := by grind
            subst e90_0
            have e90_1 : (node (node (node p1392 (node p1393 p1393)) (node (node p1392 (node p1393 p1393)) (node p1392 (node p1393 p1393)))) p1393) = v1 := by grind
            subst e90_1
            have e90_2 : (node p1392 (node p1393 p1393)) = p1257 := by grind
            subst e90_2
            have e90_3 : p1392 = p1394 := by grind
            subst e90_3
            have e90_4 : p1393 = p1395 := by grind
            subst e90_4
            rw [op_c4 hm70 hn80 hm81 hm90]
            show (node p1392 (node p1393 p1393)) = (op (node (node (node p1392 (node p1393 p1393)) (node (node p1392 (node p1393 p1393)) (node p1392 (node p1393 p1393)))) p1393) (op (node (node (node p1392 (node p1393 p1393)) (node (node p1392 (node p1393 p1393)) (node p1392 (node p1393 p1393)))) p1393) p1393))
            have hn91 : ¬ c1 (node (node (node p1392 (node p1393 p1393)) (node (node p1392 (node p1393 p1393)) (node p1392 (node p1393 p1393)))) p1393) p1393 := by
              intro h
              obtain ⟨p1410, p1411, p1412, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn92 : ¬ c2 (node (node (node p1392 (node p1393 p1393)) (node (node p1392 (node p1393 p1393)) (node p1392 (node p1393 p1393)))) p1393) p1393 := by
              intro h
              obtain ⟨p1413, p1414, p1415, p1416, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn93 : ¬ c3 (node (node (node p1392 (node p1393 p1393)) (node (node p1392 (node p1393 p1393)) (node p1392 (node p1393 p1393)))) p1393) p1393 := by
              intro h
              obtain ⟨p1417, p1418, p1419, p1420, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn94 : ¬ c4 (node (node (node p1392 (node p1393 p1393)) (node (node p1392 (node p1393 p1393)) (node p1392 (node p1393 p1393)))) p1393) p1393 := by
              intro h
              obtain ⟨p1421, p1422, p1423, p1424, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn95 : ¬ c5 (node (node (node p1392 (node p1393 p1393)) (node (node p1392 (node p1393 p1393)) (node p1392 (node p1393 p1393)))) p1393) p1393 := by
              intro h
              obtain ⟨p1425, p1426, ea, eb⟩ := c5_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn91 hn92 hn93 hn94 hn95]
            show (node p1392 (node p1393 p1393)) = (op (node (node (node p1392 (node p1393 p1393)) (node (node p1392 (node p1393 p1393)) (node p1392 (node p1393 p1393)))) p1393) (node (node (node (node p1392 (node p1393 p1393)) (node (node p1392 (node p1393 p1393)) (node p1392 (node p1393 p1393)))) p1393) p1393))
            have hn96 : ¬ c1 (node (node (node p1392 (node p1393 p1393)) (node (node p1392 (node p1393 p1393)) (node p1392 (node p1393 p1393)))) p1393) (node (node (node (node p1392 (node p1393 p1393)) (node (node p1392 (node p1393 p1393)) (node p1392 (node p1393 p1393)))) p1393) p1393) := by
              intro h
              obtain ⟨p1427, p1428, p1429, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn97 : ¬ c2 (node (node (node p1392 (node p1393 p1393)) (node (node p1392 (node p1393 p1393)) (node p1392 (node p1393 p1393)))) p1393) (node (node (node (node p1392 (node p1393 p1393)) (node (node p1392 (node p1393 p1393)) (node p1392 (node p1393 p1393)))) p1393) p1393) := by
              intro h
              obtain ⟨p1430, p1431, p1432, p1433, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            by_cases hm98 : c3 (node (node (node p1392 (node p1393 p1393)) (node (node p1392 (node p1393 p1393)) (node p1392 (node p1393 p1393)))) p1393) (node (node (node (node p1392 (node p1393 p1393)) (node (node p1392 (node p1393 p1393)) (node p1392 (node p1393 p1393)))) p1393) p1393)
            · obtain ⟨p1434, p1435, p1436, p1437, ea98, eb98⟩ := c3_elim hm98
              have e98_0 : (node p1434 (node p1393 p1393)) = p1392 := by grind
              subst e98_0
              have e98_1 : p1393 = p1435 := by grind
              subst e98_1
              have e98_2 : p1393 = p1436 := by grind
              subst e98_2
              have e98_3 : (node (node p1434 (node p1393 p1393)) (node p1393 p1393)) = p1437 := by grind
              subst e98_3
              rw [op_c3 hn96 hn97 hm98]
              show (node (node p1434 (node p1393 p1393)) (node p1393 p1393)) = (node (node p1434 (node p1393 p1393)) (node p1393 p1393))
              rfl
            · have hn99 : ¬ c4 (node (node (node p1392 (node p1393 p1393)) (node (node p1392 (node p1393 p1393)) (node p1392 (node p1393 p1393)))) p1393) (node (node (node (node p1392 (node p1393 p1393)) (node (node p1392 (node p1393 p1393)) (node p1392 (node p1393 p1393)))) p1393) p1393) := by
                intro h
                obtain ⟨p1452, p1453, p1454, p1455, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hy100 : c5 (node (node (node p1392 (node p1393 p1393)) (node (node p1392 (node p1393 p1393)) (node p1392 (node p1393 p1393)))) p1393) (node (node (node (node p1392 (node p1393 p1393)) (node (node p1392 (node p1393 p1393)) (node p1392 (node p1393 p1393)))) p1393) p1393) := c5_intro p1392 p1393
              rw [op_c5 hn96 hn97 hm98 hn99 hy100]
              show (node p1392 (node p1393 p1393)) = (node p1392 (node p1393 p1393))
              rfl
          · by_cases hm101 : c5 (node p1257 (node v0 v0)) v1
            · obtain ⟨p1458, p1459, ea101, eb101⟩ := c5_elim hm101
              have e101_0 : (node (node (node (node p1458 (node (node v0 v0) (node v0 v0))) (node (node p1458 (node (node v0 v0) (node v0 v0))) (node p1458 (node (node v0 v0) (node v0 v0))))) (node v0 v0)) (node v0 v0)) = v1 := by grind
              subst e101_0
              have e101_1 : (node (node p1458 (node (node v0 v0) (node v0 v0))) (node (node p1458 (node (node v0 v0) (node v0 v0))) (node p1458 (node (node v0 v0) (node v0 v0))))) = p1257 := by grind
              subst e101_1
              have e101_2 : (node v0 v0) = p1459 := by grind
              subst e101_2
              rw [op_c5 hm70 hn80 hm81 hm90 hm101]
              show v0 = (op (node (node (node (node p1458 (node (node v0 v0) (node v0 v0))) (node (node p1458 (node (node v0 v0) (node v0 v0))) (node p1458 (node (node v0 v0) (node v0 v0))))) (node v0 v0)) (node v0 v0)) (op (node (node (node (node p1458 (node (node v0 v0) (node v0 v0))) (node (node p1458 (node (node v0 v0) (node v0 v0))) (node p1458 (node (node v0 v0) (node v0 v0))))) (node v0 v0)) (node v0 v0)) (node p1458 (node (node v0 v0) (node v0 v0)))))
              have hn102 : ¬ c1 (node (node (node (node p1458 (node (node v0 v0) (node v0 v0))) (node (node p1458 (node (node v0 v0) (node v0 v0))) (node p1458 (node (node v0 v0) (node v0 v0))))) (node v0 v0)) (node v0 v0)) (node p1458 (node (node v0 v0) (node v0 v0))) := by
                intro h
                obtain ⟨p1476, p1477, p1478, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn103 : ¬ c2 (node (node (node (node p1458 (node (node v0 v0) (node v0 v0))) (node (node p1458 (node (node v0 v0) (node v0 v0))) (node p1458 (node (node v0 v0) (node v0 v0))))) (node v0 v0)) (node v0 v0)) (node p1458 (node (node v0 v0) (node v0 v0))) := by
                intro h
                obtain ⟨p1479, p1480, p1481, p1482, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn104 : ¬ c3 (node (node (node (node p1458 (node (node v0 v0) (node v0 v0))) (node (node p1458 (node (node v0 v0) (node v0 v0))) (node p1458 (node (node v0 v0) (node v0 v0))))) (node v0 v0)) (node v0 v0)) (node p1458 (node (node v0 v0) (node v0 v0))) := by
                intro h
                obtain ⟨p1483, p1484, p1485, p1486, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn105 : ¬ c4 (node (node (node (node p1458 (node (node v0 v0) (node v0 v0))) (node (node p1458 (node (node v0 v0) (node v0 v0))) (node p1458 (node (node v0 v0) (node v0 v0))))) (node v0 v0)) (node v0 v0)) (node p1458 (node (node v0 v0) (node v0 v0))) := by
                intro h
                obtain ⟨p1487, p1488, p1489, p1490, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn106 : ¬ c5 (node (node (node (node p1458 (node (node v0 v0) (node v0 v0))) (node (node p1458 (node (node v0 v0) (node v0 v0))) (node p1458 (node (node v0 v0) (node v0 v0))))) (node v0 v0)) (node v0 v0)) (node p1458 (node (node v0 v0) (node v0 v0))) := by
                intro h
                obtain ⟨p1491, p1492, ea, eb⟩ := c5_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn102 hn103 hn104 hn105 hn106]
              show v0 = (op (node (node (node (node p1458 (node (node v0 v0) (node v0 v0))) (node (node p1458 (node (node v0 v0) (node v0 v0))) (node p1458 (node (node v0 v0) (node v0 v0))))) (node v0 v0)) (node v0 v0)) (node (node (node (node (node p1458 (node (node v0 v0) (node v0 v0))) (node (node p1458 (node (node v0 v0) (node v0 v0))) (node p1458 (node (node v0 v0) (node v0 v0))))) (node v0 v0)) (node v0 v0)) (node p1458 (node (node v0 v0) (node v0 v0)))))
              have hn107 : ¬ c1 (node (node (node (node p1458 (node (node v0 v0) (node v0 v0))) (node (node p1458 (node (node v0 v0) (node v0 v0))) (node p1458 (node (node v0 v0) (node v0 v0))))) (node v0 v0)) (node v0 v0)) (node (node (node (node (node p1458 (node (node v0 v0) (node v0 v0))) (node (node p1458 (node (node v0 v0) (node v0 v0))) (node p1458 (node (node v0 v0) (node v0 v0))))) (node v0 v0)) (node v0 v0)) (node p1458 (node (node v0 v0) (node v0 v0)))) := by
                intro h
                obtain ⟨p1493, p1494, p1495, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn108 : ¬ c2 (node (node (node (node p1458 (node (node v0 v0) (node v0 v0))) (node (node p1458 (node (node v0 v0) (node v0 v0))) (node p1458 (node (node v0 v0) (node v0 v0))))) (node v0 v0)) (node v0 v0)) (node (node (node (node (node p1458 (node (node v0 v0) (node v0 v0))) (node (node p1458 (node (node v0 v0) (node v0 v0))) (node p1458 (node (node v0 v0) (node v0 v0))))) (node v0 v0)) (node v0 v0)) (node p1458 (node (node v0 v0) (node v0 v0)))) := by
                intro h
                obtain ⟨p1496, p1497, p1498, p1499, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hy109 : c3 (node (node (node (node p1458 (node (node v0 v0) (node v0 v0))) (node (node p1458 (node (node v0 v0) (node v0 v0))) (node p1458 (node (node v0 v0) (node v0 v0))))) (node v0 v0)) (node v0 v0)) (node (node (node (node (node p1458 (node (node v0 v0) (node v0 v0))) (node (node p1458 (node (node v0 v0) (node v0 v0))) (node p1458 (node (node v0 v0) (node v0 v0))))) (node v0 v0)) (node v0 v0)) (node p1458 (node (node v0 v0) (node v0 v0)))) := c3_intro p1458 (node v0 v0) (node p1458 (node (node v0 v0) (node v0 v0))) v0
              rw [op_c3 hn107 hn108 hy109]
              show v0 = v0
              rfl
            · rw [op_free hm70 hn80 hm81 hm90 hm101]
              show v0 = (op v1 (op v1 (node (node p1257 (node v0 v0)) v1)))
              have hn110 : ¬ c1 v1 (node (node p1257 (node v0 v0)) v1) := by
                intro h
                obtain ⟨p1504, p1505, p1506, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn111 : ¬ c2 v1 (node (node p1257 (node v0 v0)) v1) := by
                intro h
                obtain ⟨p1507, p1508, p1509, p1510, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn112 : ¬ c3 v1 (node (node p1257 (node v0 v0)) v1) := by
                intro h
                obtain ⟨p1511, p1512, p1513, p1514, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn113 : ¬ c4 v1 (node (node p1257 (node v0 v0)) v1) := by
                intro h
                obtain ⟨p1515, p1516, p1517, p1518, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn114 : ¬ c5 v1 (node (node p1257 (node v0 v0)) v1) := by
                intro h
                obtain ⟨p1519, p1520, ea, eb⟩ := c5_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn110 hn111 hn112 hn113 hn114]
              show v0 = (op v1 (node v1 (node (node p1257 (node v0 v0)) v1)))
              have hy115 : c1 v1 (node v1 (node (node p1257 (node v0 v0)) v1)) := c1_intro v1 p1257 v0
              rw [op_c1 hy115]
              show v0 = v0
              rfl
    · by_cases hm116 : c4 v2 v3
      · obtain ⟨p1524, p1525, p1526, p1527, ea116, eb116⟩ := c4_elim hm116
        have e116_0 : (node (node p1524 (node p1525 p1525)) (node (node p1526 (node p1527 p1527)) (node p1524 (node p1525 p1525)))) = v2 := by grind
        subst e116_0
        have e116_1 : (node (node (node p1524 (node p1525 p1525)) (node (node p1526 (node p1527 p1527)) (node p1524 (node p1525 p1525)))) p1527) = v3 := by grind
        subst e116_1
        rw [op_c4 hm1 hn58 hm59 hm116]
        show v0 = (op v1 (op v1 (op (op p1525 (op v0 v0)) v1)))
        have hn117 : ¬ c1 v0 v0 := by
          intro h
          obtain ⟨p1539, p1540, p1541, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn118 : ¬ c2 v0 v0 := by
          intro h
          obtain ⟨p1542, p1543, p1544, p1545, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn119 : ¬ c3 v0 v0 := by
          intro h
          obtain ⟨p1546, p1547, p1548, p1549, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn120 : ¬ c4 v0 v0 := by
          intro h
          obtain ⟨p1550, p1551, p1552, p1553, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn121 : ¬ c5 v0 v0 := by
          intro h
          obtain ⟨p1554, p1555, ea, eb⟩ := c5_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn117 hn118 hn119 hn120 hn121]
        show v0 = (op v1 (op v1 (op (op p1525 (node v0 v0)) v1)))
        have hn122 : ¬ c1 p1525 (node v0 v0) := by
          intro h
          obtain ⟨p1556, p1557, p1558, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn123 : ¬ c2 p1525 (node v0 v0) := by
          intro h
          obtain ⟨p1559, p1560, p1561, p1562, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn124 : ¬ c3 p1525 (node v0 v0) := by
          intro h
          obtain ⟨p1563, p1564, p1565, p1566, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn125 : ¬ c4 p1525 (node v0 v0) := by
          intro h
          obtain ⟨p1567, p1568, p1569, p1570, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn126 : ¬ c5 p1525 (node v0 v0) := by
          intro h
          obtain ⟨p1571, p1572, ea, eb⟩ := c5_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn122 hn123 hn124 hn125 hn126]
        show v0 = (op v1 (op v1 (op (node p1525 (node v0 v0)) v1)))
        by_cases hm127 : c1 (node p1525 (node v0 v0)) v1
        · obtain ⟨p1573, p1574, p1575, ea127, eb127⟩ := c1_elim hm127
          have e127_0 : (node (node p1525 (node v0 v0)) (node (node p1574 (node p1575 p1575)) (node p1525 (node v0 v0)))) = v1 := by grind
          subst e127_0
          have e127_1 : (node p1525 (node v0 v0)) = p1573 := by grind
          subst e127_1
          rw [op_c1 hm127]
          show v0 = (op (node (node p1525 (node v0 v0)) (node (node p1574 (node p1575 p1575)) (node p1525 (node v0 v0)))) (op (node (node p1525 (node v0 v0)) (node (node p1574 (node p1575 p1575)) (node p1525 (node v0 v0)))) p1575))
          have hn128 : ¬ c1 (node (node p1525 (node v0 v0)) (node (node p1574 (node p1575 p1575)) (node p1525 (node v0 v0)))) p1575 := by
            intro h
            obtain ⟨p1586, p1587, p1588, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn129 : ¬ c2 (node (node p1525 (node v0 v0)) (node (node p1574 (node p1575 p1575)) (node p1525 (node v0 v0)))) p1575 := by
            intro h
            obtain ⟨p1589, p1590, p1591, p1592, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn130 : ¬ c3 (node (node p1525 (node v0 v0)) (node (node p1574 (node p1575 p1575)) (node p1525 (node v0 v0)))) p1575 := by
            intro h
            obtain ⟨p1593, p1594, p1595, p1596, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn131 : ¬ c4 (node (node p1525 (node v0 v0)) (node (node p1574 (node p1575 p1575)) (node p1525 (node v0 v0)))) p1575 := by
            intro h
            obtain ⟨p1597, p1598, p1599, p1600, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn132 : ¬ c5 (node (node p1525 (node v0 v0)) (node (node p1574 (node p1575 p1575)) (node p1525 (node v0 v0)))) p1575 := by
            intro h
            obtain ⟨p1601, p1602, ea, eb⟩ := c5_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn128 hn129 hn130 hn131 hn132]
          show v0 = (op (node (node p1525 (node v0 v0)) (node (node p1574 (node p1575 p1575)) (node p1525 (node v0 v0)))) (node (node (node p1525 (node v0 v0)) (node (node p1574 (node p1575 p1575)) (node p1525 (node v0 v0)))) p1575))
          have hn133 : ¬ c1 (node (node p1525 (node v0 v0)) (node (node p1574 (node p1575 p1575)) (node p1525 (node v0 v0)))) (node (node (node p1525 (node v0 v0)) (node (node p1574 (node p1575 p1575)) (node p1525 (node v0 v0)))) p1575) := by
            intro h
            obtain ⟨p1603, p1604, p1605, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn134 : ¬ c2 (node (node p1525 (node v0 v0)) (node (node p1574 (node p1575 p1575)) (node p1525 (node v0 v0)))) (node (node (node p1525 (node v0 v0)) (node (node p1574 (node p1575 p1575)) (node p1525 (node v0 v0)))) p1575) := by
            intro h
            obtain ⟨p1606, p1607, p1608, p1609, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn135 : ¬ c3 (node (node p1525 (node v0 v0)) (node (node p1574 (node p1575 p1575)) (node p1525 (node v0 v0)))) (node (node (node p1525 (node v0 v0)) (node (node p1574 (node p1575 p1575)) (node p1525 (node v0 v0)))) p1575) := by
            intro h
            obtain ⟨p1610, p1611, p1612, p1613, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hy136 : c4 (node (node p1525 (node v0 v0)) (node (node p1574 (node p1575 p1575)) (node p1525 (node v0 v0)))) (node (node (node p1525 (node v0 v0)) (node (node p1574 (node p1575 p1575)) (node p1525 (node v0 v0)))) p1575) := c4_intro p1525 v0 p1574 p1575
          rw [op_c4 hn133 hn134 hn135 hy136]
          show v0 = v0
          rfl
        · have hn137 : ¬ c2 (node p1525 (node v0 v0)) v1 := by
            intro h
            obtain ⟨p1618, p1619, p1620, p1621, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            have w := c1_intro (node p1525 (node v0 v0)) (node p1619 p1620) p1621
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          by_cases hm138 : c3 (node p1525 (node v0 v0)) v1
          · obtain ⟨p1632, p1633, p1634, p1635, ea138, eb138⟩ := c3_elim hm138
            have e138_0 : (node (node (node (node (node p1632 (node (node v0 v0) (node v0 v0))) (node p1634 p1634)) (node p1635 p1635)) (node v0 v0)) p1634) = v1 := by grind
            subst e138_0
            have e138_1 : (node (node (node p1632 (node (node v0 v0) (node v0 v0))) (node p1634 p1634)) (node p1635 p1635)) = p1525 := by grind
            subst e138_1
            have e138_2 : (node v0 v0) = p1633 := by grind
            subst e138_2
            rw [op_c3 hm127 hn137 hm138]
            show v0 = (op (node (node (node (node (node p1632 (node (node v0 v0) (node v0 v0))) (node p1634 p1634)) (node p1635 p1635)) (node v0 v0)) p1634) (op (node (node (node (node (node p1632 (node (node v0 v0) (node v0 v0))) (node p1634 p1634)) (node p1635 p1635)) (node v0 v0)) p1634) p1635))
            have hn139 : ¬ c1 (node (node (node (node (node p1632 (node (node v0 v0) (node v0 v0))) (node p1634 p1634)) (node p1635 p1635)) (node v0 v0)) p1634) p1635 := by
              intro h
              obtain ⟨p1650, p1651, p1652, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn140 : ¬ c2 (node (node (node (node (node p1632 (node (node v0 v0) (node v0 v0))) (node p1634 p1634)) (node p1635 p1635)) (node v0 v0)) p1634) p1635 := by
              intro h
              obtain ⟨p1653, p1654, p1655, p1656, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn141 : ¬ c3 (node (node (node (node (node p1632 (node (node v0 v0) (node v0 v0))) (node p1634 p1634)) (node p1635 p1635)) (node v0 v0)) p1634) p1635 := by
              intro h
              obtain ⟨p1657, p1658, p1659, p1660, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn142 : ¬ c4 (node (node (node (node (node p1632 (node (node v0 v0) (node v0 v0))) (node p1634 p1634)) (node p1635 p1635)) (node v0 v0)) p1634) p1635 := by
              intro h
              obtain ⟨p1661, p1662, p1663, p1664, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn143 : ¬ c5 (node (node (node (node (node p1632 (node (node v0 v0) (node v0 v0))) (node p1634 p1634)) (node p1635 p1635)) (node v0 v0)) p1634) p1635 := by
              intro h
              obtain ⟨p1665, p1666, ea, eb⟩ := c5_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn139 hn140 hn141 hn142 hn143]
            show v0 = (op (node (node (node (node (node p1632 (node (node v0 v0) (node v0 v0))) (node p1634 p1634)) (node p1635 p1635)) (node v0 v0)) p1634) (node (node (node (node (node (node p1632 (node (node v0 v0) (node v0 v0))) (node p1634 p1634)) (node p1635 p1635)) (node v0 v0)) p1634) p1635))
            have hn144 : ¬ c1 (node (node (node (node (node p1632 (node (node v0 v0) (node v0 v0))) (node p1634 p1634)) (node p1635 p1635)) (node v0 v0)) p1634) (node (node (node (node (node (node p1632 (node (node v0 v0) (node v0 v0))) (node p1634 p1634)) (node p1635 p1635)) (node v0 v0)) p1634) p1635) := by
              intro h
              obtain ⟨p1667, p1668, p1669, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn145 : ¬ c2 (node (node (node (node (node p1632 (node (node v0 v0) (node v0 v0))) (node p1634 p1634)) (node p1635 p1635)) (node v0 v0)) p1634) (node (node (node (node (node (node p1632 (node (node v0 v0) (node v0 v0))) (node p1634 p1634)) (node p1635 p1635)) (node v0 v0)) p1634) p1635) := by
              intro h
              obtain ⟨p1670, p1671, p1672, p1673, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hy146 : c3 (node (node (node (node (node p1632 (node (node v0 v0) (node v0 v0))) (node p1634 p1634)) (node p1635 p1635)) (node v0 v0)) p1634) (node (node (node (node (node (node p1632 (node (node v0 v0) (node v0 v0))) (node p1634 p1634)) (node p1635 p1635)) (node v0 v0)) p1634) p1635) := c3_intro (node p1632 (node (node v0 v0) (node v0 v0))) p1634 p1635 v0
            rw [op_c3 hn144 hn145 hy146]
            show v0 = v0
            rfl
          · by_cases hm147 : c4 (node p1525 (node v0 v0)) v1
            · obtain ⟨p1678, p1679, p1680, p1681, ea147, eb147⟩ := c4_elim hm147
              have e147_0 : (node p1678 (node p1679 p1679)) = v0 := by grind
              subst e147_0
              have e147_1 : (node (node (node p1678 (node p1679 p1679)) (node (node p1678 (node p1679 p1679)) (node p1678 (node p1679 p1679)))) p1679) = v1 := by grind
              subst e147_1
              have e147_2 : (node p1678 (node p1679 p1679)) = p1525 := by grind
              subst e147_2
              have e147_3 : p1678 = p1680 := by grind
              subst e147_3
              have e147_4 : p1679 = p1681 := by grind
              subst e147_4
              rw [op_c4 hm127 hn137 hm138 hm147]
              show (node p1678 (node p1679 p1679)) = (op (node (node (node p1678 (node p1679 p1679)) (node (node p1678 (node p1679 p1679)) (node p1678 (node p1679 p1679)))) p1679) (op (node (node (node p1678 (node p1679 p1679)) (node (node p1678 (node p1679 p1679)) (node p1678 (node p1679 p1679)))) p1679) p1679))
              have hn148 : ¬ c1 (node (node (node p1678 (node p1679 p1679)) (node (node p1678 (node p1679 p1679)) (node p1678 (node p1679 p1679)))) p1679) p1679 := by
                intro h
                obtain ⟨p1700, p1701, p1702, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn149 : ¬ c2 (node (node (node p1678 (node p1679 p1679)) (node (node p1678 (node p1679 p1679)) (node p1678 (node p1679 p1679)))) p1679) p1679 := by
                intro h
                obtain ⟨p1703, p1704, p1705, p1706, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn150 : ¬ c3 (node (node (node p1678 (node p1679 p1679)) (node (node p1678 (node p1679 p1679)) (node p1678 (node p1679 p1679)))) p1679) p1679 := by
                intro h
                obtain ⟨p1707, p1708, p1709, p1710, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn151 : ¬ c4 (node (node (node p1678 (node p1679 p1679)) (node (node p1678 (node p1679 p1679)) (node p1678 (node p1679 p1679)))) p1679) p1679 := by
                intro h
                obtain ⟨p1711, p1712, p1713, p1714, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn152 : ¬ c5 (node (node (node p1678 (node p1679 p1679)) (node (node p1678 (node p1679 p1679)) (node p1678 (node p1679 p1679)))) p1679) p1679 := by
                intro h
                obtain ⟨p1715, p1716, ea, eb⟩ := c5_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn148 hn149 hn150 hn151 hn152]
              show (node p1678 (node p1679 p1679)) = (op (node (node (node p1678 (node p1679 p1679)) (node (node p1678 (node p1679 p1679)) (node p1678 (node p1679 p1679)))) p1679) (node (node (node (node p1678 (node p1679 p1679)) (node (node p1678 (node p1679 p1679)) (node p1678 (node p1679 p1679)))) p1679) p1679))
              have hn153 : ¬ c1 (node (node (node p1678 (node p1679 p1679)) (node (node p1678 (node p1679 p1679)) (node p1678 (node p1679 p1679)))) p1679) (node (node (node (node p1678 (node p1679 p1679)) (node (node p1678 (node p1679 p1679)) (node p1678 (node p1679 p1679)))) p1679) p1679) := by
                intro h
                obtain ⟨p1717, p1718, p1719, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn154 : ¬ c2 (node (node (node p1678 (node p1679 p1679)) (node (node p1678 (node p1679 p1679)) (node p1678 (node p1679 p1679)))) p1679) (node (node (node (node p1678 (node p1679 p1679)) (node (node p1678 (node p1679 p1679)) (node p1678 (node p1679 p1679)))) p1679) p1679) := by
                intro h
                obtain ⟨p1720, p1721, p1722, p1723, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              by_cases hm155 : c3 (node (node (node p1678 (node p1679 p1679)) (node (node p1678 (node p1679 p1679)) (node p1678 (node p1679 p1679)))) p1679) (node (node (node (node p1678 (node p1679 p1679)) (node (node p1678 (node p1679 p1679)) (node p1678 (node p1679 p1679)))) p1679) p1679)
              · obtain ⟨p1724, p1725, p1726, p1727, ea155, eb155⟩ := c3_elim hm155
                have e155_0 : (node p1724 (node p1679 p1679)) = p1678 := by grind
                subst e155_0
                have e155_1 : p1679 = p1725 := by grind
                subst e155_1
                have e155_2 : p1679 = p1726 := by grind
                subst e155_2
                have e155_3 : (node (node p1724 (node p1679 p1679)) (node p1679 p1679)) = p1727 := by grind
                subst e155_3
                rw [op_c3 hn153 hn154 hm155]
                show (node (node p1724 (node p1679 p1679)) (node p1679 p1679)) = (node (node p1724 (node p1679 p1679)) (node p1679 p1679))
                rfl
              · have hn156 : ¬ c4 (node (node (node p1678 (node p1679 p1679)) (node (node p1678 (node p1679 p1679)) (node p1678 (node p1679 p1679)))) p1679) (node (node (node (node p1678 (node p1679 p1679)) (node (node p1678 (node p1679 p1679)) (node p1678 (node p1679 p1679)))) p1679) p1679) := by
                  intro h
                  obtain ⟨p1746, p1747, p1748, p1749, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hy157 : c5 (node (node (node p1678 (node p1679 p1679)) (node (node p1678 (node p1679 p1679)) (node p1678 (node p1679 p1679)))) p1679) (node (node (node (node p1678 (node p1679 p1679)) (node (node p1678 (node p1679 p1679)) (node p1678 (node p1679 p1679)))) p1679) p1679) := c5_intro p1678 p1679
                rw [op_c5 hn153 hn154 hm155 hn156 hy157]
                show (node p1678 (node p1679 p1679)) = (node p1678 (node p1679 p1679))
                rfl
            · by_cases hm158 : c5 (node p1525 (node v0 v0)) v1
              · obtain ⟨p1752, p1753, ea158, eb158⟩ := c5_elim hm158
                have e158_0 : (node (node (node (node p1752 (node (node v0 v0) (node v0 v0))) (node (node p1752 (node (node v0 v0) (node v0 v0))) (node p1752 (node (node v0 v0) (node v0 v0))))) (node v0 v0)) (node v0 v0)) = v1 := by grind
                subst e158_0
                have e158_1 : (node (node p1752 (node (node v0 v0) (node v0 v0))) (node (node p1752 (node (node v0 v0) (node v0 v0))) (node p1752 (node (node v0 v0) (node v0 v0))))) = p1525 := by grind
                subst e158_1
                have e158_2 : (node v0 v0) = p1753 := by grind
                subst e158_2
                rw [op_c5 hm127 hn137 hm138 hm147 hm158]
                show v0 = (op (node (node (node (node p1752 (node (node v0 v0) (node v0 v0))) (node (node p1752 (node (node v0 v0) (node v0 v0))) (node p1752 (node (node v0 v0) (node v0 v0))))) (node v0 v0)) (node v0 v0)) (op (node (node (node (node p1752 (node (node v0 v0) (node v0 v0))) (node (node p1752 (node (node v0 v0) (node v0 v0))) (node p1752 (node (node v0 v0) (node v0 v0))))) (node v0 v0)) (node v0 v0)) (node p1752 (node (node v0 v0) (node v0 v0)))))
                have hn159 : ¬ c1 (node (node (node (node p1752 (node (node v0 v0) (node v0 v0))) (node (node p1752 (node (node v0 v0) (node v0 v0))) (node p1752 (node (node v0 v0) (node v0 v0))))) (node v0 v0)) (node v0 v0)) (node p1752 (node (node v0 v0) (node v0 v0))) := by
                  intro h
                  obtain ⟨p1774, p1775, p1776, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn160 : ¬ c2 (node (node (node (node p1752 (node (node v0 v0) (node v0 v0))) (node (node p1752 (node (node v0 v0) (node v0 v0))) (node p1752 (node (node v0 v0) (node v0 v0))))) (node v0 v0)) (node v0 v0)) (node p1752 (node (node v0 v0) (node v0 v0))) := by
                  intro h
                  obtain ⟨p1777, p1778, p1779, p1780, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn161 : ¬ c3 (node (node (node (node p1752 (node (node v0 v0) (node v0 v0))) (node (node p1752 (node (node v0 v0) (node v0 v0))) (node p1752 (node (node v0 v0) (node v0 v0))))) (node v0 v0)) (node v0 v0)) (node p1752 (node (node v0 v0) (node v0 v0))) := by
                  intro h
                  obtain ⟨p1781, p1782, p1783, p1784, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn162 : ¬ c4 (node (node (node (node p1752 (node (node v0 v0) (node v0 v0))) (node (node p1752 (node (node v0 v0) (node v0 v0))) (node p1752 (node (node v0 v0) (node v0 v0))))) (node v0 v0)) (node v0 v0)) (node p1752 (node (node v0 v0) (node v0 v0))) := by
                  intro h
                  obtain ⟨p1785, p1786, p1787, p1788, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn163 : ¬ c5 (node (node (node (node p1752 (node (node v0 v0) (node v0 v0))) (node (node p1752 (node (node v0 v0) (node v0 v0))) (node p1752 (node (node v0 v0) (node v0 v0))))) (node v0 v0)) (node v0 v0)) (node p1752 (node (node v0 v0) (node v0 v0))) := by
                  intro h
                  obtain ⟨p1789, p1790, ea, eb⟩ := c5_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                rw [op_free hn159 hn160 hn161 hn162 hn163]
                show v0 = (op (node (node (node (node p1752 (node (node v0 v0) (node v0 v0))) (node (node p1752 (node (node v0 v0) (node v0 v0))) (node p1752 (node (node v0 v0) (node v0 v0))))) (node v0 v0)) (node v0 v0)) (node (node (node (node (node p1752 (node (node v0 v0) (node v0 v0))) (node (node p1752 (node (node v0 v0) (node v0 v0))) (node p1752 (node (node v0 v0) (node v0 v0))))) (node v0 v0)) (node v0 v0)) (node p1752 (node (node v0 v0) (node v0 v0)))))
                have hn164 : ¬ c1 (node (node (node (node p1752 (node (node v0 v0) (node v0 v0))) (node (node p1752 (node (node v0 v0) (node v0 v0))) (node p1752 (node (node v0 v0) (node v0 v0))))) (node v0 v0)) (node v0 v0)) (node (node (node (node (node p1752 (node (node v0 v0) (node v0 v0))) (node (node p1752 (node (node v0 v0) (node v0 v0))) (node p1752 (node (node v0 v0) (node v0 v0))))) (node v0 v0)) (node v0 v0)) (node p1752 (node (node v0 v0) (node v0 v0)))) := by
                  intro h
                  obtain ⟨p1791, p1792, p1793, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn165 : ¬ c2 (node (node (node (node p1752 (node (node v0 v0) (node v0 v0))) (node (node p1752 (node (node v0 v0) (node v0 v0))) (node p1752 (node (node v0 v0) (node v0 v0))))) (node v0 v0)) (node v0 v0)) (node (node (node (node (node p1752 (node (node v0 v0) (node v0 v0))) (node (node p1752 (node (node v0 v0) (node v0 v0))) (node p1752 (node (node v0 v0) (node v0 v0))))) (node v0 v0)) (node v0 v0)) (node p1752 (node (node v0 v0) (node v0 v0)))) := by
                  intro h
                  obtain ⟨p1794, p1795, p1796, p1797, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hy166 : c3 (node (node (node (node p1752 (node (node v0 v0) (node v0 v0))) (node (node p1752 (node (node v0 v0) (node v0 v0))) (node p1752 (node (node v0 v0) (node v0 v0))))) (node v0 v0)) (node v0 v0)) (node (node (node (node (node p1752 (node (node v0 v0) (node v0 v0))) (node (node p1752 (node (node v0 v0) (node v0 v0))) (node p1752 (node (node v0 v0) (node v0 v0))))) (node v0 v0)) (node v0 v0)) (node p1752 (node (node v0 v0) (node v0 v0)))) := c3_intro p1752 (node v0 v0) (node p1752 (node (node v0 v0) (node v0 v0))) v0
                rw [op_c3 hn164 hn165 hy166]
                show v0 = v0
                rfl
              · rw [op_free hm127 hn137 hm138 hm147 hm158]
                show v0 = (op v1 (op v1 (node (node p1525 (node v0 v0)) v1)))
                have hn167 : ¬ c1 v1 (node (node p1525 (node v0 v0)) v1) := by
                  intro h
                  obtain ⟨p1802, p1803, p1804, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn168 : ¬ c2 v1 (node (node p1525 (node v0 v0)) v1) := by
                  intro h
                  obtain ⟨p1805, p1806, p1807, p1808, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn169 : ¬ c3 v1 (node (node p1525 (node v0 v0)) v1) := by
                  intro h
                  obtain ⟨p1809, p1810, p1811, p1812, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn170 : ¬ c4 v1 (node (node p1525 (node v0 v0)) v1) := by
                  intro h
                  obtain ⟨p1813, p1814, p1815, p1816, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn171 : ¬ c5 v1 (node (node p1525 (node v0 v0)) v1) := by
                  intro h
                  obtain ⟨p1817, p1818, ea, eb⟩ := c5_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                rw [op_free hn167 hn168 hn169 hn170 hn171]
                show v0 = (op v1 (node v1 (node (node p1525 (node v0 v0)) v1)))
                have hy172 : c1 v1 (node v1 (node (node p1525 (node v0 v0)) v1)) := c1_intro v1 p1525 v0
                rw [op_c1 hy172]
                show v0 = v0
                rfl
      · by_cases hm173 : c5 v2 v3
        · obtain ⟨p1822, p1823, ea173, eb173⟩ := c5_elim hm173
          have e173_0 : (node (node (node p1822 (node p1823 p1823)) (node (node p1822 (node p1823 p1823)) (node p1822 (node p1823 p1823)))) p1823) = v2 := by grind
          subst e173_0
          have e173_1 : (node (node (node (node p1822 (node p1823 p1823)) (node (node p1822 (node p1823 p1823)) (node p1822 (node p1823 p1823)))) p1823) p1823) = v3 := by grind
          subst e173_1
          rw [op_c5 hm1 hn58 hm59 hm116 hm173]
          show v0 = (op v1 (op v1 (op (op (node p1822 (node p1823 p1823)) (op v0 v0)) v1)))
          have hn174 : ¬ c1 v0 v0 := by
            intro h
            obtain ⟨p1837, p1838, p1839, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn175 : ¬ c2 v0 v0 := by
            intro h
            obtain ⟨p1840, p1841, p1842, p1843, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn176 : ¬ c3 v0 v0 := by
            intro h
            obtain ⟨p1844, p1845, p1846, p1847, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn177 : ¬ c4 v0 v0 := by
            intro h
            obtain ⟨p1848, p1849, p1850, p1851, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn178 : ¬ c5 v0 v0 := by
            intro h
            obtain ⟨p1852, p1853, ea, eb⟩ := c5_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn174 hn175 hn176 hn177 hn178]
          show v0 = (op v1 (op v1 (op (op (node p1822 (node p1823 p1823)) (node v0 v0)) v1)))
          have hn179 : ¬ c1 (node p1822 (node p1823 p1823)) (node v0 v0) := by
            intro h
            obtain ⟨p1854, p1855, p1856, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn180 : ¬ c2 (node p1822 (node p1823 p1823)) (node v0 v0) := by
            intro h
            obtain ⟨p1857, p1858, p1859, p1860, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn181 : ¬ c3 (node p1822 (node p1823 p1823)) (node v0 v0) := by
            intro h
            obtain ⟨p1861, p1862, p1863, p1864, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn182 : ¬ c4 (node p1822 (node p1823 p1823)) (node v0 v0) := by
            intro h
            obtain ⟨p1865, p1866, p1867, p1868, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn183 : ¬ c5 (node p1822 (node p1823 p1823)) (node v0 v0) := by
            intro h
            obtain ⟨p1869, p1870, ea, eb⟩ := c5_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn179 hn180 hn181 hn182 hn183]
          show v0 = (op v1 (op v1 (op (node (node p1822 (node p1823 p1823)) (node v0 v0)) v1)))
          by_cases hm184 : c1 (node (node p1822 (node p1823 p1823)) (node v0 v0)) v1
          · obtain ⟨p1871, p1872, p1873, ea184, eb184⟩ := c1_elim hm184
            have e184_0 : (node (node (node p1822 (node p1823 p1823)) (node v0 v0)) (node (node p1872 (node p1873 p1873)) (node (node p1822 (node p1823 p1823)) (node v0 v0)))) = v1 := by grind
            subst e184_0
            have e184_1 : (node (node p1822 (node p1823 p1823)) (node v0 v0)) = p1871 := by grind
            subst e184_1
            rw [op_c1 hm184]
            show v0 = (op (node (node (node p1822 (node p1823 p1823)) (node v0 v0)) (node (node p1872 (node p1873 p1873)) (node (node p1822 (node p1823 p1823)) (node v0 v0)))) (op (node (node (node p1822 (node p1823 p1823)) (node v0 v0)) (node (node p1872 (node p1873 p1873)) (node (node p1822 (node p1823 p1823)) (node v0 v0)))) p1873))
            have hn185 : ¬ c1 (node (node (node p1822 (node p1823 p1823)) (node v0 v0)) (node (node p1872 (node p1873 p1873)) (node (node p1822 (node p1823 p1823)) (node v0 v0)))) p1873 := by
              intro h
              obtain ⟨p1888, p1889, p1890, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn186 : ¬ c2 (node (node (node p1822 (node p1823 p1823)) (node v0 v0)) (node (node p1872 (node p1873 p1873)) (node (node p1822 (node p1823 p1823)) (node v0 v0)))) p1873 := by
              intro h
              obtain ⟨p1891, p1892, p1893, p1894, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn187 : ¬ c3 (node (node (node p1822 (node p1823 p1823)) (node v0 v0)) (node (node p1872 (node p1873 p1873)) (node (node p1822 (node p1823 p1823)) (node v0 v0)))) p1873 := by
              intro h
              obtain ⟨p1895, p1896, p1897, p1898, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn188 : ¬ c4 (node (node (node p1822 (node p1823 p1823)) (node v0 v0)) (node (node p1872 (node p1873 p1873)) (node (node p1822 (node p1823 p1823)) (node v0 v0)))) p1873 := by
              intro h
              obtain ⟨p1899, p1900, p1901, p1902, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn189 : ¬ c5 (node (node (node p1822 (node p1823 p1823)) (node v0 v0)) (node (node p1872 (node p1873 p1873)) (node (node p1822 (node p1823 p1823)) (node v0 v0)))) p1873 := by
              intro h
              obtain ⟨p1903, p1904, ea, eb⟩ := c5_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn185 hn186 hn187 hn188 hn189]
            show v0 = (op (node (node (node p1822 (node p1823 p1823)) (node v0 v0)) (node (node p1872 (node p1873 p1873)) (node (node p1822 (node p1823 p1823)) (node v0 v0)))) (node (node (node (node p1822 (node p1823 p1823)) (node v0 v0)) (node (node p1872 (node p1873 p1873)) (node (node p1822 (node p1823 p1823)) (node v0 v0)))) p1873))
            have hn190 : ¬ c1 (node (node (node p1822 (node p1823 p1823)) (node v0 v0)) (node (node p1872 (node p1873 p1873)) (node (node p1822 (node p1823 p1823)) (node v0 v0)))) (node (node (node (node p1822 (node p1823 p1823)) (node v0 v0)) (node (node p1872 (node p1873 p1873)) (node (node p1822 (node p1823 p1823)) (node v0 v0)))) p1873) := by
              intro h
              obtain ⟨p1905, p1906, p1907, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn191 : ¬ c2 (node (node (node p1822 (node p1823 p1823)) (node v0 v0)) (node (node p1872 (node p1873 p1873)) (node (node p1822 (node p1823 p1823)) (node v0 v0)))) (node (node (node (node p1822 (node p1823 p1823)) (node v0 v0)) (node (node p1872 (node p1873 p1873)) (node (node p1822 (node p1823 p1823)) (node v0 v0)))) p1873) := by
              intro h
              obtain ⟨p1908, p1909, p1910, p1911, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn192 : ¬ c3 (node (node (node p1822 (node p1823 p1823)) (node v0 v0)) (node (node p1872 (node p1873 p1873)) (node (node p1822 (node p1823 p1823)) (node v0 v0)))) (node (node (node (node p1822 (node p1823 p1823)) (node v0 v0)) (node (node p1872 (node p1873 p1873)) (node (node p1822 (node p1823 p1823)) (node v0 v0)))) p1873) := by
              intro h
              obtain ⟨p1912, p1913, p1914, p1915, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hy193 : c4 (node (node (node p1822 (node p1823 p1823)) (node v0 v0)) (node (node p1872 (node p1873 p1873)) (node (node p1822 (node p1823 p1823)) (node v0 v0)))) (node (node (node (node p1822 (node p1823 p1823)) (node v0 v0)) (node (node p1872 (node p1873 p1873)) (node (node p1822 (node p1823 p1823)) (node v0 v0)))) p1873) := c4_intro (node p1822 (node p1823 p1823)) v0 p1872 p1873
            rw [op_c4 hn190 hn191 hn192 hy193]
            show v0 = v0
            rfl
          · have hn194 : ¬ c2 (node (node p1822 (node p1823 p1823)) (node v0 v0)) v1 := by
              intro h
              obtain ⟨p1920, p1921, p1922, p1923, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              have w := c1_intro (node (node p1822 (node p1823 p1823)) (node v0 v0)) (node p1921 p1922) p1923
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            by_cases hm195 : c3 (node (node p1822 (node p1823 p1823)) (node v0 v0)) v1
            · obtain ⟨p1938, p1939, p1940, p1941, ea195, eb195⟩ := c3_elim hm195
              have e195_0 : (node (node (node (node (node p1938 (node (node v0 v0) (node v0 v0))) (node p1940 p1940)) (node p1823 p1823)) (node v0 v0)) p1940) = v1 := by grind
              subst e195_0
              have e195_1 : (node (node p1938 (node (node v0 v0) (node v0 v0))) (node p1940 p1940)) = p1822 := by grind
              subst e195_1
              have e195_2 : (node v0 v0) = p1939 := by grind
              subst e195_2
              have e195_3 : p1823 = p1941 := by grind
              subst e195_3
              rw [op_c3 hm184 hn194 hm195]
              show v0 = (op (node (node (node (node (node p1938 (node (node v0 v0) (node v0 v0))) (node p1940 p1940)) (node p1823 p1823)) (node v0 v0)) p1940) (op (node (node (node (node (node p1938 (node (node v0 v0) (node v0 v0))) (node p1940 p1940)) (node p1823 p1823)) (node v0 v0)) p1940) p1823))
              have hn196 : ¬ c1 (node (node (node (node (node p1938 (node (node v0 v0) (node v0 v0))) (node p1940 p1940)) (node p1823 p1823)) (node v0 v0)) p1940) p1823 := by
                intro h
                obtain ⟨p1960, p1961, p1962, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn197 : ¬ c2 (node (node (node (node (node p1938 (node (node v0 v0) (node v0 v0))) (node p1940 p1940)) (node p1823 p1823)) (node v0 v0)) p1940) p1823 := by
                intro h
                obtain ⟨p1963, p1964, p1965, p1966, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn198 : ¬ c3 (node (node (node (node (node p1938 (node (node v0 v0) (node v0 v0))) (node p1940 p1940)) (node p1823 p1823)) (node v0 v0)) p1940) p1823 := by
                intro h
                obtain ⟨p1967, p1968, p1969, p1970, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn199 : ¬ c4 (node (node (node (node (node p1938 (node (node v0 v0) (node v0 v0))) (node p1940 p1940)) (node p1823 p1823)) (node v0 v0)) p1940) p1823 := by
                intro h
                obtain ⟨p1971, p1972, p1973, p1974, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn200 : ¬ c5 (node (node (node (node (node p1938 (node (node v0 v0) (node v0 v0))) (node p1940 p1940)) (node p1823 p1823)) (node v0 v0)) p1940) p1823 := by
                intro h
                obtain ⟨p1975, p1976, ea, eb⟩ := c5_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn196 hn197 hn198 hn199 hn200]
              show v0 = (op (node (node (node (node (node p1938 (node (node v0 v0) (node v0 v0))) (node p1940 p1940)) (node p1823 p1823)) (node v0 v0)) p1940) (node (node (node (node (node (node p1938 (node (node v0 v0) (node v0 v0))) (node p1940 p1940)) (node p1823 p1823)) (node v0 v0)) p1940) p1823))
              have hn201 : ¬ c1 (node (node (node (node (node p1938 (node (node v0 v0) (node v0 v0))) (node p1940 p1940)) (node p1823 p1823)) (node v0 v0)) p1940) (node (node (node (node (node (node p1938 (node (node v0 v0) (node v0 v0))) (node p1940 p1940)) (node p1823 p1823)) (node v0 v0)) p1940) p1823) := by
                intro h
                obtain ⟨p1977, p1978, p1979, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn202 : ¬ c2 (node (node (node (node (node p1938 (node (node v0 v0) (node v0 v0))) (node p1940 p1940)) (node p1823 p1823)) (node v0 v0)) p1940) (node (node (node (node (node (node p1938 (node (node v0 v0) (node v0 v0))) (node p1940 p1940)) (node p1823 p1823)) (node v0 v0)) p1940) p1823) := by
                intro h
                obtain ⟨p1980, p1981, p1982, p1983, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hy203 : c3 (node (node (node (node (node p1938 (node (node v0 v0) (node v0 v0))) (node p1940 p1940)) (node p1823 p1823)) (node v0 v0)) p1940) (node (node (node (node (node (node p1938 (node (node v0 v0) (node v0 v0))) (node p1940 p1940)) (node p1823 p1823)) (node v0 v0)) p1940) p1823) := c3_intro (node p1938 (node (node v0 v0) (node v0 v0))) p1940 p1823 v0
              rw [op_c3 hn201 hn202 hy203]
              show v0 = v0
              rfl
            · by_cases hm204 : c4 (node (node p1822 (node p1823 p1823)) (node v0 v0)) v1
              · obtain ⟨p1988, p1989, p1990, p1991, ea204, eb204⟩ := c4_elim hm204
                have e204_0 : (node p1822 (node p1823 p1823)) = v0 := by grind
                subst e204_0
                have e204_1 : (node (node (node p1822 (node p1823 p1823)) (node (node p1822 (node p1823 p1823)) (node p1822 (node p1823 p1823)))) p1823) = v1 := by grind
                subst e204_1
                have e204_2 : p1822 = p1988 := by grind
                subst e204_2
                have e204_3 : p1823 = p1989 := by grind
                subst e204_3
                have e204_4 : p1822 = p1990 := by grind
                subst e204_4
                have e204_5 : p1823 = p1991 := by grind
                subst e204_5
                rw [op_c4 hm184 hn194 hm195 hm204]
                show (node p1822 (node p1823 p1823)) = (op (node (node (node p1822 (node p1823 p1823)) (node (node p1822 (node p1823 p1823)) (node p1822 (node p1823 p1823)))) p1823) (op (node (node (node p1822 (node p1823 p1823)) (node (node p1822 (node p1823 p1823)) (node p1822 (node p1823 p1823)))) p1823) p1823))
                have hn205 : ¬ c1 (node (node (node p1822 (node p1823 p1823)) (node (node p1822 (node p1823 p1823)) (node p1822 (node p1823 p1823)))) p1823) p1823 := by
                  intro h
                  obtain ⟨p2014, p2015, p2016, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn206 : ¬ c2 (node (node (node p1822 (node p1823 p1823)) (node (node p1822 (node p1823 p1823)) (node p1822 (node p1823 p1823)))) p1823) p1823 := by
                  intro h
                  obtain ⟨p2017, p2018, p2019, p2020, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn207 : ¬ c3 (node (node (node p1822 (node p1823 p1823)) (node (node p1822 (node p1823 p1823)) (node p1822 (node p1823 p1823)))) p1823) p1823 := by
                  intro h
                  obtain ⟨p2021, p2022, p2023, p2024, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn208 : ¬ c4 (node (node (node p1822 (node p1823 p1823)) (node (node p1822 (node p1823 p1823)) (node p1822 (node p1823 p1823)))) p1823) p1823 := by
                  intro h
                  obtain ⟨p2025, p2026, p2027, p2028, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn209 : ¬ c5 (node (node (node p1822 (node p1823 p1823)) (node (node p1822 (node p1823 p1823)) (node p1822 (node p1823 p1823)))) p1823) p1823 := by
                  intro h
                  obtain ⟨p2029, p2030, ea, eb⟩ := c5_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                rw [op_free hn205 hn206 hn207 hn208 hn209]
                show (node p1822 (node p1823 p1823)) = (op (node (node (node p1822 (node p1823 p1823)) (node (node p1822 (node p1823 p1823)) (node p1822 (node p1823 p1823)))) p1823) (node (node (node (node p1822 (node p1823 p1823)) (node (node p1822 (node p1823 p1823)) (node p1822 (node p1823 p1823)))) p1823) p1823))
                have hn210 : ¬ c1 (node (node (node p1822 (node p1823 p1823)) (node (node p1822 (node p1823 p1823)) (node p1822 (node p1823 p1823)))) p1823) (node (node (node (node p1822 (node p1823 p1823)) (node (node p1822 (node p1823 p1823)) (node p1822 (node p1823 p1823)))) p1823) p1823) := by
                  intro h
                  obtain ⟨p2031, p2032, p2033, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn211 : ¬ c2 (node (node (node p1822 (node p1823 p1823)) (node (node p1822 (node p1823 p1823)) (node p1822 (node p1823 p1823)))) p1823) (node (node (node (node p1822 (node p1823 p1823)) (node (node p1822 (node p1823 p1823)) (node p1822 (node p1823 p1823)))) p1823) p1823) := by
                  intro h
                  obtain ⟨p2034, p2035, p2036, p2037, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn212 : ¬ c3 (node (node (node p1822 (node p1823 p1823)) (node (node p1822 (node p1823 p1823)) (node p1822 (node p1823 p1823)))) p1823) (node (node (node (node p1822 (node p1823 p1823)) (node (node p1822 (node p1823 p1823)) (node p1822 (node p1823 p1823)))) p1823) p1823) := by
                  intro h
                  obtain ⟨p2038, p2039, p2040, p2041, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  have w := c3_intro p2038 p1823 p1823 (node (node p2038 (node p1823 p1823)) (node p1823 p1823))
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn213 : ¬ c4 (node (node (node p1822 (node p1823 p1823)) (node (node p1822 (node p1823 p1823)) (node p1822 (node p1823 p1823)))) p1823) (node (node (node (node p1822 (node p1823 p1823)) (node (node p1822 (node p1823 p1823)) (node p1822 (node p1823 p1823)))) p1823) p1823) := by
                  intro h
                  obtain ⟨p2049, p2050, p2051, p2052, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hy214 : c5 (node (node (node p1822 (node p1823 p1823)) (node (node p1822 (node p1823 p1823)) (node p1822 (node p1823 p1823)))) p1823) (node (node (node (node p1822 (node p1823 p1823)) (node (node p1822 (node p1823 p1823)) (node p1822 (node p1823 p1823)))) p1823) p1823) := c5_intro p1822 p1823
                rw [op_c5 hn210 hn211 hn212 hn213 hy214]
                show (node p1822 (node p1823 p1823)) = (node p1822 (node p1823 p1823))
                rfl
              · by_cases hm215 : c5 (node (node p1822 (node p1823 p1823)) (node v0 v0)) v1
                · obtain ⟨p2055, p2056, ea215, eb215⟩ := c5_elim hm215
                  have e215_0 : (node (node (node (node p2055 (node (node v0 v0) (node v0 v0))) (node (node p2055 (node (node v0 v0) (node v0 v0))) (node p2055 (node (node v0 v0) (node v0 v0))))) (node v0 v0)) (node v0 v0)) = v1 := by grind
                  subst e215_0
                  have e215_1 : (node p2055 (node (node v0 v0) (node v0 v0))) = p1822 := by grind
                  subst e215_1
                  have e215_2 : (node p2055 (node (node v0 v0) (node v0 v0))) = p1823 := by grind
                  subst e215_2
                  have e215_3 : (node v0 v0) = p2056 := by grind
                  subst e215_3
                  rw [op_c5 hm184 hn194 hm195 hm204 hm215]
                  show v0 = (op (node (node (node (node p2055 (node (node v0 v0) (node v0 v0))) (node (node p2055 (node (node v0 v0) (node v0 v0))) (node p2055 (node (node v0 v0) (node v0 v0))))) (node v0 v0)) (node v0 v0)) (op (node (node (node (node p2055 (node (node v0 v0) (node v0 v0))) (node (node p2055 (node (node v0 v0) (node v0 v0))) (node p2055 (node (node v0 v0) (node v0 v0))))) (node v0 v0)) (node v0 v0)) (node p2055 (node (node v0 v0) (node v0 v0)))))
                  have hn216 : ¬ c1 (node (node (node (node p2055 (node (node v0 v0) (node v0 v0))) (node (node p2055 (node (node v0 v0) (node v0 v0))) (node p2055 (node (node v0 v0) (node v0 v0))))) (node v0 v0)) (node v0 v0)) (node p2055 (node (node v0 v0) (node v0 v0))) := by
                    intro h
                    obtain ⟨p2081, p2082, p2083, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn217 : ¬ c2 (node (node (node (node p2055 (node (node v0 v0) (node v0 v0))) (node (node p2055 (node (node v0 v0) (node v0 v0))) (node p2055 (node (node v0 v0) (node v0 v0))))) (node v0 v0)) (node v0 v0)) (node p2055 (node (node v0 v0) (node v0 v0))) := by
                    intro h
                    obtain ⟨p2084, p2085, p2086, p2087, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn218 : ¬ c3 (node (node (node (node p2055 (node (node v0 v0) (node v0 v0))) (node (node p2055 (node (node v0 v0) (node v0 v0))) (node p2055 (node (node v0 v0) (node v0 v0))))) (node v0 v0)) (node v0 v0)) (node p2055 (node (node v0 v0) (node v0 v0))) := by
                    intro h
                    obtain ⟨p2088, p2089, p2090, p2091, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn219 : ¬ c4 (node (node (node (node p2055 (node (node v0 v0) (node v0 v0))) (node (node p2055 (node (node v0 v0) (node v0 v0))) (node p2055 (node (node v0 v0) (node v0 v0))))) (node v0 v0)) (node v0 v0)) (node p2055 (node (node v0 v0) (node v0 v0))) := by
                    intro h
                    obtain ⟨p2092, p2093, p2094, p2095, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn220 : ¬ c5 (node (node (node (node p2055 (node (node v0 v0) (node v0 v0))) (node (node p2055 (node (node v0 v0) (node v0 v0))) (node p2055 (node (node v0 v0) (node v0 v0))))) (node v0 v0)) (node v0 v0)) (node p2055 (node (node v0 v0) (node v0 v0))) := by
                    intro h
                    obtain ⟨p2096, p2097, ea, eb⟩ := c5_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  rw [op_free hn216 hn217 hn218 hn219 hn220]
                  show v0 = (op (node (node (node (node p2055 (node (node v0 v0) (node v0 v0))) (node (node p2055 (node (node v0 v0) (node v0 v0))) (node p2055 (node (node v0 v0) (node v0 v0))))) (node v0 v0)) (node v0 v0)) (node (node (node (node (node p2055 (node (node v0 v0) (node v0 v0))) (node (node p2055 (node (node v0 v0) (node v0 v0))) (node p2055 (node (node v0 v0) (node v0 v0))))) (node v0 v0)) (node v0 v0)) (node p2055 (node (node v0 v0) (node v0 v0)))))
                  have hn221 : ¬ c1 (node (node (node (node p2055 (node (node v0 v0) (node v0 v0))) (node (node p2055 (node (node v0 v0) (node v0 v0))) (node p2055 (node (node v0 v0) (node v0 v0))))) (node v0 v0)) (node v0 v0)) (node (node (node (node (node p2055 (node (node v0 v0) (node v0 v0))) (node (node p2055 (node (node v0 v0) (node v0 v0))) (node p2055 (node (node v0 v0) (node v0 v0))))) (node v0 v0)) (node v0 v0)) (node p2055 (node (node v0 v0) (node v0 v0)))) := by
                    intro h
                    obtain ⟨p2098, p2099, p2100, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn222 : ¬ c2 (node (node (node (node p2055 (node (node v0 v0) (node v0 v0))) (node (node p2055 (node (node v0 v0) (node v0 v0))) (node p2055 (node (node v0 v0) (node v0 v0))))) (node v0 v0)) (node v0 v0)) (node (node (node (node (node p2055 (node (node v0 v0) (node v0 v0))) (node (node p2055 (node (node v0 v0) (node v0 v0))) (node p2055 (node (node v0 v0) (node v0 v0))))) (node v0 v0)) (node v0 v0)) (node p2055 (node (node v0 v0) (node v0 v0)))) := by
                    intro h
                    obtain ⟨p2101, p2102, p2103, p2104, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hy223 : c3 (node (node (node (node p2055 (node (node v0 v0) (node v0 v0))) (node (node p2055 (node (node v0 v0) (node v0 v0))) (node p2055 (node (node v0 v0) (node v0 v0))))) (node v0 v0)) (node v0 v0)) (node (node (node (node (node p2055 (node (node v0 v0) (node v0 v0))) (node (node p2055 (node (node v0 v0) (node v0 v0))) (node p2055 (node (node v0 v0) (node v0 v0))))) (node v0 v0)) (node v0 v0)) (node p2055 (node (node v0 v0) (node v0 v0)))) := c3_intro p2055 (node v0 v0) (node p2055 (node (node v0 v0) (node v0 v0))) v0
                  rw [op_c3 hn221 hn222 hy223]
                  show v0 = v0
                  rfl
                · rw [op_free hm184 hn194 hm195 hm204 hm215]
                  show v0 = (op v1 (op v1 (node (node (node p1822 (node p1823 p1823)) (node v0 v0)) v1)))
                  have hn224 : ¬ c1 v1 (node (node (node p1822 (node p1823 p1823)) (node v0 v0)) v1) := by
                    intro h
                    obtain ⟨p2109, p2110, p2111, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn225 : ¬ c2 v1 (node (node (node p1822 (node p1823 p1823)) (node v0 v0)) v1) := by
                    intro h
                    obtain ⟨p2112, p2113, p2114, p2115, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn226 : ¬ c3 v1 (node (node (node p1822 (node p1823 p1823)) (node v0 v0)) v1) := by
                    intro h
                    obtain ⟨p2116, p2117, p2118, p2119, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn227 : ¬ c4 v1 (node (node (node p1822 (node p1823 p1823)) (node v0 v0)) v1) := by
                    intro h
                    obtain ⟨p2120, p2121, p2122, p2123, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn228 : ¬ c5 v1 (node (node (node p1822 (node p1823 p1823)) (node v0 v0)) v1) := by
                    intro h
                    obtain ⟨p2124, p2125, ea, eb⟩ := c5_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  rw [op_free hn224 hn225 hn226 hn227 hn228]
                  show v0 = (op v1 (node v1 (node (node (node p1822 (node p1823 p1823)) (node v0 v0)) v1)))
                  have hy229 : c1 v1 (node v1 (node (node (node p1822 (node p1823 p1823)) (node v0 v0)) v1)) := c1_intro v1 (node p1822 (node p1823 p1823)) v0
                  rw [op_c1 hy229]
                  show v0 = v0
                  rfl
        · rw [op_free hm1 hn58 hm59 hm116 hm173]
          show v0 = (op v1 (op v1 (op (op (node v2 v3) (op v0 v0)) v1)))
          have hn230 : ¬ c1 v0 v0 := by
            intro h
            obtain ⟨p2129, p2130, p2131, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn231 : ¬ c2 v0 v0 := by
            intro h
            obtain ⟨p2132, p2133, p2134, p2135, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn232 : ¬ c3 v0 v0 := by
            intro h
            obtain ⟨p2136, p2137, p2138, p2139, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn233 : ¬ c4 v0 v0 := by
            intro h
            obtain ⟨p2140, p2141, p2142, p2143, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn234 : ¬ c5 v0 v0 := by
            intro h
            obtain ⟨p2144, p2145, ea, eb⟩ := c5_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn230 hn231 hn232 hn233 hn234]
          show v0 = (op v1 (op v1 (op (op (node v2 v3) (node v0 v0)) v1)))
          have hn235 : ¬ c1 (node v2 v3) (node v0 v0) := by
            intro h
            obtain ⟨p2146, p2147, p2148, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn236 : ¬ c2 (node v2 v3) (node v0 v0) := by
            intro h
            obtain ⟨p2149, p2150, p2151, p2152, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn237 : ¬ c3 (node v2 v3) (node v0 v0) := by
            intro h
            obtain ⟨p2153, p2154, p2155, p2156, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn238 : ¬ c4 (node v2 v3) (node v0 v0) := by
            intro h
            obtain ⟨p2157, p2158, p2159, p2160, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn239 : ¬ c5 (node v2 v3) (node v0 v0) := by
            intro h
            obtain ⟨p2161, p2162, ea, eb⟩ := c5_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn235 hn236 hn237 hn238 hn239]
          show v0 = (op v1 (op v1 (op (node (node v2 v3) (node v0 v0)) v1)))
          by_cases hm240 : c1 (node (node v2 v3) (node v0 v0)) v1
          · obtain ⟨p2163, p2164, p2165, ea240, eb240⟩ := c1_elim hm240
            have e240_0 : (node (node (node v2 v3) (node v0 v0)) (node (node p2164 (node p2165 p2165)) (node (node v2 v3) (node v0 v0)))) = v1 := by grind
            subst e240_0
            have e240_1 : (node (node v2 v3) (node v0 v0)) = p2163 := by grind
            subst e240_1
            rw [op_c1 hm240]
            show v0 = (op (node (node (node v2 v3) (node v0 v0)) (node (node p2164 (node p2165 p2165)) (node (node v2 v3) (node v0 v0)))) (op (node (node (node v2 v3) (node v0 v0)) (node (node p2164 (node p2165 p2165)) (node (node v2 v3) (node v0 v0)))) p2165))
            have hn241 : ¬ c1 (node (node (node v2 v3) (node v0 v0)) (node (node p2164 (node p2165 p2165)) (node (node v2 v3) (node v0 v0)))) p2165 := by
              intro h
              obtain ⟨p2182, p2183, p2184, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn242 : ¬ c2 (node (node (node v2 v3) (node v0 v0)) (node (node p2164 (node p2165 p2165)) (node (node v2 v3) (node v0 v0)))) p2165 := by
              intro h
              obtain ⟨p2185, p2186, p2187, p2188, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn243 : ¬ c3 (node (node (node v2 v3) (node v0 v0)) (node (node p2164 (node p2165 p2165)) (node (node v2 v3) (node v0 v0)))) p2165 := by
              intro h
              obtain ⟨p2189, p2190, p2191, p2192, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn244 : ¬ c4 (node (node (node v2 v3) (node v0 v0)) (node (node p2164 (node p2165 p2165)) (node (node v2 v3) (node v0 v0)))) p2165 := by
              intro h
              obtain ⟨p2193, p2194, p2195, p2196, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn245 : ¬ c5 (node (node (node v2 v3) (node v0 v0)) (node (node p2164 (node p2165 p2165)) (node (node v2 v3) (node v0 v0)))) p2165 := by
              intro h
              obtain ⟨p2197, p2198, ea, eb⟩ := c5_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn241 hn242 hn243 hn244 hn245]
            show v0 = (op (node (node (node v2 v3) (node v0 v0)) (node (node p2164 (node p2165 p2165)) (node (node v2 v3) (node v0 v0)))) (node (node (node (node v2 v3) (node v0 v0)) (node (node p2164 (node p2165 p2165)) (node (node v2 v3) (node v0 v0)))) p2165))
            have hn246 : ¬ c1 (node (node (node v2 v3) (node v0 v0)) (node (node p2164 (node p2165 p2165)) (node (node v2 v3) (node v0 v0)))) (node (node (node (node v2 v3) (node v0 v0)) (node (node p2164 (node p2165 p2165)) (node (node v2 v3) (node v0 v0)))) p2165) := by
              intro h
              obtain ⟨p2199, p2200, p2201, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn247 : ¬ c2 (node (node (node v2 v3) (node v0 v0)) (node (node p2164 (node p2165 p2165)) (node (node v2 v3) (node v0 v0)))) (node (node (node (node v2 v3) (node v0 v0)) (node (node p2164 (node p2165 p2165)) (node (node v2 v3) (node v0 v0)))) p2165) := by
              intro h
              obtain ⟨p2202, p2203, p2204, p2205, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn248 : ¬ c3 (node (node (node v2 v3) (node v0 v0)) (node (node p2164 (node p2165 p2165)) (node (node v2 v3) (node v0 v0)))) (node (node (node (node v2 v3) (node v0 v0)) (node (node p2164 (node p2165 p2165)) (node (node v2 v3) (node v0 v0)))) p2165) := by
              intro h
              obtain ⟨p2206, p2207, p2208, p2209, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hy249 : c4 (node (node (node v2 v3) (node v0 v0)) (node (node p2164 (node p2165 p2165)) (node (node v2 v3) (node v0 v0)))) (node (node (node (node v2 v3) (node v0 v0)) (node (node p2164 (node p2165 p2165)) (node (node v2 v3) (node v0 v0)))) p2165) := c4_intro (node v2 v3) v0 p2164 p2165
            rw [op_c4 hn246 hn247 hn248 hy249]
            show v0 = v0
            rfl
          · have hn250 : ¬ c2 (node (node v2 v3) (node v0 v0)) v1 := by
              intro h
              obtain ⟨p2214, p2215, p2216, p2217, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              have w := c1_intro (node (node v2 v3) (node v0 v0)) (node p2215 p2216) p2217
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            by_cases hm251 : c3 (node (node v2 v3) (node v0 v0)) v1
            · obtain ⟨p2234, p2235, p2236, p2237, ea251, eb251⟩ := c3_elim hm251
              have e251_0 : (node (node (node (node (node p2234 (node (node v0 v0) (node v0 v0))) (node p2236 p2236)) (node p2237 p2237)) (node v0 v0)) p2236) = v1 := by grind
              subst e251_0
              have e251_1 : (node (node p2234 (node (node v0 v0) (node v0 v0))) (node p2236 p2236)) = v2 := by grind
              subst e251_1
              have e251_2 : (node p2237 p2237) = v3 := by grind
              subst e251_2
              have e251_3 : (node v0 v0) = p2235 := by grind
              subst e251_3
              rw [op_c3 hm240 hn250 hm251]
              show v0 = (op (node (node (node (node (node p2234 (node (node v0 v0) (node v0 v0))) (node p2236 p2236)) (node p2237 p2237)) (node v0 v0)) p2236) (op (node (node (node (node (node p2234 (node (node v0 v0) (node v0 v0))) (node p2236 p2236)) (node p2237 p2237)) (node v0 v0)) p2236) p2237))
              have hn252 : ¬ c1 (node (node (node (node (node p2234 (node (node v0 v0) (node v0 v0))) (node p2236 p2236)) (node p2237 p2237)) (node v0 v0)) p2236) p2237 := by
                intro h
                obtain ⟨p2258, p2259, p2260, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn253 : ¬ c2 (node (node (node (node (node p2234 (node (node v0 v0) (node v0 v0))) (node p2236 p2236)) (node p2237 p2237)) (node v0 v0)) p2236) p2237 := by
                intro h
                obtain ⟨p2261, p2262, p2263, p2264, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn254 : ¬ c3 (node (node (node (node (node p2234 (node (node v0 v0) (node v0 v0))) (node p2236 p2236)) (node p2237 p2237)) (node v0 v0)) p2236) p2237 := by
                intro h
                obtain ⟨p2265, p2266, p2267, p2268, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn255 : ¬ c4 (node (node (node (node (node p2234 (node (node v0 v0) (node v0 v0))) (node p2236 p2236)) (node p2237 p2237)) (node v0 v0)) p2236) p2237 := by
                intro h
                obtain ⟨p2269, p2270, p2271, p2272, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn256 : ¬ c5 (node (node (node (node (node p2234 (node (node v0 v0) (node v0 v0))) (node p2236 p2236)) (node p2237 p2237)) (node v0 v0)) p2236) p2237 := by
                intro h
                obtain ⟨p2273, p2274, ea, eb⟩ := c5_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn252 hn253 hn254 hn255 hn256]
              show v0 = (op (node (node (node (node (node p2234 (node (node v0 v0) (node v0 v0))) (node p2236 p2236)) (node p2237 p2237)) (node v0 v0)) p2236) (node (node (node (node (node (node p2234 (node (node v0 v0) (node v0 v0))) (node p2236 p2236)) (node p2237 p2237)) (node v0 v0)) p2236) p2237))
              have hn257 : ¬ c1 (node (node (node (node (node p2234 (node (node v0 v0) (node v0 v0))) (node p2236 p2236)) (node p2237 p2237)) (node v0 v0)) p2236) (node (node (node (node (node (node p2234 (node (node v0 v0) (node v0 v0))) (node p2236 p2236)) (node p2237 p2237)) (node v0 v0)) p2236) p2237) := by
                intro h
                obtain ⟨p2275, p2276, p2277, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn258 : ¬ c2 (node (node (node (node (node p2234 (node (node v0 v0) (node v0 v0))) (node p2236 p2236)) (node p2237 p2237)) (node v0 v0)) p2236) (node (node (node (node (node (node p2234 (node (node v0 v0) (node v0 v0))) (node p2236 p2236)) (node p2237 p2237)) (node v0 v0)) p2236) p2237) := by
                intro h
                obtain ⟨p2278, p2279, p2280, p2281, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hy259 : c3 (node (node (node (node (node p2234 (node (node v0 v0) (node v0 v0))) (node p2236 p2236)) (node p2237 p2237)) (node v0 v0)) p2236) (node (node (node (node (node (node p2234 (node (node v0 v0) (node v0 v0))) (node p2236 p2236)) (node p2237 p2237)) (node v0 v0)) p2236) p2237) := c3_intro (node p2234 (node (node v0 v0) (node v0 v0))) p2236 p2237 v0
              rw [op_c3 hn257 hn258 hy259]
              show v0 = v0
              rfl
            · by_cases hm260 : c4 (node (node v2 v3) (node v0 v0)) v1
              · obtain ⟨p2286, p2287, p2288, p2289, ea260, eb260⟩ := c4_elim hm260
                have e260_0 : (node v2 (node p2287 p2287)) = v0 := by grind
                subst e260_0
                have e260_1 : (node (node (node v2 (node p2287 p2287)) (node (node v2 (node p2287 p2287)) (node v2 (node p2287 p2287)))) p2287) = v1 := by grind
                subst e260_1
                have e260_2 : (node p2287 p2287) = v3 := by grind
                subst e260_2
                have e260_3 : v2 = p2286 := by grind
                subst e260_3
                have e260_4 : v2 = p2288 := by grind
                subst e260_4
                have e260_5 : p2287 = p2289 := by grind
                subst e260_5
                rw [op_c4 hm240 hn250 hm251 hm260]
                show (node v2 (node p2287 p2287)) = (op (node (node (node v2 (node p2287 p2287)) (node (node v2 (node p2287 p2287)) (node v2 (node p2287 p2287)))) p2287) (op (node (node (node v2 (node p2287 p2287)) (node (node v2 (node p2287 p2287)) (node v2 (node p2287 p2287)))) p2287) p2287))
                have hn261 : ¬ c1 (node (node (node v2 (node p2287 p2287)) (node (node v2 (node p2287 p2287)) (node v2 (node p2287 p2287)))) p2287) p2287 := by
                  intro h
                  obtain ⟨p2314, p2315, p2316, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn262 : ¬ c2 (node (node (node v2 (node p2287 p2287)) (node (node v2 (node p2287 p2287)) (node v2 (node p2287 p2287)))) p2287) p2287 := by
                  intro h
                  obtain ⟨p2317, p2318, p2319, p2320, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn263 : ¬ c3 (node (node (node v2 (node p2287 p2287)) (node (node v2 (node p2287 p2287)) (node v2 (node p2287 p2287)))) p2287) p2287 := by
                  intro h
                  obtain ⟨p2321, p2322, p2323, p2324, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn264 : ¬ c4 (node (node (node v2 (node p2287 p2287)) (node (node v2 (node p2287 p2287)) (node v2 (node p2287 p2287)))) p2287) p2287 := by
                  intro h
                  obtain ⟨p2325, p2326, p2327, p2328, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn265 : ¬ c5 (node (node (node v2 (node p2287 p2287)) (node (node v2 (node p2287 p2287)) (node v2 (node p2287 p2287)))) p2287) p2287 := by
                  intro h
                  obtain ⟨p2329, p2330, ea, eb⟩ := c5_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                rw [op_free hn261 hn262 hn263 hn264 hn265]
                show (node v2 (node p2287 p2287)) = (op (node (node (node v2 (node p2287 p2287)) (node (node v2 (node p2287 p2287)) (node v2 (node p2287 p2287)))) p2287) (node (node (node (node v2 (node p2287 p2287)) (node (node v2 (node p2287 p2287)) (node v2 (node p2287 p2287)))) p2287) p2287))
                have hn266 : ¬ c1 (node (node (node v2 (node p2287 p2287)) (node (node v2 (node p2287 p2287)) (node v2 (node p2287 p2287)))) p2287) (node (node (node (node v2 (node p2287 p2287)) (node (node v2 (node p2287 p2287)) (node v2 (node p2287 p2287)))) p2287) p2287) := by
                  intro h
                  obtain ⟨p2331, p2332, p2333, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn267 : ¬ c2 (node (node (node v2 (node p2287 p2287)) (node (node v2 (node p2287 p2287)) (node v2 (node p2287 p2287)))) p2287) (node (node (node (node v2 (node p2287 p2287)) (node (node v2 (node p2287 p2287)) (node v2 (node p2287 p2287)))) p2287) p2287) := by
                  intro h
                  obtain ⟨p2334, p2335, p2336, p2337, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                by_cases hm268 : c3 (node (node (node v2 (node p2287 p2287)) (node (node v2 (node p2287 p2287)) (node v2 (node p2287 p2287)))) p2287) (node (node (node (node v2 (node p2287 p2287)) (node (node v2 (node p2287 p2287)) (node v2 (node p2287 p2287)))) p2287) p2287)
                · obtain ⟨p2338, p2339, p2340, p2341, ea268, eb268⟩ := c3_elim hm268
                  have e268_0 : (node p2338 (node p2287 p2287)) = v2 := by grind
                  subst e268_0
                  have e268_1 : p2287 = p2339 := by grind
                  subst e268_1
                  have e268_2 : p2287 = p2340 := by grind
                  subst e268_2
                  have e268_3 : (node (node p2338 (node p2287 p2287)) (node p2287 p2287)) = p2341 := by grind
                  subst e268_3
                  rw [op_c3 hn266 hn267 hm268]
                  show (node (node p2338 (node p2287 p2287)) (node p2287 p2287)) = (node (node p2338 (node p2287 p2287)) (node p2287 p2287))
                  rfl
                · have hn269 : ¬ c4 (node (node (node v2 (node p2287 p2287)) (node (node v2 (node p2287 p2287)) (node v2 (node p2287 p2287)))) p2287) (node (node (node (node v2 (node p2287 p2287)) (node (node v2 (node p2287 p2287)) (node v2 (node p2287 p2287)))) p2287) p2287) := by
                    intro h
                    obtain ⟨p2366, p2367, p2368, p2369, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hy270 : c5 (node (node (node v2 (node p2287 p2287)) (node (node v2 (node p2287 p2287)) (node v2 (node p2287 p2287)))) p2287) (node (node (node (node v2 (node p2287 p2287)) (node (node v2 (node p2287 p2287)) (node v2 (node p2287 p2287)))) p2287) p2287) := c5_intro v2 p2287
                  rw [op_c5 hn266 hn267 hm268 hn269 hy270]
                  show (node v2 (node p2287 p2287)) = (node v2 (node p2287 p2287))
                  rfl
              · by_cases hm271 : c5 (node (node v2 v3) (node v0 v0)) v1
                · obtain ⟨p2372, p2373, ea271, eb271⟩ := c5_elim hm271
                  have e271_0 : (node (node (node (node p2372 (node (node v0 v0) (node v0 v0))) (node (node p2372 (node (node v0 v0) (node v0 v0))) (node p2372 (node (node v0 v0) (node v0 v0))))) (node v0 v0)) (node v0 v0)) = v1 := by grind
                  subst e271_0
                  have e271_1 : (node p2372 (node (node v0 v0) (node v0 v0))) = v2 := by grind
                  subst e271_1
                  have e271_2 : (node (node p2372 (node (node v0 v0) (node v0 v0))) (node p2372 (node (node v0 v0) (node v0 v0)))) = v3 := by grind
                  subst e271_2
                  have e271_3 : (node v0 v0) = p2373 := by grind
                  subst e271_3
                  rw [op_c5 hm240 hn250 hm251 hm260 hm271]
                  show v0 = (op (node (node (node (node p2372 (node (node v0 v0) (node v0 v0))) (node (node p2372 (node (node v0 v0) (node v0 v0))) (node p2372 (node (node v0 v0) (node v0 v0))))) (node v0 v0)) (node v0 v0)) (op (node (node (node (node p2372 (node (node v0 v0) (node v0 v0))) (node (node p2372 (node (node v0 v0) (node v0 v0))) (node p2372 (node (node v0 v0) (node v0 v0))))) (node v0 v0)) (node v0 v0)) (node p2372 (node (node v0 v0) (node v0 v0)))))
                  have hn272 : ¬ c1 (node (node (node (node p2372 (node (node v0 v0) (node v0 v0))) (node (node p2372 (node (node v0 v0) (node v0 v0))) (node p2372 (node (node v0 v0) (node v0 v0))))) (node v0 v0)) (node v0 v0)) (node p2372 (node (node v0 v0) (node v0 v0))) := by
                    intro h
                    obtain ⟨p2400, p2401, p2402, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn273 : ¬ c2 (node (node (node (node p2372 (node (node v0 v0) (node v0 v0))) (node (node p2372 (node (node v0 v0) (node v0 v0))) (node p2372 (node (node v0 v0) (node v0 v0))))) (node v0 v0)) (node v0 v0)) (node p2372 (node (node v0 v0) (node v0 v0))) := by
                    intro h
                    obtain ⟨p2403, p2404, p2405, p2406, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn274 : ¬ c3 (node (node (node (node p2372 (node (node v0 v0) (node v0 v0))) (node (node p2372 (node (node v0 v0) (node v0 v0))) (node p2372 (node (node v0 v0) (node v0 v0))))) (node v0 v0)) (node v0 v0)) (node p2372 (node (node v0 v0) (node v0 v0))) := by
                    intro h
                    obtain ⟨p2407, p2408, p2409, p2410, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn275 : ¬ c4 (node (node (node (node p2372 (node (node v0 v0) (node v0 v0))) (node (node p2372 (node (node v0 v0) (node v0 v0))) (node p2372 (node (node v0 v0) (node v0 v0))))) (node v0 v0)) (node v0 v0)) (node p2372 (node (node v0 v0) (node v0 v0))) := by
                    intro h
                    obtain ⟨p2411, p2412, p2413, p2414, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn276 : ¬ c5 (node (node (node (node p2372 (node (node v0 v0) (node v0 v0))) (node (node p2372 (node (node v0 v0) (node v0 v0))) (node p2372 (node (node v0 v0) (node v0 v0))))) (node v0 v0)) (node v0 v0)) (node p2372 (node (node v0 v0) (node v0 v0))) := by
                    intro h
                    obtain ⟨p2415, p2416, ea, eb⟩ := c5_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  rw [op_free hn272 hn273 hn274 hn275 hn276]
                  show v0 = (op (node (node (node (node p2372 (node (node v0 v0) (node v0 v0))) (node (node p2372 (node (node v0 v0) (node v0 v0))) (node p2372 (node (node v0 v0) (node v0 v0))))) (node v0 v0)) (node v0 v0)) (node (node (node (node (node p2372 (node (node v0 v0) (node v0 v0))) (node (node p2372 (node (node v0 v0) (node v0 v0))) (node p2372 (node (node v0 v0) (node v0 v0))))) (node v0 v0)) (node v0 v0)) (node p2372 (node (node v0 v0) (node v0 v0)))))
                  have hn277 : ¬ c1 (node (node (node (node p2372 (node (node v0 v0) (node v0 v0))) (node (node p2372 (node (node v0 v0) (node v0 v0))) (node p2372 (node (node v0 v0) (node v0 v0))))) (node v0 v0)) (node v0 v0)) (node (node (node (node (node p2372 (node (node v0 v0) (node v0 v0))) (node (node p2372 (node (node v0 v0) (node v0 v0))) (node p2372 (node (node v0 v0) (node v0 v0))))) (node v0 v0)) (node v0 v0)) (node p2372 (node (node v0 v0) (node v0 v0)))) := by
                    intro h
                    obtain ⟨p2417, p2418, p2419, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn278 : ¬ c2 (node (node (node (node p2372 (node (node v0 v0) (node v0 v0))) (node (node p2372 (node (node v0 v0) (node v0 v0))) (node p2372 (node (node v0 v0) (node v0 v0))))) (node v0 v0)) (node v0 v0)) (node (node (node (node (node p2372 (node (node v0 v0) (node v0 v0))) (node (node p2372 (node (node v0 v0) (node v0 v0))) (node p2372 (node (node v0 v0) (node v0 v0))))) (node v0 v0)) (node v0 v0)) (node p2372 (node (node v0 v0) (node v0 v0)))) := by
                    intro h
                    obtain ⟨p2420, p2421, p2422, p2423, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hy279 : c3 (node (node (node (node p2372 (node (node v0 v0) (node v0 v0))) (node (node p2372 (node (node v0 v0) (node v0 v0))) (node p2372 (node (node v0 v0) (node v0 v0))))) (node v0 v0)) (node v0 v0)) (node (node (node (node (node p2372 (node (node v0 v0) (node v0 v0))) (node (node p2372 (node (node v0 v0) (node v0 v0))) (node p2372 (node (node v0 v0) (node v0 v0))))) (node v0 v0)) (node v0 v0)) (node p2372 (node (node v0 v0) (node v0 v0)))) := c3_intro p2372 (node v0 v0) (node p2372 (node (node v0 v0) (node v0 v0))) v0
                  rw [op_c3 hn277 hn278 hy279]
                  show v0 = v0
                  rfl
                · rw [op_free hm240 hn250 hm251 hm260 hm271]
                  show v0 = (op v1 (op v1 (node (node (node v2 v3) (node v0 v0)) v1)))
                  have hn280 : ¬ c1 v1 (node (node (node v2 v3) (node v0 v0)) v1) := by
                    intro h
                    obtain ⟨p2428, p2429, p2430, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn281 : ¬ c2 v1 (node (node (node v2 v3) (node v0 v0)) v1) := by
                    intro h
                    obtain ⟨p2431, p2432, p2433, p2434, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn282 : ¬ c3 v1 (node (node (node v2 v3) (node v0 v0)) v1) := by
                    intro h
                    obtain ⟨p2435, p2436, p2437, p2438, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn283 : ¬ c4 v1 (node (node (node v2 v3) (node v0 v0)) v1) := by
                    intro h
                    obtain ⟨p2439, p2440, p2441, p2442, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn284 : ¬ c5 v1 (node (node (node v2 v3) (node v0 v0)) v1) := by
                    intro h
                    obtain ⟨p2443, p2444, ea, eb⟩ := c5_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  rw [op_free hn280 hn281 hn282 hn283 hn284]
                  show v0 = (op v1 (node v1 (node (node (node v2 v3) (node v0 v0)) v1)))
                  have hy285 : c1 v1 (node v1 (node (node (node v2 v3) (node v0 v0)) v1)) := c1_intro v1 (node v2 v3) v0
                  rw [op_c1 hy285]
                  show v0 = v0
                  rfl

end MDLab.TermModel.Adc6676888d

#print axioms MDLab.TermModel.Adc6676888d.law
