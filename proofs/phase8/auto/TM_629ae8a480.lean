/-!
# A term model for  x = (((y*y)*y)*x)*((y*x)*z)  (5 rules)

Written by p8/leanmodel9.py from the exact completion (p8/kb9.py) of the law.  Carrier: all binary trees;
product: the first rule whose left side the pair matches, else the node.  Core Lean 4, no imports.
-/

namespace MDLab.TermModel.A629ae8a480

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

/-- rule 1:  (node (node (node X0 X0) X0) X1) * (node (node X0 X1) X2)  ->  X1 -/
def c1 (a b : Tr) : Prop := a = (node (node (node (l (l (l a))) (l (l (l a)))) (l (l (l a)))) (r a)) ∧ b = (node (node (l (l (l a))) (r a)) (r b))

instance (a b : Tr) : Decidable (c1 a b) := by unfold c1; exact inferInstance

theorem c1_elim {a b : Tr} (h : c1 a b) : ∃ X0 X1 X2, a = (node (node (node X0 X0) X0) X1) ∧ b = (node (node X0 X1) X2) :=
  ⟨(l (l (l a))), (r a), (r b), h.1, h.2⟩

theorem c1_intro (X0 X1 X2 : Tr) : c1 (node (node (node X0 X0) X0) X1) (node (node X0 X1) X2) := by
  simp [c1, l, r]

/-- rule 2:  (node (node (node (node (node X0 X0) X0) (node (node X0 X0) X0)) (node (node X0 X0) X0)) X1) * X1  ->  X1 -/
def c2 (a b : Tr) : Prop := a = (node (node (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (l (l (l (l (l a)))))) (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (l (l (l (l (l a))))))) (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (l (l (l (l (l a))))))) (r a)) ∧ b = (r a)

instance (a b : Tr) : Decidable (c2 a b) := by unfold c2; exact inferInstance

theorem c2_elim {a b : Tr} (h : c2 a b) : ∃ X0 X1, a = (node (node (node (node (node X0 X0) X0) (node (node X0 X0) X0)) (node (node X0 X0) X0)) X1) ∧ b = X1 :=
  ⟨(l (l (l (l (l a))))), (r a), h.1, h.2⟩

theorem c2_intro (X0 X1 : Tr) : c2 (node (node (node (node (node X0 X0) X0) (node (node X0 X0) X0)) (node (node X0 X0) X0)) X1) X1 := by
  simp [c2, l, r]

/-- rule 3:  (node (node (node (node (node (node X0 X0) X0) X1) (node (node (node X0 X0) X0) X1)) (node (node (node X0 X0) X0) X1)) X2) * (node X1 X3)  ->  X2 -/
def c3 (a b : Tr) : Prop := a = (node (node (node (node (node (node (l (l (l (l (l (l a)))))) (l (l (l (l (l (l a))))))) (l (l (l (l (l (l a))))))) (r (l (l (l a))))) (node (node (node (l (l (l (l (l (l a)))))) (l (l (l (l (l (l a))))))) (l (l (l (l (l (l a))))))) (r (l (l (l a)))))) (node (node (node (l (l (l (l (l (l a)))))) (l (l (l (l (l (l a))))))) (l (l (l (l (l (l a))))))) (r (l (l (l a)))))) (r a)) ∧ b = (node (r (l (l (l a)))) (r b))

instance (a b : Tr) : Decidable (c3 a b) := by unfold c3; exact inferInstance

theorem c3_elim {a b : Tr} (h : c3 a b) : ∃ X0 X1 X2 X3, a = (node (node (node (node (node (node X0 X0) X0) X1) (node (node (node X0 X0) X0) X1)) (node (node (node X0 X0) X0) X1)) X2) ∧ b = (node X1 X3) :=
  ⟨(l (l (l (l (l (l a)))))), (r (l (l (l a)))), (r a), (r b), h.1, h.2⟩

theorem c3_intro (X0 X1 X2 X3 : Tr) : c3 (node (node (node (node (node (node X0 X0) X0) X1) (node (node (node X0 X0) X0) X1)) (node (node (node X0 X0) X0) X1)) X2) (node X1 X3) := by
  simp [c3, l, r]

/-- rule 4:  (node (node (node (node (node X0 X0) X0) (node (node X0 X0) X0)) (node (node X0 X0) X0)) X1) * (node (node (node (node (node (node X0 X0) X0) (node (node X0 X0) X0)) (node (node X0 X0) X0)) X1) X2)  ->  X1 -/
def c4 (a b : Tr) : Prop := a = (node (node (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (l (l (l (l (l a)))))) (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (l (l (l (l (l a))))))) (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (l (l (l (l (l a))))))) (r a)) ∧ b = (node (node (node (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (l (l (l (l (l a)))))) (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (l (l (l (l (l a))))))) (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (l (l (l (l (l a))))))) (r a)) (r b))

instance (a b : Tr) : Decidable (c4 a b) := by unfold c4; exact inferInstance

theorem c4_elim {a b : Tr} (h : c4 a b) : ∃ X0 X1 X2, a = (node (node (node (node (node X0 X0) X0) (node (node X0 X0) X0)) (node (node X0 X0) X0)) X1) ∧ b = (node (node (node (node (node (node X0 X0) X0) (node (node X0 X0) X0)) (node (node X0 X0) X0)) X1) X2) :=
  ⟨(l (l (l (l (l a))))), (r a), (r b), h.1, h.2⟩

theorem c4_intro (X0 X1 X2 : Tr) : c4 (node (node (node (node (node X0 X0) X0) (node (node X0 X0) X0)) (node (node X0 X0) X0)) X1) (node (node (node (node (node (node X0 X0) X0) (node (node X0 X0) X0)) (node (node X0 X0) X0)) X1) X2) := by
  simp [c4, l, r]

/-- rule 5:  (node (node (node (node (node (node X0 X0) X0) (node (node (node X1 X1) X1) X2)) (node (node (node X0 X0) X0) (node (node (node X1 X1) X1) X2))) (node (node (node X0 X0) X0) (node (node (node X1 X1) X1) X2))) X3) * X2  ->  X3 -/
def c5 (a b : Tr) : Prop := a = (node (node (node (node (node (node (l (l (l (l (l (l a)))))) (l (l (l (l (l (l a))))))) (l (l (l (l (l (l a))))))) (node (node (node (l (l (l (r (l (l (l a))))))) (l (l (l (r (l (l (l a)))))))) (l (l (l (r (l (l (l a)))))))) (r (r (l (l (l a))))))) (node (node (node (l (l (l (l (l (l a)))))) (l (l (l (l (l (l a))))))) (l (l (l (l (l (l a))))))) (node (node (node (l (l (l (r (l (l (l a))))))) (l (l (l (r (l (l (l a)))))))) (l (l (l (r (l (l (l a)))))))) (r (r (l (l (l a)))))))) (node (node (node (l (l (l (l (l (l a)))))) (l (l (l (l (l (l a))))))) (l (l (l (l (l (l a))))))) (node (node (node (l (l (l (r (l (l (l a))))))) (l (l (l (r (l (l (l a)))))))) (l (l (l (r (l (l (l a)))))))) (r (r (l (l (l a)))))))) (r a)) ∧ b = (r (r (l (l (l a)))))

instance (a b : Tr) : Decidable (c5 a b) := by unfold c5; exact inferInstance

theorem c5_elim {a b : Tr} (h : c5 a b) : ∃ X0 X1 X2 X3, a = (node (node (node (node (node (node X0 X0) X0) (node (node (node X1 X1) X1) X2)) (node (node (node X0 X0) X0) (node (node (node X1 X1) X1) X2))) (node (node (node X0 X0) X0) (node (node (node X1 X1) X1) X2))) X3) ∧ b = X2 :=
  ⟨(l (l (l (l (l (l a)))))), (l (l (l (r (l (l (l a))))))), (r (r (l (l (l a))))), (r a), h.1, h.2⟩

theorem c5_intro (X0 X1 X2 X3 : Tr) : c5 (node (node (node (node (node (node X0 X0) X0) (node (node (node X1 X1) X1) X2)) (node (node (node X0 X0) X0) (node (node (node X1 X1) X1) X2))) (node (node (node X0 X0) X0) (node (node (node X1 X1) X1) X2))) X3) X2 := by
  simp [c5, l, r]

def op (a b : Tr) : Tr := if c1 a b then (r a) else if c2 a b then (r a) else if c3 a b then (r a) else if c4 a b then (r a) else if c5 a b then (r a) else node a b

theorem op_free {a b : Tr} (h1 : ¬ c1 a b) (h2 : ¬ c2 a b) (h3 : ¬ c3 a b) (h4 : ¬ c4 a b) (h5 : ¬ c5 a b) : op a b = node a b := by
  simp [op, h1, h2, h3, h4, h5]

theorem op_c1 {a b : Tr} (h1 : c1 a b) : op a b = (r a) := by
  simp [op, h1]

theorem op_c2 {a b : Tr} (h1 : ¬ c1 a b) (h2 : c2 a b) : op a b = (r a) := by
  simp [op, h1, h2]

theorem op_c3 {a b : Tr} (h1 : ¬ c1 a b) (h2 : ¬ c2 a b) (h3 : c3 a b) : op a b = (r a) := by
  simp [op, h1, h2, h3]

theorem op_c4 {a b : Tr} (h1 : ¬ c1 a b) (h2 : ¬ c2 a b) (h3 : ¬ c3 a b) (h4 : c4 a b) : op a b = (r a) := by
  simp [op, h1, h2, h3, h4]

theorem op_c5 {a b : Tr} (h1 : ¬ c1 a b) (h2 : ¬ c2 a b) (h3 : ¬ c3 a b) (h4 : ¬ c4 a b) (h5 : c5 a b) : op a b = (r a) := by
  simp [op, h1, h2, h3, h4, h5]

theorem law (v0 v1 v2 : Tr) : v0 = (op (op (op (op v1 v1) v1) v0) (op (op v1 v0) v2)) := by
  have hn1 : ¬ c1 v1 v1 := by
    intro h
    obtain ⟨p1000, p1001, p1002, ea, eb⟩ := c1_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  have hn2 : ¬ c2 v1 v1 := by
    intro h
    obtain ⟨p1003, p1004, ea, eb⟩ := c2_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  have hn3 : ¬ c3 v1 v1 := by
    intro h
    obtain ⟨p1005, p1006, p1007, p1008, ea, eb⟩ := c3_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  have hn4 : ¬ c4 v1 v1 := by
    intro h
    obtain ⟨p1009, p1010, p1011, ea, eb⟩ := c4_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  have hn5 : ¬ c5 v1 v1 := by
    intro h
    obtain ⟨p1012, p1013, p1014, p1015, ea, eb⟩ := c5_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  rw [op_free hn1 hn2 hn3 hn4 hn5]
  show v0 = (op (op (op (node v1 v1) v1) v0) (op (op v1 v0) v2))
  have hn6 : ¬ c1 (node v1 v1) v1 := by
    intro h
    obtain ⟨p1016, p1017, p1018, ea, eb⟩ := c1_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  by_cases hm7 : c2 (node v1 v1) v1
  · obtain ⟨p1019, p1020, ea7, eb7⟩ := c2_elim hm7
    have e7_0 : (node (node (node (node p1019 p1019) p1019) (node (node p1019 p1019) p1019)) (node (node p1019 p1019) p1019)) = v1 := by grind
    subst e7_0
    have e7_1 : (node (node (node (node p1019 p1019) p1019) (node (node p1019 p1019) p1019)) (node (node p1019 p1019) p1019)) = p1020 := by grind
    subst e7_1
    rw [op_c2 hn6 hm7]
    show v0 = (op (op (node (node (node (node p1019 p1019) p1019) (node (node p1019 p1019) p1019)) (node (node p1019 p1019) p1019)) v0) (op (op (node (node (node (node p1019 p1019) p1019) (node (node p1019 p1019) p1019)) (node (node p1019 p1019) p1019)) v0) v2))
    have hn8 : ¬ c1 (node (node (node (node p1019 p1019) p1019) (node (node p1019 p1019) p1019)) (node (node p1019 p1019) p1019)) v0 := by
      intro h
      obtain ⟨p1023, p1024, p1025, ea, eb⟩ := c1_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    have hn9 : ¬ c2 (node (node (node (node p1019 p1019) p1019) (node (node p1019 p1019) p1019)) (node (node p1019 p1019) p1019)) v0 := by
      intro h
      obtain ⟨p1026, p1027, ea, eb⟩ := c2_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    have hn10 : ¬ c3 (node (node (node (node p1019 p1019) p1019) (node (node p1019 p1019) p1019)) (node (node p1019 p1019) p1019)) v0 := by
      intro h
      obtain ⟨p1028, p1029, p1030, p1031, ea, eb⟩ := c3_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    have hn11 : ¬ c4 (node (node (node (node p1019 p1019) p1019) (node (node p1019 p1019) p1019)) (node (node p1019 p1019) p1019)) v0 := by
      intro h
      obtain ⟨p1032, p1033, p1034, ea, eb⟩ := c4_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    have hn12 : ¬ c5 (node (node (node (node p1019 p1019) p1019) (node (node p1019 p1019) p1019)) (node (node p1019 p1019) p1019)) v0 := by
      intro h
      obtain ⟨p1035, p1036, p1037, p1038, ea, eb⟩ := c5_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    rw [op_free hn8 hn9 hn10 hn11 hn12]
    show v0 = (op (node (node (node (node (node p1019 p1019) p1019) (node (node p1019 p1019) p1019)) (node (node p1019 p1019) p1019)) v0) (op (node (node (node (node (node p1019 p1019) p1019) (node (node p1019 p1019) p1019)) (node (node p1019 p1019) p1019)) v0) v2))
    by_cases hm13 : c1 (node (node (node (node (node p1019 p1019) p1019) (node (node p1019 p1019) p1019)) (node (node p1019 p1019) p1019)) v0) v2
    · obtain ⟨p1039, p1040, p1041, ea13, eb13⟩ := c1_elim hm13
      have e13_0 : (node (node (node (node p1019 p1019) p1019) v0) p1041) = v2 := by grind
      subst e13_0
      have e13_1 : (node (node p1019 p1019) p1019) = p1039 := by grind
      subst e13_1
      have e13_2 : v0 = p1040 := by grind
      subst e13_2
      rw [op_c1 hm13]
      show v0 = (op (node (node (node (node (node p1019 p1019) p1019) (node (node p1019 p1019) p1019)) (node (node p1019 p1019) p1019)) v0) v0)
      have hn14 : ¬ c1 (node (node (node (node (node p1019 p1019) p1019) (node (node p1019 p1019) p1019)) (node (node p1019 p1019) p1019)) v0) v0 := by
        intro h
        obtain ⟨p1045, p1046, p1047, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hy15 : c2 (node (node (node (node (node p1019 p1019) p1019) (node (node p1019 p1019) p1019)) (node (node p1019 p1019) p1019)) v0) v0 := c2_intro p1019 v0
      rw [op_c2 hn14 hy15]
      show v0 = v0
      rfl
    · by_cases hm16 : c2 (node (node (node (node (node p1019 p1019) p1019) (node (node p1019 p1019) p1019)) (node (node p1019 p1019) p1019)) v0) v2
      · obtain ⟨p1050, p1051, ea16, eb16⟩ := c2_elim hm16
        have e16_0 : v0 = v2 := by grind
        subst e16_0
        have e16_1 : p1019 = p1050 := by grind
        subst e16_1
        have e16_2 : v0 = p1051 := by grind
        subst e16_2
        rw [op_c2 hm13 hm16]
        show v0 = (op (node (node (node (node (node p1019 p1019) p1019) (node (node p1019 p1019) p1019)) (node (node p1019 p1019) p1019)) v0) v0)
        have hn17 : ¬ c1 (node (node (node (node (node p1019 p1019) p1019) (node (node p1019 p1019) p1019)) (node (node p1019 p1019) p1019)) v0) v0 := by
          intro h
          obtain ⟨p1057, p1058, p1059, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hy18 : c2 (node (node (node (node (node p1019 p1019) p1019) (node (node p1019 p1019) p1019)) (node (node p1019 p1019) p1019)) v0) v0 := c2_intro p1019 v0
        rw [op_c2 hn17 hy18]
        show v0 = v0
        rfl
      · have hn19 : ¬ c3 (node (node (node (node (node p1019 p1019) p1019) (node (node p1019 p1019) p1019)) (node (node p1019 p1019) p1019)) v0) v2 := by
          intro h
          obtain ⟨p1062, p1063, p1064, p1065, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        by_cases hm20 : c4 (node (node (node (node (node p1019 p1019) p1019) (node (node p1019 p1019) p1019)) (node (node p1019 p1019) p1019)) v0) v2
        · obtain ⟨p1066, p1067, p1068, ea20, eb20⟩ := c4_elim hm20
          have e20_0 : (node (node (node (node (node (node p1019 p1019) p1019) (node (node p1019 p1019) p1019)) (node (node p1019 p1019) p1019)) v0) p1068) = v2 := by grind
          subst e20_0
          have e20_1 : p1019 = p1066 := by grind
          subst e20_1
          have e20_2 : v0 = p1067 := by grind
          subst e20_2
          rw [op_c4 hm13 hm16 hn19 hm20]
          show v0 = (op (node (node (node (node (node p1019 p1019) p1019) (node (node p1019 p1019) p1019)) (node (node p1019 p1019) p1019)) v0) v0)
          have hn21 : ¬ c1 (node (node (node (node (node p1019 p1019) p1019) (node (node p1019 p1019) p1019)) (node (node p1019 p1019) p1019)) v0) v0 := by
            intro h
            obtain ⟨p1077, p1078, p1079, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hy22 : c2 (node (node (node (node (node p1019 p1019) p1019) (node (node p1019 p1019) p1019)) (node (node p1019 p1019) p1019)) v0) v0 := c2_intro p1019 v0
          rw [op_c2 hn21 hy22]
          show v0 = v0
          rfl
        · have hn23 : ¬ c5 (node (node (node (node (node p1019 p1019) p1019) (node (node p1019 p1019) p1019)) (node (node p1019 p1019) p1019)) v0) v2 := by
            intro h
            obtain ⟨p1082, p1083, p1084, p1085, ea, eb⟩ := c5_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hm13 hm16 hn19 hm20 hn23]
          show v0 = (op (node (node (node (node (node p1019 p1019) p1019) (node (node p1019 p1019) p1019)) (node (node p1019 p1019) p1019)) v0) (node (node (node (node (node (node p1019 p1019) p1019) (node (node p1019 p1019) p1019)) (node (node p1019 p1019) p1019)) v0) v2))
          have hn24 : ¬ c1 (node (node (node (node (node p1019 p1019) p1019) (node (node p1019 p1019) p1019)) (node (node p1019 p1019) p1019)) v0) (node (node (node (node (node (node p1019 p1019) p1019) (node (node p1019 p1019) p1019)) (node (node p1019 p1019) p1019)) v0) v2) := by
            intro h
            obtain ⟨p1086, p1087, p1088, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn25 : ¬ c2 (node (node (node (node (node p1019 p1019) p1019) (node (node p1019 p1019) p1019)) (node (node p1019 p1019) p1019)) v0) (node (node (node (node (node (node p1019 p1019) p1019) (node (node p1019 p1019) p1019)) (node (node p1019 p1019) p1019)) v0) v2) := by
            intro h
            obtain ⟨p1089, p1090, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn26 : ¬ c3 (node (node (node (node (node p1019 p1019) p1019) (node (node p1019 p1019) p1019)) (node (node p1019 p1019) p1019)) v0) (node (node (node (node (node (node p1019 p1019) p1019) (node (node p1019 p1019) p1019)) (node (node p1019 p1019) p1019)) v0) v2) := by
            intro h
            obtain ⟨p1091, p1092, p1093, p1094, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hy27 : c4 (node (node (node (node (node p1019 p1019) p1019) (node (node p1019 p1019) p1019)) (node (node p1019 p1019) p1019)) v0) (node (node (node (node (node (node p1019 p1019) p1019) (node (node p1019 p1019) p1019)) (node (node p1019 p1019) p1019)) v0) v2) := c4_intro p1019 v0 v2
          rw [op_c4 hn24 hn25 hn26 hy27]
          show v0 = v0
          rfl
  · have hn28 : ¬ c3 (node v1 v1) v1 := by
      intro h
      obtain ⟨p1098, p1099, p1100, p1101, ea, eb⟩ := c3_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    have hn29 : ¬ c4 (node v1 v1) v1 := by
      intro h
      obtain ⟨p1102, p1103, p1104, ea, eb⟩ := c4_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    have hn30 : ¬ c5 (node v1 v1) v1 := by
      intro h
      obtain ⟨p1105, p1106, p1107, p1108, ea, eb⟩ := c5_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    rw [op_free hn6 hm7 hn28 hn29 hn30]
    show v0 = (op (op (node (node v1 v1) v1) v0) (op (op v1 v0) v2))
    have hn31 : ¬ c1 (node (node v1 v1) v1) v0 := by
      intro h
      obtain ⟨p1109, p1110, p1111, ea, eb⟩ := c1_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    have hn32 : ¬ c2 (node (node v1 v1) v1) v0 := by
      intro h
      obtain ⟨p1112, p1113, ea, eb⟩ := c2_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    have hn33 : ¬ c3 (node (node v1 v1) v1) v0 := by
      intro h
      obtain ⟨p1114, p1115, p1116, p1117, ea, eb⟩ := c3_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    have hn34 : ¬ c4 (node (node v1 v1) v1) v0 := by
      intro h
      obtain ⟨p1118, p1119, p1120, ea, eb⟩ := c4_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    have hn35 : ¬ c5 (node (node v1 v1) v1) v0 := by
      intro h
      obtain ⟨p1121, p1122, p1123, p1124, ea, eb⟩ := c5_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    rw [op_free hn31 hn32 hn33 hn34 hn35]
    show v0 = (op (node (node (node v1 v1) v1) v0) (op (op v1 v0) v2))
    by_cases hm36 : c1 v1 v0
    · obtain ⟨p1125, p1126, p1127, ea36, eb36⟩ := c1_elim hm36
      have e36_0 : (node (node p1125 p1126) p1127) = v0 := by grind
      subst e36_0
      have e36_1 : (node (node (node p1125 p1125) p1125) p1126) = v1 := by grind
      subst e36_1
      rw [op_c1 hm36]
      show (node (node p1125 p1126) p1127) = (op (node (node (node (node (node (node p1125 p1125) p1125) p1126) (node (node (node p1125 p1125) p1125) p1126)) (node (node (node p1125 p1125) p1125) p1126)) (node (node p1125 p1126) p1127)) (op p1126 v2))
      by_cases hm37 : c1 p1126 v2
      · obtain ⟨p1133, p1134, p1135, ea37, eb37⟩ := c1_elim hm37
        have e37_0 : (node (node p1133 p1134) p1135) = v2 := by grind
        subst e37_0
        have e37_1 : (node (node (node p1133 p1133) p1133) p1134) = p1126 := by grind
        subst e37_1
        rw [op_c1 hm37]
        show (node (node p1125 (node (node (node p1133 p1133) p1133) p1134)) p1127) = (op (node (node (node (node (node (node p1125 p1125) p1125) (node (node (node p1133 p1133) p1133) p1134)) (node (node (node p1125 p1125) p1125) (node (node (node p1133 p1133) p1133) p1134))) (node (node (node p1125 p1125) p1125) (node (node (node p1133 p1133) p1133) p1134))) (node (node p1125 (node (node (node p1133 p1133) p1133) p1134)) p1127)) p1134)
        have hn38 : ¬ c1 (node (node (node (node (node (node p1125 p1125) p1125) (node (node (node p1133 p1133) p1133) p1134)) (node (node (node p1125 p1125) p1125) (node (node (node p1133 p1133) p1133) p1134))) (node (node (node p1125 p1125) p1125) (node (node (node p1133 p1133) p1133) p1134))) (node (node p1125 (node (node (node p1133 p1133) p1133) p1134)) p1127)) p1134 := by
          intro h
          obtain ⟨p1141, p1142, p1143, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn39 : ¬ c2 (node (node (node (node (node (node p1125 p1125) p1125) (node (node (node p1133 p1133) p1133) p1134)) (node (node (node p1125 p1125) p1125) (node (node (node p1133 p1133) p1133) p1134))) (node (node (node p1125 p1125) p1125) (node (node (node p1133 p1133) p1133) p1134))) (node (node p1125 (node (node (node p1133 p1133) p1133) p1134)) p1127)) p1134 := by
          intro h
          obtain ⟨p1144, p1145, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn40 : ¬ c3 (node (node (node (node (node (node p1125 p1125) p1125) (node (node (node p1133 p1133) p1133) p1134)) (node (node (node p1125 p1125) p1125) (node (node (node p1133 p1133) p1133) p1134))) (node (node (node p1125 p1125) p1125) (node (node (node p1133 p1133) p1133) p1134))) (node (node p1125 (node (node (node p1133 p1133) p1133) p1134)) p1127)) p1134 := by
          intro h
          obtain ⟨p1146, p1147, p1148, p1149, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn41 : ¬ c4 (node (node (node (node (node (node p1125 p1125) p1125) (node (node (node p1133 p1133) p1133) p1134)) (node (node (node p1125 p1125) p1125) (node (node (node p1133 p1133) p1133) p1134))) (node (node (node p1125 p1125) p1125) (node (node (node p1133 p1133) p1133) p1134))) (node (node p1125 (node (node (node p1133 p1133) p1133) p1134)) p1127)) p1134 := by
          intro h
          obtain ⟨p1150, p1151, p1152, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hy42 : c5 (node (node (node (node (node (node p1125 p1125) p1125) (node (node (node p1133 p1133) p1133) p1134)) (node (node (node p1125 p1125) p1125) (node (node (node p1133 p1133) p1133) p1134))) (node (node (node p1125 p1125) p1125) (node (node (node p1133 p1133) p1133) p1134))) (node (node p1125 (node (node (node p1133 p1133) p1133) p1134)) p1127)) p1134 := c5_intro p1125 p1133 p1134 (node (node p1125 (node (node (node p1133 p1133) p1133) p1134)) p1127)
        rw [op_c5 hn38 hn39 hn40 hn41 hy42]
        show (node (node p1125 (node (node (node p1133 p1133) p1133) p1134)) p1127) = (node (node p1125 (node (node (node p1133 p1133) p1133) p1134)) p1127)
        rfl
      · by_cases hm43 : c2 p1126 v2
        · obtain ⟨p1157, p1158, ea43, eb43⟩ := c2_elim hm43
          have e43_0 : (node (node (node (node (node p1157 p1157) p1157) (node (node p1157 p1157) p1157)) (node (node p1157 p1157) p1157)) v2) = p1126 := by grind
          subst e43_0
          have e43_1 : v2 = p1158 := by grind
          subst e43_1
          rw [op_c2 hm37 hm43]
          show (node (node p1125 (node (node (node (node (node p1157 p1157) p1157) (node (node p1157 p1157) p1157)) (node (node p1157 p1157) p1157)) v2)) p1127) = (op (node (node (node (node (node (node p1125 p1125) p1125) (node (node (node (node (node p1157 p1157) p1157) (node (node p1157 p1157) p1157)) (node (node p1157 p1157) p1157)) v2)) (node (node (node p1125 p1125) p1125) (node (node (node (node (node p1157 p1157) p1157) (node (node p1157 p1157) p1157)) (node (node p1157 p1157) p1157)) v2))) (node (node (node p1125 p1125) p1125) (node (node (node (node (node p1157 p1157) p1157) (node (node p1157 p1157) p1157)) (node (node p1157 p1157) p1157)) v2))) (node (node p1125 (node (node (node (node (node p1157 p1157) p1157) (node (node p1157 p1157) p1157)) (node (node p1157 p1157) p1157)) v2)) p1127)) v2)
          have hn44 : ¬ c1 (node (node (node (node (node (node p1125 p1125) p1125) (node (node (node (node (node p1157 p1157) p1157) (node (node p1157 p1157) p1157)) (node (node p1157 p1157) p1157)) v2)) (node (node (node p1125 p1125) p1125) (node (node (node (node (node p1157 p1157) p1157) (node (node p1157 p1157) p1157)) (node (node p1157 p1157) p1157)) v2))) (node (node (node p1125 p1125) p1125) (node (node (node (node (node p1157 p1157) p1157) (node (node p1157 p1157) p1157)) (node (node p1157 p1157) p1157)) v2))) (node (node p1125 (node (node (node (node (node p1157 p1157) p1157) (node (node p1157 p1157) p1157)) (node (node p1157 p1157) p1157)) v2)) p1127)) v2 := by
            intro h
            obtain ⟨p1166, p1167, p1168, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn45 : ¬ c2 (node (node (node (node (node (node p1125 p1125) p1125) (node (node (node (node (node p1157 p1157) p1157) (node (node p1157 p1157) p1157)) (node (node p1157 p1157) p1157)) v2)) (node (node (node p1125 p1125) p1125) (node (node (node (node (node p1157 p1157) p1157) (node (node p1157 p1157) p1157)) (node (node p1157 p1157) p1157)) v2))) (node (node (node p1125 p1125) p1125) (node (node (node (node (node p1157 p1157) p1157) (node (node p1157 p1157) p1157)) (node (node p1157 p1157) p1157)) v2))) (node (node p1125 (node (node (node (node (node p1157 p1157) p1157) (node (node p1157 p1157) p1157)) (node (node p1157 p1157) p1157)) v2)) p1127)) v2 := by
            intro h
            obtain ⟨p1169, p1170, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn46 : ¬ c3 (node (node (node (node (node (node p1125 p1125) p1125) (node (node (node (node (node p1157 p1157) p1157) (node (node p1157 p1157) p1157)) (node (node p1157 p1157) p1157)) v2)) (node (node (node p1125 p1125) p1125) (node (node (node (node (node p1157 p1157) p1157) (node (node p1157 p1157) p1157)) (node (node p1157 p1157) p1157)) v2))) (node (node (node p1125 p1125) p1125) (node (node (node (node (node p1157 p1157) p1157) (node (node p1157 p1157) p1157)) (node (node p1157 p1157) p1157)) v2))) (node (node p1125 (node (node (node (node (node p1157 p1157) p1157) (node (node p1157 p1157) p1157)) (node (node p1157 p1157) p1157)) v2)) p1127)) v2 := by
            intro h
            obtain ⟨p1171, p1172, p1173, p1174, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn47 : ¬ c4 (node (node (node (node (node (node p1125 p1125) p1125) (node (node (node (node (node p1157 p1157) p1157) (node (node p1157 p1157) p1157)) (node (node p1157 p1157) p1157)) v2)) (node (node (node p1125 p1125) p1125) (node (node (node (node (node p1157 p1157) p1157) (node (node p1157 p1157) p1157)) (node (node p1157 p1157) p1157)) v2))) (node (node (node p1125 p1125) p1125) (node (node (node (node (node p1157 p1157) p1157) (node (node p1157 p1157) p1157)) (node (node p1157 p1157) p1157)) v2))) (node (node p1125 (node (node (node (node (node p1157 p1157) p1157) (node (node p1157 p1157) p1157)) (node (node p1157 p1157) p1157)) v2)) p1127)) v2 := by
            intro h
            obtain ⟨p1175, p1176, p1177, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hy48 : c5 (node (node (node (node (node (node p1125 p1125) p1125) (node (node (node (node (node p1157 p1157) p1157) (node (node p1157 p1157) p1157)) (node (node p1157 p1157) p1157)) v2)) (node (node (node p1125 p1125) p1125) (node (node (node (node (node p1157 p1157) p1157) (node (node p1157 p1157) p1157)) (node (node p1157 p1157) p1157)) v2))) (node (node (node p1125 p1125) p1125) (node (node (node (node (node p1157 p1157) p1157) (node (node p1157 p1157) p1157)) (node (node p1157 p1157) p1157)) v2))) (node (node p1125 (node (node (node (node (node p1157 p1157) p1157) (node (node p1157 p1157) p1157)) (node (node p1157 p1157) p1157)) v2)) p1127)) v2 := c5_intro p1125 (node (node p1157 p1157) p1157) v2 (node (node p1125 (node (node (node (node (node p1157 p1157) p1157) (node (node p1157 p1157) p1157)) (node (node p1157 p1157) p1157)) v2)) p1127)
          rw [op_c5 hn44 hn45 hn46 hn47 hy48]
          show (node (node p1125 (node (node (node (node (node p1157 p1157) p1157) (node (node p1157 p1157) p1157)) (node (node p1157 p1157) p1157)) v2)) p1127) = (node (node p1125 (node (node (node (node (node p1157 p1157) p1157) (node (node p1157 p1157) p1157)) (node (node p1157 p1157) p1157)) v2)) p1127)
          rfl
        · by_cases hm49 : c3 p1126 v2
          · obtain ⟨p1182, p1183, p1184, p1185, ea49, eb49⟩ := c3_elim hm49
            have e49_0 : (node p1183 p1185) = v2 := by grind
            subst e49_0
            have e49_1 : (node (node (node (node (node (node p1182 p1182) p1182) p1183) (node (node (node p1182 p1182) p1182) p1183)) (node (node (node p1182 p1182) p1182) p1183)) p1184) = p1126 := by grind
            subst e49_1
            rw [op_c3 hm37 hm43 hm49]
            show (node (node p1125 (node (node (node (node (node (node p1182 p1182) p1182) p1183) (node (node (node p1182 p1182) p1182) p1183)) (node (node (node p1182 p1182) p1182) p1183)) p1184)) p1127) = (op (node (node (node (node (node (node p1125 p1125) p1125) (node (node (node (node (node (node p1182 p1182) p1182) p1183) (node (node (node p1182 p1182) p1182) p1183)) (node (node (node p1182 p1182) p1182) p1183)) p1184)) (node (node (node p1125 p1125) p1125) (node (node (node (node (node (node p1182 p1182) p1182) p1183) (node (node (node p1182 p1182) p1182) p1183)) (node (node (node p1182 p1182) p1182) p1183)) p1184))) (node (node (node p1125 p1125) p1125) (node (node (node (node (node (node p1182 p1182) p1182) p1183) (node (node (node p1182 p1182) p1182) p1183)) (node (node (node p1182 p1182) p1182) p1183)) p1184))) (node (node p1125 (node (node (node (node (node (node p1182 p1182) p1182) p1183) (node (node (node p1182 p1182) p1182) p1183)) (node (node (node p1182 p1182) p1182) p1183)) p1184)) p1127)) p1184)
            have hn50 : ¬ c1 (node (node (node (node (node (node p1125 p1125) p1125) (node (node (node (node (node (node p1182 p1182) p1182) p1183) (node (node (node p1182 p1182) p1182) p1183)) (node (node (node p1182 p1182) p1182) p1183)) p1184)) (node (node (node p1125 p1125) p1125) (node (node (node (node (node (node p1182 p1182) p1182) p1183) (node (node (node p1182 p1182) p1182) p1183)) (node (node (node p1182 p1182) p1182) p1183)) p1184))) (node (node (node p1125 p1125) p1125) (node (node (node (node (node (node p1182 p1182) p1182) p1183) (node (node (node p1182 p1182) p1182) p1183)) (node (node (node p1182 p1182) p1182) p1183)) p1184))) (node (node p1125 (node (node (node (node (node (node p1182 p1182) p1182) p1183) (node (node (node p1182 p1182) p1182) p1183)) (node (node (node p1182 p1182) p1182) p1183)) p1184)) p1127)) p1184 := by
              intro h
              obtain ⟨p1197, p1198, p1199, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn51 : ¬ c2 (node (node (node (node (node (node p1125 p1125) p1125) (node (node (node (node (node (node p1182 p1182) p1182) p1183) (node (node (node p1182 p1182) p1182) p1183)) (node (node (node p1182 p1182) p1182) p1183)) p1184)) (node (node (node p1125 p1125) p1125) (node (node (node (node (node (node p1182 p1182) p1182) p1183) (node (node (node p1182 p1182) p1182) p1183)) (node (node (node p1182 p1182) p1182) p1183)) p1184))) (node (node (node p1125 p1125) p1125) (node (node (node (node (node (node p1182 p1182) p1182) p1183) (node (node (node p1182 p1182) p1182) p1183)) (node (node (node p1182 p1182) p1182) p1183)) p1184))) (node (node p1125 (node (node (node (node (node (node p1182 p1182) p1182) p1183) (node (node (node p1182 p1182) p1182) p1183)) (node (node (node p1182 p1182) p1182) p1183)) p1184)) p1127)) p1184 := by
              intro h
              obtain ⟨p1200, p1201, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn52 : ¬ c3 (node (node (node (node (node (node p1125 p1125) p1125) (node (node (node (node (node (node p1182 p1182) p1182) p1183) (node (node (node p1182 p1182) p1182) p1183)) (node (node (node p1182 p1182) p1182) p1183)) p1184)) (node (node (node p1125 p1125) p1125) (node (node (node (node (node (node p1182 p1182) p1182) p1183) (node (node (node p1182 p1182) p1182) p1183)) (node (node (node p1182 p1182) p1182) p1183)) p1184))) (node (node (node p1125 p1125) p1125) (node (node (node (node (node (node p1182 p1182) p1182) p1183) (node (node (node p1182 p1182) p1182) p1183)) (node (node (node p1182 p1182) p1182) p1183)) p1184))) (node (node p1125 (node (node (node (node (node (node p1182 p1182) p1182) p1183) (node (node (node p1182 p1182) p1182) p1183)) (node (node (node p1182 p1182) p1182) p1183)) p1184)) p1127)) p1184 := by
              intro h
              obtain ⟨p1202, p1203, p1204, p1205, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn53 : ¬ c4 (node (node (node (node (node (node p1125 p1125) p1125) (node (node (node (node (node (node p1182 p1182) p1182) p1183) (node (node (node p1182 p1182) p1182) p1183)) (node (node (node p1182 p1182) p1182) p1183)) p1184)) (node (node (node p1125 p1125) p1125) (node (node (node (node (node (node p1182 p1182) p1182) p1183) (node (node (node p1182 p1182) p1182) p1183)) (node (node (node p1182 p1182) p1182) p1183)) p1184))) (node (node (node p1125 p1125) p1125) (node (node (node (node (node (node p1182 p1182) p1182) p1183) (node (node (node p1182 p1182) p1182) p1183)) (node (node (node p1182 p1182) p1182) p1183)) p1184))) (node (node p1125 (node (node (node (node (node (node p1182 p1182) p1182) p1183) (node (node (node p1182 p1182) p1182) p1183)) (node (node (node p1182 p1182) p1182) p1183)) p1184)) p1127)) p1184 := by
              intro h
              obtain ⟨p1206, p1207, p1208, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hy54 : c5 (node (node (node (node (node (node p1125 p1125) p1125) (node (node (node (node (node (node p1182 p1182) p1182) p1183) (node (node (node p1182 p1182) p1182) p1183)) (node (node (node p1182 p1182) p1182) p1183)) p1184)) (node (node (node p1125 p1125) p1125) (node (node (node (node (node (node p1182 p1182) p1182) p1183) (node (node (node p1182 p1182) p1182) p1183)) (node (node (node p1182 p1182) p1182) p1183)) p1184))) (node (node (node p1125 p1125) p1125) (node (node (node (node (node (node p1182 p1182) p1182) p1183) (node (node (node p1182 p1182) p1182) p1183)) (node (node (node p1182 p1182) p1182) p1183)) p1184))) (node (node p1125 (node (node (node (node (node (node p1182 p1182) p1182) p1183) (node (node (node p1182 p1182) p1182) p1183)) (node (node (node p1182 p1182) p1182) p1183)) p1184)) p1127)) p1184 := c5_intro p1125 (node (node (node p1182 p1182) p1182) p1183) p1184 (node (node p1125 (node (node (node (node (node (node p1182 p1182) p1182) p1183) (node (node (node p1182 p1182) p1182) p1183)) (node (node (node p1182 p1182) p1182) p1183)) p1184)) p1127)
            rw [op_c5 hn50 hn51 hn52 hn53 hy54]
            show (node (node p1125 (node (node (node (node (node (node p1182 p1182) p1182) p1183) (node (node (node p1182 p1182) p1182) p1183)) (node (node (node p1182 p1182) p1182) p1183)) p1184)) p1127) = (node (node p1125 (node (node (node (node (node (node p1182 p1182) p1182) p1183) (node (node (node p1182 p1182) p1182) p1183)) (node (node (node p1182 p1182) p1182) p1183)) p1184)) p1127)
            rfl
          · by_cases hm55 : c4 p1126 v2
            · obtain ⟨p1213, p1214, p1215, ea55, eb55⟩ := c4_elim hm55
              have e55_0 : (node (node (node (node (node (node p1213 p1213) p1213) (node (node p1213 p1213) p1213)) (node (node p1213 p1213) p1213)) p1214) p1215) = v2 := by grind
              subst e55_0
              have e55_1 : (node (node (node (node (node p1213 p1213) p1213) (node (node p1213 p1213) p1213)) (node (node p1213 p1213) p1213)) p1214) = p1126 := by grind
              subst e55_1
              rw [op_c4 hm37 hm43 hm49 hm55]
              show (node (node p1125 (node (node (node (node (node p1213 p1213) p1213) (node (node p1213 p1213) p1213)) (node (node p1213 p1213) p1213)) p1214)) p1127) = (op (node (node (node (node (node (node p1125 p1125) p1125) (node (node (node (node (node p1213 p1213) p1213) (node (node p1213 p1213) p1213)) (node (node p1213 p1213) p1213)) p1214)) (node (node (node p1125 p1125) p1125) (node (node (node (node (node p1213 p1213) p1213) (node (node p1213 p1213) p1213)) (node (node p1213 p1213) p1213)) p1214))) (node (node (node p1125 p1125) p1125) (node (node (node (node (node p1213 p1213) p1213) (node (node p1213 p1213) p1213)) (node (node p1213 p1213) p1213)) p1214))) (node (node p1125 (node (node (node (node (node p1213 p1213) p1213) (node (node p1213 p1213) p1213)) (node (node p1213 p1213) p1213)) p1214)) p1127)) p1214)
              have hn56 : ¬ c1 (node (node (node (node (node (node p1125 p1125) p1125) (node (node (node (node (node p1213 p1213) p1213) (node (node p1213 p1213) p1213)) (node (node p1213 p1213) p1213)) p1214)) (node (node (node p1125 p1125) p1125) (node (node (node (node (node p1213 p1213) p1213) (node (node p1213 p1213) p1213)) (node (node p1213 p1213) p1213)) p1214))) (node (node (node p1125 p1125) p1125) (node (node (node (node (node p1213 p1213) p1213) (node (node p1213 p1213) p1213)) (node (node p1213 p1213) p1213)) p1214))) (node (node p1125 (node (node (node (node (node p1213 p1213) p1213) (node (node p1213 p1213) p1213)) (node (node p1213 p1213) p1213)) p1214)) p1127)) p1214 := by
                intro h
                obtain ⟨p1230, p1231, p1232, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn57 : ¬ c2 (node (node (node (node (node (node p1125 p1125) p1125) (node (node (node (node (node p1213 p1213) p1213) (node (node p1213 p1213) p1213)) (node (node p1213 p1213) p1213)) p1214)) (node (node (node p1125 p1125) p1125) (node (node (node (node (node p1213 p1213) p1213) (node (node p1213 p1213) p1213)) (node (node p1213 p1213) p1213)) p1214))) (node (node (node p1125 p1125) p1125) (node (node (node (node (node p1213 p1213) p1213) (node (node p1213 p1213) p1213)) (node (node p1213 p1213) p1213)) p1214))) (node (node p1125 (node (node (node (node (node p1213 p1213) p1213) (node (node p1213 p1213) p1213)) (node (node p1213 p1213) p1213)) p1214)) p1127)) p1214 := by
                intro h
                obtain ⟨p1233, p1234, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn58 : ¬ c3 (node (node (node (node (node (node p1125 p1125) p1125) (node (node (node (node (node p1213 p1213) p1213) (node (node p1213 p1213) p1213)) (node (node p1213 p1213) p1213)) p1214)) (node (node (node p1125 p1125) p1125) (node (node (node (node (node p1213 p1213) p1213) (node (node p1213 p1213) p1213)) (node (node p1213 p1213) p1213)) p1214))) (node (node (node p1125 p1125) p1125) (node (node (node (node (node p1213 p1213) p1213) (node (node p1213 p1213) p1213)) (node (node p1213 p1213) p1213)) p1214))) (node (node p1125 (node (node (node (node (node p1213 p1213) p1213) (node (node p1213 p1213) p1213)) (node (node p1213 p1213) p1213)) p1214)) p1127)) p1214 := by
                intro h
                obtain ⟨p1235, p1236, p1237, p1238, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn59 : ¬ c4 (node (node (node (node (node (node p1125 p1125) p1125) (node (node (node (node (node p1213 p1213) p1213) (node (node p1213 p1213) p1213)) (node (node p1213 p1213) p1213)) p1214)) (node (node (node p1125 p1125) p1125) (node (node (node (node (node p1213 p1213) p1213) (node (node p1213 p1213) p1213)) (node (node p1213 p1213) p1213)) p1214))) (node (node (node p1125 p1125) p1125) (node (node (node (node (node p1213 p1213) p1213) (node (node p1213 p1213) p1213)) (node (node p1213 p1213) p1213)) p1214))) (node (node p1125 (node (node (node (node (node p1213 p1213) p1213) (node (node p1213 p1213) p1213)) (node (node p1213 p1213) p1213)) p1214)) p1127)) p1214 := by
                intro h
                obtain ⟨p1239, p1240, p1241, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hy60 : c5 (node (node (node (node (node (node p1125 p1125) p1125) (node (node (node (node (node p1213 p1213) p1213) (node (node p1213 p1213) p1213)) (node (node p1213 p1213) p1213)) p1214)) (node (node (node p1125 p1125) p1125) (node (node (node (node (node p1213 p1213) p1213) (node (node p1213 p1213) p1213)) (node (node p1213 p1213) p1213)) p1214))) (node (node (node p1125 p1125) p1125) (node (node (node (node (node p1213 p1213) p1213) (node (node p1213 p1213) p1213)) (node (node p1213 p1213) p1213)) p1214))) (node (node p1125 (node (node (node (node (node p1213 p1213) p1213) (node (node p1213 p1213) p1213)) (node (node p1213 p1213) p1213)) p1214)) p1127)) p1214 := c5_intro p1125 (node (node p1213 p1213) p1213) p1214 (node (node p1125 (node (node (node (node (node p1213 p1213) p1213) (node (node p1213 p1213) p1213)) (node (node p1213 p1213) p1213)) p1214)) p1127)
              rw [op_c5 hn56 hn57 hn58 hn59 hy60]
              show (node (node p1125 (node (node (node (node (node p1213 p1213) p1213) (node (node p1213 p1213) p1213)) (node (node p1213 p1213) p1213)) p1214)) p1127) = (node (node p1125 (node (node (node (node (node p1213 p1213) p1213) (node (node p1213 p1213) p1213)) (node (node p1213 p1213) p1213)) p1214)) p1127)
              rfl
            · by_cases hm61 : c5 p1126 v2
              · obtain ⟨p1246, p1247, p1248, p1249, ea61, eb61⟩ := c5_elim hm61
                have e61_0 : (node (node (node (node (node (node p1246 p1246) p1246) (node (node (node p1247 p1247) p1247) v2)) (node (node (node p1246 p1246) p1246) (node (node (node p1247 p1247) p1247) v2))) (node (node (node p1246 p1246) p1246) (node (node (node p1247 p1247) p1247) v2))) p1249) = p1126 := by grind
                subst e61_0
                have e61_1 : v2 = p1248 := by grind
                subst e61_1
                rw [op_c5 hm37 hm43 hm49 hm55 hm61]
                show (node (node p1125 (node (node (node (node (node (node p1246 p1246) p1246) (node (node (node p1247 p1247) p1247) v2)) (node (node (node p1246 p1246) p1246) (node (node (node p1247 p1247) p1247) v2))) (node (node (node p1246 p1246) p1246) (node (node (node p1247 p1247) p1247) v2))) p1249)) p1127) = (op (node (node (node (node (node (node p1125 p1125) p1125) (node (node (node (node (node (node p1246 p1246) p1246) (node (node (node p1247 p1247) p1247) v2)) (node (node (node p1246 p1246) p1246) (node (node (node p1247 p1247) p1247) v2))) (node (node (node p1246 p1246) p1246) (node (node (node p1247 p1247) p1247) v2))) p1249)) (node (node (node p1125 p1125) p1125) (node (node (node (node (node (node p1246 p1246) p1246) (node (node (node p1247 p1247) p1247) v2)) (node (node (node p1246 p1246) p1246) (node (node (node p1247 p1247) p1247) v2))) (node (node (node p1246 p1246) p1246) (node (node (node p1247 p1247) p1247) v2))) p1249))) (node (node (node p1125 p1125) p1125) (node (node (node (node (node (node p1246 p1246) p1246) (node (node (node p1247 p1247) p1247) v2)) (node (node (node p1246 p1246) p1246) (node (node (node p1247 p1247) p1247) v2))) (node (node (node p1246 p1246) p1246) (node (node (node p1247 p1247) p1247) v2))) p1249))) (node (node p1125 (node (node (node (node (node (node p1246 p1246) p1246) (node (node (node p1247 p1247) p1247) v2)) (node (node (node p1246 p1246) p1246) (node (node (node p1247 p1247) p1247) v2))) (node (node (node p1246 p1246) p1246) (node (node (node p1247 p1247) p1247) v2))) p1249)) p1127)) p1249)
                have hn62 : ¬ c1 (node (node (node (node (node (node p1125 p1125) p1125) (node (node (node (node (node (node p1246 p1246) p1246) (node (node (node p1247 p1247) p1247) v2)) (node (node (node p1246 p1246) p1246) (node (node (node p1247 p1247) p1247) v2))) (node (node (node p1246 p1246) p1246) (node (node (node p1247 p1247) p1247) v2))) p1249)) (node (node (node p1125 p1125) p1125) (node (node (node (node (node (node p1246 p1246) p1246) (node (node (node p1247 p1247) p1247) v2)) (node (node (node p1246 p1246) p1246) (node (node (node p1247 p1247) p1247) v2))) (node (node (node p1246 p1246) p1246) (node (node (node p1247 p1247) p1247) v2))) p1249))) (node (node (node p1125 p1125) p1125) (node (node (node (node (node (node p1246 p1246) p1246) (node (node (node p1247 p1247) p1247) v2)) (node (node (node p1246 p1246) p1246) (node (node (node p1247 p1247) p1247) v2))) (node (node (node p1246 p1246) p1246) (node (node (node p1247 p1247) p1247) v2))) p1249))) (node (node p1125 (node (node (node (node (node (node p1246 p1246) p1246) (node (node (node p1247 p1247) p1247) v2)) (node (node (node p1246 p1246) p1246) (node (node (node p1247 p1247) p1247) v2))) (node (node (node p1246 p1246) p1246) (node (node (node p1247 p1247) p1247) v2))) p1249)) p1127)) p1249 := by
                  intro h
                  obtain ⟨p1268, p1269, p1270, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn63 : ¬ c2 (node (node (node (node (node (node p1125 p1125) p1125) (node (node (node (node (node (node p1246 p1246) p1246) (node (node (node p1247 p1247) p1247) v2)) (node (node (node p1246 p1246) p1246) (node (node (node p1247 p1247) p1247) v2))) (node (node (node p1246 p1246) p1246) (node (node (node p1247 p1247) p1247) v2))) p1249)) (node (node (node p1125 p1125) p1125) (node (node (node (node (node (node p1246 p1246) p1246) (node (node (node p1247 p1247) p1247) v2)) (node (node (node p1246 p1246) p1246) (node (node (node p1247 p1247) p1247) v2))) (node (node (node p1246 p1246) p1246) (node (node (node p1247 p1247) p1247) v2))) p1249))) (node (node (node p1125 p1125) p1125) (node (node (node (node (node (node p1246 p1246) p1246) (node (node (node p1247 p1247) p1247) v2)) (node (node (node p1246 p1246) p1246) (node (node (node p1247 p1247) p1247) v2))) (node (node (node p1246 p1246) p1246) (node (node (node p1247 p1247) p1247) v2))) p1249))) (node (node p1125 (node (node (node (node (node (node p1246 p1246) p1246) (node (node (node p1247 p1247) p1247) v2)) (node (node (node p1246 p1246) p1246) (node (node (node p1247 p1247) p1247) v2))) (node (node (node p1246 p1246) p1246) (node (node (node p1247 p1247) p1247) v2))) p1249)) p1127)) p1249 := by
                  intro h
                  obtain ⟨p1271, p1272, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn64 : ¬ c3 (node (node (node (node (node (node p1125 p1125) p1125) (node (node (node (node (node (node p1246 p1246) p1246) (node (node (node p1247 p1247) p1247) v2)) (node (node (node p1246 p1246) p1246) (node (node (node p1247 p1247) p1247) v2))) (node (node (node p1246 p1246) p1246) (node (node (node p1247 p1247) p1247) v2))) p1249)) (node (node (node p1125 p1125) p1125) (node (node (node (node (node (node p1246 p1246) p1246) (node (node (node p1247 p1247) p1247) v2)) (node (node (node p1246 p1246) p1246) (node (node (node p1247 p1247) p1247) v2))) (node (node (node p1246 p1246) p1246) (node (node (node p1247 p1247) p1247) v2))) p1249))) (node (node (node p1125 p1125) p1125) (node (node (node (node (node (node p1246 p1246) p1246) (node (node (node p1247 p1247) p1247) v2)) (node (node (node p1246 p1246) p1246) (node (node (node p1247 p1247) p1247) v2))) (node (node (node p1246 p1246) p1246) (node (node (node p1247 p1247) p1247) v2))) p1249))) (node (node p1125 (node (node (node (node (node (node p1246 p1246) p1246) (node (node (node p1247 p1247) p1247) v2)) (node (node (node p1246 p1246) p1246) (node (node (node p1247 p1247) p1247) v2))) (node (node (node p1246 p1246) p1246) (node (node (node p1247 p1247) p1247) v2))) p1249)) p1127)) p1249 := by
                  intro h
                  obtain ⟨p1273, p1274, p1275, p1276, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn65 : ¬ c4 (node (node (node (node (node (node p1125 p1125) p1125) (node (node (node (node (node (node p1246 p1246) p1246) (node (node (node p1247 p1247) p1247) v2)) (node (node (node p1246 p1246) p1246) (node (node (node p1247 p1247) p1247) v2))) (node (node (node p1246 p1246) p1246) (node (node (node p1247 p1247) p1247) v2))) p1249)) (node (node (node p1125 p1125) p1125) (node (node (node (node (node (node p1246 p1246) p1246) (node (node (node p1247 p1247) p1247) v2)) (node (node (node p1246 p1246) p1246) (node (node (node p1247 p1247) p1247) v2))) (node (node (node p1246 p1246) p1246) (node (node (node p1247 p1247) p1247) v2))) p1249))) (node (node (node p1125 p1125) p1125) (node (node (node (node (node (node p1246 p1246) p1246) (node (node (node p1247 p1247) p1247) v2)) (node (node (node p1246 p1246) p1246) (node (node (node p1247 p1247) p1247) v2))) (node (node (node p1246 p1246) p1246) (node (node (node p1247 p1247) p1247) v2))) p1249))) (node (node p1125 (node (node (node (node (node (node p1246 p1246) p1246) (node (node (node p1247 p1247) p1247) v2)) (node (node (node p1246 p1246) p1246) (node (node (node p1247 p1247) p1247) v2))) (node (node (node p1246 p1246) p1246) (node (node (node p1247 p1247) p1247) v2))) p1249)) p1127)) p1249 := by
                  intro h
                  obtain ⟨p1277, p1278, p1279, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hy66 : c5 (node (node (node (node (node (node p1125 p1125) p1125) (node (node (node (node (node (node p1246 p1246) p1246) (node (node (node p1247 p1247) p1247) v2)) (node (node (node p1246 p1246) p1246) (node (node (node p1247 p1247) p1247) v2))) (node (node (node p1246 p1246) p1246) (node (node (node p1247 p1247) p1247) v2))) p1249)) (node (node (node p1125 p1125) p1125) (node (node (node (node (node (node p1246 p1246) p1246) (node (node (node p1247 p1247) p1247) v2)) (node (node (node p1246 p1246) p1246) (node (node (node p1247 p1247) p1247) v2))) (node (node (node p1246 p1246) p1246) (node (node (node p1247 p1247) p1247) v2))) p1249))) (node (node (node p1125 p1125) p1125) (node (node (node (node (node (node p1246 p1246) p1246) (node (node (node p1247 p1247) p1247) v2)) (node (node (node p1246 p1246) p1246) (node (node (node p1247 p1247) p1247) v2))) (node (node (node p1246 p1246) p1246) (node (node (node p1247 p1247) p1247) v2))) p1249))) (node (node p1125 (node (node (node (node (node (node p1246 p1246) p1246) (node (node (node p1247 p1247) p1247) v2)) (node (node (node p1246 p1246) p1246) (node (node (node p1247 p1247) p1247) v2))) (node (node (node p1246 p1246) p1246) (node (node (node p1247 p1247) p1247) v2))) p1249)) p1127)) p1249 := c5_intro p1125 (node (node (node p1246 p1246) p1246) (node (node (node p1247 p1247) p1247) v2)) p1249 (node (node p1125 (node (node (node (node (node (node p1246 p1246) p1246) (node (node (node p1247 p1247) p1247) v2)) (node (node (node p1246 p1246) p1246) (node (node (node p1247 p1247) p1247) v2))) (node (node (node p1246 p1246) p1246) (node (node (node p1247 p1247) p1247) v2))) p1249)) p1127)
                rw [op_c5 hn62 hn63 hn64 hn65 hy66]
                show (node (node p1125 (node (node (node (node (node (node p1246 p1246) p1246) (node (node (node p1247 p1247) p1247) v2)) (node (node (node p1246 p1246) p1246) (node (node (node p1247 p1247) p1247) v2))) (node (node (node p1246 p1246) p1246) (node (node (node p1247 p1247) p1247) v2))) p1249)) p1127) = (node (node p1125 (node (node (node (node (node (node p1246 p1246) p1246) (node (node (node p1247 p1247) p1247) v2)) (node (node (node p1246 p1246) p1246) (node (node (node p1247 p1247) p1247) v2))) (node (node (node p1246 p1246) p1246) (node (node (node p1247 p1247) p1247) v2))) p1249)) p1127)
                rfl
              · rw [op_free hm37 hm43 hm49 hm55 hm61]
                show (node (node p1125 p1126) p1127) = (op (node (node (node (node (node (node p1125 p1125) p1125) p1126) (node (node (node p1125 p1125) p1125) p1126)) (node (node (node p1125 p1125) p1125) p1126)) (node (node p1125 p1126) p1127)) (node p1126 v2))
                have hn67 : ¬ c1 (node (node (node (node (node (node p1125 p1125) p1125) p1126) (node (node (node p1125 p1125) p1125) p1126)) (node (node (node p1125 p1125) p1125) p1126)) (node (node p1125 p1126) p1127)) (node p1126 v2) := by
                  intro h
                  obtain ⟨p1284, p1285, p1286, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn68 : ¬ c2 (node (node (node (node (node (node p1125 p1125) p1125) p1126) (node (node (node p1125 p1125) p1125) p1126)) (node (node (node p1125 p1125) p1125) p1126)) (node (node p1125 p1126) p1127)) (node p1126 v2) := by
                  intro h
                  obtain ⟨p1287, p1288, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hy69 : c3 (node (node (node (node (node (node p1125 p1125) p1125) p1126) (node (node (node p1125 p1125) p1125) p1126)) (node (node (node p1125 p1125) p1125) p1126)) (node (node p1125 p1126) p1127)) (node p1126 v2) := c3_intro p1125 p1126 (node (node p1125 p1126) p1127) v2
                rw [op_c3 hn67 hn68 hy69]
                show (node (node p1125 p1126) p1127) = (node (node p1125 p1126) p1127)
                rfl
    · by_cases hm70 : c2 v1 v0
      · obtain ⟨p1293, p1294, ea70, eb70⟩ := c2_elim hm70
        have e70_0 : (node (node (node (node (node p1293 p1293) p1293) (node (node p1293 p1293) p1293)) (node (node p1293 p1293) p1293)) v0) = v1 := by grind
        subst e70_0
        have e70_1 : v0 = p1294 := by grind
        subst e70_1
        rw [op_c2 hm36 hm70]
        show v0 = (op (node (node (node (node (node (node (node (node p1293 p1293) p1293) (node (node p1293 p1293) p1293)) (node (node p1293 p1293) p1293)) v0) (node (node (node (node (node p1293 p1293) p1293) (node (node p1293 p1293) p1293)) (node (node p1293 p1293) p1293)) v0)) (node (node (node (node (node p1293 p1293) p1293) (node (node p1293 p1293) p1293)) (node (node p1293 p1293) p1293)) v0)) v0) (op v0 v2))
        by_cases hm71 : c1 v0 v2
        · obtain ⟨p1302, p1303, p1304, ea71, eb71⟩ := c1_elim hm71
          have e71_0 : (node (node (node p1302 p1302) p1302) p1303) = v0 := by grind
          subst e71_0
          have e71_1 : (node (node p1302 p1303) p1304) = v2 := by grind
          subst e71_1
          rw [op_c1 hm71]
          show (node (node (node p1302 p1302) p1302) p1303) = (op (node (node (node (node (node (node (node (node p1293 p1293) p1293) (node (node p1293 p1293) p1293)) (node (node p1293 p1293) p1293)) (node (node (node p1302 p1302) p1302) p1303)) (node (node (node (node (node p1293 p1293) p1293) (node (node p1293 p1293) p1293)) (node (node p1293 p1293) p1293)) (node (node (node p1302 p1302) p1302) p1303))) (node (node (node (node (node p1293 p1293) p1293) (node (node p1293 p1293) p1293)) (node (node p1293 p1293) p1293)) (node (node (node p1302 p1302) p1302) p1303))) (node (node (node p1302 p1302) p1302) p1303)) p1303)
          have hn72 : ¬ c1 (node (node (node (node (node (node (node (node p1293 p1293) p1293) (node (node p1293 p1293) p1293)) (node (node p1293 p1293) p1293)) (node (node (node p1302 p1302) p1302) p1303)) (node (node (node (node (node p1293 p1293) p1293) (node (node p1293 p1293) p1293)) (node (node p1293 p1293) p1293)) (node (node (node p1302 p1302) p1302) p1303))) (node (node (node (node (node p1293 p1293) p1293) (node (node p1293 p1293) p1293)) (node (node p1293 p1293) p1293)) (node (node (node p1302 p1302) p1302) p1303))) (node (node (node p1302 p1302) p1302) p1303)) p1303 := by
            intro h
            obtain ⟨p1313, p1314, p1315, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn73 : ¬ c2 (node (node (node (node (node (node (node (node p1293 p1293) p1293) (node (node p1293 p1293) p1293)) (node (node p1293 p1293) p1293)) (node (node (node p1302 p1302) p1302) p1303)) (node (node (node (node (node p1293 p1293) p1293) (node (node p1293 p1293) p1293)) (node (node p1293 p1293) p1293)) (node (node (node p1302 p1302) p1302) p1303))) (node (node (node (node (node p1293 p1293) p1293) (node (node p1293 p1293) p1293)) (node (node p1293 p1293) p1293)) (node (node (node p1302 p1302) p1302) p1303))) (node (node (node p1302 p1302) p1302) p1303)) p1303 := by
            intro h
            obtain ⟨p1316, p1317, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn74 : ¬ c3 (node (node (node (node (node (node (node (node p1293 p1293) p1293) (node (node p1293 p1293) p1293)) (node (node p1293 p1293) p1293)) (node (node (node p1302 p1302) p1302) p1303)) (node (node (node (node (node p1293 p1293) p1293) (node (node p1293 p1293) p1293)) (node (node p1293 p1293) p1293)) (node (node (node p1302 p1302) p1302) p1303))) (node (node (node (node (node p1293 p1293) p1293) (node (node p1293 p1293) p1293)) (node (node p1293 p1293) p1293)) (node (node (node p1302 p1302) p1302) p1303))) (node (node (node p1302 p1302) p1302) p1303)) p1303 := by
            intro h
            obtain ⟨p1318, p1319, p1320, p1321, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn75 : ¬ c4 (node (node (node (node (node (node (node (node p1293 p1293) p1293) (node (node p1293 p1293) p1293)) (node (node p1293 p1293) p1293)) (node (node (node p1302 p1302) p1302) p1303)) (node (node (node (node (node p1293 p1293) p1293) (node (node p1293 p1293) p1293)) (node (node p1293 p1293) p1293)) (node (node (node p1302 p1302) p1302) p1303))) (node (node (node (node (node p1293 p1293) p1293) (node (node p1293 p1293) p1293)) (node (node p1293 p1293) p1293)) (node (node (node p1302 p1302) p1302) p1303))) (node (node (node p1302 p1302) p1302) p1303)) p1303 := by
            intro h
            obtain ⟨p1322, p1323, p1324, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hy76 : c5 (node (node (node (node (node (node (node (node p1293 p1293) p1293) (node (node p1293 p1293) p1293)) (node (node p1293 p1293) p1293)) (node (node (node p1302 p1302) p1302) p1303)) (node (node (node (node (node p1293 p1293) p1293) (node (node p1293 p1293) p1293)) (node (node p1293 p1293) p1293)) (node (node (node p1302 p1302) p1302) p1303))) (node (node (node (node (node p1293 p1293) p1293) (node (node p1293 p1293) p1293)) (node (node p1293 p1293) p1293)) (node (node (node p1302 p1302) p1302) p1303))) (node (node (node p1302 p1302) p1302) p1303)) p1303 := c5_intro (node (node p1293 p1293) p1293) p1302 p1303 (node (node (node p1302 p1302) p1302) p1303)
          rw [op_c5 hn72 hn73 hn74 hn75 hy76]
          show (node (node (node p1302 p1302) p1302) p1303) = (node (node (node p1302 p1302) p1302) p1303)
          rfl
        · by_cases hm77 : c2 v0 v2
          · obtain ⟨p1329, p1330, ea77, eb77⟩ := c2_elim hm77
            have e77_0 : (node (node (node (node (node p1329 p1329) p1329) (node (node p1329 p1329) p1329)) (node (node p1329 p1329) p1329)) v2) = v0 := by grind
            subst e77_0
            have e77_1 : v2 = p1330 := by grind
            subst e77_1
            rw [op_c2 hm71 hm77]
            show (node (node (node (node (node p1329 p1329) p1329) (node (node p1329 p1329) p1329)) (node (node p1329 p1329) p1329)) v2) = (op (node (node (node (node (node (node (node (node p1293 p1293) p1293) (node (node p1293 p1293) p1293)) (node (node p1293 p1293) p1293)) (node (node (node (node (node p1329 p1329) p1329) (node (node p1329 p1329) p1329)) (node (node p1329 p1329) p1329)) v2)) (node (node (node (node (node p1293 p1293) p1293) (node (node p1293 p1293) p1293)) (node (node p1293 p1293) p1293)) (node (node (node (node (node p1329 p1329) p1329) (node (node p1329 p1329) p1329)) (node (node p1329 p1329) p1329)) v2))) (node (node (node (node (node p1293 p1293) p1293) (node (node p1293 p1293) p1293)) (node (node p1293 p1293) p1293)) (node (node (node (node (node p1329 p1329) p1329) (node (node p1329 p1329) p1329)) (node (node p1329 p1329) p1329)) v2))) (node (node (node (node (node p1329 p1329) p1329) (node (node p1329 p1329) p1329)) (node (node p1329 p1329) p1329)) v2)) v2)
            have hn78 : ¬ c1 (node (node (node (node (node (node (node (node p1293 p1293) p1293) (node (node p1293 p1293) p1293)) (node (node p1293 p1293) p1293)) (node (node (node (node (node p1329 p1329) p1329) (node (node p1329 p1329) p1329)) (node (node p1329 p1329) p1329)) v2)) (node (node (node (node (node p1293 p1293) p1293) (node (node p1293 p1293) p1293)) (node (node p1293 p1293) p1293)) (node (node (node (node (node p1329 p1329) p1329) (node (node p1329 p1329) p1329)) (node (node p1329 p1329) p1329)) v2))) (node (node (node (node (node p1293 p1293) p1293) (node (node p1293 p1293) p1293)) (node (node p1293 p1293) p1293)) (node (node (node (node (node p1329 p1329) p1329) (node (node p1329 p1329) p1329)) (node (node p1329 p1329) p1329)) v2))) (node (node (node (node (node p1329 p1329) p1329) (node (node p1329 p1329) p1329)) (node (node p1329 p1329) p1329)) v2)) v2 := by
              intro h
              obtain ⟨p1341, p1342, p1343, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn79 : ¬ c2 (node (node (node (node (node (node (node (node p1293 p1293) p1293) (node (node p1293 p1293) p1293)) (node (node p1293 p1293) p1293)) (node (node (node (node (node p1329 p1329) p1329) (node (node p1329 p1329) p1329)) (node (node p1329 p1329) p1329)) v2)) (node (node (node (node (node p1293 p1293) p1293) (node (node p1293 p1293) p1293)) (node (node p1293 p1293) p1293)) (node (node (node (node (node p1329 p1329) p1329) (node (node p1329 p1329) p1329)) (node (node p1329 p1329) p1329)) v2))) (node (node (node (node (node p1293 p1293) p1293) (node (node p1293 p1293) p1293)) (node (node p1293 p1293) p1293)) (node (node (node (node (node p1329 p1329) p1329) (node (node p1329 p1329) p1329)) (node (node p1329 p1329) p1329)) v2))) (node (node (node (node (node p1329 p1329) p1329) (node (node p1329 p1329) p1329)) (node (node p1329 p1329) p1329)) v2)) v2 := by
              intro h
              obtain ⟨p1344, p1345, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn80 : ¬ c3 (node (node (node (node (node (node (node (node p1293 p1293) p1293) (node (node p1293 p1293) p1293)) (node (node p1293 p1293) p1293)) (node (node (node (node (node p1329 p1329) p1329) (node (node p1329 p1329) p1329)) (node (node p1329 p1329) p1329)) v2)) (node (node (node (node (node p1293 p1293) p1293) (node (node p1293 p1293) p1293)) (node (node p1293 p1293) p1293)) (node (node (node (node (node p1329 p1329) p1329) (node (node p1329 p1329) p1329)) (node (node p1329 p1329) p1329)) v2))) (node (node (node (node (node p1293 p1293) p1293) (node (node p1293 p1293) p1293)) (node (node p1293 p1293) p1293)) (node (node (node (node (node p1329 p1329) p1329) (node (node p1329 p1329) p1329)) (node (node p1329 p1329) p1329)) v2))) (node (node (node (node (node p1329 p1329) p1329) (node (node p1329 p1329) p1329)) (node (node p1329 p1329) p1329)) v2)) v2 := by
              intro h
              obtain ⟨p1346, p1347, p1348, p1349, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn81 : ¬ c4 (node (node (node (node (node (node (node (node p1293 p1293) p1293) (node (node p1293 p1293) p1293)) (node (node p1293 p1293) p1293)) (node (node (node (node (node p1329 p1329) p1329) (node (node p1329 p1329) p1329)) (node (node p1329 p1329) p1329)) v2)) (node (node (node (node (node p1293 p1293) p1293) (node (node p1293 p1293) p1293)) (node (node p1293 p1293) p1293)) (node (node (node (node (node p1329 p1329) p1329) (node (node p1329 p1329) p1329)) (node (node p1329 p1329) p1329)) v2))) (node (node (node (node (node p1293 p1293) p1293) (node (node p1293 p1293) p1293)) (node (node p1293 p1293) p1293)) (node (node (node (node (node p1329 p1329) p1329) (node (node p1329 p1329) p1329)) (node (node p1329 p1329) p1329)) v2))) (node (node (node (node (node p1329 p1329) p1329) (node (node p1329 p1329) p1329)) (node (node p1329 p1329) p1329)) v2)) v2 := by
              intro h
              obtain ⟨p1350, p1351, p1352, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hy82 : c5 (node (node (node (node (node (node (node (node p1293 p1293) p1293) (node (node p1293 p1293) p1293)) (node (node p1293 p1293) p1293)) (node (node (node (node (node p1329 p1329) p1329) (node (node p1329 p1329) p1329)) (node (node p1329 p1329) p1329)) v2)) (node (node (node (node (node p1293 p1293) p1293) (node (node p1293 p1293) p1293)) (node (node p1293 p1293) p1293)) (node (node (node (node (node p1329 p1329) p1329) (node (node p1329 p1329) p1329)) (node (node p1329 p1329) p1329)) v2))) (node (node (node (node (node p1293 p1293) p1293) (node (node p1293 p1293) p1293)) (node (node p1293 p1293) p1293)) (node (node (node (node (node p1329 p1329) p1329) (node (node p1329 p1329) p1329)) (node (node p1329 p1329) p1329)) v2))) (node (node (node (node (node p1329 p1329) p1329) (node (node p1329 p1329) p1329)) (node (node p1329 p1329) p1329)) v2)) v2 := c5_intro (node (node p1293 p1293) p1293) (node (node p1329 p1329) p1329) v2 (node (node (node (node (node p1329 p1329) p1329) (node (node p1329 p1329) p1329)) (node (node p1329 p1329) p1329)) v2)
            rw [op_c5 hn78 hn79 hn80 hn81 hy82]
            show (node (node (node (node (node p1329 p1329) p1329) (node (node p1329 p1329) p1329)) (node (node p1329 p1329) p1329)) v2) = (node (node (node (node (node p1329 p1329) p1329) (node (node p1329 p1329) p1329)) (node (node p1329 p1329) p1329)) v2)
            rfl
          · by_cases hm83 : c3 v0 v2
            · obtain ⟨p1357, p1358, p1359, p1360, ea83, eb83⟩ := c3_elim hm83
              have e83_0 : (node (node (node (node (node (node p1357 p1357) p1357) p1358) (node (node (node p1357 p1357) p1357) p1358)) (node (node (node p1357 p1357) p1357) p1358)) p1359) = v0 := by grind
              subst e83_0
              have e83_1 : (node p1358 p1360) = v2 := by grind
              subst e83_1
              rw [op_c3 hm71 hm77 hm83]
              show (node (node (node (node (node (node p1357 p1357) p1357) p1358) (node (node (node p1357 p1357) p1357) p1358)) (node (node (node p1357 p1357) p1357) p1358)) p1359) = (op (node (node (node (node (node (node (node (node p1293 p1293) p1293) (node (node p1293 p1293) p1293)) (node (node p1293 p1293) p1293)) (node (node (node (node (node (node p1357 p1357) p1357) p1358) (node (node (node p1357 p1357) p1357) p1358)) (node (node (node p1357 p1357) p1357) p1358)) p1359)) (node (node (node (node (node p1293 p1293) p1293) (node (node p1293 p1293) p1293)) (node (node p1293 p1293) p1293)) (node (node (node (node (node (node p1357 p1357) p1357) p1358) (node (node (node p1357 p1357) p1357) p1358)) (node (node (node p1357 p1357) p1357) p1358)) p1359))) (node (node (node (node (node p1293 p1293) p1293) (node (node p1293 p1293) p1293)) (node (node p1293 p1293) p1293)) (node (node (node (node (node (node p1357 p1357) p1357) p1358) (node (node (node p1357 p1357) p1357) p1358)) (node (node (node p1357 p1357) p1357) p1358)) p1359))) (node (node (node (node (node (node p1357 p1357) p1357) p1358) (node (node (node p1357 p1357) p1357) p1358)) (node (node (node p1357 p1357) p1357) p1358)) p1359)) p1359)
              have hn84 : ¬ c1 (node (node (node (node (node (node (node (node p1293 p1293) p1293) (node (node p1293 p1293) p1293)) (node (node p1293 p1293) p1293)) (node (node (node (node (node (node p1357 p1357) p1357) p1358) (node (node (node p1357 p1357) p1357) p1358)) (node (node (node p1357 p1357) p1357) p1358)) p1359)) (node (node (node (node (node p1293 p1293) p1293) (node (node p1293 p1293) p1293)) (node (node p1293 p1293) p1293)) (node (node (node (node (node (node p1357 p1357) p1357) p1358) (node (node (node p1357 p1357) p1357) p1358)) (node (node (node p1357 p1357) p1357) p1358)) p1359))) (node (node (node (node (node p1293 p1293) p1293) (node (node p1293 p1293) p1293)) (node (node p1293 p1293) p1293)) (node (node (node (node (node (node p1357 p1357) p1357) p1358) (node (node (node p1357 p1357) p1357) p1358)) (node (node (node p1357 p1357) p1357) p1358)) p1359))) (node (node (node (node (node (node p1357 p1357) p1357) p1358) (node (node (node p1357 p1357) p1357) p1358)) (node (node (node p1357 p1357) p1357) p1358)) p1359)) p1359 := by
                intro h
                obtain ⟨p1375, p1376, p1377, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn85 : ¬ c2 (node (node (node (node (node (node (node (node p1293 p1293) p1293) (node (node p1293 p1293) p1293)) (node (node p1293 p1293) p1293)) (node (node (node (node (node (node p1357 p1357) p1357) p1358) (node (node (node p1357 p1357) p1357) p1358)) (node (node (node p1357 p1357) p1357) p1358)) p1359)) (node (node (node (node (node p1293 p1293) p1293) (node (node p1293 p1293) p1293)) (node (node p1293 p1293) p1293)) (node (node (node (node (node (node p1357 p1357) p1357) p1358) (node (node (node p1357 p1357) p1357) p1358)) (node (node (node p1357 p1357) p1357) p1358)) p1359))) (node (node (node (node (node p1293 p1293) p1293) (node (node p1293 p1293) p1293)) (node (node p1293 p1293) p1293)) (node (node (node (node (node (node p1357 p1357) p1357) p1358) (node (node (node p1357 p1357) p1357) p1358)) (node (node (node p1357 p1357) p1357) p1358)) p1359))) (node (node (node (node (node (node p1357 p1357) p1357) p1358) (node (node (node p1357 p1357) p1357) p1358)) (node (node (node p1357 p1357) p1357) p1358)) p1359)) p1359 := by
                intro h
                obtain ⟨p1378, p1379, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn86 : ¬ c3 (node (node (node (node (node (node (node (node p1293 p1293) p1293) (node (node p1293 p1293) p1293)) (node (node p1293 p1293) p1293)) (node (node (node (node (node (node p1357 p1357) p1357) p1358) (node (node (node p1357 p1357) p1357) p1358)) (node (node (node p1357 p1357) p1357) p1358)) p1359)) (node (node (node (node (node p1293 p1293) p1293) (node (node p1293 p1293) p1293)) (node (node p1293 p1293) p1293)) (node (node (node (node (node (node p1357 p1357) p1357) p1358) (node (node (node p1357 p1357) p1357) p1358)) (node (node (node p1357 p1357) p1357) p1358)) p1359))) (node (node (node (node (node p1293 p1293) p1293) (node (node p1293 p1293) p1293)) (node (node p1293 p1293) p1293)) (node (node (node (node (node (node p1357 p1357) p1357) p1358) (node (node (node p1357 p1357) p1357) p1358)) (node (node (node p1357 p1357) p1357) p1358)) p1359))) (node (node (node (node (node (node p1357 p1357) p1357) p1358) (node (node (node p1357 p1357) p1357) p1358)) (node (node (node p1357 p1357) p1357) p1358)) p1359)) p1359 := by
                intro h
                obtain ⟨p1380, p1381, p1382, p1383, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn87 : ¬ c4 (node (node (node (node (node (node (node (node p1293 p1293) p1293) (node (node p1293 p1293) p1293)) (node (node p1293 p1293) p1293)) (node (node (node (node (node (node p1357 p1357) p1357) p1358) (node (node (node p1357 p1357) p1357) p1358)) (node (node (node p1357 p1357) p1357) p1358)) p1359)) (node (node (node (node (node p1293 p1293) p1293) (node (node p1293 p1293) p1293)) (node (node p1293 p1293) p1293)) (node (node (node (node (node (node p1357 p1357) p1357) p1358) (node (node (node p1357 p1357) p1357) p1358)) (node (node (node p1357 p1357) p1357) p1358)) p1359))) (node (node (node (node (node p1293 p1293) p1293) (node (node p1293 p1293) p1293)) (node (node p1293 p1293) p1293)) (node (node (node (node (node (node p1357 p1357) p1357) p1358) (node (node (node p1357 p1357) p1357) p1358)) (node (node (node p1357 p1357) p1357) p1358)) p1359))) (node (node (node (node (node (node p1357 p1357) p1357) p1358) (node (node (node p1357 p1357) p1357) p1358)) (node (node (node p1357 p1357) p1357) p1358)) p1359)) p1359 := by
                intro h
                obtain ⟨p1384, p1385, p1386, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hy88 : c5 (node (node (node (node (node (node (node (node p1293 p1293) p1293) (node (node p1293 p1293) p1293)) (node (node p1293 p1293) p1293)) (node (node (node (node (node (node p1357 p1357) p1357) p1358) (node (node (node p1357 p1357) p1357) p1358)) (node (node (node p1357 p1357) p1357) p1358)) p1359)) (node (node (node (node (node p1293 p1293) p1293) (node (node p1293 p1293) p1293)) (node (node p1293 p1293) p1293)) (node (node (node (node (node (node p1357 p1357) p1357) p1358) (node (node (node p1357 p1357) p1357) p1358)) (node (node (node p1357 p1357) p1357) p1358)) p1359))) (node (node (node (node (node p1293 p1293) p1293) (node (node p1293 p1293) p1293)) (node (node p1293 p1293) p1293)) (node (node (node (node (node (node p1357 p1357) p1357) p1358) (node (node (node p1357 p1357) p1357) p1358)) (node (node (node p1357 p1357) p1357) p1358)) p1359))) (node (node (node (node (node (node p1357 p1357) p1357) p1358) (node (node (node p1357 p1357) p1357) p1358)) (node (node (node p1357 p1357) p1357) p1358)) p1359)) p1359 := c5_intro (node (node p1293 p1293) p1293) (node (node (node p1357 p1357) p1357) p1358) p1359 (node (node (node (node (node (node p1357 p1357) p1357) p1358) (node (node (node p1357 p1357) p1357) p1358)) (node (node (node p1357 p1357) p1357) p1358)) p1359)
              rw [op_c5 hn84 hn85 hn86 hn87 hy88]
              show (node (node (node (node (node (node p1357 p1357) p1357) p1358) (node (node (node p1357 p1357) p1357) p1358)) (node (node (node p1357 p1357) p1357) p1358)) p1359) = (node (node (node (node (node (node p1357 p1357) p1357) p1358) (node (node (node p1357 p1357) p1357) p1358)) (node (node (node p1357 p1357) p1357) p1358)) p1359)
              rfl
            · by_cases hm89 : c4 v0 v2
              · obtain ⟨p1391, p1392, p1393, ea89, eb89⟩ := c4_elim hm89
                have e89_0 : (node (node (node (node (node p1391 p1391) p1391) (node (node p1391 p1391) p1391)) (node (node p1391 p1391) p1391)) p1392) = v0 := by grind
                subst e89_0
                have e89_1 : (node (node (node (node (node (node p1391 p1391) p1391) (node (node p1391 p1391) p1391)) (node (node p1391 p1391) p1391)) p1392) p1393) = v2 := by grind
                subst e89_1
                rw [op_c4 hm71 hm77 hm83 hm89]
                show (node (node (node (node (node p1391 p1391) p1391) (node (node p1391 p1391) p1391)) (node (node p1391 p1391) p1391)) p1392) = (op (node (node (node (node (node (node (node (node p1293 p1293) p1293) (node (node p1293 p1293) p1293)) (node (node p1293 p1293) p1293)) (node (node (node (node (node p1391 p1391) p1391) (node (node p1391 p1391) p1391)) (node (node p1391 p1391) p1391)) p1392)) (node (node (node (node (node p1293 p1293) p1293) (node (node p1293 p1293) p1293)) (node (node p1293 p1293) p1293)) (node (node (node (node (node p1391 p1391) p1391) (node (node p1391 p1391) p1391)) (node (node p1391 p1391) p1391)) p1392))) (node (node (node (node (node p1293 p1293) p1293) (node (node p1293 p1293) p1293)) (node (node p1293 p1293) p1293)) (node (node (node (node (node p1391 p1391) p1391) (node (node p1391 p1391) p1391)) (node (node p1391 p1391) p1391)) p1392))) (node (node (node (node (node p1391 p1391) p1391) (node (node p1391 p1391) p1391)) (node (node p1391 p1391) p1391)) p1392)) p1392)
                have hn90 : ¬ c1 (node (node (node (node (node (node (node (node p1293 p1293) p1293) (node (node p1293 p1293) p1293)) (node (node p1293 p1293) p1293)) (node (node (node (node (node p1391 p1391) p1391) (node (node p1391 p1391) p1391)) (node (node p1391 p1391) p1391)) p1392)) (node (node (node (node (node p1293 p1293) p1293) (node (node p1293 p1293) p1293)) (node (node p1293 p1293) p1293)) (node (node (node (node (node p1391 p1391) p1391) (node (node p1391 p1391) p1391)) (node (node p1391 p1391) p1391)) p1392))) (node (node (node (node (node p1293 p1293) p1293) (node (node p1293 p1293) p1293)) (node (node p1293 p1293) p1293)) (node (node (node (node (node p1391 p1391) p1391) (node (node p1391 p1391) p1391)) (node (node p1391 p1391) p1391)) p1392))) (node (node (node (node (node p1391 p1391) p1391) (node (node p1391 p1391) p1391)) (node (node p1391 p1391) p1391)) p1392)) p1392 := by
                  intro h
                  obtain ⟨p1411, p1412, p1413, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn91 : ¬ c2 (node (node (node (node (node (node (node (node p1293 p1293) p1293) (node (node p1293 p1293) p1293)) (node (node p1293 p1293) p1293)) (node (node (node (node (node p1391 p1391) p1391) (node (node p1391 p1391) p1391)) (node (node p1391 p1391) p1391)) p1392)) (node (node (node (node (node p1293 p1293) p1293) (node (node p1293 p1293) p1293)) (node (node p1293 p1293) p1293)) (node (node (node (node (node p1391 p1391) p1391) (node (node p1391 p1391) p1391)) (node (node p1391 p1391) p1391)) p1392))) (node (node (node (node (node p1293 p1293) p1293) (node (node p1293 p1293) p1293)) (node (node p1293 p1293) p1293)) (node (node (node (node (node p1391 p1391) p1391) (node (node p1391 p1391) p1391)) (node (node p1391 p1391) p1391)) p1392))) (node (node (node (node (node p1391 p1391) p1391) (node (node p1391 p1391) p1391)) (node (node p1391 p1391) p1391)) p1392)) p1392 := by
                  intro h
                  obtain ⟨p1414, p1415, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn92 : ¬ c3 (node (node (node (node (node (node (node (node p1293 p1293) p1293) (node (node p1293 p1293) p1293)) (node (node p1293 p1293) p1293)) (node (node (node (node (node p1391 p1391) p1391) (node (node p1391 p1391) p1391)) (node (node p1391 p1391) p1391)) p1392)) (node (node (node (node (node p1293 p1293) p1293) (node (node p1293 p1293) p1293)) (node (node p1293 p1293) p1293)) (node (node (node (node (node p1391 p1391) p1391) (node (node p1391 p1391) p1391)) (node (node p1391 p1391) p1391)) p1392))) (node (node (node (node (node p1293 p1293) p1293) (node (node p1293 p1293) p1293)) (node (node p1293 p1293) p1293)) (node (node (node (node (node p1391 p1391) p1391) (node (node p1391 p1391) p1391)) (node (node p1391 p1391) p1391)) p1392))) (node (node (node (node (node p1391 p1391) p1391) (node (node p1391 p1391) p1391)) (node (node p1391 p1391) p1391)) p1392)) p1392 := by
                  intro h
                  obtain ⟨p1416, p1417, p1418, p1419, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn93 : ¬ c4 (node (node (node (node (node (node (node (node p1293 p1293) p1293) (node (node p1293 p1293) p1293)) (node (node p1293 p1293) p1293)) (node (node (node (node (node p1391 p1391) p1391) (node (node p1391 p1391) p1391)) (node (node p1391 p1391) p1391)) p1392)) (node (node (node (node (node p1293 p1293) p1293) (node (node p1293 p1293) p1293)) (node (node p1293 p1293) p1293)) (node (node (node (node (node p1391 p1391) p1391) (node (node p1391 p1391) p1391)) (node (node p1391 p1391) p1391)) p1392))) (node (node (node (node (node p1293 p1293) p1293) (node (node p1293 p1293) p1293)) (node (node p1293 p1293) p1293)) (node (node (node (node (node p1391 p1391) p1391) (node (node p1391 p1391) p1391)) (node (node p1391 p1391) p1391)) p1392))) (node (node (node (node (node p1391 p1391) p1391) (node (node p1391 p1391) p1391)) (node (node p1391 p1391) p1391)) p1392)) p1392 := by
                  intro h
                  obtain ⟨p1420, p1421, p1422, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hy94 : c5 (node (node (node (node (node (node (node (node p1293 p1293) p1293) (node (node p1293 p1293) p1293)) (node (node p1293 p1293) p1293)) (node (node (node (node (node p1391 p1391) p1391) (node (node p1391 p1391) p1391)) (node (node p1391 p1391) p1391)) p1392)) (node (node (node (node (node p1293 p1293) p1293) (node (node p1293 p1293) p1293)) (node (node p1293 p1293) p1293)) (node (node (node (node (node p1391 p1391) p1391) (node (node p1391 p1391) p1391)) (node (node p1391 p1391) p1391)) p1392))) (node (node (node (node (node p1293 p1293) p1293) (node (node p1293 p1293) p1293)) (node (node p1293 p1293) p1293)) (node (node (node (node (node p1391 p1391) p1391) (node (node p1391 p1391) p1391)) (node (node p1391 p1391) p1391)) p1392))) (node (node (node (node (node p1391 p1391) p1391) (node (node p1391 p1391) p1391)) (node (node p1391 p1391) p1391)) p1392)) p1392 := c5_intro (node (node p1293 p1293) p1293) (node (node p1391 p1391) p1391) p1392 (node (node (node (node (node p1391 p1391) p1391) (node (node p1391 p1391) p1391)) (node (node p1391 p1391) p1391)) p1392)
                rw [op_c5 hn90 hn91 hn92 hn93 hy94]
                show (node (node (node (node (node p1391 p1391) p1391) (node (node p1391 p1391) p1391)) (node (node p1391 p1391) p1391)) p1392) = (node (node (node (node (node p1391 p1391) p1391) (node (node p1391 p1391) p1391)) (node (node p1391 p1391) p1391)) p1392)
                rfl
              · by_cases hm95 : c5 v0 v2
                · obtain ⟨p1427, p1428, p1429, p1430, ea95, eb95⟩ := c5_elim hm95
                  have e95_0 : (node (node (node (node (node (node p1427 p1427) p1427) (node (node (node p1428 p1428) p1428) v2)) (node (node (node p1427 p1427) p1427) (node (node (node p1428 p1428) p1428) v2))) (node (node (node p1427 p1427) p1427) (node (node (node p1428 p1428) p1428) v2))) p1430) = v0 := by grind
                  subst e95_0
                  have e95_1 : v2 = p1429 := by grind
                  subst e95_1
                  rw [op_c5 hm71 hm77 hm83 hm89 hm95]
                  show (node (node (node (node (node (node p1427 p1427) p1427) (node (node (node p1428 p1428) p1428) v2)) (node (node (node p1427 p1427) p1427) (node (node (node p1428 p1428) p1428) v2))) (node (node (node p1427 p1427) p1427) (node (node (node p1428 p1428) p1428) v2))) p1430) = (op (node (node (node (node (node (node (node (node p1293 p1293) p1293) (node (node p1293 p1293) p1293)) (node (node p1293 p1293) p1293)) (node (node (node (node (node (node p1427 p1427) p1427) (node (node (node p1428 p1428) p1428) v2)) (node (node (node p1427 p1427) p1427) (node (node (node p1428 p1428) p1428) v2))) (node (node (node p1427 p1427) p1427) (node (node (node p1428 p1428) p1428) v2))) p1430)) (node (node (node (node (node p1293 p1293) p1293) (node (node p1293 p1293) p1293)) (node (node p1293 p1293) p1293)) (node (node (node (node (node (node p1427 p1427) p1427) (node (node (node p1428 p1428) p1428) v2)) (node (node (node p1427 p1427) p1427) (node (node (node p1428 p1428) p1428) v2))) (node (node (node p1427 p1427) p1427) (node (node (node p1428 p1428) p1428) v2))) p1430))) (node (node (node (node (node p1293 p1293) p1293) (node (node p1293 p1293) p1293)) (node (node p1293 p1293) p1293)) (node (node (node (node (node (node p1427 p1427) p1427) (node (node (node p1428 p1428) p1428) v2)) (node (node (node p1427 p1427) p1427) (node (node (node p1428 p1428) p1428) v2))) (node (node (node p1427 p1427) p1427) (node (node (node p1428 p1428) p1428) v2))) p1430))) (node (node (node (node (node (node p1427 p1427) p1427) (node (node (node p1428 p1428) p1428) v2)) (node (node (node p1427 p1427) p1427) (node (node (node p1428 p1428) p1428) v2))) (node (node (node p1427 p1427) p1427) (node (node (node p1428 p1428) p1428) v2))) p1430)) p1430)
                  have hn96 : ¬ c1 (node (node (node (node (node (node (node (node p1293 p1293) p1293) (node (node p1293 p1293) p1293)) (node (node p1293 p1293) p1293)) (node (node (node (node (node (node p1427 p1427) p1427) (node (node (node p1428 p1428) p1428) v2)) (node (node (node p1427 p1427) p1427) (node (node (node p1428 p1428) p1428) v2))) (node (node (node p1427 p1427) p1427) (node (node (node p1428 p1428) p1428) v2))) p1430)) (node (node (node (node (node p1293 p1293) p1293) (node (node p1293 p1293) p1293)) (node (node p1293 p1293) p1293)) (node (node (node (node (node (node p1427 p1427) p1427) (node (node (node p1428 p1428) p1428) v2)) (node (node (node p1427 p1427) p1427) (node (node (node p1428 p1428) p1428) v2))) (node (node (node p1427 p1427) p1427) (node (node (node p1428 p1428) p1428) v2))) p1430))) (node (node (node (node (node p1293 p1293) p1293) (node (node p1293 p1293) p1293)) (node (node p1293 p1293) p1293)) (node (node (node (node (node (node p1427 p1427) p1427) (node (node (node p1428 p1428) p1428) v2)) (node (node (node p1427 p1427) p1427) (node (node (node p1428 p1428) p1428) v2))) (node (node (node p1427 p1427) p1427) (node (node (node p1428 p1428) p1428) v2))) p1430))) (node (node (node (node (node (node p1427 p1427) p1427) (node (node (node p1428 p1428) p1428) v2)) (node (node (node p1427 p1427) p1427) (node (node (node p1428 p1428) p1428) v2))) (node (node (node p1427 p1427) p1427) (node (node (node p1428 p1428) p1428) v2))) p1430)) p1430 := by
                    intro h
                    obtain ⟨p1452, p1453, p1454, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn97 : ¬ c2 (node (node (node (node (node (node (node (node p1293 p1293) p1293) (node (node p1293 p1293) p1293)) (node (node p1293 p1293) p1293)) (node (node (node (node (node (node p1427 p1427) p1427) (node (node (node p1428 p1428) p1428) v2)) (node (node (node p1427 p1427) p1427) (node (node (node p1428 p1428) p1428) v2))) (node (node (node p1427 p1427) p1427) (node (node (node p1428 p1428) p1428) v2))) p1430)) (node (node (node (node (node p1293 p1293) p1293) (node (node p1293 p1293) p1293)) (node (node p1293 p1293) p1293)) (node (node (node (node (node (node p1427 p1427) p1427) (node (node (node p1428 p1428) p1428) v2)) (node (node (node p1427 p1427) p1427) (node (node (node p1428 p1428) p1428) v2))) (node (node (node p1427 p1427) p1427) (node (node (node p1428 p1428) p1428) v2))) p1430))) (node (node (node (node (node p1293 p1293) p1293) (node (node p1293 p1293) p1293)) (node (node p1293 p1293) p1293)) (node (node (node (node (node (node p1427 p1427) p1427) (node (node (node p1428 p1428) p1428) v2)) (node (node (node p1427 p1427) p1427) (node (node (node p1428 p1428) p1428) v2))) (node (node (node p1427 p1427) p1427) (node (node (node p1428 p1428) p1428) v2))) p1430))) (node (node (node (node (node (node p1427 p1427) p1427) (node (node (node p1428 p1428) p1428) v2)) (node (node (node p1427 p1427) p1427) (node (node (node p1428 p1428) p1428) v2))) (node (node (node p1427 p1427) p1427) (node (node (node p1428 p1428) p1428) v2))) p1430)) p1430 := by
                    intro h
                    obtain ⟨p1455, p1456, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn98 : ¬ c3 (node (node (node (node (node (node (node (node p1293 p1293) p1293) (node (node p1293 p1293) p1293)) (node (node p1293 p1293) p1293)) (node (node (node (node (node (node p1427 p1427) p1427) (node (node (node p1428 p1428) p1428) v2)) (node (node (node p1427 p1427) p1427) (node (node (node p1428 p1428) p1428) v2))) (node (node (node p1427 p1427) p1427) (node (node (node p1428 p1428) p1428) v2))) p1430)) (node (node (node (node (node p1293 p1293) p1293) (node (node p1293 p1293) p1293)) (node (node p1293 p1293) p1293)) (node (node (node (node (node (node p1427 p1427) p1427) (node (node (node p1428 p1428) p1428) v2)) (node (node (node p1427 p1427) p1427) (node (node (node p1428 p1428) p1428) v2))) (node (node (node p1427 p1427) p1427) (node (node (node p1428 p1428) p1428) v2))) p1430))) (node (node (node (node (node p1293 p1293) p1293) (node (node p1293 p1293) p1293)) (node (node p1293 p1293) p1293)) (node (node (node (node (node (node p1427 p1427) p1427) (node (node (node p1428 p1428) p1428) v2)) (node (node (node p1427 p1427) p1427) (node (node (node p1428 p1428) p1428) v2))) (node (node (node p1427 p1427) p1427) (node (node (node p1428 p1428) p1428) v2))) p1430))) (node (node (node (node (node (node p1427 p1427) p1427) (node (node (node p1428 p1428) p1428) v2)) (node (node (node p1427 p1427) p1427) (node (node (node p1428 p1428) p1428) v2))) (node (node (node p1427 p1427) p1427) (node (node (node p1428 p1428) p1428) v2))) p1430)) p1430 := by
                    intro h
                    obtain ⟨p1457, p1458, p1459, p1460, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn99 : ¬ c4 (node (node (node (node (node (node (node (node p1293 p1293) p1293) (node (node p1293 p1293) p1293)) (node (node p1293 p1293) p1293)) (node (node (node (node (node (node p1427 p1427) p1427) (node (node (node p1428 p1428) p1428) v2)) (node (node (node p1427 p1427) p1427) (node (node (node p1428 p1428) p1428) v2))) (node (node (node p1427 p1427) p1427) (node (node (node p1428 p1428) p1428) v2))) p1430)) (node (node (node (node (node p1293 p1293) p1293) (node (node p1293 p1293) p1293)) (node (node p1293 p1293) p1293)) (node (node (node (node (node (node p1427 p1427) p1427) (node (node (node p1428 p1428) p1428) v2)) (node (node (node p1427 p1427) p1427) (node (node (node p1428 p1428) p1428) v2))) (node (node (node p1427 p1427) p1427) (node (node (node p1428 p1428) p1428) v2))) p1430))) (node (node (node (node (node p1293 p1293) p1293) (node (node p1293 p1293) p1293)) (node (node p1293 p1293) p1293)) (node (node (node (node (node (node p1427 p1427) p1427) (node (node (node p1428 p1428) p1428) v2)) (node (node (node p1427 p1427) p1427) (node (node (node p1428 p1428) p1428) v2))) (node (node (node p1427 p1427) p1427) (node (node (node p1428 p1428) p1428) v2))) p1430))) (node (node (node (node (node (node p1427 p1427) p1427) (node (node (node p1428 p1428) p1428) v2)) (node (node (node p1427 p1427) p1427) (node (node (node p1428 p1428) p1428) v2))) (node (node (node p1427 p1427) p1427) (node (node (node p1428 p1428) p1428) v2))) p1430)) p1430 := by
                    intro h
                    obtain ⟨p1461, p1462, p1463, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hy100 : c5 (node (node (node (node (node (node (node (node p1293 p1293) p1293) (node (node p1293 p1293) p1293)) (node (node p1293 p1293) p1293)) (node (node (node (node (node (node p1427 p1427) p1427) (node (node (node p1428 p1428) p1428) v2)) (node (node (node p1427 p1427) p1427) (node (node (node p1428 p1428) p1428) v2))) (node (node (node p1427 p1427) p1427) (node (node (node p1428 p1428) p1428) v2))) p1430)) (node (node (node (node (node p1293 p1293) p1293) (node (node p1293 p1293) p1293)) (node (node p1293 p1293) p1293)) (node (node (node (node (node (node p1427 p1427) p1427) (node (node (node p1428 p1428) p1428) v2)) (node (node (node p1427 p1427) p1427) (node (node (node p1428 p1428) p1428) v2))) (node (node (node p1427 p1427) p1427) (node (node (node p1428 p1428) p1428) v2))) p1430))) (node (node (node (node (node p1293 p1293) p1293) (node (node p1293 p1293) p1293)) (node (node p1293 p1293) p1293)) (node (node (node (node (node (node p1427 p1427) p1427) (node (node (node p1428 p1428) p1428) v2)) (node (node (node p1427 p1427) p1427) (node (node (node p1428 p1428) p1428) v2))) (node (node (node p1427 p1427) p1427) (node (node (node p1428 p1428) p1428) v2))) p1430))) (node (node (node (node (node (node p1427 p1427) p1427) (node (node (node p1428 p1428) p1428) v2)) (node (node (node p1427 p1427) p1427) (node (node (node p1428 p1428) p1428) v2))) (node (node (node p1427 p1427) p1427) (node (node (node p1428 p1428) p1428) v2))) p1430)) p1430 := c5_intro (node (node p1293 p1293) p1293) (node (node (node p1427 p1427) p1427) (node (node (node p1428 p1428) p1428) v2)) p1430 (node (node (node (node (node (node p1427 p1427) p1427) (node (node (node p1428 p1428) p1428) v2)) (node (node (node p1427 p1427) p1427) (node (node (node p1428 p1428) p1428) v2))) (node (node (node p1427 p1427) p1427) (node (node (node p1428 p1428) p1428) v2))) p1430)
                  rw [op_c5 hn96 hn97 hn98 hn99 hy100]
                  show (node (node (node (node (node (node p1427 p1427) p1427) (node (node (node p1428 p1428) p1428) v2)) (node (node (node p1427 p1427) p1427) (node (node (node p1428 p1428) p1428) v2))) (node (node (node p1427 p1427) p1427) (node (node (node p1428 p1428) p1428) v2))) p1430) = (node (node (node (node (node (node p1427 p1427) p1427) (node (node (node p1428 p1428) p1428) v2)) (node (node (node p1427 p1427) p1427) (node (node (node p1428 p1428) p1428) v2))) (node (node (node p1427 p1427) p1427) (node (node (node p1428 p1428) p1428) v2))) p1430)
                  rfl
                · rw [op_free hm71 hm77 hm83 hm89 hm95]
                  show v0 = (op (node (node (node (node (node (node (node (node p1293 p1293) p1293) (node (node p1293 p1293) p1293)) (node (node p1293 p1293) p1293)) v0) (node (node (node (node (node p1293 p1293) p1293) (node (node p1293 p1293) p1293)) (node (node p1293 p1293) p1293)) v0)) (node (node (node (node (node p1293 p1293) p1293) (node (node p1293 p1293) p1293)) (node (node p1293 p1293) p1293)) v0)) v0) (node v0 v2))
                  have hn101 : ¬ c1 (node (node (node (node (node (node (node (node p1293 p1293) p1293) (node (node p1293 p1293) p1293)) (node (node p1293 p1293) p1293)) v0) (node (node (node (node (node p1293 p1293) p1293) (node (node p1293 p1293) p1293)) (node (node p1293 p1293) p1293)) v0)) (node (node (node (node (node p1293 p1293) p1293) (node (node p1293 p1293) p1293)) (node (node p1293 p1293) p1293)) v0)) v0) (node v0 v2) := by
                    intro h
                    obtain ⟨p1468, p1469, p1470, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn102 : ¬ c2 (node (node (node (node (node (node (node (node p1293 p1293) p1293) (node (node p1293 p1293) p1293)) (node (node p1293 p1293) p1293)) v0) (node (node (node (node (node p1293 p1293) p1293) (node (node p1293 p1293) p1293)) (node (node p1293 p1293) p1293)) v0)) (node (node (node (node (node p1293 p1293) p1293) (node (node p1293 p1293) p1293)) (node (node p1293 p1293) p1293)) v0)) v0) (node v0 v2) := by
                    intro h
                    obtain ⟨p1471, p1472, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hy103 : c3 (node (node (node (node (node (node (node (node p1293 p1293) p1293) (node (node p1293 p1293) p1293)) (node (node p1293 p1293) p1293)) v0) (node (node (node (node (node p1293 p1293) p1293) (node (node p1293 p1293) p1293)) (node (node p1293 p1293) p1293)) v0)) (node (node (node (node (node p1293 p1293) p1293) (node (node p1293 p1293) p1293)) (node (node p1293 p1293) p1293)) v0)) v0) (node v0 v2) := c3_intro (node (node p1293 p1293) p1293) v0 v0 v2
                  rw [op_c3 hn101 hn102 hy103]
                  show v0 = v0
                  rfl
      · by_cases hm104 : c3 v1 v0
        · obtain ⟨p1477, p1478, p1479, p1480, ea104, eb104⟩ := c3_elim hm104
          have e104_0 : (node p1478 p1480) = v0 := by grind
          subst e104_0
          have e104_1 : (node (node (node (node (node (node p1477 p1477) p1477) p1478) (node (node (node p1477 p1477) p1477) p1478)) (node (node (node p1477 p1477) p1477) p1478)) p1479) = v1 := by grind
          subst e104_1
          rw [op_c3 hm36 hm70 hm104]
          show (node p1478 p1480) = (op (node (node (node (node (node (node (node (node (node p1477 p1477) p1477) p1478) (node (node (node p1477 p1477) p1477) p1478)) (node (node (node p1477 p1477) p1477) p1478)) p1479) (node (node (node (node (node (node p1477 p1477) p1477) p1478) (node (node (node p1477 p1477) p1477) p1478)) (node (node (node p1477 p1477) p1477) p1478)) p1479)) (node (node (node (node (node (node p1477 p1477) p1477) p1478) (node (node (node p1477 p1477) p1477) p1478)) (node (node (node p1477 p1477) p1477) p1478)) p1479)) (node p1478 p1480)) (op p1479 v2))
          by_cases hm105 : c1 p1479 v2
          · obtain ⟨p1492, p1493, p1494, ea105, eb105⟩ := c1_elim hm105
            have e105_0 : (node (node p1492 p1493) p1494) = v2 := by grind
            subst e105_0
            have e105_1 : (node (node (node p1492 p1492) p1492) p1493) = p1479 := by grind
            subst e105_1
            rw [op_c1 hm105]
            show (node p1478 p1480) = (op (node (node (node (node (node (node (node (node (node p1477 p1477) p1477) p1478) (node (node (node p1477 p1477) p1477) p1478)) (node (node (node p1477 p1477) p1477) p1478)) (node (node (node p1492 p1492) p1492) p1493)) (node (node (node (node (node (node p1477 p1477) p1477) p1478) (node (node (node p1477 p1477) p1477) p1478)) (node (node (node p1477 p1477) p1477) p1478)) (node (node (node p1492 p1492) p1492) p1493))) (node (node (node (node (node (node p1477 p1477) p1477) p1478) (node (node (node p1477 p1477) p1477) p1478)) (node (node (node p1477 p1477) p1477) p1478)) (node (node (node p1492 p1492) p1492) p1493))) (node p1478 p1480)) p1493)
            have hn106 : ¬ c1 (node (node (node (node (node (node (node (node (node p1477 p1477) p1477) p1478) (node (node (node p1477 p1477) p1477) p1478)) (node (node (node p1477 p1477) p1477) p1478)) (node (node (node p1492 p1492) p1492) p1493)) (node (node (node (node (node (node p1477 p1477) p1477) p1478) (node (node (node p1477 p1477) p1477) p1478)) (node (node (node p1477 p1477) p1477) p1478)) (node (node (node p1492 p1492) p1492) p1493))) (node (node (node (node (node (node p1477 p1477) p1477) p1478) (node (node (node p1477 p1477) p1477) p1478)) (node (node (node p1477 p1477) p1477) p1478)) (node (node (node p1492 p1492) p1492) p1493))) (node p1478 p1480)) p1493 := by
              intro h
              obtain ⟨p1505, p1506, p1507, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn107 : ¬ c2 (node (node (node (node (node (node (node (node (node p1477 p1477) p1477) p1478) (node (node (node p1477 p1477) p1477) p1478)) (node (node (node p1477 p1477) p1477) p1478)) (node (node (node p1492 p1492) p1492) p1493)) (node (node (node (node (node (node p1477 p1477) p1477) p1478) (node (node (node p1477 p1477) p1477) p1478)) (node (node (node p1477 p1477) p1477) p1478)) (node (node (node p1492 p1492) p1492) p1493))) (node (node (node (node (node (node p1477 p1477) p1477) p1478) (node (node (node p1477 p1477) p1477) p1478)) (node (node (node p1477 p1477) p1477) p1478)) (node (node (node p1492 p1492) p1492) p1493))) (node p1478 p1480)) p1493 := by
              intro h
              obtain ⟨p1508, p1509, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn108 : ¬ c3 (node (node (node (node (node (node (node (node (node p1477 p1477) p1477) p1478) (node (node (node p1477 p1477) p1477) p1478)) (node (node (node p1477 p1477) p1477) p1478)) (node (node (node p1492 p1492) p1492) p1493)) (node (node (node (node (node (node p1477 p1477) p1477) p1478) (node (node (node p1477 p1477) p1477) p1478)) (node (node (node p1477 p1477) p1477) p1478)) (node (node (node p1492 p1492) p1492) p1493))) (node (node (node (node (node (node p1477 p1477) p1477) p1478) (node (node (node p1477 p1477) p1477) p1478)) (node (node (node p1477 p1477) p1477) p1478)) (node (node (node p1492 p1492) p1492) p1493))) (node p1478 p1480)) p1493 := by
              intro h
              obtain ⟨p1510, p1511, p1512, p1513, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn109 : ¬ c4 (node (node (node (node (node (node (node (node (node p1477 p1477) p1477) p1478) (node (node (node p1477 p1477) p1477) p1478)) (node (node (node p1477 p1477) p1477) p1478)) (node (node (node p1492 p1492) p1492) p1493)) (node (node (node (node (node (node p1477 p1477) p1477) p1478) (node (node (node p1477 p1477) p1477) p1478)) (node (node (node p1477 p1477) p1477) p1478)) (node (node (node p1492 p1492) p1492) p1493))) (node (node (node (node (node (node p1477 p1477) p1477) p1478) (node (node (node p1477 p1477) p1477) p1478)) (node (node (node p1477 p1477) p1477) p1478)) (node (node (node p1492 p1492) p1492) p1493))) (node p1478 p1480)) p1493 := by
              intro h
              obtain ⟨p1514, p1515, p1516, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hy110 : c5 (node (node (node (node (node (node (node (node (node p1477 p1477) p1477) p1478) (node (node (node p1477 p1477) p1477) p1478)) (node (node (node p1477 p1477) p1477) p1478)) (node (node (node p1492 p1492) p1492) p1493)) (node (node (node (node (node (node p1477 p1477) p1477) p1478) (node (node (node p1477 p1477) p1477) p1478)) (node (node (node p1477 p1477) p1477) p1478)) (node (node (node p1492 p1492) p1492) p1493))) (node (node (node (node (node (node p1477 p1477) p1477) p1478) (node (node (node p1477 p1477) p1477) p1478)) (node (node (node p1477 p1477) p1477) p1478)) (node (node (node p1492 p1492) p1492) p1493))) (node p1478 p1480)) p1493 := c5_intro (node (node (node p1477 p1477) p1477) p1478) p1492 p1493 (node p1478 p1480)
            rw [op_c5 hn106 hn107 hn108 hn109 hy110]
            show (node p1478 p1480) = (node p1478 p1480)
            rfl
          · by_cases hm111 : c2 p1479 v2
            · obtain ⟨p1521, p1522, ea111, eb111⟩ := c2_elim hm111
              have e111_0 : (node (node (node (node (node p1521 p1521) p1521) (node (node p1521 p1521) p1521)) (node (node p1521 p1521) p1521)) v2) = p1479 := by grind
              subst e111_0
              have e111_1 : v2 = p1522 := by grind
              subst e111_1
              rw [op_c2 hm105 hm111]
              show (node p1478 p1480) = (op (node (node (node (node (node (node (node (node (node p1477 p1477) p1477) p1478) (node (node (node p1477 p1477) p1477) p1478)) (node (node (node p1477 p1477) p1477) p1478)) (node (node (node (node (node p1521 p1521) p1521) (node (node p1521 p1521) p1521)) (node (node p1521 p1521) p1521)) v2)) (node (node (node (node (node (node p1477 p1477) p1477) p1478) (node (node (node p1477 p1477) p1477) p1478)) (node (node (node p1477 p1477) p1477) p1478)) (node (node (node (node (node p1521 p1521) p1521) (node (node p1521 p1521) p1521)) (node (node p1521 p1521) p1521)) v2))) (node (node (node (node (node (node p1477 p1477) p1477) p1478) (node (node (node p1477 p1477) p1477) p1478)) (node (node (node p1477 p1477) p1477) p1478)) (node (node (node (node (node p1521 p1521) p1521) (node (node p1521 p1521) p1521)) (node (node p1521 p1521) p1521)) v2))) (node p1478 p1480)) v2)
              have hn112 : ¬ c1 (node (node (node (node (node (node (node (node (node p1477 p1477) p1477) p1478) (node (node (node p1477 p1477) p1477) p1478)) (node (node (node p1477 p1477) p1477) p1478)) (node (node (node (node (node p1521 p1521) p1521) (node (node p1521 p1521) p1521)) (node (node p1521 p1521) p1521)) v2)) (node (node (node (node (node (node p1477 p1477) p1477) p1478) (node (node (node p1477 p1477) p1477) p1478)) (node (node (node p1477 p1477) p1477) p1478)) (node (node (node (node (node p1521 p1521) p1521) (node (node p1521 p1521) p1521)) (node (node p1521 p1521) p1521)) v2))) (node (node (node (node (node (node p1477 p1477) p1477) p1478) (node (node (node p1477 p1477) p1477) p1478)) (node (node (node p1477 p1477) p1477) p1478)) (node (node (node (node (node p1521 p1521) p1521) (node (node p1521 p1521) p1521)) (node (node p1521 p1521) p1521)) v2))) (node p1478 p1480)) v2 := by
                intro h
                obtain ⟨p1535, p1536, p1537, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn113 : ¬ c2 (node (node (node (node (node (node (node (node (node p1477 p1477) p1477) p1478) (node (node (node p1477 p1477) p1477) p1478)) (node (node (node p1477 p1477) p1477) p1478)) (node (node (node (node (node p1521 p1521) p1521) (node (node p1521 p1521) p1521)) (node (node p1521 p1521) p1521)) v2)) (node (node (node (node (node (node p1477 p1477) p1477) p1478) (node (node (node p1477 p1477) p1477) p1478)) (node (node (node p1477 p1477) p1477) p1478)) (node (node (node (node (node p1521 p1521) p1521) (node (node p1521 p1521) p1521)) (node (node p1521 p1521) p1521)) v2))) (node (node (node (node (node (node p1477 p1477) p1477) p1478) (node (node (node p1477 p1477) p1477) p1478)) (node (node (node p1477 p1477) p1477) p1478)) (node (node (node (node (node p1521 p1521) p1521) (node (node p1521 p1521) p1521)) (node (node p1521 p1521) p1521)) v2))) (node p1478 p1480)) v2 := by
                intro h
                obtain ⟨p1538, p1539, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn114 : ¬ c3 (node (node (node (node (node (node (node (node (node p1477 p1477) p1477) p1478) (node (node (node p1477 p1477) p1477) p1478)) (node (node (node p1477 p1477) p1477) p1478)) (node (node (node (node (node p1521 p1521) p1521) (node (node p1521 p1521) p1521)) (node (node p1521 p1521) p1521)) v2)) (node (node (node (node (node (node p1477 p1477) p1477) p1478) (node (node (node p1477 p1477) p1477) p1478)) (node (node (node p1477 p1477) p1477) p1478)) (node (node (node (node (node p1521 p1521) p1521) (node (node p1521 p1521) p1521)) (node (node p1521 p1521) p1521)) v2))) (node (node (node (node (node (node p1477 p1477) p1477) p1478) (node (node (node p1477 p1477) p1477) p1478)) (node (node (node p1477 p1477) p1477) p1478)) (node (node (node (node (node p1521 p1521) p1521) (node (node p1521 p1521) p1521)) (node (node p1521 p1521) p1521)) v2))) (node p1478 p1480)) v2 := by
                intro h
                obtain ⟨p1540, p1541, p1542, p1543, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn115 : ¬ c4 (node (node (node (node (node (node (node (node (node p1477 p1477) p1477) p1478) (node (node (node p1477 p1477) p1477) p1478)) (node (node (node p1477 p1477) p1477) p1478)) (node (node (node (node (node p1521 p1521) p1521) (node (node p1521 p1521) p1521)) (node (node p1521 p1521) p1521)) v2)) (node (node (node (node (node (node p1477 p1477) p1477) p1478) (node (node (node p1477 p1477) p1477) p1478)) (node (node (node p1477 p1477) p1477) p1478)) (node (node (node (node (node p1521 p1521) p1521) (node (node p1521 p1521) p1521)) (node (node p1521 p1521) p1521)) v2))) (node (node (node (node (node (node p1477 p1477) p1477) p1478) (node (node (node p1477 p1477) p1477) p1478)) (node (node (node p1477 p1477) p1477) p1478)) (node (node (node (node (node p1521 p1521) p1521) (node (node p1521 p1521) p1521)) (node (node p1521 p1521) p1521)) v2))) (node p1478 p1480)) v2 := by
                intro h
                obtain ⟨p1544, p1545, p1546, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hy116 : c5 (node (node (node (node (node (node (node (node (node p1477 p1477) p1477) p1478) (node (node (node p1477 p1477) p1477) p1478)) (node (node (node p1477 p1477) p1477) p1478)) (node (node (node (node (node p1521 p1521) p1521) (node (node p1521 p1521) p1521)) (node (node p1521 p1521) p1521)) v2)) (node (node (node (node (node (node p1477 p1477) p1477) p1478) (node (node (node p1477 p1477) p1477) p1478)) (node (node (node p1477 p1477) p1477) p1478)) (node (node (node (node (node p1521 p1521) p1521) (node (node p1521 p1521) p1521)) (node (node p1521 p1521) p1521)) v2))) (node (node (node (node (node (node p1477 p1477) p1477) p1478) (node (node (node p1477 p1477) p1477) p1478)) (node (node (node p1477 p1477) p1477) p1478)) (node (node (node (node (node p1521 p1521) p1521) (node (node p1521 p1521) p1521)) (node (node p1521 p1521) p1521)) v2))) (node p1478 p1480)) v2 := c5_intro (node (node (node p1477 p1477) p1477) p1478) (node (node p1521 p1521) p1521) v2 (node p1478 p1480)
              rw [op_c5 hn112 hn113 hn114 hn115 hy116]
              show (node p1478 p1480) = (node p1478 p1480)
              rfl
            · by_cases hm117 : c3 p1479 v2
              · obtain ⟨p1551, p1552, p1553, p1554, ea117, eb117⟩ := c3_elim hm117
                have e117_0 : (node p1552 p1554) = v2 := by grind
                subst e117_0
                have e117_1 : (node (node (node (node (node (node p1551 p1551) p1551) p1552) (node (node (node p1551 p1551) p1551) p1552)) (node (node (node p1551 p1551) p1551) p1552)) p1553) = p1479 := by grind
                subst e117_1
                rw [op_c3 hm105 hm111 hm117]
                show (node p1478 p1480) = (op (node (node (node (node (node (node (node (node (node p1477 p1477) p1477) p1478) (node (node (node p1477 p1477) p1477) p1478)) (node (node (node p1477 p1477) p1477) p1478)) (node (node (node (node (node (node p1551 p1551) p1551) p1552) (node (node (node p1551 p1551) p1551) p1552)) (node (node (node p1551 p1551) p1551) p1552)) p1553)) (node (node (node (node (node (node p1477 p1477) p1477) p1478) (node (node (node p1477 p1477) p1477) p1478)) (node (node (node p1477 p1477) p1477) p1478)) (node (node (node (node (node (node p1551 p1551) p1551) p1552) (node (node (node p1551 p1551) p1551) p1552)) (node (node (node p1551 p1551) p1551) p1552)) p1553))) (node (node (node (node (node (node p1477 p1477) p1477) p1478) (node (node (node p1477 p1477) p1477) p1478)) (node (node (node p1477 p1477) p1477) p1478)) (node (node (node (node (node (node p1551 p1551) p1551) p1552) (node (node (node p1551 p1551) p1551) p1552)) (node (node (node p1551 p1551) p1551) p1552)) p1553))) (node p1478 p1480)) p1553)
                have hn118 : ¬ c1 (node (node (node (node (node (node (node (node (node p1477 p1477) p1477) p1478) (node (node (node p1477 p1477) p1477) p1478)) (node (node (node p1477 p1477) p1477) p1478)) (node (node (node (node (node (node p1551 p1551) p1551) p1552) (node (node (node p1551 p1551) p1551) p1552)) (node (node (node p1551 p1551) p1551) p1552)) p1553)) (node (node (node (node (node (node p1477 p1477) p1477) p1478) (node (node (node p1477 p1477) p1477) p1478)) (node (node (node p1477 p1477) p1477) p1478)) (node (node (node (node (node (node p1551 p1551) p1551) p1552) (node (node (node p1551 p1551) p1551) p1552)) (node (node (node p1551 p1551) p1551) p1552)) p1553))) (node (node (node (node (node (node p1477 p1477) p1477) p1478) (node (node (node p1477 p1477) p1477) p1478)) (node (node (node p1477 p1477) p1477) p1478)) (node (node (node (node (node (node p1551 p1551) p1551) p1552) (node (node (node p1551 p1551) p1551) p1552)) (node (node (node p1551 p1551) p1551) p1552)) p1553))) (node p1478 p1480)) p1553 := by
                  intro h
                  obtain ⟨p1571, p1572, p1573, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn119 : ¬ c2 (node (node (node (node (node (node (node (node (node p1477 p1477) p1477) p1478) (node (node (node p1477 p1477) p1477) p1478)) (node (node (node p1477 p1477) p1477) p1478)) (node (node (node (node (node (node p1551 p1551) p1551) p1552) (node (node (node p1551 p1551) p1551) p1552)) (node (node (node p1551 p1551) p1551) p1552)) p1553)) (node (node (node (node (node (node p1477 p1477) p1477) p1478) (node (node (node p1477 p1477) p1477) p1478)) (node (node (node p1477 p1477) p1477) p1478)) (node (node (node (node (node (node p1551 p1551) p1551) p1552) (node (node (node p1551 p1551) p1551) p1552)) (node (node (node p1551 p1551) p1551) p1552)) p1553))) (node (node (node (node (node (node p1477 p1477) p1477) p1478) (node (node (node p1477 p1477) p1477) p1478)) (node (node (node p1477 p1477) p1477) p1478)) (node (node (node (node (node (node p1551 p1551) p1551) p1552) (node (node (node p1551 p1551) p1551) p1552)) (node (node (node p1551 p1551) p1551) p1552)) p1553))) (node p1478 p1480)) p1553 := by
                  intro h
                  obtain ⟨p1574, p1575, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn120 : ¬ c3 (node (node (node (node (node (node (node (node (node p1477 p1477) p1477) p1478) (node (node (node p1477 p1477) p1477) p1478)) (node (node (node p1477 p1477) p1477) p1478)) (node (node (node (node (node (node p1551 p1551) p1551) p1552) (node (node (node p1551 p1551) p1551) p1552)) (node (node (node p1551 p1551) p1551) p1552)) p1553)) (node (node (node (node (node (node p1477 p1477) p1477) p1478) (node (node (node p1477 p1477) p1477) p1478)) (node (node (node p1477 p1477) p1477) p1478)) (node (node (node (node (node (node p1551 p1551) p1551) p1552) (node (node (node p1551 p1551) p1551) p1552)) (node (node (node p1551 p1551) p1551) p1552)) p1553))) (node (node (node (node (node (node p1477 p1477) p1477) p1478) (node (node (node p1477 p1477) p1477) p1478)) (node (node (node p1477 p1477) p1477) p1478)) (node (node (node (node (node (node p1551 p1551) p1551) p1552) (node (node (node p1551 p1551) p1551) p1552)) (node (node (node p1551 p1551) p1551) p1552)) p1553))) (node p1478 p1480)) p1553 := by
                  intro h
                  obtain ⟨p1576, p1577, p1578, p1579, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn121 : ¬ c4 (node (node (node (node (node (node (node (node (node p1477 p1477) p1477) p1478) (node (node (node p1477 p1477) p1477) p1478)) (node (node (node p1477 p1477) p1477) p1478)) (node (node (node (node (node (node p1551 p1551) p1551) p1552) (node (node (node p1551 p1551) p1551) p1552)) (node (node (node p1551 p1551) p1551) p1552)) p1553)) (node (node (node (node (node (node p1477 p1477) p1477) p1478) (node (node (node p1477 p1477) p1477) p1478)) (node (node (node p1477 p1477) p1477) p1478)) (node (node (node (node (node (node p1551 p1551) p1551) p1552) (node (node (node p1551 p1551) p1551) p1552)) (node (node (node p1551 p1551) p1551) p1552)) p1553))) (node (node (node (node (node (node p1477 p1477) p1477) p1478) (node (node (node p1477 p1477) p1477) p1478)) (node (node (node p1477 p1477) p1477) p1478)) (node (node (node (node (node (node p1551 p1551) p1551) p1552) (node (node (node p1551 p1551) p1551) p1552)) (node (node (node p1551 p1551) p1551) p1552)) p1553))) (node p1478 p1480)) p1553 := by
                  intro h
                  obtain ⟨p1580, p1581, p1582, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hy122 : c5 (node (node (node (node (node (node (node (node (node p1477 p1477) p1477) p1478) (node (node (node p1477 p1477) p1477) p1478)) (node (node (node p1477 p1477) p1477) p1478)) (node (node (node (node (node (node p1551 p1551) p1551) p1552) (node (node (node p1551 p1551) p1551) p1552)) (node (node (node p1551 p1551) p1551) p1552)) p1553)) (node (node (node (node (node (node p1477 p1477) p1477) p1478) (node (node (node p1477 p1477) p1477) p1478)) (node (node (node p1477 p1477) p1477) p1478)) (node (node (node (node (node (node p1551 p1551) p1551) p1552) (node (node (node p1551 p1551) p1551) p1552)) (node (node (node p1551 p1551) p1551) p1552)) p1553))) (node (node (node (node (node (node p1477 p1477) p1477) p1478) (node (node (node p1477 p1477) p1477) p1478)) (node (node (node p1477 p1477) p1477) p1478)) (node (node (node (node (node (node p1551 p1551) p1551) p1552) (node (node (node p1551 p1551) p1551) p1552)) (node (node (node p1551 p1551) p1551) p1552)) p1553))) (node p1478 p1480)) p1553 := c5_intro (node (node (node p1477 p1477) p1477) p1478) (node (node (node p1551 p1551) p1551) p1552) p1553 (node p1478 p1480)
                rw [op_c5 hn118 hn119 hn120 hn121 hy122]
                show (node p1478 p1480) = (node p1478 p1480)
                rfl
              · by_cases hm123 : c4 p1479 v2
                · obtain ⟨p1587, p1588, p1589, ea123, eb123⟩ := c4_elim hm123
                  have e123_0 : (node (node (node (node (node (node p1587 p1587) p1587) (node (node p1587 p1587) p1587)) (node (node p1587 p1587) p1587)) p1588) p1589) = v2 := by grind
                  subst e123_0
                  have e123_1 : (node (node (node (node (node p1587 p1587) p1587) (node (node p1587 p1587) p1587)) (node (node p1587 p1587) p1587)) p1588) = p1479 := by grind
                  subst e123_1
                  rw [op_c4 hm105 hm111 hm117 hm123]
                  show (node p1478 p1480) = (op (node (node (node (node (node (node (node (node (node p1477 p1477) p1477) p1478) (node (node (node p1477 p1477) p1477) p1478)) (node (node (node p1477 p1477) p1477) p1478)) (node (node (node (node (node p1587 p1587) p1587) (node (node p1587 p1587) p1587)) (node (node p1587 p1587) p1587)) p1588)) (node (node (node (node (node (node p1477 p1477) p1477) p1478) (node (node (node p1477 p1477) p1477) p1478)) (node (node (node p1477 p1477) p1477) p1478)) (node (node (node (node (node p1587 p1587) p1587) (node (node p1587 p1587) p1587)) (node (node p1587 p1587) p1587)) p1588))) (node (node (node (node (node (node p1477 p1477) p1477) p1478) (node (node (node p1477 p1477) p1477) p1478)) (node (node (node p1477 p1477) p1477) p1478)) (node (node (node (node (node p1587 p1587) p1587) (node (node p1587 p1587) p1587)) (node (node p1587 p1587) p1587)) p1588))) (node p1478 p1480)) p1588)
                  have hn124 : ¬ c1 (node (node (node (node (node (node (node (node (node p1477 p1477) p1477) p1478) (node (node (node p1477 p1477) p1477) p1478)) (node (node (node p1477 p1477) p1477) p1478)) (node (node (node (node (node p1587 p1587) p1587) (node (node p1587 p1587) p1587)) (node (node p1587 p1587) p1587)) p1588)) (node (node (node (node (node (node p1477 p1477) p1477) p1478) (node (node (node p1477 p1477) p1477) p1478)) (node (node (node p1477 p1477) p1477) p1478)) (node (node (node (node (node p1587 p1587) p1587) (node (node p1587 p1587) p1587)) (node (node p1587 p1587) p1587)) p1588))) (node (node (node (node (node (node p1477 p1477) p1477) p1478) (node (node (node p1477 p1477) p1477) p1478)) (node (node (node p1477 p1477) p1477) p1478)) (node (node (node (node (node p1587 p1587) p1587) (node (node p1587 p1587) p1587)) (node (node p1587 p1587) p1587)) p1588))) (node p1478 p1480)) p1588 := by
                    intro h
                    obtain ⟨p1609, p1610, p1611, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn125 : ¬ c2 (node (node (node (node (node (node (node (node (node p1477 p1477) p1477) p1478) (node (node (node p1477 p1477) p1477) p1478)) (node (node (node p1477 p1477) p1477) p1478)) (node (node (node (node (node p1587 p1587) p1587) (node (node p1587 p1587) p1587)) (node (node p1587 p1587) p1587)) p1588)) (node (node (node (node (node (node p1477 p1477) p1477) p1478) (node (node (node p1477 p1477) p1477) p1478)) (node (node (node p1477 p1477) p1477) p1478)) (node (node (node (node (node p1587 p1587) p1587) (node (node p1587 p1587) p1587)) (node (node p1587 p1587) p1587)) p1588))) (node (node (node (node (node (node p1477 p1477) p1477) p1478) (node (node (node p1477 p1477) p1477) p1478)) (node (node (node p1477 p1477) p1477) p1478)) (node (node (node (node (node p1587 p1587) p1587) (node (node p1587 p1587) p1587)) (node (node p1587 p1587) p1587)) p1588))) (node p1478 p1480)) p1588 := by
                    intro h
                    obtain ⟨p1612, p1613, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn126 : ¬ c3 (node (node (node (node (node (node (node (node (node p1477 p1477) p1477) p1478) (node (node (node p1477 p1477) p1477) p1478)) (node (node (node p1477 p1477) p1477) p1478)) (node (node (node (node (node p1587 p1587) p1587) (node (node p1587 p1587) p1587)) (node (node p1587 p1587) p1587)) p1588)) (node (node (node (node (node (node p1477 p1477) p1477) p1478) (node (node (node p1477 p1477) p1477) p1478)) (node (node (node p1477 p1477) p1477) p1478)) (node (node (node (node (node p1587 p1587) p1587) (node (node p1587 p1587) p1587)) (node (node p1587 p1587) p1587)) p1588))) (node (node (node (node (node (node p1477 p1477) p1477) p1478) (node (node (node p1477 p1477) p1477) p1478)) (node (node (node p1477 p1477) p1477) p1478)) (node (node (node (node (node p1587 p1587) p1587) (node (node p1587 p1587) p1587)) (node (node p1587 p1587) p1587)) p1588))) (node p1478 p1480)) p1588 := by
                    intro h
                    obtain ⟨p1614, p1615, p1616, p1617, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn127 : ¬ c4 (node (node (node (node (node (node (node (node (node p1477 p1477) p1477) p1478) (node (node (node p1477 p1477) p1477) p1478)) (node (node (node p1477 p1477) p1477) p1478)) (node (node (node (node (node p1587 p1587) p1587) (node (node p1587 p1587) p1587)) (node (node p1587 p1587) p1587)) p1588)) (node (node (node (node (node (node p1477 p1477) p1477) p1478) (node (node (node p1477 p1477) p1477) p1478)) (node (node (node p1477 p1477) p1477) p1478)) (node (node (node (node (node p1587 p1587) p1587) (node (node p1587 p1587) p1587)) (node (node p1587 p1587) p1587)) p1588))) (node (node (node (node (node (node p1477 p1477) p1477) p1478) (node (node (node p1477 p1477) p1477) p1478)) (node (node (node p1477 p1477) p1477) p1478)) (node (node (node (node (node p1587 p1587) p1587) (node (node p1587 p1587) p1587)) (node (node p1587 p1587) p1587)) p1588))) (node p1478 p1480)) p1588 := by
                    intro h
                    obtain ⟨p1618, p1619, p1620, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hy128 : c5 (node (node (node (node (node (node (node (node (node p1477 p1477) p1477) p1478) (node (node (node p1477 p1477) p1477) p1478)) (node (node (node p1477 p1477) p1477) p1478)) (node (node (node (node (node p1587 p1587) p1587) (node (node p1587 p1587) p1587)) (node (node p1587 p1587) p1587)) p1588)) (node (node (node (node (node (node p1477 p1477) p1477) p1478) (node (node (node p1477 p1477) p1477) p1478)) (node (node (node p1477 p1477) p1477) p1478)) (node (node (node (node (node p1587 p1587) p1587) (node (node p1587 p1587) p1587)) (node (node p1587 p1587) p1587)) p1588))) (node (node (node (node (node (node p1477 p1477) p1477) p1478) (node (node (node p1477 p1477) p1477) p1478)) (node (node (node p1477 p1477) p1477) p1478)) (node (node (node (node (node p1587 p1587) p1587) (node (node p1587 p1587) p1587)) (node (node p1587 p1587) p1587)) p1588))) (node p1478 p1480)) p1588 := c5_intro (node (node (node p1477 p1477) p1477) p1478) (node (node p1587 p1587) p1587) p1588 (node p1478 p1480)
                  rw [op_c5 hn124 hn125 hn126 hn127 hy128]
                  show (node p1478 p1480) = (node p1478 p1480)
                  rfl
                · by_cases hm129 : c5 p1479 v2
                  · obtain ⟨p1625, p1626, p1627, p1628, ea129, eb129⟩ := c5_elim hm129
                    have e129_0 : (node (node (node (node (node (node p1625 p1625) p1625) (node (node (node p1626 p1626) p1626) v2)) (node (node (node p1625 p1625) p1625) (node (node (node p1626 p1626) p1626) v2))) (node (node (node p1625 p1625) p1625) (node (node (node p1626 p1626) p1626) v2))) p1628) = p1479 := by grind
                    subst e129_0
                    have e129_1 : v2 = p1627 := by grind
                    subst e129_1
                    rw [op_c5 hm105 hm111 hm117 hm123 hm129]
                    show (node p1478 p1480) = (op (node (node (node (node (node (node (node (node (node p1477 p1477) p1477) p1478) (node (node (node p1477 p1477) p1477) p1478)) (node (node (node p1477 p1477) p1477) p1478)) (node (node (node (node (node (node p1625 p1625) p1625) (node (node (node p1626 p1626) p1626) v2)) (node (node (node p1625 p1625) p1625) (node (node (node p1626 p1626) p1626) v2))) (node (node (node p1625 p1625) p1625) (node (node (node p1626 p1626) p1626) v2))) p1628)) (node (node (node (node (node (node p1477 p1477) p1477) p1478) (node (node (node p1477 p1477) p1477) p1478)) (node (node (node p1477 p1477) p1477) p1478)) (node (node (node (node (node (node p1625 p1625) p1625) (node (node (node p1626 p1626) p1626) v2)) (node (node (node p1625 p1625) p1625) (node (node (node p1626 p1626) p1626) v2))) (node (node (node p1625 p1625) p1625) (node (node (node p1626 p1626) p1626) v2))) p1628))) (node (node (node (node (node (node p1477 p1477) p1477) p1478) (node (node (node p1477 p1477) p1477) p1478)) (node (node (node p1477 p1477) p1477) p1478)) (node (node (node (node (node (node p1625 p1625) p1625) (node (node (node p1626 p1626) p1626) v2)) (node (node (node p1625 p1625) p1625) (node (node (node p1626 p1626) p1626) v2))) (node (node (node p1625 p1625) p1625) (node (node (node p1626 p1626) p1626) v2))) p1628))) (node p1478 p1480)) p1628)
                    have hn130 : ¬ c1 (node (node (node (node (node (node (node (node (node p1477 p1477) p1477) p1478) (node (node (node p1477 p1477) p1477) p1478)) (node (node (node p1477 p1477) p1477) p1478)) (node (node (node (node (node (node p1625 p1625) p1625) (node (node (node p1626 p1626) p1626) v2)) (node (node (node p1625 p1625) p1625) (node (node (node p1626 p1626) p1626) v2))) (node (node (node p1625 p1625) p1625) (node (node (node p1626 p1626) p1626) v2))) p1628)) (node (node (node (node (node (node p1477 p1477) p1477) p1478) (node (node (node p1477 p1477) p1477) p1478)) (node (node (node p1477 p1477) p1477) p1478)) (node (node (node (node (node (node p1625 p1625) p1625) (node (node (node p1626 p1626) p1626) v2)) (node (node (node p1625 p1625) p1625) (node (node (node p1626 p1626) p1626) v2))) (node (node (node p1625 p1625) p1625) (node (node (node p1626 p1626) p1626) v2))) p1628))) (node (node (node (node (node (node p1477 p1477) p1477) p1478) (node (node (node p1477 p1477) p1477) p1478)) (node (node (node p1477 p1477) p1477) p1478)) (node (node (node (node (node (node p1625 p1625) p1625) (node (node (node p1626 p1626) p1626) v2)) (node (node (node p1625 p1625) p1625) (node (node (node p1626 p1626) p1626) v2))) (node (node (node p1625 p1625) p1625) (node (node (node p1626 p1626) p1626) v2))) p1628))) (node p1478 p1480)) p1628 := by
                      intro h
                      obtain ⟨p1652, p1653, p1654, ea, eb⟩ := c1_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn131 : ¬ c2 (node (node (node (node (node (node (node (node (node p1477 p1477) p1477) p1478) (node (node (node p1477 p1477) p1477) p1478)) (node (node (node p1477 p1477) p1477) p1478)) (node (node (node (node (node (node p1625 p1625) p1625) (node (node (node p1626 p1626) p1626) v2)) (node (node (node p1625 p1625) p1625) (node (node (node p1626 p1626) p1626) v2))) (node (node (node p1625 p1625) p1625) (node (node (node p1626 p1626) p1626) v2))) p1628)) (node (node (node (node (node (node p1477 p1477) p1477) p1478) (node (node (node p1477 p1477) p1477) p1478)) (node (node (node p1477 p1477) p1477) p1478)) (node (node (node (node (node (node p1625 p1625) p1625) (node (node (node p1626 p1626) p1626) v2)) (node (node (node p1625 p1625) p1625) (node (node (node p1626 p1626) p1626) v2))) (node (node (node p1625 p1625) p1625) (node (node (node p1626 p1626) p1626) v2))) p1628))) (node (node (node (node (node (node p1477 p1477) p1477) p1478) (node (node (node p1477 p1477) p1477) p1478)) (node (node (node p1477 p1477) p1477) p1478)) (node (node (node (node (node (node p1625 p1625) p1625) (node (node (node p1626 p1626) p1626) v2)) (node (node (node p1625 p1625) p1625) (node (node (node p1626 p1626) p1626) v2))) (node (node (node p1625 p1625) p1625) (node (node (node p1626 p1626) p1626) v2))) p1628))) (node p1478 p1480)) p1628 := by
                      intro h
                      obtain ⟨p1655, p1656, ea, eb⟩ := c2_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn132 : ¬ c3 (node (node (node (node (node (node (node (node (node p1477 p1477) p1477) p1478) (node (node (node p1477 p1477) p1477) p1478)) (node (node (node p1477 p1477) p1477) p1478)) (node (node (node (node (node (node p1625 p1625) p1625) (node (node (node p1626 p1626) p1626) v2)) (node (node (node p1625 p1625) p1625) (node (node (node p1626 p1626) p1626) v2))) (node (node (node p1625 p1625) p1625) (node (node (node p1626 p1626) p1626) v2))) p1628)) (node (node (node (node (node (node p1477 p1477) p1477) p1478) (node (node (node p1477 p1477) p1477) p1478)) (node (node (node p1477 p1477) p1477) p1478)) (node (node (node (node (node (node p1625 p1625) p1625) (node (node (node p1626 p1626) p1626) v2)) (node (node (node p1625 p1625) p1625) (node (node (node p1626 p1626) p1626) v2))) (node (node (node p1625 p1625) p1625) (node (node (node p1626 p1626) p1626) v2))) p1628))) (node (node (node (node (node (node p1477 p1477) p1477) p1478) (node (node (node p1477 p1477) p1477) p1478)) (node (node (node p1477 p1477) p1477) p1478)) (node (node (node (node (node (node p1625 p1625) p1625) (node (node (node p1626 p1626) p1626) v2)) (node (node (node p1625 p1625) p1625) (node (node (node p1626 p1626) p1626) v2))) (node (node (node p1625 p1625) p1625) (node (node (node p1626 p1626) p1626) v2))) p1628))) (node p1478 p1480)) p1628 := by
                      intro h
                      obtain ⟨p1657, p1658, p1659, p1660, ea, eb⟩ := c3_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn133 : ¬ c4 (node (node (node (node (node (node (node (node (node p1477 p1477) p1477) p1478) (node (node (node p1477 p1477) p1477) p1478)) (node (node (node p1477 p1477) p1477) p1478)) (node (node (node (node (node (node p1625 p1625) p1625) (node (node (node p1626 p1626) p1626) v2)) (node (node (node p1625 p1625) p1625) (node (node (node p1626 p1626) p1626) v2))) (node (node (node p1625 p1625) p1625) (node (node (node p1626 p1626) p1626) v2))) p1628)) (node (node (node (node (node (node p1477 p1477) p1477) p1478) (node (node (node p1477 p1477) p1477) p1478)) (node (node (node p1477 p1477) p1477) p1478)) (node (node (node (node (node (node p1625 p1625) p1625) (node (node (node p1626 p1626) p1626) v2)) (node (node (node p1625 p1625) p1625) (node (node (node p1626 p1626) p1626) v2))) (node (node (node p1625 p1625) p1625) (node (node (node p1626 p1626) p1626) v2))) p1628))) (node (node (node (node (node (node p1477 p1477) p1477) p1478) (node (node (node p1477 p1477) p1477) p1478)) (node (node (node p1477 p1477) p1477) p1478)) (node (node (node (node (node (node p1625 p1625) p1625) (node (node (node p1626 p1626) p1626) v2)) (node (node (node p1625 p1625) p1625) (node (node (node p1626 p1626) p1626) v2))) (node (node (node p1625 p1625) p1625) (node (node (node p1626 p1626) p1626) v2))) p1628))) (node p1478 p1480)) p1628 := by
                      intro h
                      obtain ⟨p1661, p1662, p1663, ea, eb⟩ := c4_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hy134 : c5 (node (node (node (node (node (node (node (node (node p1477 p1477) p1477) p1478) (node (node (node p1477 p1477) p1477) p1478)) (node (node (node p1477 p1477) p1477) p1478)) (node (node (node (node (node (node p1625 p1625) p1625) (node (node (node p1626 p1626) p1626) v2)) (node (node (node p1625 p1625) p1625) (node (node (node p1626 p1626) p1626) v2))) (node (node (node p1625 p1625) p1625) (node (node (node p1626 p1626) p1626) v2))) p1628)) (node (node (node (node (node (node p1477 p1477) p1477) p1478) (node (node (node p1477 p1477) p1477) p1478)) (node (node (node p1477 p1477) p1477) p1478)) (node (node (node (node (node (node p1625 p1625) p1625) (node (node (node p1626 p1626) p1626) v2)) (node (node (node p1625 p1625) p1625) (node (node (node p1626 p1626) p1626) v2))) (node (node (node p1625 p1625) p1625) (node (node (node p1626 p1626) p1626) v2))) p1628))) (node (node (node (node (node (node p1477 p1477) p1477) p1478) (node (node (node p1477 p1477) p1477) p1478)) (node (node (node p1477 p1477) p1477) p1478)) (node (node (node (node (node (node p1625 p1625) p1625) (node (node (node p1626 p1626) p1626) v2)) (node (node (node p1625 p1625) p1625) (node (node (node p1626 p1626) p1626) v2))) (node (node (node p1625 p1625) p1625) (node (node (node p1626 p1626) p1626) v2))) p1628))) (node p1478 p1480)) p1628 := c5_intro (node (node (node p1477 p1477) p1477) p1478) (node (node (node p1625 p1625) p1625) (node (node (node p1626 p1626) p1626) v2)) p1628 (node p1478 p1480)
                    rw [op_c5 hn130 hn131 hn132 hn133 hy134]
                    show (node p1478 p1480) = (node p1478 p1480)
                    rfl
                  · rw [op_free hm105 hm111 hm117 hm123 hm129]
                    show (node p1478 p1480) = (op (node (node (node (node (node (node (node (node (node p1477 p1477) p1477) p1478) (node (node (node p1477 p1477) p1477) p1478)) (node (node (node p1477 p1477) p1477) p1478)) p1479) (node (node (node (node (node (node p1477 p1477) p1477) p1478) (node (node (node p1477 p1477) p1477) p1478)) (node (node (node p1477 p1477) p1477) p1478)) p1479)) (node (node (node (node (node (node p1477 p1477) p1477) p1478) (node (node (node p1477 p1477) p1477) p1478)) (node (node (node p1477 p1477) p1477) p1478)) p1479)) (node p1478 p1480)) (node p1479 v2))
                    have hn135 : ¬ c1 (node (node (node (node (node (node (node (node (node p1477 p1477) p1477) p1478) (node (node (node p1477 p1477) p1477) p1478)) (node (node (node p1477 p1477) p1477) p1478)) p1479) (node (node (node (node (node (node p1477 p1477) p1477) p1478) (node (node (node p1477 p1477) p1477) p1478)) (node (node (node p1477 p1477) p1477) p1478)) p1479)) (node (node (node (node (node (node p1477 p1477) p1477) p1478) (node (node (node p1477 p1477) p1477) p1478)) (node (node (node p1477 p1477) p1477) p1478)) p1479)) (node p1478 p1480)) (node p1479 v2) := by
                      intro h
                      obtain ⟨p1668, p1669, p1670, ea, eb⟩ := c1_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn136 : ¬ c2 (node (node (node (node (node (node (node (node (node p1477 p1477) p1477) p1478) (node (node (node p1477 p1477) p1477) p1478)) (node (node (node p1477 p1477) p1477) p1478)) p1479) (node (node (node (node (node (node p1477 p1477) p1477) p1478) (node (node (node p1477 p1477) p1477) p1478)) (node (node (node p1477 p1477) p1477) p1478)) p1479)) (node (node (node (node (node (node p1477 p1477) p1477) p1478) (node (node (node p1477 p1477) p1477) p1478)) (node (node (node p1477 p1477) p1477) p1478)) p1479)) (node p1478 p1480)) (node p1479 v2) := by
                      intro h
                      obtain ⟨p1671, p1672, ea, eb⟩ := c2_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hy137 : c3 (node (node (node (node (node (node (node (node (node p1477 p1477) p1477) p1478) (node (node (node p1477 p1477) p1477) p1478)) (node (node (node p1477 p1477) p1477) p1478)) p1479) (node (node (node (node (node (node p1477 p1477) p1477) p1478) (node (node (node p1477 p1477) p1477) p1478)) (node (node (node p1477 p1477) p1477) p1478)) p1479)) (node (node (node (node (node (node p1477 p1477) p1477) p1478) (node (node (node p1477 p1477) p1477) p1478)) (node (node (node p1477 p1477) p1477) p1478)) p1479)) (node p1478 p1480)) (node p1479 v2) := c3_intro (node (node (node p1477 p1477) p1477) p1478) p1479 (node p1478 p1480) v2
                    rw [op_c3 hn135 hn136 hy137]
                    show (node p1478 p1480) = (node p1478 p1480)
                    rfl
        · by_cases hm138 : c4 v1 v0
          · obtain ⟨p1677, p1678, p1679, ea138, eb138⟩ := c4_elim hm138
            have e138_0 : (node (node (node (node (node (node p1677 p1677) p1677) (node (node p1677 p1677) p1677)) (node (node p1677 p1677) p1677)) p1678) p1679) = v0 := by grind
            subst e138_0
            have e138_1 : (node (node (node (node (node p1677 p1677) p1677) (node (node p1677 p1677) p1677)) (node (node p1677 p1677) p1677)) p1678) = v1 := by grind
            subst e138_1
            rw [op_c4 hm36 hm70 hm104 hm138]
            show (node (node (node (node (node (node p1677 p1677) p1677) (node (node p1677 p1677) p1677)) (node (node p1677 p1677) p1677)) p1678) p1679) = (op (node (node (node (node (node (node (node (node p1677 p1677) p1677) (node (node p1677 p1677) p1677)) (node (node p1677 p1677) p1677)) p1678) (node (node (node (node (node p1677 p1677) p1677) (node (node p1677 p1677) p1677)) (node (node p1677 p1677) p1677)) p1678)) (node (node (node (node (node p1677 p1677) p1677) (node (node p1677 p1677) p1677)) (node (node p1677 p1677) p1677)) p1678)) (node (node (node (node (node (node p1677 p1677) p1677) (node (node p1677 p1677) p1677)) (node (node p1677 p1677) p1677)) p1678) p1679)) (op p1678 v2))
            by_cases hm139 : c1 p1678 v2
            · obtain ⟨p1694, p1695, p1696, ea139, eb139⟩ := c1_elim hm139
              have e139_0 : (node (node p1694 p1695) p1696) = v2 := by grind
              subst e139_0
              have e139_1 : (node (node (node p1694 p1694) p1694) p1695) = p1678 := by grind
              subst e139_1
              rw [op_c1 hm139]
              show (node (node (node (node (node (node p1677 p1677) p1677) (node (node p1677 p1677) p1677)) (node (node p1677 p1677) p1677)) (node (node (node p1694 p1694) p1694) p1695)) p1679) = (op (node (node (node (node (node (node (node (node p1677 p1677) p1677) (node (node p1677 p1677) p1677)) (node (node p1677 p1677) p1677)) (node (node (node p1694 p1694) p1694) p1695)) (node (node (node (node (node p1677 p1677) p1677) (node (node p1677 p1677) p1677)) (node (node p1677 p1677) p1677)) (node (node (node p1694 p1694) p1694) p1695))) (node (node (node (node (node p1677 p1677) p1677) (node (node p1677 p1677) p1677)) (node (node p1677 p1677) p1677)) (node (node (node p1694 p1694) p1694) p1695))) (node (node (node (node (node (node p1677 p1677) p1677) (node (node p1677 p1677) p1677)) (node (node p1677 p1677) p1677)) (node (node (node p1694 p1694) p1694) p1695)) p1679)) p1695)
              have hn140 : ¬ c1 (node (node (node (node (node (node (node (node p1677 p1677) p1677) (node (node p1677 p1677) p1677)) (node (node p1677 p1677) p1677)) (node (node (node p1694 p1694) p1694) p1695)) (node (node (node (node (node p1677 p1677) p1677) (node (node p1677 p1677) p1677)) (node (node p1677 p1677) p1677)) (node (node (node p1694 p1694) p1694) p1695))) (node (node (node (node (node p1677 p1677) p1677) (node (node p1677 p1677) p1677)) (node (node p1677 p1677) p1677)) (node (node (node p1694 p1694) p1694) p1695))) (node (node (node (node (node (node p1677 p1677) p1677) (node (node p1677 p1677) p1677)) (node (node p1677 p1677) p1677)) (node (node (node p1694 p1694) p1694) p1695)) p1679)) p1695 := by
                intro h
                obtain ⟨p1711, p1712, p1713, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn141 : ¬ c2 (node (node (node (node (node (node (node (node p1677 p1677) p1677) (node (node p1677 p1677) p1677)) (node (node p1677 p1677) p1677)) (node (node (node p1694 p1694) p1694) p1695)) (node (node (node (node (node p1677 p1677) p1677) (node (node p1677 p1677) p1677)) (node (node p1677 p1677) p1677)) (node (node (node p1694 p1694) p1694) p1695))) (node (node (node (node (node p1677 p1677) p1677) (node (node p1677 p1677) p1677)) (node (node p1677 p1677) p1677)) (node (node (node p1694 p1694) p1694) p1695))) (node (node (node (node (node (node p1677 p1677) p1677) (node (node p1677 p1677) p1677)) (node (node p1677 p1677) p1677)) (node (node (node p1694 p1694) p1694) p1695)) p1679)) p1695 := by
                intro h
                obtain ⟨p1714, p1715, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn142 : ¬ c3 (node (node (node (node (node (node (node (node p1677 p1677) p1677) (node (node p1677 p1677) p1677)) (node (node p1677 p1677) p1677)) (node (node (node p1694 p1694) p1694) p1695)) (node (node (node (node (node p1677 p1677) p1677) (node (node p1677 p1677) p1677)) (node (node p1677 p1677) p1677)) (node (node (node p1694 p1694) p1694) p1695))) (node (node (node (node (node p1677 p1677) p1677) (node (node p1677 p1677) p1677)) (node (node p1677 p1677) p1677)) (node (node (node p1694 p1694) p1694) p1695))) (node (node (node (node (node (node p1677 p1677) p1677) (node (node p1677 p1677) p1677)) (node (node p1677 p1677) p1677)) (node (node (node p1694 p1694) p1694) p1695)) p1679)) p1695 := by
                intro h
                obtain ⟨p1716, p1717, p1718, p1719, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn143 : ¬ c4 (node (node (node (node (node (node (node (node p1677 p1677) p1677) (node (node p1677 p1677) p1677)) (node (node p1677 p1677) p1677)) (node (node (node p1694 p1694) p1694) p1695)) (node (node (node (node (node p1677 p1677) p1677) (node (node p1677 p1677) p1677)) (node (node p1677 p1677) p1677)) (node (node (node p1694 p1694) p1694) p1695))) (node (node (node (node (node p1677 p1677) p1677) (node (node p1677 p1677) p1677)) (node (node p1677 p1677) p1677)) (node (node (node p1694 p1694) p1694) p1695))) (node (node (node (node (node (node p1677 p1677) p1677) (node (node p1677 p1677) p1677)) (node (node p1677 p1677) p1677)) (node (node (node p1694 p1694) p1694) p1695)) p1679)) p1695 := by
                intro h
                obtain ⟨p1720, p1721, p1722, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hy144 : c5 (node (node (node (node (node (node (node (node p1677 p1677) p1677) (node (node p1677 p1677) p1677)) (node (node p1677 p1677) p1677)) (node (node (node p1694 p1694) p1694) p1695)) (node (node (node (node (node p1677 p1677) p1677) (node (node p1677 p1677) p1677)) (node (node p1677 p1677) p1677)) (node (node (node p1694 p1694) p1694) p1695))) (node (node (node (node (node p1677 p1677) p1677) (node (node p1677 p1677) p1677)) (node (node p1677 p1677) p1677)) (node (node (node p1694 p1694) p1694) p1695))) (node (node (node (node (node (node p1677 p1677) p1677) (node (node p1677 p1677) p1677)) (node (node p1677 p1677) p1677)) (node (node (node p1694 p1694) p1694) p1695)) p1679)) p1695 := c5_intro (node (node p1677 p1677) p1677) p1694 p1695 (node (node (node (node (node (node p1677 p1677) p1677) (node (node p1677 p1677) p1677)) (node (node p1677 p1677) p1677)) (node (node (node p1694 p1694) p1694) p1695)) p1679)
              rw [op_c5 hn140 hn141 hn142 hn143 hy144]
              show (node (node (node (node (node (node p1677 p1677) p1677) (node (node p1677 p1677) p1677)) (node (node p1677 p1677) p1677)) (node (node (node p1694 p1694) p1694) p1695)) p1679) = (node (node (node (node (node (node p1677 p1677) p1677) (node (node p1677 p1677) p1677)) (node (node p1677 p1677) p1677)) (node (node (node p1694 p1694) p1694) p1695)) p1679)
              rfl
            · by_cases hm145 : c2 p1678 v2
              · obtain ⟨p1727, p1728, ea145, eb145⟩ := c2_elim hm145
                have e145_0 : (node (node (node (node (node p1727 p1727) p1727) (node (node p1727 p1727) p1727)) (node (node p1727 p1727) p1727)) v2) = p1678 := by grind
                subst e145_0
                have e145_1 : v2 = p1728 := by grind
                subst e145_1
                rw [op_c2 hm139 hm145]
                show (node (node (node (node (node (node p1677 p1677) p1677) (node (node p1677 p1677) p1677)) (node (node p1677 p1677) p1677)) (node (node (node (node (node p1727 p1727) p1727) (node (node p1727 p1727) p1727)) (node (node p1727 p1727) p1727)) v2)) p1679) = (op (node (node (node (node (node (node (node (node p1677 p1677) p1677) (node (node p1677 p1677) p1677)) (node (node p1677 p1677) p1677)) (node (node (node (node (node p1727 p1727) p1727) (node (node p1727 p1727) p1727)) (node (node p1727 p1727) p1727)) v2)) (node (node (node (node (node p1677 p1677) p1677) (node (node p1677 p1677) p1677)) (node (node p1677 p1677) p1677)) (node (node (node (node (node p1727 p1727) p1727) (node (node p1727 p1727) p1727)) (node (node p1727 p1727) p1727)) v2))) (node (node (node (node (node p1677 p1677) p1677) (node (node p1677 p1677) p1677)) (node (node p1677 p1677) p1677)) (node (node (node (node (node p1727 p1727) p1727) (node (node p1727 p1727) p1727)) (node (node p1727 p1727) p1727)) v2))) (node (node (node (node (node (node p1677 p1677) p1677) (node (node p1677 p1677) p1677)) (node (node p1677 p1677) p1677)) (node (node (node (node (node p1727 p1727) p1727) (node (node p1727 p1727) p1727)) (node (node p1727 p1727) p1727)) v2)) p1679)) v2)
                have hn146 : ¬ c1 (node (node (node (node (node (node (node (node p1677 p1677) p1677) (node (node p1677 p1677) p1677)) (node (node p1677 p1677) p1677)) (node (node (node (node (node p1727 p1727) p1727) (node (node p1727 p1727) p1727)) (node (node p1727 p1727) p1727)) v2)) (node (node (node (node (node p1677 p1677) p1677) (node (node p1677 p1677) p1677)) (node (node p1677 p1677) p1677)) (node (node (node (node (node p1727 p1727) p1727) (node (node p1727 p1727) p1727)) (node (node p1727 p1727) p1727)) v2))) (node (node (node (node (node p1677 p1677) p1677) (node (node p1677 p1677) p1677)) (node (node p1677 p1677) p1677)) (node (node (node (node (node p1727 p1727) p1727) (node (node p1727 p1727) p1727)) (node (node p1727 p1727) p1727)) v2))) (node (node (node (node (node (node p1677 p1677) p1677) (node (node p1677 p1677) p1677)) (node (node p1677 p1677) p1677)) (node (node (node (node (node p1727 p1727) p1727) (node (node p1727 p1727) p1727)) (node (node p1727 p1727) p1727)) v2)) p1679)) v2 := by
                  intro h
                  obtain ⟨p1745, p1746, p1747, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn147 : ¬ c2 (node (node (node (node (node (node (node (node p1677 p1677) p1677) (node (node p1677 p1677) p1677)) (node (node p1677 p1677) p1677)) (node (node (node (node (node p1727 p1727) p1727) (node (node p1727 p1727) p1727)) (node (node p1727 p1727) p1727)) v2)) (node (node (node (node (node p1677 p1677) p1677) (node (node p1677 p1677) p1677)) (node (node p1677 p1677) p1677)) (node (node (node (node (node p1727 p1727) p1727) (node (node p1727 p1727) p1727)) (node (node p1727 p1727) p1727)) v2))) (node (node (node (node (node p1677 p1677) p1677) (node (node p1677 p1677) p1677)) (node (node p1677 p1677) p1677)) (node (node (node (node (node p1727 p1727) p1727) (node (node p1727 p1727) p1727)) (node (node p1727 p1727) p1727)) v2))) (node (node (node (node (node (node p1677 p1677) p1677) (node (node p1677 p1677) p1677)) (node (node p1677 p1677) p1677)) (node (node (node (node (node p1727 p1727) p1727) (node (node p1727 p1727) p1727)) (node (node p1727 p1727) p1727)) v2)) p1679)) v2 := by
                  intro h
                  obtain ⟨p1748, p1749, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn148 : ¬ c3 (node (node (node (node (node (node (node (node p1677 p1677) p1677) (node (node p1677 p1677) p1677)) (node (node p1677 p1677) p1677)) (node (node (node (node (node p1727 p1727) p1727) (node (node p1727 p1727) p1727)) (node (node p1727 p1727) p1727)) v2)) (node (node (node (node (node p1677 p1677) p1677) (node (node p1677 p1677) p1677)) (node (node p1677 p1677) p1677)) (node (node (node (node (node p1727 p1727) p1727) (node (node p1727 p1727) p1727)) (node (node p1727 p1727) p1727)) v2))) (node (node (node (node (node p1677 p1677) p1677) (node (node p1677 p1677) p1677)) (node (node p1677 p1677) p1677)) (node (node (node (node (node p1727 p1727) p1727) (node (node p1727 p1727) p1727)) (node (node p1727 p1727) p1727)) v2))) (node (node (node (node (node (node p1677 p1677) p1677) (node (node p1677 p1677) p1677)) (node (node p1677 p1677) p1677)) (node (node (node (node (node p1727 p1727) p1727) (node (node p1727 p1727) p1727)) (node (node p1727 p1727) p1727)) v2)) p1679)) v2 := by
                  intro h
                  obtain ⟨p1750, p1751, p1752, p1753, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn149 : ¬ c4 (node (node (node (node (node (node (node (node p1677 p1677) p1677) (node (node p1677 p1677) p1677)) (node (node p1677 p1677) p1677)) (node (node (node (node (node p1727 p1727) p1727) (node (node p1727 p1727) p1727)) (node (node p1727 p1727) p1727)) v2)) (node (node (node (node (node p1677 p1677) p1677) (node (node p1677 p1677) p1677)) (node (node p1677 p1677) p1677)) (node (node (node (node (node p1727 p1727) p1727) (node (node p1727 p1727) p1727)) (node (node p1727 p1727) p1727)) v2))) (node (node (node (node (node p1677 p1677) p1677) (node (node p1677 p1677) p1677)) (node (node p1677 p1677) p1677)) (node (node (node (node (node p1727 p1727) p1727) (node (node p1727 p1727) p1727)) (node (node p1727 p1727) p1727)) v2))) (node (node (node (node (node (node p1677 p1677) p1677) (node (node p1677 p1677) p1677)) (node (node p1677 p1677) p1677)) (node (node (node (node (node p1727 p1727) p1727) (node (node p1727 p1727) p1727)) (node (node p1727 p1727) p1727)) v2)) p1679)) v2 := by
                  intro h
                  obtain ⟨p1754, p1755, p1756, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hy150 : c5 (node (node (node (node (node (node (node (node p1677 p1677) p1677) (node (node p1677 p1677) p1677)) (node (node p1677 p1677) p1677)) (node (node (node (node (node p1727 p1727) p1727) (node (node p1727 p1727) p1727)) (node (node p1727 p1727) p1727)) v2)) (node (node (node (node (node p1677 p1677) p1677) (node (node p1677 p1677) p1677)) (node (node p1677 p1677) p1677)) (node (node (node (node (node p1727 p1727) p1727) (node (node p1727 p1727) p1727)) (node (node p1727 p1727) p1727)) v2))) (node (node (node (node (node p1677 p1677) p1677) (node (node p1677 p1677) p1677)) (node (node p1677 p1677) p1677)) (node (node (node (node (node p1727 p1727) p1727) (node (node p1727 p1727) p1727)) (node (node p1727 p1727) p1727)) v2))) (node (node (node (node (node (node p1677 p1677) p1677) (node (node p1677 p1677) p1677)) (node (node p1677 p1677) p1677)) (node (node (node (node (node p1727 p1727) p1727) (node (node p1727 p1727) p1727)) (node (node p1727 p1727) p1727)) v2)) p1679)) v2 := c5_intro (node (node p1677 p1677) p1677) (node (node p1727 p1727) p1727) v2 (node (node (node (node (node (node p1677 p1677) p1677) (node (node p1677 p1677) p1677)) (node (node p1677 p1677) p1677)) (node (node (node (node (node p1727 p1727) p1727) (node (node p1727 p1727) p1727)) (node (node p1727 p1727) p1727)) v2)) p1679)
                rw [op_c5 hn146 hn147 hn148 hn149 hy150]
                show (node (node (node (node (node (node p1677 p1677) p1677) (node (node p1677 p1677) p1677)) (node (node p1677 p1677) p1677)) (node (node (node (node (node p1727 p1727) p1727) (node (node p1727 p1727) p1727)) (node (node p1727 p1727) p1727)) v2)) p1679) = (node (node (node (node (node (node p1677 p1677) p1677) (node (node p1677 p1677) p1677)) (node (node p1677 p1677) p1677)) (node (node (node (node (node p1727 p1727) p1727) (node (node p1727 p1727) p1727)) (node (node p1727 p1727) p1727)) v2)) p1679)
                rfl
              · by_cases hm151 : c3 p1678 v2
                · obtain ⟨p1761, p1762, p1763, p1764, ea151, eb151⟩ := c3_elim hm151
                  have e151_0 : (node p1762 p1764) = v2 := by grind
                  subst e151_0
                  have e151_1 : (node (node (node (node (node (node p1761 p1761) p1761) p1762) (node (node (node p1761 p1761) p1761) p1762)) (node (node (node p1761 p1761) p1761) p1762)) p1763) = p1678 := by grind
                  subst e151_1
                  rw [op_c3 hm139 hm145 hm151]
                  show (node (node (node (node (node (node p1677 p1677) p1677) (node (node p1677 p1677) p1677)) (node (node p1677 p1677) p1677)) (node (node (node (node (node (node p1761 p1761) p1761) p1762) (node (node (node p1761 p1761) p1761) p1762)) (node (node (node p1761 p1761) p1761) p1762)) p1763)) p1679) = (op (node (node (node (node (node (node (node (node p1677 p1677) p1677) (node (node p1677 p1677) p1677)) (node (node p1677 p1677) p1677)) (node (node (node (node (node (node p1761 p1761) p1761) p1762) (node (node (node p1761 p1761) p1761) p1762)) (node (node (node p1761 p1761) p1761) p1762)) p1763)) (node (node (node (node (node p1677 p1677) p1677) (node (node p1677 p1677) p1677)) (node (node p1677 p1677) p1677)) (node (node (node (node (node (node p1761 p1761) p1761) p1762) (node (node (node p1761 p1761) p1761) p1762)) (node (node (node p1761 p1761) p1761) p1762)) p1763))) (node (node (node (node (node p1677 p1677) p1677) (node (node p1677 p1677) p1677)) (node (node p1677 p1677) p1677)) (node (node (node (node (node (node p1761 p1761) p1761) p1762) (node (node (node p1761 p1761) p1761) p1762)) (node (node (node p1761 p1761) p1761) p1762)) p1763))) (node (node (node (node (node (node p1677 p1677) p1677) (node (node p1677 p1677) p1677)) (node (node p1677 p1677) p1677)) (node (node (node (node (node (node p1761 p1761) p1761) p1762) (node (node (node p1761 p1761) p1761) p1762)) (node (node (node p1761 p1761) p1761) p1762)) p1763)) p1679)) p1763)
                  have hn152 : ¬ c1 (node (node (node (node (node (node (node (node p1677 p1677) p1677) (node (node p1677 p1677) p1677)) (node (node p1677 p1677) p1677)) (node (node (node (node (node (node p1761 p1761) p1761) p1762) (node (node (node p1761 p1761) p1761) p1762)) (node (node (node p1761 p1761) p1761) p1762)) p1763)) (node (node (node (node (node p1677 p1677) p1677) (node (node p1677 p1677) p1677)) (node (node p1677 p1677) p1677)) (node (node (node (node (node (node p1761 p1761) p1761) p1762) (node (node (node p1761 p1761) p1761) p1762)) (node (node (node p1761 p1761) p1761) p1762)) p1763))) (node (node (node (node (node p1677 p1677) p1677) (node (node p1677 p1677) p1677)) (node (node p1677 p1677) p1677)) (node (node (node (node (node (node p1761 p1761) p1761) p1762) (node (node (node p1761 p1761) p1761) p1762)) (node (node (node p1761 p1761) p1761) p1762)) p1763))) (node (node (node (node (node (node p1677 p1677) p1677) (node (node p1677 p1677) p1677)) (node (node p1677 p1677) p1677)) (node (node (node (node (node (node p1761 p1761) p1761) p1762) (node (node (node p1761 p1761) p1761) p1762)) (node (node (node p1761 p1761) p1761) p1762)) p1763)) p1679)) p1763 := by
                    intro h
                    obtain ⟨p1785, p1786, p1787, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn153 : ¬ c2 (node (node (node (node (node (node (node (node p1677 p1677) p1677) (node (node p1677 p1677) p1677)) (node (node p1677 p1677) p1677)) (node (node (node (node (node (node p1761 p1761) p1761) p1762) (node (node (node p1761 p1761) p1761) p1762)) (node (node (node p1761 p1761) p1761) p1762)) p1763)) (node (node (node (node (node p1677 p1677) p1677) (node (node p1677 p1677) p1677)) (node (node p1677 p1677) p1677)) (node (node (node (node (node (node p1761 p1761) p1761) p1762) (node (node (node p1761 p1761) p1761) p1762)) (node (node (node p1761 p1761) p1761) p1762)) p1763))) (node (node (node (node (node p1677 p1677) p1677) (node (node p1677 p1677) p1677)) (node (node p1677 p1677) p1677)) (node (node (node (node (node (node p1761 p1761) p1761) p1762) (node (node (node p1761 p1761) p1761) p1762)) (node (node (node p1761 p1761) p1761) p1762)) p1763))) (node (node (node (node (node (node p1677 p1677) p1677) (node (node p1677 p1677) p1677)) (node (node p1677 p1677) p1677)) (node (node (node (node (node (node p1761 p1761) p1761) p1762) (node (node (node p1761 p1761) p1761) p1762)) (node (node (node p1761 p1761) p1761) p1762)) p1763)) p1679)) p1763 := by
                    intro h
                    obtain ⟨p1788, p1789, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn154 : ¬ c3 (node (node (node (node (node (node (node (node p1677 p1677) p1677) (node (node p1677 p1677) p1677)) (node (node p1677 p1677) p1677)) (node (node (node (node (node (node p1761 p1761) p1761) p1762) (node (node (node p1761 p1761) p1761) p1762)) (node (node (node p1761 p1761) p1761) p1762)) p1763)) (node (node (node (node (node p1677 p1677) p1677) (node (node p1677 p1677) p1677)) (node (node p1677 p1677) p1677)) (node (node (node (node (node (node p1761 p1761) p1761) p1762) (node (node (node p1761 p1761) p1761) p1762)) (node (node (node p1761 p1761) p1761) p1762)) p1763))) (node (node (node (node (node p1677 p1677) p1677) (node (node p1677 p1677) p1677)) (node (node p1677 p1677) p1677)) (node (node (node (node (node (node p1761 p1761) p1761) p1762) (node (node (node p1761 p1761) p1761) p1762)) (node (node (node p1761 p1761) p1761) p1762)) p1763))) (node (node (node (node (node (node p1677 p1677) p1677) (node (node p1677 p1677) p1677)) (node (node p1677 p1677) p1677)) (node (node (node (node (node (node p1761 p1761) p1761) p1762) (node (node (node p1761 p1761) p1761) p1762)) (node (node (node p1761 p1761) p1761) p1762)) p1763)) p1679)) p1763 := by
                    intro h
                    obtain ⟨p1790, p1791, p1792, p1793, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn155 : ¬ c4 (node (node (node (node (node (node (node (node p1677 p1677) p1677) (node (node p1677 p1677) p1677)) (node (node p1677 p1677) p1677)) (node (node (node (node (node (node p1761 p1761) p1761) p1762) (node (node (node p1761 p1761) p1761) p1762)) (node (node (node p1761 p1761) p1761) p1762)) p1763)) (node (node (node (node (node p1677 p1677) p1677) (node (node p1677 p1677) p1677)) (node (node p1677 p1677) p1677)) (node (node (node (node (node (node p1761 p1761) p1761) p1762) (node (node (node p1761 p1761) p1761) p1762)) (node (node (node p1761 p1761) p1761) p1762)) p1763))) (node (node (node (node (node p1677 p1677) p1677) (node (node p1677 p1677) p1677)) (node (node p1677 p1677) p1677)) (node (node (node (node (node (node p1761 p1761) p1761) p1762) (node (node (node p1761 p1761) p1761) p1762)) (node (node (node p1761 p1761) p1761) p1762)) p1763))) (node (node (node (node (node (node p1677 p1677) p1677) (node (node p1677 p1677) p1677)) (node (node p1677 p1677) p1677)) (node (node (node (node (node (node p1761 p1761) p1761) p1762) (node (node (node p1761 p1761) p1761) p1762)) (node (node (node p1761 p1761) p1761) p1762)) p1763)) p1679)) p1763 := by
                    intro h
                    obtain ⟨p1794, p1795, p1796, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hy156 : c5 (node (node (node (node (node (node (node (node p1677 p1677) p1677) (node (node p1677 p1677) p1677)) (node (node p1677 p1677) p1677)) (node (node (node (node (node (node p1761 p1761) p1761) p1762) (node (node (node p1761 p1761) p1761) p1762)) (node (node (node p1761 p1761) p1761) p1762)) p1763)) (node (node (node (node (node p1677 p1677) p1677) (node (node p1677 p1677) p1677)) (node (node p1677 p1677) p1677)) (node (node (node (node (node (node p1761 p1761) p1761) p1762) (node (node (node p1761 p1761) p1761) p1762)) (node (node (node p1761 p1761) p1761) p1762)) p1763))) (node (node (node (node (node p1677 p1677) p1677) (node (node p1677 p1677) p1677)) (node (node p1677 p1677) p1677)) (node (node (node (node (node (node p1761 p1761) p1761) p1762) (node (node (node p1761 p1761) p1761) p1762)) (node (node (node p1761 p1761) p1761) p1762)) p1763))) (node (node (node (node (node (node p1677 p1677) p1677) (node (node p1677 p1677) p1677)) (node (node p1677 p1677) p1677)) (node (node (node (node (node (node p1761 p1761) p1761) p1762) (node (node (node p1761 p1761) p1761) p1762)) (node (node (node p1761 p1761) p1761) p1762)) p1763)) p1679)) p1763 := c5_intro (node (node p1677 p1677) p1677) (node (node (node p1761 p1761) p1761) p1762) p1763 (node (node (node (node (node (node p1677 p1677) p1677) (node (node p1677 p1677) p1677)) (node (node p1677 p1677) p1677)) (node (node (node (node (node (node p1761 p1761) p1761) p1762) (node (node (node p1761 p1761) p1761) p1762)) (node (node (node p1761 p1761) p1761) p1762)) p1763)) p1679)
                  rw [op_c5 hn152 hn153 hn154 hn155 hy156]
                  show (node (node (node (node (node (node p1677 p1677) p1677) (node (node p1677 p1677) p1677)) (node (node p1677 p1677) p1677)) (node (node (node (node (node (node p1761 p1761) p1761) p1762) (node (node (node p1761 p1761) p1761) p1762)) (node (node (node p1761 p1761) p1761) p1762)) p1763)) p1679) = (node (node (node (node (node (node p1677 p1677) p1677) (node (node p1677 p1677) p1677)) (node (node p1677 p1677) p1677)) (node (node (node (node (node (node p1761 p1761) p1761) p1762) (node (node (node p1761 p1761) p1761) p1762)) (node (node (node p1761 p1761) p1761) p1762)) p1763)) p1679)
                  rfl
                · by_cases hm157 : c4 p1678 v2
                  · obtain ⟨p1801, p1802, p1803, ea157, eb157⟩ := c4_elim hm157
                    have e157_0 : (node (node (node (node (node (node p1801 p1801) p1801) (node (node p1801 p1801) p1801)) (node (node p1801 p1801) p1801)) p1802) p1803) = v2 := by grind
                    subst e157_0
                    have e157_1 : (node (node (node (node (node p1801 p1801) p1801) (node (node p1801 p1801) p1801)) (node (node p1801 p1801) p1801)) p1802) = p1678 := by grind
                    subst e157_1
                    rw [op_c4 hm139 hm145 hm151 hm157]
                    show (node (node (node (node (node (node p1677 p1677) p1677) (node (node p1677 p1677) p1677)) (node (node p1677 p1677) p1677)) (node (node (node (node (node p1801 p1801) p1801) (node (node p1801 p1801) p1801)) (node (node p1801 p1801) p1801)) p1802)) p1679) = (op (node (node (node (node (node (node (node (node p1677 p1677) p1677) (node (node p1677 p1677) p1677)) (node (node p1677 p1677) p1677)) (node (node (node (node (node p1801 p1801) p1801) (node (node p1801 p1801) p1801)) (node (node p1801 p1801) p1801)) p1802)) (node (node (node (node (node p1677 p1677) p1677) (node (node p1677 p1677) p1677)) (node (node p1677 p1677) p1677)) (node (node (node (node (node p1801 p1801) p1801) (node (node p1801 p1801) p1801)) (node (node p1801 p1801) p1801)) p1802))) (node (node (node (node (node p1677 p1677) p1677) (node (node p1677 p1677) p1677)) (node (node p1677 p1677) p1677)) (node (node (node (node (node p1801 p1801) p1801) (node (node p1801 p1801) p1801)) (node (node p1801 p1801) p1801)) p1802))) (node (node (node (node (node (node p1677 p1677) p1677) (node (node p1677 p1677) p1677)) (node (node p1677 p1677) p1677)) (node (node (node (node (node p1801 p1801) p1801) (node (node p1801 p1801) p1801)) (node (node p1801 p1801) p1801)) p1802)) p1679)) p1802)
                    have hn158 : ¬ c1 (node (node (node (node (node (node (node (node p1677 p1677) p1677) (node (node p1677 p1677) p1677)) (node (node p1677 p1677) p1677)) (node (node (node (node (node p1801 p1801) p1801) (node (node p1801 p1801) p1801)) (node (node p1801 p1801) p1801)) p1802)) (node (node (node (node (node p1677 p1677) p1677) (node (node p1677 p1677) p1677)) (node (node p1677 p1677) p1677)) (node (node (node (node (node p1801 p1801) p1801) (node (node p1801 p1801) p1801)) (node (node p1801 p1801) p1801)) p1802))) (node (node (node (node (node p1677 p1677) p1677) (node (node p1677 p1677) p1677)) (node (node p1677 p1677) p1677)) (node (node (node (node (node p1801 p1801) p1801) (node (node p1801 p1801) p1801)) (node (node p1801 p1801) p1801)) p1802))) (node (node (node (node (node (node p1677 p1677) p1677) (node (node p1677 p1677) p1677)) (node (node p1677 p1677) p1677)) (node (node (node (node (node p1801 p1801) p1801) (node (node p1801 p1801) p1801)) (node (node p1801 p1801) p1801)) p1802)) p1679)) p1802 := by
                      intro h
                      obtain ⟨p1827, p1828, p1829, ea, eb⟩ := c1_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn159 : ¬ c2 (node (node (node (node (node (node (node (node p1677 p1677) p1677) (node (node p1677 p1677) p1677)) (node (node p1677 p1677) p1677)) (node (node (node (node (node p1801 p1801) p1801) (node (node p1801 p1801) p1801)) (node (node p1801 p1801) p1801)) p1802)) (node (node (node (node (node p1677 p1677) p1677) (node (node p1677 p1677) p1677)) (node (node p1677 p1677) p1677)) (node (node (node (node (node p1801 p1801) p1801) (node (node p1801 p1801) p1801)) (node (node p1801 p1801) p1801)) p1802))) (node (node (node (node (node p1677 p1677) p1677) (node (node p1677 p1677) p1677)) (node (node p1677 p1677) p1677)) (node (node (node (node (node p1801 p1801) p1801) (node (node p1801 p1801) p1801)) (node (node p1801 p1801) p1801)) p1802))) (node (node (node (node (node (node p1677 p1677) p1677) (node (node p1677 p1677) p1677)) (node (node p1677 p1677) p1677)) (node (node (node (node (node p1801 p1801) p1801) (node (node p1801 p1801) p1801)) (node (node p1801 p1801) p1801)) p1802)) p1679)) p1802 := by
                      intro h
                      obtain ⟨p1830, p1831, ea, eb⟩ := c2_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn160 : ¬ c3 (node (node (node (node (node (node (node (node p1677 p1677) p1677) (node (node p1677 p1677) p1677)) (node (node p1677 p1677) p1677)) (node (node (node (node (node p1801 p1801) p1801) (node (node p1801 p1801) p1801)) (node (node p1801 p1801) p1801)) p1802)) (node (node (node (node (node p1677 p1677) p1677) (node (node p1677 p1677) p1677)) (node (node p1677 p1677) p1677)) (node (node (node (node (node p1801 p1801) p1801) (node (node p1801 p1801) p1801)) (node (node p1801 p1801) p1801)) p1802))) (node (node (node (node (node p1677 p1677) p1677) (node (node p1677 p1677) p1677)) (node (node p1677 p1677) p1677)) (node (node (node (node (node p1801 p1801) p1801) (node (node p1801 p1801) p1801)) (node (node p1801 p1801) p1801)) p1802))) (node (node (node (node (node (node p1677 p1677) p1677) (node (node p1677 p1677) p1677)) (node (node p1677 p1677) p1677)) (node (node (node (node (node p1801 p1801) p1801) (node (node p1801 p1801) p1801)) (node (node p1801 p1801) p1801)) p1802)) p1679)) p1802 := by
                      intro h
                      obtain ⟨p1832, p1833, p1834, p1835, ea, eb⟩ := c3_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn161 : ¬ c4 (node (node (node (node (node (node (node (node p1677 p1677) p1677) (node (node p1677 p1677) p1677)) (node (node p1677 p1677) p1677)) (node (node (node (node (node p1801 p1801) p1801) (node (node p1801 p1801) p1801)) (node (node p1801 p1801) p1801)) p1802)) (node (node (node (node (node p1677 p1677) p1677) (node (node p1677 p1677) p1677)) (node (node p1677 p1677) p1677)) (node (node (node (node (node p1801 p1801) p1801) (node (node p1801 p1801) p1801)) (node (node p1801 p1801) p1801)) p1802))) (node (node (node (node (node p1677 p1677) p1677) (node (node p1677 p1677) p1677)) (node (node p1677 p1677) p1677)) (node (node (node (node (node p1801 p1801) p1801) (node (node p1801 p1801) p1801)) (node (node p1801 p1801) p1801)) p1802))) (node (node (node (node (node (node p1677 p1677) p1677) (node (node p1677 p1677) p1677)) (node (node p1677 p1677) p1677)) (node (node (node (node (node p1801 p1801) p1801) (node (node p1801 p1801) p1801)) (node (node p1801 p1801) p1801)) p1802)) p1679)) p1802 := by
                      intro h
                      obtain ⟨p1836, p1837, p1838, ea, eb⟩ := c4_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hy162 : c5 (node (node (node (node (node (node (node (node p1677 p1677) p1677) (node (node p1677 p1677) p1677)) (node (node p1677 p1677) p1677)) (node (node (node (node (node p1801 p1801) p1801) (node (node p1801 p1801) p1801)) (node (node p1801 p1801) p1801)) p1802)) (node (node (node (node (node p1677 p1677) p1677) (node (node p1677 p1677) p1677)) (node (node p1677 p1677) p1677)) (node (node (node (node (node p1801 p1801) p1801) (node (node p1801 p1801) p1801)) (node (node p1801 p1801) p1801)) p1802))) (node (node (node (node (node p1677 p1677) p1677) (node (node p1677 p1677) p1677)) (node (node p1677 p1677) p1677)) (node (node (node (node (node p1801 p1801) p1801) (node (node p1801 p1801) p1801)) (node (node p1801 p1801) p1801)) p1802))) (node (node (node (node (node (node p1677 p1677) p1677) (node (node p1677 p1677) p1677)) (node (node p1677 p1677) p1677)) (node (node (node (node (node p1801 p1801) p1801) (node (node p1801 p1801) p1801)) (node (node p1801 p1801) p1801)) p1802)) p1679)) p1802 := c5_intro (node (node p1677 p1677) p1677) (node (node p1801 p1801) p1801) p1802 (node (node (node (node (node (node p1677 p1677) p1677) (node (node p1677 p1677) p1677)) (node (node p1677 p1677) p1677)) (node (node (node (node (node p1801 p1801) p1801) (node (node p1801 p1801) p1801)) (node (node p1801 p1801) p1801)) p1802)) p1679)
                    rw [op_c5 hn158 hn159 hn160 hn161 hy162]
                    show (node (node (node (node (node (node p1677 p1677) p1677) (node (node p1677 p1677) p1677)) (node (node p1677 p1677) p1677)) (node (node (node (node (node p1801 p1801) p1801) (node (node p1801 p1801) p1801)) (node (node p1801 p1801) p1801)) p1802)) p1679) = (node (node (node (node (node (node p1677 p1677) p1677) (node (node p1677 p1677) p1677)) (node (node p1677 p1677) p1677)) (node (node (node (node (node p1801 p1801) p1801) (node (node p1801 p1801) p1801)) (node (node p1801 p1801) p1801)) p1802)) p1679)
                    rfl
                  · by_cases hm163 : c5 p1678 v2
                    · obtain ⟨p1843, p1844, p1845, p1846, ea163, eb163⟩ := c5_elim hm163
                      have e163_0 : (node (node (node (node (node (node p1843 p1843) p1843) (node (node (node p1844 p1844) p1844) v2)) (node (node (node p1843 p1843) p1843) (node (node (node p1844 p1844) p1844) v2))) (node (node (node p1843 p1843) p1843) (node (node (node p1844 p1844) p1844) v2))) p1846) = p1678 := by grind
                      subst e163_0
                      have e163_1 : v2 = p1845 := by grind
                      subst e163_1
                      rw [op_c5 hm139 hm145 hm151 hm157 hm163]
                      show (node (node (node (node (node (node p1677 p1677) p1677) (node (node p1677 p1677) p1677)) (node (node p1677 p1677) p1677)) (node (node (node (node (node (node p1843 p1843) p1843) (node (node (node p1844 p1844) p1844) v2)) (node (node (node p1843 p1843) p1843) (node (node (node p1844 p1844) p1844) v2))) (node (node (node p1843 p1843) p1843) (node (node (node p1844 p1844) p1844) v2))) p1846)) p1679) = (op (node (node (node (node (node (node (node (node p1677 p1677) p1677) (node (node p1677 p1677) p1677)) (node (node p1677 p1677) p1677)) (node (node (node (node (node (node p1843 p1843) p1843) (node (node (node p1844 p1844) p1844) v2)) (node (node (node p1843 p1843) p1843) (node (node (node p1844 p1844) p1844) v2))) (node (node (node p1843 p1843) p1843) (node (node (node p1844 p1844) p1844) v2))) p1846)) (node (node (node (node (node p1677 p1677) p1677) (node (node p1677 p1677) p1677)) (node (node p1677 p1677) p1677)) (node (node (node (node (node (node p1843 p1843) p1843) (node (node (node p1844 p1844) p1844) v2)) (node (node (node p1843 p1843) p1843) (node (node (node p1844 p1844) p1844) v2))) (node (node (node p1843 p1843) p1843) (node (node (node p1844 p1844) p1844) v2))) p1846))) (node (node (node (node (node p1677 p1677) p1677) (node (node p1677 p1677) p1677)) (node (node p1677 p1677) p1677)) (node (node (node (node (node (node p1843 p1843) p1843) (node (node (node p1844 p1844) p1844) v2)) (node (node (node p1843 p1843) p1843) (node (node (node p1844 p1844) p1844) v2))) (node (node (node p1843 p1843) p1843) (node (node (node p1844 p1844) p1844) v2))) p1846))) (node (node (node (node (node (node p1677 p1677) p1677) (node (node p1677 p1677) p1677)) (node (node p1677 p1677) p1677)) (node (node (node (node (node (node p1843 p1843) p1843) (node (node (node p1844 p1844) p1844) v2)) (node (node (node p1843 p1843) p1843) (node (node (node p1844 p1844) p1844) v2))) (node (node (node p1843 p1843) p1843) (node (node (node p1844 p1844) p1844) v2))) p1846)) p1679)) p1846)
                      have hn164 : ¬ c1 (node (node (node (node (node (node (node (node p1677 p1677) p1677) (node (node p1677 p1677) p1677)) (node (node p1677 p1677) p1677)) (node (node (node (node (node (node p1843 p1843) p1843) (node (node (node p1844 p1844) p1844) v2)) (node (node (node p1843 p1843) p1843) (node (node (node p1844 p1844) p1844) v2))) (node (node (node p1843 p1843) p1843) (node (node (node p1844 p1844) p1844) v2))) p1846)) (node (node (node (node (node p1677 p1677) p1677) (node (node p1677 p1677) p1677)) (node (node p1677 p1677) p1677)) (node (node (node (node (node (node p1843 p1843) p1843) (node (node (node p1844 p1844) p1844) v2)) (node (node (node p1843 p1843) p1843) (node (node (node p1844 p1844) p1844) v2))) (node (node (node p1843 p1843) p1843) (node (node (node p1844 p1844) p1844) v2))) p1846))) (node (node (node (node (node p1677 p1677) p1677) (node (node p1677 p1677) p1677)) (node (node p1677 p1677) p1677)) (node (node (node (node (node (node p1843 p1843) p1843) (node (node (node p1844 p1844) p1844) v2)) (node (node (node p1843 p1843) p1843) (node (node (node p1844 p1844) p1844) v2))) (node (node (node p1843 p1843) p1843) (node (node (node p1844 p1844) p1844) v2))) p1846))) (node (node (node (node (node (node p1677 p1677) p1677) (node (node p1677 p1677) p1677)) (node (node p1677 p1677) p1677)) (node (node (node (node (node (node p1843 p1843) p1843) (node (node (node p1844 p1844) p1844) v2)) (node (node (node p1843 p1843) p1843) (node (node (node p1844 p1844) p1844) v2))) (node (node (node p1843 p1843) p1843) (node (node (node p1844 p1844) p1844) v2))) p1846)) p1679)) p1846 := by
                        intro h
                        obtain ⟨p1874, p1875, p1876, ea, eb⟩ := c1_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn165 : ¬ c2 (node (node (node (node (node (node (node (node p1677 p1677) p1677) (node (node p1677 p1677) p1677)) (node (node p1677 p1677) p1677)) (node (node (node (node (node (node p1843 p1843) p1843) (node (node (node p1844 p1844) p1844) v2)) (node (node (node p1843 p1843) p1843) (node (node (node p1844 p1844) p1844) v2))) (node (node (node p1843 p1843) p1843) (node (node (node p1844 p1844) p1844) v2))) p1846)) (node (node (node (node (node p1677 p1677) p1677) (node (node p1677 p1677) p1677)) (node (node p1677 p1677) p1677)) (node (node (node (node (node (node p1843 p1843) p1843) (node (node (node p1844 p1844) p1844) v2)) (node (node (node p1843 p1843) p1843) (node (node (node p1844 p1844) p1844) v2))) (node (node (node p1843 p1843) p1843) (node (node (node p1844 p1844) p1844) v2))) p1846))) (node (node (node (node (node p1677 p1677) p1677) (node (node p1677 p1677) p1677)) (node (node p1677 p1677) p1677)) (node (node (node (node (node (node p1843 p1843) p1843) (node (node (node p1844 p1844) p1844) v2)) (node (node (node p1843 p1843) p1843) (node (node (node p1844 p1844) p1844) v2))) (node (node (node p1843 p1843) p1843) (node (node (node p1844 p1844) p1844) v2))) p1846))) (node (node (node (node (node (node p1677 p1677) p1677) (node (node p1677 p1677) p1677)) (node (node p1677 p1677) p1677)) (node (node (node (node (node (node p1843 p1843) p1843) (node (node (node p1844 p1844) p1844) v2)) (node (node (node p1843 p1843) p1843) (node (node (node p1844 p1844) p1844) v2))) (node (node (node p1843 p1843) p1843) (node (node (node p1844 p1844) p1844) v2))) p1846)) p1679)) p1846 := by
                        intro h
                        obtain ⟨p1877, p1878, ea, eb⟩ := c2_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn166 : ¬ c3 (node (node (node (node (node (node (node (node p1677 p1677) p1677) (node (node p1677 p1677) p1677)) (node (node p1677 p1677) p1677)) (node (node (node (node (node (node p1843 p1843) p1843) (node (node (node p1844 p1844) p1844) v2)) (node (node (node p1843 p1843) p1843) (node (node (node p1844 p1844) p1844) v2))) (node (node (node p1843 p1843) p1843) (node (node (node p1844 p1844) p1844) v2))) p1846)) (node (node (node (node (node p1677 p1677) p1677) (node (node p1677 p1677) p1677)) (node (node p1677 p1677) p1677)) (node (node (node (node (node (node p1843 p1843) p1843) (node (node (node p1844 p1844) p1844) v2)) (node (node (node p1843 p1843) p1843) (node (node (node p1844 p1844) p1844) v2))) (node (node (node p1843 p1843) p1843) (node (node (node p1844 p1844) p1844) v2))) p1846))) (node (node (node (node (node p1677 p1677) p1677) (node (node p1677 p1677) p1677)) (node (node p1677 p1677) p1677)) (node (node (node (node (node (node p1843 p1843) p1843) (node (node (node p1844 p1844) p1844) v2)) (node (node (node p1843 p1843) p1843) (node (node (node p1844 p1844) p1844) v2))) (node (node (node p1843 p1843) p1843) (node (node (node p1844 p1844) p1844) v2))) p1846))) (node (node (node (node (node (node p1677 p1677) p1677) (node (node p1677 p1677) p1677)) (node (node p1677 p1677) p1677)) (node (node (node (node (node (node p1843 p1843) p1843) (node (node (node p1844 p1844) p1844) v2)) (node (node (node p1843 p1843) p1843) (node (node (node p1844 p1844) p1844) v2))) (node (node (node p1843 p1843) p1843) (node (node (node p1844 p1844) p1844) v2))) p1846)) p1679)) p1846 := by
                        intro h
                        obtain ⟨p1879, p1880, p1881, p1882, ea, eb⟩ := c3_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn167 : ¬ c4 (node (node (node (node (node (node (node (node p1677 p1677) p1677) (node (node p1677 p1677) p1677)) (node (node p1677 p1677) p1677)) (node (node (node (node (node (node p1843 p1843) p1843) (node (node (node p1844 p1844) p1844) v2)) (node (node (node p1843 p1843) p1843) (node (node (node p1844 p1844) p1844) v2))) (node (node (node p1843 p1843) p1843) (node (node (node p1844 p1844) p1844) v2))) p1846)) (node (node (node (node (node p1677 p1677) p1677) (node (node p1677 p1677) p1677)) (node (node p1677 p1677) p1677)) (node (node (node (node (node (node p1843 p1843) p1843) (node (node (node p1844 p1844) p1844) v2)) (node (node (node p1843 p1843) p1843) (node (node (node p1844 p1844) p1844) v2))) (node (node (node p1843 p1843) p1843) (node (node (node p1844 p1844) p1844) v2))) p1846))) (node (node (node (node (node p1677 p1677) p1677) (node (node p1677 p1677) p1677)) (node (node p1677 p1677) p1677)) (node (node (node (node (node (node p1843 p1843) p1843) (node (node (node p1844 p1844) p1844) v2)) (node (node (node p1843 p1843) p1843) (node (node (node p1844 p1844) p1844) v2))) (node (node (node p1843 p1843) p1843) (node (node (node p1844 p1844) p1844) v2))) p1846))) (node (node (node (node (node (node p1677 p1677) p1677) (node (node p1677 p1677) p1677)) (node (node p1677 p1677) p1677)) (node (node (node (node (node (node p1843 p1843) p1843) (node (node (node p1844 p1844) p1844) v2)) (node (node (node p1843 p1843) p1843) (node (node (node p1844 p1844) p1844) v2))) (node (node (node p1843 p1843) p1843) (node (node (node p1844 p1844) p1844) v2))) p1846)) p1679)) p1846 := by
                        intro h
                        obtain ⟨p1883, p1884, p1885, ea, eb⟩ := c4_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hy168 : c5 (node (node (node (node (node (node (node (node p1677 p1677) p1677) (node (node p1677 p1677) p1677)) (node (node p1677 p1677) p1677)) (node (node (node (node (node (node p1843 p1843) p1843) (node (node (node p1844 p1844) p1844) v2)) (node (node (node p1843 p1843) p1843) (node (node (node p1844 p1844) p1844) v2))) (node (node (node p1843 p1843) p1843) (node (node (node p1844 p1844) p1844) v2))) p1846)) (node (node (node (node (node p1677 p1677) p1677) (node (node p1677 p1677) p1677)) (node (node p1677 p1677) p1677)) (node (node (node (node (node (node p1843 p1843) p1843) (node (node (node p1844 p1844) p1844) v2)) (node (node (node p1843 p1843) p1843) (node (node (node p1844 p1844) p1844) v2))) (node (node (node p1843 p1843) p1843) (node (node (node p1844 p1844) p1844) v2))) p1846))) (node (node (node (node (node p1677 p1677) p1677) (node (node p1677 p1677) p1677)) (node (node p1677 p1677) p1677)) (node (node (node (node (node (node p1843 p1843) p1843) (node (node (node p1844 p1844) p1844) v2)) (node (node (node p1843 p1843) p1843) (node (node (node p1844 p1844) p1844) v2))) (node (node (node p1843 p1843) p1843) (node (node (node p1844 p1844) p1844) v2))) p1846))) (node (node (node (node (node (node p1677 p1677) p1677) (node (node p1677 p1677) p1677)) (node (node p1677 p1677) p1677)) (node (node (node (node (node (node p1843 p1843) p1843) (node (node (node p1844 p1844) p1844) v2)) (node (node (node p1843 p1843) p1843) (node (node (node p1844 p1844) p1844) v2))) (node (node (node p1843 p1843) p1843) (node (node (node p1844 p1844) p1844) v2))) p1846)) p1679)) p1846 := c5_intro (node (node p1677 p1677) p1677) (node (node (node p1843 p1843) p1843) (node (node (node p1844 p1844) p1844) v2)) p1846 (node (node (node (node (node (node p1677 p1677) p1677) (node (node p1677 p1677) p1677)) (node (node p1677 p1677) p1677)) (node (node (node (node (node (node p1843 p1843) p1843) (node (node (node p1844 p1844) p1844) v2)) (node (node (node p1843 p1843) p1843) (node (node (node p1844 p1844) p1844) v2))) (node (node (node p1843 p1843) p1843) (node (node (node p1844 p1844) p1844) v2))) p1846)) p1679)
                      rw [op_c5 hn164 hn165 hn166 hn167 hy168]
                      show (node (node (node (node (node (node p1677 p1677) p1677) (node (node p1677 p1677) p1677)) (node (node p1677 p1677) p1677)) (node (node (node (node (node (node p1843 p1843) p1843) (node (node (node p1844 p1844) p1844) v2)) (node (node (node p1843 p1843) p1843) (node (node (node p1844 p1844) p1844) v2))) (node (node (node p1843 p1843) p1843) (node (node (node p1844 p1844) p1844) v2))) p1846)) p1679) = (node (node (node (node (node (node p1677 p1677) p1677) (node (node p1677 p1677) p1677)) (node (node p1677 p1677) p1677)) (node (node (node (node (node (node p1843 p1843) p1843) (node (node (node p1844 p1844) p1844) v2)) (node (node (node p1843 p1843) p1843) (node (node (node p1844 p1844) p1844) v2))) (node (node (node p1843 p1843) p1843) (node (node (node p1844 p1844) p1844) v2))) p1846)) p1679)
                      rfl
                    · rw [op_free hm139 hm145 hm151 hm157 hm163]
                      show (node (node (node (node (node (node p1677 p1677) p1677) (node (node p1677 p1677) p1677)) (node (node p1677 p1677) p1677)) p1678) p1679) = (op (node (node (node (node (node (node (node (node p1677 p1677) p1677) (node (node p1677 p1677) p1677)) (node (node p1677 p1677) p1677)) p1678) (node (node (node (node (node p1677 p1677) p1677) (node (node p1677 p1677) p1677)) (node (node p1677 p1677) p1677)) p1678)) (node (node (node (node (node p1677 p1677) p1677) (node (node p1677 p1677) p1677)) (node (node p1677 p1677) p1677)) p1678)) (node (node (node (node (node (node p1677 p1677) p1677) (node (node p1677 p1677) p1677)) (node (node p1677 p1677) p1677)) p1678) p1679)) (node p1678 v2))
                      have hn169 : ¬ c1 (node (node (node (node (node (node (node (node p1677 p1677) p1677) (node (node p1677 p1677) p1677)) (node (node p1677 p1677) p1677)) p1678) (node (node (node (node (node p1677 p1677) p1677) (node (node p1677 p1677) p1677)) (node (node p1677 p1677) p1677)) p1678)) (node (node (node (node (node p1677 p1677) p1677) (node (node p1677 p1677) p1677)) (node (node p1677 p1677) p1677)) p1678)) (node (node (node (node (node (node p1677 p1677) p1677) (node (node p1677 p1677) p1677)) (node (node p1677 p1677) p1677)) p1678) p1679)) (node p1678 v2) := by
                        intro h
                        obtain ⟨p1890, p1891, p1892, ea, eb⟩ := c1_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn170 : ¬ c2 (node (node (node (node (node (node (node (node p1677 p1677) p1677) (node (node p1677 p1677) p1677)) (node (node p1677 p1677) p1677)) p1678) (node (node (node (node (node p1677 p1677) p1677) (node (node p1677 p1677) p1677)) (node (node p1677 p1677) p1677)) p1678)) (node (node (node (node (node p1677 p1677) p1677) (node (node p1677 p1677) p1677)) (node (node p1677 p1677) p1677)) p1678)) (node (node (node (node (node (node p1677 p1677) p1677) (node (node p1677 p1677) p1677)) (node (node p1677 p1677) p1677)) p1678) p1679)) (node p1678 v2) := by
                        intro h
                        obtain ⟨p1893, p1894, ea, eb⟩ := c2_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hy171 : c3 (node (node (node (node (node (node (node (node p1677 p1677) p1677) (node (node p1677 p1677) p1677)) (node (node p1677 p1677) p1677)) p1678) (node (node (node (node (node p1677 p1677) p1677) (node (node p1677 p1677) p1677)) (node (node p1677 p1677) p1677)) p1678)) (node (node (node (node (node p1677 p1677) p1677) (node (node p1677 p1677) p1677)) (node (node p1677 p1677) p1677)) p1678)) (node (node (node (node (node (node p1677 p1677) p1677) (node (node p1677 p1677) p1677)) (node (node p1677 p1677) p1677)) p1678) p1679)) (node p1678 v2) := c3_intro (node (node p1677 p1677) p1677) p1678 (node (node (node (node (node (node p1677 p1677) p1677) (node (node p1677 p1677) p1677)) (node (node p1677 p1677) p1677)) p1678) p1679) v2
                      rw [op_c3 hn169 hn170 hy171]
                      show (node (node (node (node (node (node p1677 p1677) p1677) (node (node p1677 p1677) p1677)) (node (node p1677 p1677) p1677)) p1678) p1679) = (node (node (node (node (node (node p1677 p1677) p1677) (node (node p1677 p1677) p1677)) (node (node p1677 p1677) p1677)) p1678) p1679)
                      rfl
          · by_cases hm172 : c5 v1 v0
            · obtain ⟨p1899, p1900, p1901, p1902, ea172, eb172⟩ := c5_elim hm172
              have e172_0 : (node (node (node (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0)) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) p1902) = v1 := by grind
              subst e172_0
              have e172_1 : v0 = p1901 := by grind
              subst e172_1
              rw [op_c5 hm36 hm70 hm104 hm138 hm172]
              show v0 = (op (node (node (node (node (node (node (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0)) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) p1902) (node (node (node (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0)) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) p1902)) (node (node (node (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0)) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) p1902)) v0) (op p1902 v2))
              by_cases hm173 : c1 p1902 v2
              · obtain ⟨p1921, p1922, p1923, ea173, eb173⟩ := c1_elim hm173
                have e173_0 : (node (node p1921 p1922) p1923) = v2 := by grind
                subst e173_0
                have e173_1 : (node (node (node p1921 p1921) p1921) p1922) = p1902 := by grind
                subst e173_1
                rw [op_c1 hm173]
                show v0 = (op (node (node (node (node (node (node (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0)) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) (node (node (node p1921 p1921) p1921) p1922)) (node (node (node (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0)) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) (node (node (node p1921 p1921) p1921) p1922))) (node (node (node (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0)) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) (node (node (node p1921 p1921) p1921) p1922))) v0) p1922)
                have hn174 : ¬ c1 (node (node (node (node (node (node (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0)) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) (node (node (node p1921 p1921) p1921) p1922)) (node (node (node (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0)) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) (node (node (node p1921 p1921) p1921) p1922))) (node (node (node (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0)) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) (node (node (node p1921 p1921) p1921) p1922))) v0) p1922 := by
                  intro h
                  obtain ⟨p1941, p1942, p1943, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn175 : ¬ c2 (node (node (node (node (node (node (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0)) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) (node (node (node p1921 p1921) p1921) p1922)) (node (node (node (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0)) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) (node (node (node p1921 p1921) p1921) p1922))) (node (node (node (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0)) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) (node (node (node p1921 p1921) p1921) p1922))) v0) p1922 := by
                  intro h
                  obtain ⟨p1944, p1945, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn176 : ¬ c3 (node (node (node (node (node (node (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0)) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) (node (node (node p1921 p1921) p1921) p1922)) (node (node (node (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0)) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) (node (node (node p1921 p1921) p1921) p1922))) (node (node (node (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0)) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) (node (node (node p1921 p1921) p1921) p1922))) v0) p1922 := by
                  intro h
                  obtain ⟨p1946, p1947, p1948, p1949, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn177 : ¬ c4 (node (node (node (node (node (node (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0)) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) (node (node (node p1921 p1921) p1921) p1922)) (node (node (node (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0)) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) (node (node (node p1921 p1921) p1921) p1922))) (node (node (node (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0)) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) (node (node (node p1921 p1921) p1921) p1922))) v0) p1922 := by
                  intro h
                  obtain ⟨p1950, p1951, p1952, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hy178 : c5 (node (node (node (node (node (node (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0)) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) (node (node (node p1921 p1921) p1921) p1922)) (node (node (node (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0)) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) (node (node (node p1921 p1921) p1921) p1922))) (node (node (node (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0)) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) (node (node (node p1921 p1921) p1921) p1922))) v0) p1922 := c5_intro (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0)) p1921 p1922 v0
                rw [op_c5 hn174 hn175 hn176 hn177 hy178]
                show v0 = v0
                rfl
              · by_cases hm179 : c2 p1902 v2
                · obtain ⟨p1957, p1958, ea179, eb179⟩ := c2_elim hm179
                  have e179_0 : (node (node (node (node (node p1957 p1957) p1957) (node (node p1957 p1957) p1957)) (node (node p1957 p1957) p1957)) v2) = p1902 := by grind
                  subst e179_0
                  have e179_1 : v2 = p1958 := by grind
                  subst e179_1
                  rw [op_c2 hm173 hm179]
                  show v0 = (op (node (node (node (node (node (node (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0)) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) (node (node (node (node (node p1957 p1957) p1957) (node (node p1957 p1957) p1957)) (node (node p1957 p1957) p1957)) v2)) (node (node (node (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0)) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) (node (node (node (node (node p1957 p1957) p1957) (node (node p1957 p1957) p1957)) (node (node p1957 p1957) p1957)) v2))) (node (node (node (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0)) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) (node (node (node (node (node p1957 p1957) p1957) (node (node p1957 p1957) p1957)) (node (node p1957 p1957) p1957)) v2))) v0) v2)
                  have hn180 : ¬ c1 (node (node (node (node (node (node (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0)) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) (node (node (node (node (node p1957 p1957) p1957) (node (node p1957 p1957) p1957)) (node (node p1957 p1957) p1957)) v2)) (node (node (node (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0)) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) (node (node (node (node (node p1957 p1957) p1957) (node (node p1957 p1957) p1957)) (node (node p1957 p1957) p1957)) v2))) (node (node (node (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0)) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) (node (node (node (node (node p1957 p1957) p1957) (node (node p1957 p1957) p1957)) (node (node p1957 p1957) p1957)) v2))) v0) v2 := by
                    intro h
                    obtain ⟨p1978, p1979, p1980, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn181 : ¬ c2 (node (node (node (node (node (node (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0)) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) (node (node (node (node (node p1957 p1957) p1957) (node (node p1957 p1957) p1957)) (node (node p1957 p1957) p1957)) v2)) (node (node (node (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0)) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) (node (node (node (node (node p1957 p1957) p1957) (node (node p1957 p1957) p1957)) (node (node p1957 p1957) p1957)) v2))) (node (node (node (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0)) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) (node (node (node (node (node p1957 p1957) p1957) (node (node p1957 p1957) p1957)) (node (node p1957 p1957) p1957)) v2))) v0) v2 := by
                    intro h
                    obtain ⟨p1981, p1982, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn182 : ¬ c3 (node (node (node (node (node (node (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0)) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) (node (node (node (node (node p1957 p1957) p1957) (node (node p1957 p1957) p1957)) (node (node p1957 p1957) p1957)) v2)) (node (node (node (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0)) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) (node (node (node (node (node p1957 p1957) p1957) (node (node p1957 p1957) p1957)) (node (node p1957 p1957) p1957)) v2))) (node (node (node (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0)) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) (node (node (node (node (node p1957 p1957) p1957) (node (node p1957 p1957) p1957)) (node (node p1957 p1957) p1957)) v2))) v0) v2 := by
                    intro h
                    obtain ⟨p1983, p1984, p1985, p1986, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn183 : ¬ c4 (node (node (node (node (node (node (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0)) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) (node (node (node (node (node p1957 p1957) p1957) (node (node p1957 p1957) p1957)) (node (node p1957 p1957) p1957)) v2)) (node (node (node (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0)) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) (node (node (node (node (node p1957 p1957) p1957) (node (node p1957 p1957) p1957)) (node (node p1957 p1957) p1957)) v2))) (node (node (node (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0)) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) (node (node (node (node (node p1957 p1957) p1957) (node (node p1957 p1957) p1957)) (node (node p1957 p1957) p1957)) v2))) v0) v2 := by
                    intro h
                    obtain ⟨p1987, p1988, p1989, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hy184 : c5 (node (node (node (node (node (node (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0)) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) (node (node (node (node (node p1957 p1957) p1957) (node (node p1957 p1957) p1957)) (node (node p1957 p1957) p1957)) v2)) (node (node (node (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0)) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) (node (node (node (node (node p1957 p1957) p1957) (node (node p1957 p1957) p1957)) (node (node p1957 p1957) p1957)) v2))) (node (node (node (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0)) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) (node (node (node (node (node p1957 p1957) p1957) (node (node p1957 p1957) p1957)) (node (node p1957 p1957) p1957)) v2))) v0) v2 := c5_intro (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0)) (node (node p1957 p1957) p1957) v2 v0
                  rw [op_c5 hn180 hn181 hn182 hn183 hy184]
                  show v0 = v0
                  rfl
                · by_cases hm185 : c3 p1902 v2
                  · obtain ⟨p1994, p1995, p1996, p1997, ea185, eb185⟩ := c3_elim hm185
                    have e185_0 : (node p1995 p1997) = v2 := by grind
                    subst e185_0
                    have e185_1 : (node (node (node (node (node (node p1994 p1994) p1994) p1995) (node (node (node p1994 p1994) p1994) p1995)) (node (node (node p1994 p1994) p1994) p1995)) p1996) = p1902 := by grind
                    subst e185_1
                    rw [op_c3 hm173 hm179 hm185]
                    show v0 = (op (node (node (node (node (node (node (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0)) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) (node (node (node (node (node (node p1994 p1994) p1994) p1995) (node (node (node p1994 p1994) p1994) p1995)) (node (node (node p1994 p1994) p1994) p1995)) p1996)) (node (node (node (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0)) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) (node (node (node (node (node (node p1994 p1994) p1994) p1995) (node (node (node p1994 p1994) p1994) p1995)) (node (node (node p1994 p1994) p1994) p1995)) p1996))) (node (node (node (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0)) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) (node (node (node (node (node (node p1994 p1994) p1994) p1995) (node (node (node p1994 p1994) p1994) p1995)) (node (node (node p1994 p1994) p1994) p1995)) p1996))) v0) p1996)
                    have hn186 : ¬ c1 (node (node (node (node (node (node (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0)) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) (node (node (node (node (node (node p1994 p1994) p1994) p1995) (node (node (node p1994 p1994) p1994) p1995)) (node (node (node p1994 p1994) p1994) p1995)) p1996)) (node (node (node (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0)) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) (node (node (node (node (node (node p1994 p1994) p1994) p1995) (node (node (node p1994 p1994) p1994) p1995)) (node (node (node p1994 p1994) p1994) p1995)) p1996))) (node (node (node (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0)) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) (node (node (node (node (node (node p1994 p1994) p1994) p1995) (node (node (node p1994 p1994) p1994) p1995)) (node (node (node p1994 p1994) p1994) p1995)) p1996))) v0) p1996 := by
                      intro h
                      obtain ⟨p2021, p2022, p2023, ea, eb⟩ := c1_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn187 : ¬ c2 (node (node (node (node (node (node (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0)) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) (node (node (node (node (node (node p1994 p1994) p1994) p1995) (node (node (node p1994 p1994) p1994) p1995)) (node (node (node p1994 p1994) p1994) p1995)) p1996)) (node (node (node (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0)) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) (node (node (node (node (node (node p1994 p1994) p1994) p1995) (node (node (node p1994 p1994) p1994) p1995)) (node (node (node p1994 p1994) p1994) p1995)) p1996))) (node (node (node (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0)) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) (node (node (node (node (node (node p1994 p1994) p1994) p1995) (node (node (node p1994 p1994) p1994) p1995)) (node (node (node p1994 p1994) p1994) p1995)) p1996))) v0) p1996 := by
                      intro h
                      obtain ⟨p2024, p2025, ea, eb⟩ := c2_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn188 : ¬ c3 (node (node (node (node (node (node (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0)) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) (node (node (node (node (node (node p1994 p1994) p1994) p1995) (node (node (node p1994 p1994) p1994) p1995)) (node (node (node p1994 p1994) p1994) p1995)) p1996)) (node (node (node (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0)) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) (node (node (node (node (node (node p1994 p1994) p1994) p1995) (node (node (node p1994 p1994) p1994) p1995)) (node (node (node p1994 p1994) p1994) p1995)) p1996))) (node (node (node (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0)) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) (node (node (node (node (node (node p1994 p1994) p1994) p1995) (node (node (node p1994 p1994) p1994) p1995)) (node (node (node p1994 p1994) p1994) p1995)) p1996))) v0) p1996 := by
                      intro h
                      obtain ⟨p2026, p2027, p2028, p2029, ea, eb⟩ := c3_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn189 : ¬ c4 (node (node (node (node (node (node (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0)) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) (node (node (node (node (node (node p1994 p1994) p1994) p1995) (node (node (node p1994 p1994) p1994) p1995)) (node (node (node p1994 p1994) p1994) p1995)) p1996)) (node (node (node (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0)) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) (node (node (node (node (node (node p1994 p1994) p1994) p1995) (node (node (node p1994 p1994) p1994) p1995)) (node (node (node p1994 p1994) p1994) p1995)) p1996))) (node (node (node (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0)) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) (node (node (node (node (node (node p1994 p1994) p1994) p1995) (node (node (node p1994 p1994) p1994) p1995)) (node (node (node p1994 p1994) p1994) p1995)) p1996))) v0) p1996 := by
                      intro h
                      obtain ⟨p2030, p2031, p2032, ea, eb⟩ := c4_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hy190 : c5 (node (node (node (node (node (node (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0)) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) (node (node (node (node (node (node p1994 p1994) p1994) p1995) (node (node (node p1994 p1994) p1994) p1995)) (node (node (node p1994 p1994) p1994) p1995)) p1996)) (node (node (node (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0)) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) (node (node (node (node (node (node p1994 p1994) p1994) p1995) (node (node (node p1994 p1994) p1994) p1995)) (node (node (node p1994 p1994) p1994) p1995)) p1996))) (node (node (node (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0)) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) (node (node (node (node (node (node p1994 p1994) p1994) p1995) (node (node (node p1994 p1994) p1994) p1995)) (node (node (node p1994 p1994) p1994) p1995)) p1996))) v0) p1996 := c5_intro (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0)) (node (node (node p1994 p1994) p1994) p1995) p1996 v0
                    rw [op_c5 hn186 hn187 hn188 hn189 hy190]
                    show v0 = v0
                    rfl
                  · by_cases hm191 : c4 p1902 v2
                    · obtain ⟨p2037, p2038, p2039, ea191, eb191⟩ := c4_elim hm191
                      have e191_0 : (node (node (node (node (node (node p2037 p2037) p2037) (node (node p2037 p2037) p2037)) (node (node p2037 p2037) p2037)) p2038) p2039) = v2 := by grind
                      subst e191_0
                      have e191_1 : (node (node (node (node (node p2037 p2037) p2037) (node (node p2037 p2037) p2037)) (node (node p2037 p2037) p2037)) p2038) = p1902 := by grind
                      subst e191_1
                      rw [op_c4 hm173 hm179 hm185 hm191]
                      show v0 = (op (node (node (node (node (node (node (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0)) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) (node (node (node (node (node p2037 p2037) p2037) (node (node p2037 p2037) p2037)) (node (node p2037 p2037) p2037)) p2038)) (node (node (node (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0)) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) (node (node (node (node (node p2037 p2037) p2037) (node (node p2037 p2037) p2037)) (node (node p2037 p2037) p2037)) p2038))) (node (node (node (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0)) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) (node (node (node (node (node p2037 p2037) p2037) (node (node p2037 p2037) p2037)) (node (node p2037 p2037) p2037)) p2038))) v0) p2038)
                      have hn192 : ¬ c1 (node (node (node (node (node (node (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0)) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) (node (node (node (node (node p2037 p2037) p2037) (node (node p2037 p2037) p2037)) (node (node p2037 p2037) p2037)) p2038)) (node (node (node (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0)) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) (node (node (node (node (node p2037 p2037) p2037) (node (node p2037 p2037) p2037)) (node (node p2037 p2037) p2037)) p2038))) (node (node (node (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0)) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) (node (node (node (node (node p2037 p2037) p2037) (node (node p2037 p2037) p2037)) (node (node p2037 p2037) p2037)) p2038))) v0) p2038 := by
                        intro h
                        obtain ⟨p2066, p2067, p2068, ea, eb⟩ := c1_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn193 : ¬ c2 (node (node (node (node (node (node (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0)) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) (node (node (node (node (node p2037 p2037) p2037) (node (node p2037 p2037) p2037)) (node (node p2037 p2037) p2037)) p2038)) (node (node (node (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0)) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) (node (node (node (node (node p2037 p2037) p2037) (node (node p2037 p2037) p2037)) (node (node p2037 p2037) p2037)) p2038))) (node (node (node (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0)) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) (node (node (node (node (node p2037 p2037) p2037) (node (node p2037 p2037) p2037)) (node (node p2037 p2037) p2037)) p2038))) v0) p2038 := by
                        intro h
                        obtain ⟨p2069, p2070, ea, eb⟩ := c2_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn194 : ¬ c3 (node (node (node (node (node (node (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0)) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) (node (node (node (node (node p2037 p2037) p2037) (node (node p2037 p2037) p2037)) (node (node p2037 p2037) p2037)) p2038)) (node (node (node (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0)) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) (node (node (node (node (node p2037 p2037) p2037) (node (node p2037 p2037) p2037)) (node (node p2037 p2037) p2037)) p2038))) (node (node (node (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0)) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) (node (node (node (node (node p2037 p2037) p2037) (node (node p2037 p2037) p2037)) (node (node p2037 p2037) p2037)) p2038))) v0) p2038 := by
                        intro h
                        obtain ⟨p2071, p2072, p2073, p2074, ea, eb⟩ := c3_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn195 : ¬ c4 (node (node (node (node (node (node (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0)) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) (node (node (node (node (node p2037 p2037) p2037) (node (node p2037 p2037) p2037)) (node (node p2037 p2037) p2037)) p2038)) (node (node (node (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0)) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) (node (node (node (node (node p2037 p2037) p2037) (node (node p2037 p2037) p2037)) (node (node p2037 p2037) p2037)) p2038))) (node (node (node (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0)) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) (node (node (node (node (node p2037 p2037) p2037) (node (node p2037 p2037) p2037)) (node (node p2037 p2037) p2037)) p2038))) v0) p2038 := by
                        intro h
                        obtain ⟨p2075, p2076, p2077, ea, eb⟩ := c4_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hy196 : c5 (node (node (node (node (node (node (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0)) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) (node (node (node (node (node p2037 p2037) p2037) (node (node p2037 p2037) p2037)) (node (node p2037 p2037) p2037)) p2038)) (node (node (node (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0)) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) (node (node (node (node (node p2037 p2037) p2037) (node (node p2037 p2037) p2037)) (node (node p2037 p2037) p2037)) p2038))) (node (node (node (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0)) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) (node (node (node (node (node p2037 p2037) p2037) (node (node p2037 p2037) p2037)) (node (node p2037 p2037) p2037)) p2038))) v0) p2038 := c5_intro (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0)) (node (node p2037 p2037) p2037) p2038 v0
                      rw [op_c5 hn192 hn193 hn194 hn195 hy196]
                      show v0 = v0
                      rfl
                    · by_cases hm197 : c5 p1902 v2
                      · obtain ⟨p2082, p2083, p2084, p2085, ea197, eb197⟩ := c5_elim hm197
                        have e197_0 : (node (node (node (node (node (node p2082 p2082) p2082) (node (node (node p2083 p2083) p2083) v2)) (node (node (node p2082 p2082) p2082) (node (node (node p2083 p2083) p2083) v2))) (node (node (node p2082 p2082) p2082) (node (node (node p2083 p2083) p2083) v2))) p2085) = p1902 := by grind
                        subst e197_0
                        have e197_1 : v2 = p2084 := by grind
                        subst e197_1
                        rw [op_c5 hm173 hm179 hm185 hm191 hm197]
                        show v0 = (op (node (node (node (node (node (node (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0)) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) (node (node (node (node (node (node p2082 p2082) p2082) (node (node (node p2083 p2083) p2083) v2)) (node (node (node p2082 p2082) p2082) (node (node (node p2083 p2083) p2083) v2))) (node (node (node p2082 p2082) p2082) (node (node (node p2083 p2083) p2083) v2))) p2085)) (node (node (node (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0)) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) (node (node (node (node (node (node p2082 p2082) p2082) (node (node (node p2083 p2083) p2083) v2)) (node (node (node p2082 p2082) p2082) (node (node (node p2083 p2083) p2083) v2))) (node (node (node p2082 p2082) p2082) (node (node (node p2083 p2083) p2083) v2))) p2085))) (node (node (node (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0)) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) (node (node (node (node (node (node p2082 p2082) p2082) (node (node (node p2083 p2083) p2083) v2)) (node (node (node p2082 p2082) p2082) (node (node (node p2083 p2083) p2083) v2))) (node (node (node p2082 p2082) p2082) (node (node (node p2083 p2083) p2083) v2))) p2085))) v0) p2085)
                        have hn198 : ¬ c1 (node (node (node (node (node (node (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0)) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) (node (node (node (node (node (node p2082 p2082) p2082) (node (node (node p2083 p2083) p2083) v2)) (node (node (node p2082 p2082) p2082) (node (node (node p2083 p2083) p2083) v2))) (node (node (node p2082 p2082) p2082) (node (node (node p2083 p2083) p2083) v2))) p2085)) (node (node (node (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0)) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) (node (node (node (node (node (node p2082 p2082) p2082) (node (node (node p2083 p2083) p2083) v2)) (node (node (node p2082 p2082) p2082) (node (node (node p2083 p2083) p2083) v2))) (node (node (node p2082 p2082) p2082) (node (node (node p2083 p2083) p2083) v2))) p2085))) (node (node (node (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0)) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) (node (node (node (node (node (node p2082 p2082) p2082) (node (node (node p2083 p2083) p2083) v2)) (node (node (node p2082 p2082) p2082) (node (node (node p2083 p2083) p2083) v2))) (node (node (node p2082 p2082) p2082) (node (node (node p2083 p2083) p2083) v2))) p2085))) v0) p2085 := by
                          intro h
                          obtain ⟨p2116, p2117, p2118, ea, eb⟩ := c1_elim h
                          have s1 := congrArg sz ea
                          have s2 := congrArg sz eb
                          first
                            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                            | grind [sz]
                        have hn199 : ¬ c2 (node (node (node (node (node (node (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0)) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) (node (node (node (node (node (node p2082 p2082) p2082) (node (node (node p2083 p2083) p2083) v2)) (node (node (node p2082 p2082) p2082) (node (node (node p2083 p2083) p2083) v2))) (node (node (node p2082 p2082) p2082) (node (node (node p2083 p2083) p2083) v2))) p2085)) (node (node (node (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0)) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) (node (node (node (node (node (node p2082 p2082) p2082) (node (node (node p2083 p2083) p2083) v2)) (node (node (node p2082 p2082) p2082) (node (node (node p2083 p2083) p2083) v2))) (node (node (node p2082 p2082) p2082) (node (node (node p2083 p2083) p2083) v2))) p2085))) (node (node (node (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0)) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) (node (node (node (node (node (node p2082 p2082) p2082) (node (node (node p2083 p2083) p2083) v2)) (node (node (node p2082 p2082) p2082) (node (node (node p2083 p2083) p2083) v2))) (node (node (node p2082 p2082) p2082) (node (node (node p2083 p2083) p2083) v2))) p2085))) v0) p2085 := by
                          intro h
                          obtain ⟨p2119, p2120, ea, eb⟩ := c2_elim h
                          have s1 := congrArg sz ea
                          have s2 := congrArg sz eb
                          first
                            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                            | grind [sz]
                        have hn200 : ¬ c3 (node (node (node (node (node (node (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0)) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) (node (node (node (node (node (node p2082 p2082) p2082) (node (node (node p2083 p2083) p2083) v2)) (node (node (node p2082 p2082) p2082) (node (node (node p2083 p2083) p2083) v2))) (node (node (node p2082 p2082) p2082) (node (node (node p2083 p2083) p2083) v2))) p2085)) (node (node (node (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0)) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) (node (node (node (node (node (node p2082 p2082) p2082) (node (node (node p2083 p2083) p2083) v2)) (node (node (node p2082 p2082) p2082) (node (node (node p2083 p2083) p2083) v2))) (node (node (node p2082 p2082) p2082) (node (node (node p2083 p2083) p2083) v2))) p2085))) (node (node (node (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0)) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) (node (node (node (node (node (node p2082 p2082) p2082) (node (node (node p2083 p2083) p2083) v2)) (node (node (node p2082 p2082) p2082) (node (node (node p2083 p2083) p2083) v2))) (node (node (node p2082 p2082) p2082) (node (node (node p2083 p2083) p2083) v2))) p2085))) v0) p2085 := by
                          intro h
                          obtain ⟨p2121, p2122, p2123, p2124, ea, eb⟩ := c3_elim h
                          have s1 := congrArg sz ea
                          have s2 := congrArg sz eb
                          first
                            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                            | grind [sz]
                        have hn201 : ¬ c4 (node (node (node (node (node (node (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0)) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) (node (node (node (node (node (node p2082 p2082) p2082) (node (node (node p2083 p2083) p2083) v2)) (node (node (node p2082 p2082) p2082) (node (node (node p2083 p2083) p2083) v2))) (node (node (node p2082 p2082) p2082) (node (node (node p2083 p2083) p2083) v2))) p2085)) (node (node (node (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0)) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) (node (node (node (node (node (node p2082 p2082) p2082) (node (node (node p2083 p2083) p2083) v2)) (node (node (node p2082 p2082) p2082) (node (node (node p2083 p2083) p2083) v2))) (node (node (node p2082 p2082) p2082) (node (node (node p2083 p2083) p2083) v2))) p2085))) (node (node (node (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0)) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) (node (node (node (node (node (node p2082 p2082) p2082) (node (node (node p2083 p2083) p2083) v2)) (node (node (node p2082 p2082) p2082) (node (node (node p2083 p2083) p2083) v2))) (node (node (node p2082 p2082) p2082) (node (node (node p2083 p2083) p2083) v2))) p2085))) v0) p2085 := by
                          intro h
                          obtain ⟨p2125, p2126, p2127, ea, eb⟩ := c4_elim h
                          have s1 := congrArg sz ea
                          have s2 := congrArg sz eb
                          first
                            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                            | grind [sz]
                        have hy202 : c5 (node (node (node (node (node (node (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0)) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) (node (node (node (node (node (node p2082 p2082) p2082) (node (node (node p2083 p2083) p2083) v2)) (node (node (node p2082 p2082) p2082) (node (node (node p2083 p2083) p2083) v2))) (node (node (node p2082 p2082) p2082) (node (node (node p2083 p2083) p2083) v2))) p2085)) (node (node (node (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0)) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) (node (node (node (node (node (node p2082 p2082) p2082) (node (node (node p2083 p2083) p2083) v2)) (node (node (node p2082 p2082) p2082) (node (node (node p2083 p2083) p2083) v2))) (node (node (node p2082 p2082) p2082) (node (node (node p2083 p2083) p2083) v2))) p2085))) (node (node (node (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0)) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) (node (node (node (node (node (node p2082 p2082) p2082) (node (node (node p2083 p2083) p2083) v2)) (node (node (node p2082 p2082) p2082) (node (node (node p2083 p2083) p2083) v2))) (node (node (node p2082 p2082) p2082) (node (node (node p2083 p2083) p2083) v2))) p2085))) v0) p2085 := c5_intro (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0)) (node (node (node p2082 p2082) p2082) (node (node (node p2083 p2083) p2083) v2)) p2085 v0
                        rw [op_c5 hn198 hn199 hn200 hn201 hy202]
                        show v0 = v0
                        rfl
                      · rw [op_free hm173 hm179 hm185 hm191 hm197]
                        show v0 = (op (node (node (node (node (node (node (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0)) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) p1902) (node (node (node (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0)) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) p1902)) (node (node (node (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0)) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) p1902)) v0) (node p1902 v2))
                        have hn203 : ¬ c1 (node (node (node (node (node (node (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0)) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) p1902) (node (node (node (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0)) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) p1902)) (node (node (node (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0)) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) p1902)) v0) (node p1902 v2) := by
                          intro h
                          obtain ⟨p2132, p2133, p2134, ea, eb⟩ := c1_elim h
                          have s1 := congrArg sz ea
                          have s2 := congrArg sz eb
                          first
                            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                            | grind [sz]
                        have hn204 : ¬ c2 (node (node (node (node (node (node (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0)) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) p1902) (node (node (node (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0)) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) p1902)) (node (node (node (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0)) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) p1902)) v0) (node p1902 v2) := by
                          intro h
                          obtain ⟨p2135, p2136, ea, eb⟩ := c2_elim h
                          have s1 := congrArg sz ea
                          have s2 := congrArg sz eb
                          first
                            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                            | grind [sz]
                        have hy205 : c3 (node (node (node (node (node (node (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0)) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) p1902) (node (node (node (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0)) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) p1902)) (node (node (node (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0)) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0))) p1902)) v0) (node p1902 v2) := c3_intro (node (node (node p1899 p1899) p1899) (node (node (node p1900 p1900) p1900) v0)) p1902 v0 v2
                        rw [op_c3 hn203 hn204 hy205]
                        show v0 = v0
                        rfl
            · rw [op_free hm36 hm70 hm104 hm138 hm172]
              show v0 = (op (node (node (node v1 v1) v1) v0) (op (node v1 v0) v2))
              by_cases hm206 : c1 (node v1 v0) v2
              · obtain ⟨p2141, p2142, p2143, ea206, eb206⟩ := c1_elim hm206
                have e206_0 : (node (node p2141 p2141) p2141) = v1 := by grind
                subst e206_0
                have e206_1 : (node (node p2141 v0) p2143) = v2 := by grind
                subst e206_1
                have e206_2 : v0 = p2142 := by grind
                subst e206_2
                rw [op_c1 hm206]
                show v0 = (op (node (node (node (node (node p2141 p2141) p2141) (node (node p2141 p2141) p2141)) (node (node p2141 p2141) p2141)) v0) v0)
                have hn207 : ¬ c1 (node (node (node (node (node p2141 p2141) p2141) (node (node p2141 p2141) p2141)) (node (node p2141 p2141) p2141)) v0) v0 := by
                  intro h
                  obtain ⟨p2165, p2166, p2167, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hy208 : c2 (node (node (node (node (node p2141 p2141) p2141) (node (node p2141 p2141) p2141)) (node (node p2141 p2141) p2141)) v0) v0 := c2_intro p2141 v0
                rw [op_c2 hn207 hy208]
                show v0 = v0
                rfl
              · have hn209 : ¬ c2 (node v1 v0) v2 := by
                  intro h
                  obtain ⟨p2170, p2171, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  have w := c2_intro p2170 (node (node (node (node p2170 p2170) p2170) (node (node p2170 p2170) p2170)) (node (node p2170 p2170) p2170))
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                by_cases hm210 : c3 (node v1 v0) v2
                · obtain ⟨p2174, p2175, p2176, p2177, ea210, eb210⟩ := c3_elim hm210
                  have e210_0 : (node (node (node (node (node p2174 p2174) p2174) p2175) (node (node (node p2174 p2174) p2174) p2175)) (node (node (node p2174 p2174) p2174) p2175)) = v1 := by grind
                  subst e210_0
                  have e210_1 : (node p2175 p2177) = v2 := by grind
                  subst e210_1
                  have e210_2 : v0 = p2176 := by grind
                  subst e210_2
                  rw [op_c3 hm206 hn209 hm210]
                  show v0 = (op (node (node (node (node (node (node (node (node p2174 p2174) p2174) p2175) (node (node (node p2174 p2174) p2174) p2175)) (node (node (node p2174 p2174) p2174) p2175)) (node (node (node (node (node p2174 p2174) p2174) p2175) (node (node (node p2174 p2174) p2174) p2175)) (node (node (node p2174 p2174) p2174) p2175))) (node (node (node (node (node p2174 p2174) p2174) p2175) (node (node (node p2174 p2174) p2174) p2175)) (node (node (node p2174 p2174) p2174) p2175))) v0) v0)
                  have hn211 : ¬ c1 (node (node (node (node (node (node (node (node p2174 p2174) p2174) p2175) (node (node (node p2174 p2174) p2174) p2175)) (node (node (node p2174 p2174) p2174) p2175)) (node (node (node (node (node p2174 p2174) p2174) p2175) (node (node (node p2174 p2174) p2174) p2175)) (node (node (node p2174 p2174) p2174) p2175))) (node (node (node (node (node p2174 p2174) p2174) p2175) (node (node (node p2174 p2174) p2174) p2175)) (node (node (node p2174 p2174) p2174) p2175))) v0) v0 := by
                    intro h
                    obtain ⟨p2203, p2204, p2205, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hy212 : c2 (node (node (node (node (node (node (node (node p2174 p2174) p2174) p2175) (node (node (node p2174 p2174) p2174) p2175)) (node (node (node p2174 p2174) p2174) p2175)) (node (node (node (node (node p2174 p2174) p2174) p2175) (node (node (node p2174 p2174) p2174) p2175)) (node (node (node p2174 p2174) p2174) p2175))) (node (node (node (node (node p2174 p2174) p2174) p2175) (node (node (node p2174 p2174) p2174) p2175)) (node (node (node p2174 p2174) p2174) p2175))) v0) v0 := c2_intro (node (node (node p2174 p2174) p2174) p2175) v0
                  rw [op_c2 hn211 hy212]
                  show v0 = v0
                  rfl
                · have hn213 : ¬ c4 (node v1 v0) v2 := by
                    intro h
                    obtain ⟨p2208, p2209, p2210, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    have w := c2_intro p2208 (node (node (node (node p2208 p2208) p2208) (node (node p2208 p2208) p2208)) (node (node p2208 p2208) p2208))
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  by_cases hm214 : c5 (node v1 v0) v2
                  · obtain ⟨p2213, p2214, p2215, p2216, ea214, eb214⟩ := c5_elim hm214
                    have e214_0 : (node (node (node (node (node p2213 p2213) p2213) (node (node (node p2214 p2214) p2214) v2)) (node (node (node p2213 p2213) p2213) (node (node (node p2214 p2214) p2214) v2))) (node (node (node p2213 p2213) p2213) (node (node (node p2214 p2214) p2214) v2))) = v1 := by grind
                    subst e214_0
                    have e214_1 : v2 = p2215 := by grind
                    subst e214_1
                    have e214_2 : v0 = p2216 := by grind
                    subst e214_2
                    rw [op_c5 hm206 hn209 hm210 hn213 hm214]
                    show v0 = (op (node (node (node (node (node (node (node (node p2213 p2213) p2213) (node (node (node p2214 p2214) p2214) v2)) (node (node (node p2213 p2213) p2213) (node (node (node p2214 p2214) p2214) v2))) (node (node (node p2213 p2213) p2213) (node (node (node p2214 p2214) p2214) v2))) (node (node (node (node (node p2213 p2213) p2213) (node (node (node p2214 p2214) p2214) v2)) (node (node (node p2213 p2213) p2213) (node (node (node p2214 p2214) p2214) v2))) (node (node (node p2213 p2213) p2213) (node (node (node p2214 p2214) p2214) v2)))) (node (node (node (node (node p2213 p2213) p2213) (node (node (node p2214 p2214) p2214) v2)) (node (node (node p2213 p2213) p2213) (node (node (node p2214 p2214) p2214) v2))) (node (node (node p2213 p2213) p2213) (node (node (node p2214 p2214) p2214) v2)))) v0) v0)
                    have hn215 : ¬ c1 (node (node (node (node (node (node (node (node p2213 p2213) p2213) (node (node (node p2214 p2214) p2214) v2)) (node (node (node p2213 p2213) p2213) (node (node (node p2214 p2214) p2214) v2))) (node (node (node p2213 p2213) p2213) (node (node (node p2214 p2214) p2214) v2))) (node (node (node (node (node p2213 p2213) p2213) (node (node (node p2214 p2214) p2214) v2)) (node (node (node p2213 p2213) p2213) (node (node (node p2214 p2214) p2214) v2))) (node (node (node p2213 p2213) p2213) (node (node (node p2214 p2214) p2214) v2)))) (node (node (node (node (node p2213 p2213) p2213) (node (node (node p2214 p2214) p2214) v2)) (node (node (node p2213 p2213) p2213) (node (node (node p2214 p2214) p2214) v2))) (node (node (node p2213 p2213) p2213) (node (node (node p2214 p2214) p2214) v2)))) v0) v0 := by
                      intro h
                      obtain ⟨p2246, p2247, p2248, ea, eb⟩ := c1_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hy216 : c2 (node (node (node (node (node (node (node (node p2213 p2213) p2213) (node (node (node p2214 p2214) p2214) v2)) (node (node (node p2213 p2213) p2213) (node (node (node p2214 p2214) p2214) v2))) (node (node (node p2213 p2213) p2213) (node (node (node p2214 p2214) p2214) v2))) (node (node (node (node (node p2213 p2213) p2213) (node (node (node p2214 p2214) p2214) v2)) (node (node (node p2213 p2213) p2213) (node (node (node p2214 p2214) p2214) v2))) (node (node (node p2213 p2213) p2213) (node (node (node p2214 p2214) p2214) v2)))) (node (node (node (node (node p2213 p2213) p2213) (node (node (node p2214 p2214) p2214) v2)) (node (node (node p2213 p2213) p2213) (node (node (node p2214 p2214) p2214) v2))) (node (node (node p2213 p2213) p2213) (node (node (node p2214 p2214) p2214) v2)))) v0) v0 := c2_intro (node (node (node p2213 p2213) p2213) (node (node (node p2214 p2214) p2214) v2)) v0
                    rw [op_c2 hn215 hy216]
                    show v0 = v0
                    rfl
                  · rw [op_free hm206 hn209 hm210 hn213 hm214]
                    show v0 = (op (node (node (node v1 v1) v1) v0) (node (node v1 v0) v2))
                    have hy217 : c1 (node (node (node v1 v1) v1) v0) (node (node v1 v0) v2) := c1_intro v1 v0 v2
                    rw [op_c1 hy217]
                    show v0 = v0
                    rfl

end MDLab.TermModel.A629ae8a480

#print axioms MDLab.TermModel.A629ae8a480.law
