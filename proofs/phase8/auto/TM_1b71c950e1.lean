/-!
# A term model for  x = ((y*((x*x)*((z*w)*(z*y))))*y)*y  (4 rules)

Written by p8/leanmodel9.py from the exact completion (p8/kb9.py) of the law.  Carrier: all binary trees;
product: the first rule whose left side the pair matches, else the node.  Core Lean 4, no imports.
-/

namespace MDLab.TermModel.A1b71c950e1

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

/-- rule 1:  (node (node X0 (node (node X1 X1) X2)) X0) * X0  ->  X1 -/
def c1 (a b : Tr) : Prop := a = (node (node (l (l a)) (node (node (l (l (r (l a)))) (l (l (r (l a))))) (r (r (l a))))) (l (l a))) ∧ b = (l (l a))

instance (a b : Tr) : Decidable (c1 a b) := by unfold c1; exact inferInstance

theorem c1_elim {a b : Tr} (h : c1 a b) : ∃ X0 X1 X2, a = (node (node X0 (node (node X1 X1) X2)) X0) ∧ b = X0 :=
  ⟨(l (l a)), (l (l (r (l a)))), (r (r (l a))), h.1, h.2⟩

theorem c1_intro (X0 X1 X2 : Tr) : c1 (node (node X0 (node (node X1 X1) X2)) X0) X0 := by
  simp [c1, l, r]

/-- rule 2:  (node X0 (node X1 (node (node X2 X2) (node (node X0 X0) (node (node X1 X1) X3))))) * (node X1 (node (node X2 X2) (node (node X0 X0) (node (node X1 X1) X3))))  ->  X2 -/
def c2 (a b : Tr) : Prop := a = (node (l a) (node (l (r a)) (node (node (l (l (r (r a)))) (l (l (r (r a))))) (node (node (l a) (l a)) (node (node (l (r a)) (l (r a))) (r (r (r (r (r a)))))))))) ∧ b = (node (l (r a)) (node (node (l (l (r (r a)))) (l (l (r (r a))))) (node (node (l a) (l a)) (node (node (l (r a)) (l (r a))) (r (r (r (r (r a)))))))))

instance (a b : Tr) : Decidable (c2 a b) := by unfold c2; exact inferInstance

theorem c2_elim {a b : Tr} (h : c2 a b) : ∃ X0 X1 X2 X3, a = (node X0 (node X1 (node (node X2 X2) (node (node X0 X0) (node (node X1 X1) X3))))) ∧ b = (node X1 (node (node X2 X2) (node (node X0 X0) (node (node X1 X1) X3)))) :=
  ⟨(l a), (l (r a)), (l (l (r (r a)))), (r (r (r (r (r a))))), h.1, h.2⟩

theorem c2_intro (X0 X1 X2 X3 : Tr) : c2 (node X0 (node X1 (node (node X2 X2) (node (node X0 X0) (node (node X1 X1) X3))))) (node X1 (node (node X2 X2) (node (node X0 X0) (node (node X1 X1) X3)))) := by
  simp [c2, l, r]

/-- rule 3:  (node X0 (node (node (node (node X1 X1) X2) (node (node X0 X0) X3)) (node (node X1 X1) X2))) * (node (node (node (node X1 X1) X2) (node (node X0 X0) X3)) (node (node X1 X1) X2))  ->  X1 -/
def c3 (a b : Tr) : Prop := a = (node (l a) (node (node (node (node (l (l (l (l (r a))))) (l (l (l (l (r a)))))) (r (l (l (r a))))) (node (node (l a) (l a)) (r (r (l (r a)))))) (node (node (l (l (l (l (r a))))) (l (l (l (l (r a)))))) (r (l (l (r a))))))) ∧ b = (node (node (node (node (l (l (l (l (r a))))) (l (l (l (l (r a)))))) (r (l (l (r a))))) (node (node (l a) (l a)) (r (r (l (r a)))))) (node (node (l (l (l (l (r a))))) (l (l (l (l (r a)))))) (r (l (l (r a))))))

instance (a b : Tr) : Decidable (c3 a b) := by unfold c3; exact inferInstance

theorem c3_elim {a b : Tr} (h : c3 a b) : ∃ X0 X1 X2 X3, a = (node X0 (node (node (node (node X1 X1) X2) (node (node X0 X0) X3)) (node (node X1 X1) X2))) ∧ b = (node (node (node (node X1 X1) X2) (node (node X0 X0) X3)) (node (node X1 X1) X2)) :=
  ⟨(l a), (l (l (l (l (r a))))), (r (l (l (r a)))), (r (r (l (r a)))), h.1, h.2⟩

theorem c3_intro (X0 X1 X2 X3 : Tr) : c3 (node X0 (node (node (node (node X1 X1) X2) (node (node X0 X0) X3)) (node (node X1 X1) X2))) (node (node (node (node X1 X1) X2) (node (node X0 X0) X3)) (node (node X1 X1) X2)) := by
  simp [c3, l, r]

/-- rule 4:  (node X0 (node X0 (node (node (node (node X0 X0) X1) (node (node X0 X0) X1)) (node (node X0 X0) X1)))) * (node X0 (node (node (node (node X0 X0) X1) (node (node X0 X0) X1)) (node (node X0 X0) X1)))  ->  (node (node X0 X0) X1) -/
def c4 (a b : Tr) : Prop := a = (node (l a) (node (l a) (node (node (node (node (l a) (l a)) (r (l (l (r (r a)))))) (node (node (l a) (l a)) (r (l (l (r (r a))))))) (node (node (l a) (l a)) (r (l (l (r (r a))))))))) ∧ b = (node (l a) (node (node (node (node (l a) (l a)) (r (l (l (r (r a)))))) (node (node (l a) (l a)) (r (l (l (r (r a))))))) (node (node (l a) (l a)) (r (l (l (r (r a))))))))

instance (a b : Tr) : Decidable (c4 a b) := by unfold c4; exact inferInstance

theorem c4_elim {a b : Tr} (h : c4 a b) : ∃ X0 X1, a = (node X0 (node X0 (node (node (node (node X0 X0) X1) (node (node X0 X0) X1)) (node (node X0 X0) X1)))) ∧ b = (node X0 (node (node (node (node X0 X0) X1) (node (node X0 X0) X1)) (node (node X0 X0) X1))) :=
  ⟨(l a), (r (l (l (r (r a))))), h.1, h.2⟩

theorem c4_intro (X0 X1 : Tr) : c4 (node X0 (node X0 (node (node (node (node X0 X0) X1) (node (node X0 X0) X1)) (node (node X0 X0) X1)))) (node X0 (node (node (node (node X0 X0) X1) (node (node X0 X0) X1)) (node (node X0 X0) X1))) := by
  simp [c4, l, r]

def op (a b : Tr) : Tr := if c1 a b then (l (l (r (l a)))) else if c2 a b then (l (l (r (r a)))) else if c3 a b then (l (l (l (l (r a))))) else if c4 a b then (node (node (l a) (l a)) (r (l (l (r (r a)))))) else node a b

theorem op_free {a b : Tr} (h1 : ¬ c1 a b) (h2 : ¬ c2 a b) (h3 : ¬ c3 a b) (h4 : ¬ c4 a b) : op a b = node a b := by
  simp [op, h1, h2, h3, h4]

theorem op_c1 {a b : Tr} (h1 : c1 a b) : op a b = (l (l (r (l a)))) := by
  simp [op, h1]

theorem op_c2 {a b : Tr} (h1 : ¬ c1 a b) (h2 : c2 a b) : op a b = (l (l (r (r a)))) := by
  simp [op, h1, h2]

theorem op_c3 {a b : Tr} (h1 : ¬ c1 a b) (h2 : ¬ c2 a b) (h3 : c3 a b) : op a b = (l (l (l (l (r a))))) := by
  simp [op, h1, h2, h3]

theorem op_c4 {a b : Tr} (h1 : ¬ c1 a b) (h2 : ¬ c2 a b) (h3 : ¬ c3 a b) (h4 : c4 a b) : op a b = (node (node (l a) (l a)) (r (l (l (r (r a)))))) := by
  simp [op, h1, h2, h3, h4]

theorem law (v0 v1 v2 v3 : Tr) : v0 = (op (op (op v1 (op (op v0 v0) (op (op v2 v3) (op v2 v1)))) v1) v1) := by
  have hn1 : ¬ c1 v0 v0 := by
    intro h
    obtain ⟨p1000, p1001, p1002, ea, eb⟩ := c1_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  have hn2 : ¬ c2 v0 v0 := by
    intro h
    obtain ⟨p1003, p1004, p1005, p1006, ea, eb⟩ := c2_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  have hn3 : ¬ c3 v0 v0 := by
    intro h
    obtain ⟨p1007, p1008, p1009, p1010, ea, eb⟩ := c3_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  have hn4 : ¬ c4 v0 v0 := by
    intro h
    obtain ⟨p1011, p1012, ea, eb⟩ := c4_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  rw [op_free hn1 hn2 hn3 hn4]
  show v0 = (op (op (op v1 (op (node v0 v0) (op (op v2 v3) (op v2 v1)))) v1) v1)
  by_cases hm5 : c1 v2 v3
  · obtain ⟨p1013, p1014, p1015, ea5, eb5⟩ := c1_elim hm5
    have e5_0 : (node (node v3 (node (node p1014 p1014) p1015)) v3) = v2 := by grind
    subst e5_0
    have e5_1 : v3 = p1013 := by grind
    subst e5_1
    rw [op_c1 hm5]
    show v0 = (op (op (op v1 (op (node v0 v0) (op p1014 (op (node (node v3 (node (node p1014 p1014) p1015)) v3) v1)))) v1) v1)
    by_cases hm6 : c1 (node (node v3 (node (node p1014 p1014) p1015)) v3) v1
    · obtain ⟨p1019, p1020, p1021, ea6, eb6⟩ := c1_elim hm6
      have e6_0 : v3 = v1 := by grind
      subst e6_0
      have e6_1 : v3 = p1019 := by grind
      subst e6_1
      have e6_2 : p1014 = p1020 := by grind
      subst e6_2
      have e6_3 : p1015 = p1021 := by grind
      subst e6_3
      rw [op_c1 hm6]
      show v0 = (op (op (op v3 (op (node v0 v0) (op p1014 p1014))) v3) v3)
      have hn7 : ¬ c1 p1014 p1014 := by
        intro h
        obtain ⟨p1025, p1026, p1027, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn8 : ¬ c2 p1014 p1014 := by
        intro h
        obtain ⟨p1028, p1029, p1030, p1031, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn9 : ¬ c3 p1014 p1014 := by
        intro h
        obtain ⟨p1032, p1033, p1034, p1035, ea, eb⟩ := c3_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn10 : ¬ c4 p1014 p1014 := by
        intro h
        obtain ⟨p1036, p1037, ea, eb⟩ := c4_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      rw [op_free hn7 hn8 hn9 hn10]
      show v0 = (op (op (op v3 (op (node v0 v0) (node p1014 p1014))) v3) v3)
      have hn11 : ¬ c1 (node v0 v0) (node p1014 p1014) := by
        intro h
        obtain ⟨p1038, p1039, p1040, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn12 : ¬ c2 (node v0 v0) (node p1014 p1014) := by
        intro h
        obtain ⟨p1041, p1042, p1043, p1044, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn13 : ¬ c3 (node v0 v0) (node p1014 p1014) := by
        intro h
        obtain ⟨p1045, p1046, p1047, p1048, ea, eb⟩ := c3_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn14 : ¬ c4 (node v0 v0) (node p1014 p1014) := by
        intro h
        obtain ⟨p1049, p1050, ea, eb⟩ := c4_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      rw [op_free hn11 hn12 hn13 hn14]
      show v0 = (op (op (op v3 (node (node v0 v0) (node p1014 p1014))) v3) v3)
      by_cases hm15 : c1 v3 (node (node v0 v0) (node p1014 p1014))
      · obtain ⟨p1051, p1052, p1053, ea15, eb15⟩ := c1_elim hm15
        have e15_0 : (node (node (node (node v0 v0) (node p1014 p1014)) (node (node p1052 p1052) p1053)) (node (node v0 v0) (node p1014 p1014))) = v3 := by grind
        subst e15_0
        have e15_1 : (node (node v0 v0) (node p1014 p1014)) = p1051 := by grind
        subst e15_1
        rw [op_c1 hm15]
        show v0 = (op (op p1052 (node (node (node (node v0 v0) (node p1014 p1014)) (node (node p1052 p1052) p1053)) (node (node v0 v0) (node p1014 p1014)))) (node (node (node (node v0 v0) (node p1014 p1014)) (node (node p1052 p1052) p1053)) (node (node v0 v0) (node p1014 p1014))))
        have hn16 : ¬ c1 p1052 (node (node (node (node v0 v0) (node p1014 p1014)) (node (node p1052 p1052) p1053)) (node (node v0 v0) (node p1014 p1014))) := by
          intro h
          obtain ⟨p1057, p1058, p1059, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn17 : ¬ c2 p1052 (node (node (node (node v0 v0) (node p1014 p1014)) (node (node p1052 p1052) p1053)) (node (node v0 v0) (node p1014 p1014))) := by
          intro h
          obtain ⟨p1060, p1061, p1062, p1063, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn18 : ¬ c3 p1052 (node (node (node (node v0 v0) (node p1014 p1014)) (node (node p1052 p1052) p1053)) (node (node v0 v0) (node p1014 p1014))) := by
          intro h
          obtain ⟨p1064, p1065, p1066, p1067, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn19 : ¬ c4 p1052 (node (node (node (node v0 v0) (node p1014 p1014)) (node (node p1052 p1052) p1053)) (node (node v0 v0) (node p1014 p1014))) := by
          intro h
          obtain ⟨p1068, p1069, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn16 hn17 hn18 hn19]
        show v0 = (op (node p1052 (node (node (node (node v0 v0) (node p1014 p1014)) (node (node p1052 p1052) p1053)) (node (node v0 v0) (node p1014 p1014)))) (node (node (node (node v0 v0) (node p1014 p1014)) (node (node p1052 p1052) p1053)) (node (node v0 v0) (node p1014 p1014))))
        have hn20 : ¬ c1 (node p1052 (node (node (node (node v0 v0) (node p1014 p1014)) (node (node p1052 p1052) p1053)) (node (node v0 v0) (node p1014 p1014)))) (node (node (node (node v0 v0) (node p1014 p1014)) (node (node p1052 p1052) p1053)) (node (node v0 v0) (node p1014 p1014))) := by
          intro h
          obtain ⟨p1070, p1071, p1072, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn21 : ¬ c2 (node p1052 (node (node (node (node v0 v0) (node p1014 p1014)) (node (node p1052 p1052) p1053)) (node (node v0 v0) (node p1014 p1014)))) (node (node (node (node v0 v0) (node p1014 p1014)) (node (node p1052 p1052) p1053)) (node (node v0 v0) (node p1014 p1014))) := by
          intro h
          obtain ⟨p1073, p1074, p1075, p1076, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hy22 : c3 (node p1052 (node (node (node (node v0 v0) (node p1014 p1014)) (node (node p1052 p1052) p1053)) (node (node v0 v0) (node p1014 p1014)))) (node (node (node (node v0 v0) (node p1014 p1014)) (node (node p1052 p1052) p1053)) (node (node v0 v0) (node p1014 p1014))) := c3_intro p1052 v0 (node p1014 p1014) p1053
        rw [op_c3 hn20 hn21 hy22]
        show v0 = v0
        rfl
      · by_cases hm23 : c2 v3 (node (node v0 v0) (node p1014 p1014))
        · obtain ⟨p1081, p1082, p1083, p1084, ea23, eb23⟩ := c2_elim hm23
          have e23_0 : (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))))))) = v3 := by grind
          subst e23_0
          have e23_1 : (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))) = p1014 := by grind
          subst e23_1
          have e23_2 : (node (node v0 v0) (node v0 v0)) = p1081 := by grind
          subst e23_2
          have e23_3 : (node v0 v0) = p1082 := by grind
          subst e23_3
          have e23_4 : (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) = p1083 := by grind
          subst e23_4
          have e23_5 : (node (node v0 v0) (node v0 v0)) = p1084 := by grind
          subst e23_5
          rw [op_c2 hm15 hm23]
          show v0 = (op (op (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))))))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))))))))
          have hn24 : ¬ c1 (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))))))) := by
            intro h
            obtain ⟨p1092, p1093, p1094, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn25 : ¬ c2 (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))))))) := by
            intro h
            obtain ⟨p1095, p1096, p1097, p1098, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn26 : ¬ c3 (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))))))) := by
            intro h
            obtain ⟨p1099, p1100, p1101, p1102, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn27 : ¬ c4 (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))))))) := by
            intro h
            obtain ⟨p1103, p1104, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn24 hn25 hn26 hn27]
          show v0 = (op (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))))))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))))))))
          have hn28 : ¬ c1 (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))))))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))))))) := by
            intro h
            obtain ⟨p1105, p1106, p1107, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hy29 : c2 (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))))))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))))))) := c2_intro (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node v0 v0) (node v0 v0)) v0 (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))
          rw [op_c2 hn28 hy29]
          show v0 = v0
          rfl
        · by_cases hm30 : c3 v3 (node (node v0 v0) (node p1014 p1014))
          · obtain ⟨p1112, p1113, p1114, p1115, ea30, eb30⟩ := c3_elim hm30
            have e30_0 : (node (node p1112 p1112) (node p1112 p1112)) = v0 := by grind
            subst e30_0
            have e30_1 : (node p1112 (node (node (node (node p1112 p1112) (node p1112 p1112)) (node (node p1112 p1112) (node p1112 p1112))) (node (node p1112 p1112) (node p1112 p1112)))) = v3 := by grind
            subst e30_1
            have e30_2 : (node p1112 p1112) = p1014 := by grind
            subst e30_2
            have e30_3 : p1112 = p1113 := by grind
            subst e30_3
            have e30_4 : (node p1112 p1112) = p1114 := by grind
            subst e30_4
            have e30_5 : (node p1112 p1112) = p1115 := by grind
            subst e30_5
            rw [op_c3 hm15 hm23 hm30]
            show (node (node p1112 p1112) (node p1112 p1112)) = (op (op p1112 (node p1112 (node (node (node (node p1112 p1112) (node p1112 p1112)) (node (node p1112 p1112) (node p1112 p1112))) (node (node p1112 p1112) (node p1112 p1112))))) (node p1112 (node (node (node (node p1112 p1112) (node p1112 p1112)) (node (node p1112 p1112) (node p1112 p1112))) (node (node p1112 p1112) (node p1112 p1112)))))
            have hn31 : ¬ c1 p1112 (node p1112 (node (node (node (node p1112 p1112) (node p1112 p1112)) (node (node p1112 p1112) (node p1112 p1112))) (node (node p1112 p1112) (node p1112 p1112)))) := by
              intro h
              obtain ⟨p1127, p1128, p1129, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn32 : ¬ c2 p1112 (node p1112 (node (node (node (node p1112 p1112) (node p1112 p1112)) (node (node p1112 p1112) (node p1112 p1112))) (node (node p1112 p1112) (node p1112 p1112)))) := by
              intro h
              obtain ⟨p1130, p1131, p1132, p1133, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn33 : ¬ c3 p1112 (node p1112 (node (node (node (node p1112 p1112) (node p1112 p1112)) (node (node p1112 p1112) (node p1112 p1112))) (node (node p1112 p1112) (node p1112 p1112)))) := by
              intro h
              obtain ⟨p1134, p1135, p1136, p1137, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn34 : ¬ c4 p1112 (node p1112 (node (node (node (node p1112 p1112) (node p1112 p1112)) (node (node p1112 p1112) (node p1112 p1112))) (node (node p1112 p1112) (node p1112 p1112)))) := by
              intro h
              obtain ⟨p1138, p1139, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn31 hn32 hn33 hn34]
            show (node (node p1112 p1112) (node p1112 p1112)) = (op (node p1112 (node p1112 (node (node (node (node p1112 p1112) (node p1112 p1112)) (node (node p1112 p1112) (node p1112 p1112))) (node (node p1112 p1112) (node p1112 p1112))))) (node p1112 (node (node (node (node p1112 p1112) (node p1112 p1112)) (node (node p1112 p1112) (node p1112 p1112))) (node (node p1112 p1112) (node p1112 p1112)))))
            have hn35 : ¬ c1 (node p1112 (node p1112 (node (node (node (node p1112 p1112) (node p1112 p1112)) (node (node p1112 p1112) (node p1112 p1112))) (node (node p1112 p1112) (node p1112 p1112))))) (node p1112 (node (node (node (node p1112 p1112) (node p1112 p1112)) (node (node p1112 p1112) (node p1112 p1112))) (node (node p1112 p1112) (node p1112 p1112)))) := by
              intro h
              obtain ⟨p1140, p1141, p1142, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn36 : ¬ c2 (node p1112 (node p1112 (node (node (node (node p1112 p1112) (node p1112 p1112)) (node (node p1112 p1112) (node p1112 p1112))) (node (node p1112 p1112) (node p1112 p1112))))) (node p1112 (node (node (node (node p1112 p1112) (node p1112 p1112)) (node (node p1112 p1112) (node p1112 p1112))) (node (node p1112 p1112) (node p1112 p1112)))) := by
              intro h
              obtain ⟨p1143, p1144, p1145, p1146, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn37 : ¬ c3 (node p1112 (node p1112 (node (node (node (node p1112 p1112) (node p1112 p1112)) (node (node p1112 p1112) (node p1112 p1112))) (node (node p1112 p1112) (node p1112 p1112))))) (node p1112 (node (node (node (node p1112 p1112) (node p1112 p1112)) (node (node p1112 p1112) (node p1112 p1112))) (node (node p1112 p1112) (node p1112 p1112)))) := by
              intro h
              obtain ⟨p1147, p1148, p1149, p1150, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hy38 : c4 (node p1112 (node p1112 (node (node (node (node p1112 p1112) (node p1112 p1112)) (node (node p1112 p1112) (node p1112 p1112))) (node (node p1112 p1112) (node p1112 p1112))))) (node p1112 (node (node (node (node p1112 p1112) (node p1112 p1112)) (node (node p1112 p1112) (node p1112 p1112))) (node (node p1112 p1112) (node p1112 p1112)))) := c4_intro p1112 (node p1112 p1112)
            rw [op_c4 hn35 hn36 hn37 hy38]
            show (node (node p1112 p1112) (node p1112 p1112)) = (node (node p1112 p1112) (node p1112 p1112))
            rfl
          · have hn39 : ¬ c4 v3 (node (node v0 v0) (node p1014 p1014)) := by
              intro h
              obtain ⟨p1153, p1154, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hm15 hm23 hm30 hn39]
            show v0 = (op (op (node v3 (node (node v0 v0) (node p1014 p1014))) v3) v3)
            have hn40 : ¬ c1 (node v3 (node (node v0 v0) (node p1014 p1014))) v3 := by
              intro h
              obtain ⟨p1155, p1156, p1157, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn41 : ¬ c2 (node v3 (node (node v0 v0) (node p1014 p1014))) v3 := by
              intro h
              obtain ⟨p1158, p1159, p1160, p1161, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn42 : ¬ c3 (node v3 (node (node v0 v0) (node p1014 p1014))) v3 := by
              intro h
              obtain ⟨p1162, p1163, p1164, p1165, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn43 : ¬ c4 (node v3 (node (node v0 v0) (node p1014 p1014))) v3 := by
              intro h
              obtain ⟨p1166, p1167, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn40 hn41 hn42 hn43]
            show v0 = (op (node (node v3 (node (node v0 v0) (node p1014 p1014))) v3) v3)
            have hy44 : c1 (node (node v3 (node (node v0 v0) (node p1014 p1014))) v3) v3 := c1_intro v3 v0 (node p1014 p1014)
            rw [op_c1 hy44]
            show v0 = v0
            rfl
    · have hn45 : ¬ c2 (node (node v3 (node (node p1014 p1014) p1015)) v3) v1 := by
        intro h
        obtain ⟨p1171, p1172, p1173, p1174, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn46 : ¬ c3 (node (node v3 (node (node p1014 p1014) p1015)) v3) v1 := by
        intro h
        obtain ⟨p1175, p1176, p1177, p1178, ea, eb⟩ := c3_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn47 : ¬ c4 (node (node v3 (node (node p1014 p1014) p1015)) v3) v1 := by
        intro h
        obtain ⟨p1179, p1180, ea, eb⟩ := c4_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      rw [op_free hm6 hn45 hn46 hn47]
      show v0 = (op (op (op v1 (op (node v0 v0) (op p1014 (node (node (node v3 (node (node p1014 p1014) p1015)) v3) v1)))) v1) v1)
      have hn48 : ¬ c1 p1014 (node (node (node v3 (node (node p1014 p1014) p1015)) v3) v1) := by
        intro h
        obtain ⟨p1181, p1182, p1183, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn49 : ¬ c2 p1014 (node (node (node v3 (node (node p1014 p1014) p1015)) v3) v1) := by
        intro h
        obtain ⟨p1184, p1185, p1186, p1187, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn50 : ¬ c3 p1014 (node (node (node v3 (node (node p1014 p1014) p1015)) v3) v1) := by
        intro h
        obtain ⟨p1188, p1189, p1190, p1191, ea, eb⟩ := c3_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn51 : ¬ c4 p1014 (node (node (node v3 (node (node p1014 p1014) p1015)) v3) v1) := by
        intro h
        obtain ⟨p1192, p1193, ea, eb⟩ := c4_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      rw [op_free hn48 hn49 hn50 hn51]
      show v0 = (op (op (op v1 (op (node v0 v0) (node p1014 (node (node (node v3 (node (node p1014 p1014) p1015)) v3) v1)))) v1) v1)
      have hn52 : ¬ c1 (node v0 v0) (node p1014 (node (node (node v3 (node (node p1014 p1014) p1015)) v3) v1)) := by
        intro h
        obtain ⟨p1194, p1195, p1196, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn53 : ¬ c2 (node v0 v0) (node p1014 (node (node (node v3 (node (node p1014 p1014) p1015)) v3) v1)) := by
        intro h
        obtain ⟨p1197, p1198, p1199, p1200, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn54 : ¬ c3 (node v0 v0) (node p1014 (node (node (node v3 (node (node p1014 p1014) p1015)) v3) v1)) := by
        intro h
        obtain ⟨p1201, p1202, p1203, p1204, ea, eb⟩ := c3_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn55 : ¬ c4 (node v0 v0) (node p1014 (node (node (node v3 (node (node p1014 p1014) p1015)) v3) v1)) := by
        intro h
        obtain ⟨p1205, p1206, ea, eb⟩ := c4_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      rw [op_free hn52 hn53 hn54 hn55]
      show v0 = (op (op (op v1 (node (node v0 v0) (node p1014 (node (node (node v3 (node (node p1014 p1014) p1015)) v3) v1)))) v1) v1)
      have hn56 : ¬ c1 v1 (node (node v0 v0) (node p1014 (node (node (node v3 (node (node p1014 p1014) p1015)) v3) v1))) := by
        intro h
        obtain ⟨p1207, p1208, p1209, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn57 : ¬ c2 v1 (node (node v0 v0) (node p1014 (node (node (node v3 (node (node p1014 p1014) p1015)) v3) v1))) := by
        intro h
        obtain ⟨p1210, p1211, p1212, p1213, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn58 : ¬ c3 v1 (node (node v0 v0) (node p1014 (node (node (node v3 (node (node p1014 p1014) p1015)) v3) v1))) := by
        intro h
        obtain ⟨p1214, p1215, p1216, p1217, ea, eb⟩ := c3_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn59 : ¬ c4 v1 (node (node v0 v0) (node p1014 (node (node (node v3 (node (node p1014 p1014) p1015)) v3) v1))) := by
        intro h
        obtain ⟨p1218, p1219, ea, eb⟩ := c4_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      rw [op_free hn56 hn57 hn58 hn59]
      show v0 = (op (op (node v1 (node (node v0 v0) (node p1014 (node (node (node v3 (node (node p1014 p1014) p1015)) v3) v1)))) v1) v1)
      have hn60 : ¬ c1 (node v1 (node (node v0 v0) (node p1014 (node (node (node v3 (node (node p1014 p1014) p1015)) v3) v1)))) v1 := by
        intro h
        obtain ⟨p1220, p1221, p1222, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn61 : ¬ c2 (node v1 (node (node v0 v0) (node p1014 (node (node (node v3 (node (node p1014 p1014) p1015)) v3) v1)))) v1 := by
        intro h
        obtain ⟨p1223, p1224, p1225, p1226, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn62 : ¬ c3 (node v1 (node (node v0 v0) (node p1014 (node (node (node v3 (node (node p1014 p1014) p1015)) v3) v1)))) v1 := by
        intro h
        obtain ⟨p1227, p1228, p1229, p1230, ea, eb⟩ := c3_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn63 : ¬ c4 (node v1 (node (node v0 v0) (node p1014 (node (node (node v3 (node (node p1014 p1014) p1015)) v3) v1)))) v1 := by
        intro h
        obtain ⟨p1231, p1232, ea, eb⟩ := c4_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      rw [op_free hn60 hn61 hn62 hn63]
      show v0 = (op (node (node v1 (node (node v0 v0) (node p1014 (node (node (node v3 (node (node p1014 p1014) p1015)) v3) v1)))) v1) v1)
      have hy64 : c1 (node (node v1 (node (node v0 v0) (node p1014 (node (node (node v3 (node (node p1014 p1014) p1015)) v3) v1)))) v1) v1 := c1_intro v1 v0 (node p1014 (node (node (node v3 (node (node p1014 p1014) p1015)) v3) v1))
      rw [op_c1 hy64]
      show v0 = v0
      rfl
  · by_cases hm65 : c2 v2 v3
    · obtain ⟨p1236, p1237, p1238, p1239, ea65, eb65⟩ := c2_elim hm65
      have e65_0 : (node p1236 (node p1237 (node (node p1238 p1238) (node (node p1236 p1236) (node (node p1237 p1237) p1239))))) = v2 := by grind
      subst e65_0
      have e65_1 : (node p1237 (node (node p1238 p1238) (node (node p1236 p1236) (node (node p1237 p1237) p1239)))) = v3 := by grind
      subst e65_1
      rw [op_c2 hm5 hm65]
      show v0 = (op (op (op v1 (op (node v0 v0) (op p1238 (op (node p1236 (node p1237 (node (node p1238 p1238) (node (node p1236 p1236) (node (node p1237 p1237) p1239))))) v1)))) v1) v1)
      have hn66 : ¬ c1 (node p1236 (node p1237 (node (node p1238 p1238) (node (node p1236 p1236) (node (node p1237 p1237) p1239))))) v1 := by
        intro h
        obtain ⟨p1247, p1248, p1249, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      by_cases hm67 : c2 (node p1236 (node p1237 (node (node p1238 p1238) (node (node p1236 p1236) (node (node p1237 p1237) p1239))))) v1
      · obtain ⟨p1250, p1251, p1252, p1253, ea67, eb67⟩ := c2_elim hm67
        have e67_0 : (node p1237 (node (node p1238 p1238) (node (node p1236 p1236) (node (node p1237 p1237) p1239)))) = v1 := by grind
        subst e67_0
        have e67_1 : p1236 = p1250 := by grind
        subst e67_1
        have e67_2 : p1237 = p1251 := by grind
        subst e67_2
        have e67_3 : p1238 = p1252 := by grind
        subst e67_3
        have e67_4 : p1239 = p1253 := by grind
        subst e67_4
        rw [op_c2 hn66 hm67]
        show v0 = (op (op (op (node p1237 (node (node p1238 p1238) (node (node p1236 p1236) (node (node p1237 p1237) p1239)))) (op (node v0 v0) (op p1238 p1238))) (node p1237 (node (node p1238 p1238) (node (node p1236 p1236) (node (node p1237 p1237) p1239))))) (node p1237 (node (node p1238 p1238) (node (node p1236 p1236) (node (node p1237 p1237) p1239)))))
        have hn68 : ¬ c1 p1238 p1238 := by
          intro h
          obtain ⟨p1261, p1262, p1263, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn69 : ¬ c2 p1238 p1238 := by
          intro h
          obtain ⟨p1264, p1265, p1266, p1267, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn70 : ¬ c3 p1238 p1238 := by
          intro h
          obtain ⟨p1268, p1269, p1270, p1271, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn71 : ¬ c4 p1238 p1238 := by
          intro h
          obtain ⟨p1272, p1273, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn68 hn69 hn70 hn71]
        show v0 = (op (op (op (node p1237 (node (node p1238 p1238) (node (node p1236 p1236) (node (node p1237 p1237) p1239)))) (op (node v0 v0) (node p1238 p1238))) (node p1237 (node (node p1238 p1238) (node (node p1236 p1236) (node (node p1237 p1237) p1239))))) (node p1237 (node (node p1238 p1238) (node (node p1236 p1236) (node (node p1237 p1237) p1239)))))
        have hn72 : ¬ c1 (node v0 v0) (node p1238 p1238) := by
          intro h
          obtain ⟨p1274, p1275, p1276, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn73 : ¬ c2 (node v0 v0) (node p1238 p1238) := by
          intro h
          obtain ⟨p1277, p1278, p1279, p1280, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn74 : ¬ c3 (node v0 v0) (node p1238 p1238) := by
          intro h
          obtain ⟨p1281, p1282, p1283, p1284, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn75 : ¬ c4 (node v0 v0) (node p1238 p1238) := by
          intro h
          obtain ⟨p1285, p1286, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn72 hn73 hn74 hn75]
        show v0 = (op (op (op (node p1237 (node (node p1238 p1238) (node (node p1236 p1236) (node (node p1237 p1237) p1239)))) (node (node v0 v0) (node p1238 p1238))) (node p1237 (node (node p1238 p1238) (node (node p1236 p1236) (node (node p1237 p1237) p1239))))) (node p1237 (node (node p1238 p1238) (node (node p1236 p1236) (node (node p1237 p1237) p1239)))))
        have hn76 : ¬ c1 (node p1237 (node (node p1238 p1238) (node (node p1236 p1236) (node (node p1237 p1237) p1239)))) (node (node v0 v0) (node p1238 p1238)) := by
          intro h
          obtain ⟨p1287, p1288, p1289, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn77 : ¬ c2 (node p1237 (node (node p1238 p1238) (node (node p1236 p1236) (node (node p1237 p1237) p1239)))) (node (node v0 v0) (node p1238 p1238)) := by
          intro h
          obtain ⟨p1290, p1291, p1292, p1293, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn78 : ¬ c3 (node p1237 (node (node p1238 p1238) (node (node p1236 p1236) (node (node p1237 p1237) p1239)))) (node (node v0 v0) (node p1238 p1238)) := by
          intro h
          obtain ⟨p1294, p1295, p1296, p1297, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn79 : ¬ c4 (node p1237 (node (node p1238 p1238) (node (node p1236 p1236) (node (node p1237 p1237) p1239)))) (node (node v0 v0) (node p1238 p1238)) := by
          intro h
          obtain ⟨p1298, p1299, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn76 hn77 hn78 hn79]
        show v0 = (op (op (node (node p1237 (node (node p1238 p1238) (node (node p1236 p1236) (node (node p1237 p1237) p1239)))) (node (node v0 v0) (node p1238 p1238))) (node p1237 (node (node p1238 p1238) (node (node p1236 p1236) (node (node p1237 p1237) p1239))))) (node p1237 (node (node p1238 p1238) (node (node p1236 p1236) (node (node p1237 p1237) p1239)))))
        have hn80 : ¬ c1 (node (node p1237 (node (node p1238 p1238) (node (node p1236 p1236) (node (node p1237 p1237) p1239)))) (node (node v0 v0) (node p1238 p1238))) (node p1237 (node (node p1238 p1238) (node (node p1236 p1236) (node (node p1237 p1237) p1239)))) := by
          intro h
          obtain ⟨p1300, p1301, p1302, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn81 : ¬ c2 (node (node p1237 (node (node p1238 p1238) (node (node p1236 p1236) (node (node p1237 p1237) p1239)))) (node (node v0 v0) (node p1238 p1238))) (node p1237 (node (node p1238 p1238) (node (node p1236 p1236) (node (node p1237 p1237) p1239)))) := by
          intro h
          obtain ⟨p1303, p1304, p1305, p1306, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn82 : ¬ c3 (node (node p1237 (node (node p1238 p1238) (node (node p1236 p1236) (node (node p1237 p1237) p1239)))) (node (node v0 v0) (node p1238 p1238))) (node p1237 (node (node p1238 p1238) (node (node p1236 p1236) (node (node p1237 p1237) p1239)))) := by
          intro h
          obtain ⟨p1307, p1308, p1309, p1310, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn83 : ¬ c4 (node (node p1237 (node (node p1238 p1238) (node (node p1236 p1236) (node (node p1237 p1237) p1239)))) (node (node v0 v0) (node p1238 p1238))) (node p1237 (node (node p1238 p1238) (node (node p1236 p1236) (node (node p1237 p1237) p1239)))) := by
          intro h
          obtain ⟨p1311, p1312, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn80 hn81 hn82 hn83]
        show v0 = (op (node (node (node p1237 (node (node p1238 p1238) (node (node p1236 p1236) (node (node p1237 p1237) p1239)))) (node (node v0 v0) (node p1238 p1238))) (node p1237 (node (node p1238 p1238) (node (node p1236 p1236) (node (node p1237 p1237) p1239))))) (node p1237 (node (node p1238 p1238) (node (node p1236 p1236) (node (node p1237 p1237) p1239)))))
        have hy84 : c1 (node (node (node p1237 (node (node p1238 p1238) (node (node p1236 p1236) (node (node p1237 p1237) p1239)))) (node (node v0 v0) (node p1238 p1238))) (node p1237 (node (node p1238 p1238) (node (node p1236 p1236) (node (node p1237 p1237) p1239))))) (node p1237 (node (node p1238 p1238) (node (node p1236 p1236) (node (node p1237 p1237) p1239)))) := c1_intro (node p1237 (node (node p1238 p1238) (node (node p1236 p1236) (node (node p1237 p1237) p1239)))) v0 (node p1238 p1238)
        rw [op_c1 hy84]
        show v0 = v0
        rfl
      · have hn85 : ¬ c3 (node p1236 (node p1237 (node (node p1238 p1238) (node (node p1236 p1236) (node (node p1237 p1237) p1239))))) v1 := by
          intro h
          obtain ⟨p1316, p1317, p1318, p1319, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn86 : ¬ c4 (node p1236 (node p1237 (node (node p1238 p1238) (node (node p1236 p1236) (node (node p1237 p1237) p1239))))) v1 := by
          intro h
          obtain ⟨p1320, p1321, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          have w := c2_intro p1237 p1237 (node (node p1237 p1237) (node (node p1237 p1237) p1239)) p1239
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn66 hm67 hn85 hn86]
        show v0 = (op (op (op v1 (op (node v0 v0) (op p1238 (node (node p1236 (node p1237 (node (node p1238 p1238) (node (node p1236 p1236) (node (node p1237 p1237) p1239))))) v1)))) v1) v1)
        have hn87 : ¬ c1 p1238 (node (node p1236 (node p1237 (node (node p1238 p1238) (node (node p1236 p1236) (node (node p1237 p1237) p1239))))) v1) := by
          intro h
          obtain ⟨p1329, p1330, p1331, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn88 : ¬ c2 p1238 (node (node p1236 (node p1237 (node (node p1238 p1238) (node (node p1236 p1236) (node (node p1237 p1237) p1239))))) v1) := by
          intro h
          obtain ⟨p1332, p1333, p1334, p1335, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn89 : ¬ c3 p1238 (node (node p1236 (node p1237 (node (node p1238 p1238) (node (node p1236 p1236) (node (node p1237 p1237) p1239))))) v1) := by
          intro h
          obtain ⟨p1336, p1337, p1338, p1339, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn90 : ¬ c4 p1238 (node (node p1236 (node p1237 (node (node p1238 p1238) (node (node p1236 p1236) (node (node p1237 p1237) p1239))))) v1) := by
          intro h
          obtain ⟨p1340, p1341, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn87 hn88 hn89 hn90]
        show v0 = (op (op (op v1 (op (node v0 v0) (node p1238 (node (node p1236 (node p1237 (node (node p1238 p1238) (node (node p1236 p1236) (node (node p1237 p1237) p1239))))) v1)))) v1) v1)
        have hn91 : ¬ c1 (node v0 v0) (node p1238 (node (node p1236 (node p1237 (node (node p1238 p1238) (node (node p1236 p1236) (node (node p1237 p1237) p1239))))) v1)) := by
          intro h
          obtain ⟨p1342, p1343, p1344, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn92 : ¬ c2 (node v0 v0) (node p1238 (node (node p1236 (node p1237 (node (node p1238 p1238) (node (node p1236 p1236) (node (node p1237 p1237) p1239))))) v1)) := by
          intro h
          obtain ⟨p1345, p1346, p1347, p1348, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn93 : ¬ c3 (node v0 v0) (node p1238 (node (node p1236 (node p1237 (node (node p1238 p1238) (node (node p1236 p1236) (node (node p1237 p1237) p1239))))) v1)) := by
          intro h
          obtain ⟨p1349, p1350, p1351, p1352, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn94 : ¬ c4 (node v0 v0) (node p1238 (node (node p1236 (node p1237 (node (node p1238 p1238) (node (node p1236 p1236) (node (node p1237 p1237) p1239))))) v1)) := by
          intro h
          obtain ⟨p1353, p1354, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn91 hn92 hn93 hn94]
        show v0 = (op (op (op v1 (node (node v0 v0) (node p1238 (node (node p1236 (node p1237 (node (node p1238 p1238) (node (node p1236 p1236) (node (node p1237 p1237) p1239))))) v1)))) v1) v1)
        have hn95 : ¬ c1 v1 (node (node v0 v0) (node p1238 (node (node p1236 (node p1237 (node (node p1238 p1238) (node (node p1236 p1236) (node (node p1237 p1237) p1239))))) v1))) := by
          intro h
          obtain ⟨p1355, p1356, p1357, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn96 : ¬ c2 v1 (node (node v0 v0) (node p1238 (node (node p1236 (node p1237 (node (node p1238 p1238) (node (node p1236 p1236) (node (node p1237 p1237) p1239))))) v1))) := by
          intro h
          obtain ⟨p1358, p1359, p1360, p1361, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn97 : ¬ c3 v1 (node (node v0 v0) (node p1238 (node (node p1236 (node p1237 (node (node p1238 p1238) (node (node p1236 p1236) (node (node p1237 p1237) p1239))))) v1))) := by
          intro h
          obtain ⟨p1362, p1363, p1364, p1365, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn98 : ¬ c4 v1 (node (node v0 v0) (node p1238 (node (node p1236 (node p1237 (node (node p1238 p1238) (node (node p1236 p1236) (node (node p1237 p1237) p1239))))) v1))) := by
          intro h
          obtain ⟨p1366, p1367, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn95 hn96 hn97 hn98]
        show v0 = (op (op (node v1 (node (node v0 v0) (node p1238 (node (node p1236 (node p1237 (node (node p1238 p1238) (node (node p1236 p1236) (node (node p1237 p1237) p1239))))) v1)))) v1) v1)
        have hn99 : ¬ c1 (node v1 (node (node v0 v0) (node p1238 (node (node p1236 (node p1237 (node (node p1238 p1238) (node (node p1236 p1236) (node (node p1237 p1237) p1239))))) v1)))) v1 := by
          intro h
          obtain ⟨p1368, p1369, p1370, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn100 : ¬ c2 (node v1 (node (node v0 v0) (node p1238 (node (node p1236 (node p1237 (node (node p1238 p1238) (node (node p1236 p1236) (node (node p1237 p1237) p1239))))) v1)))) v1 := by
          intro h
          obtain ⟨p1371, p1372, p1373, p1374, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn101 : ¬ c3 (node v1 (node (node v0 v0) (node p1238 (node (node p1236 (node p1237 (node (node p1238 p1238) (node (node p1236 p1236) (node (node p1237 p1237) p1239))))) v1)))) v1 := by
          intro h
          obtain ⟨p1375, p1376, p1377, p1378, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn102 : ¬ c4 (node v1 (node (node v0 v0) (node p1238 (node (node p1236 (node p1237 (node (node p1238 p1238) (node (node p1236 p1236) (node (node p1237 p1237) p1239))))) v1)))) v1 := by
          intro h
          obtain ⟨p1379, p1380, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn99 hn100 hn101 hn102]
        show v0 = (op (node (node v1 (node (node v0 v0) (node p1238 (node (node p1236 (node p1237 (node (node p1238 p1238) (node (node p1236 p1236) (node (node p1237 p1237) p1239))))) v1)))) v1) v1)
        have hy103 : c1 (node (node v1 (node (node v0 v0) (node p1238 (node (node p1236 (node p1237 (node (node p1238 p1238) (node (node p1236 p1236) (node (node p1237 p1237) p1239))))) v1)))) v1) v1 := c1_intro v1 v0 (node p1238 (node (node p1236 (node p1237 (node (node p1238 p1238) (node (node p1236 p1236) (node (node p1237 p1237) p1239))))) v1))
        rw [op_c1 hy103]
        show v0 = v0
        rfl
    · by_cases hm104 : c3 v2 v3
      · obtain ⟨p1384, p1385, p1386, p1387, ea104, eb104⟩ := c3_elim hm104
        have e104_0 : (node p1384 (node (node (node (node p1385 p1385) p1386) (node (node p1384 p1384) p1387)) (node (node p1385 p1385) p1386))) = v2 := by grind
        subst e104_0
        have e104_1 : (node (node (node (node p1385 p1385) p1386) (node (node p1384 p1384) p1387)) (node (node p1385 p1385) p1386)) = v3 := by grind
        subst e104_1
        rw [op_c3 hm5 hm65 hm104]
        show v0 = (op (op (op v1 (op (node v0 v0) (op p1385 (op (node p1384 (node (node (node (node p1385 p1385) p1386) (node (node p1384 p1384) p1387)) (node (node p1385 p1385) p1386))) v1)))) v1) v1)
        have hn105 : ¬ c1 (node p1384 (node (node (node (node p1385 p1385) p1386) (node (node p1384 p1384) p1387)) (node (node p1385 p1385) p1386))) v1 := by
          intro h
          obtain ⟨p1399, p1400, p1401, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn106 : ¬ c2 (node p1384 (node (node (node (node p1385 p1385) p1386) (node (node p1384 p1384) p1387)) (node (node p1385 p1385) p1386))) v1 := by
          intro h
          obtain ⟨p1402, p1403, p1404, p1405, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        by_cases hm107 : c3 (node p1384 (node (node (node (node p1385 p1385) p1386) (node (node p1384 p1384) p1387)) (node (node p1385 p1385) p1386))) v1
        · obtain ⟨p1406, p1407, p1408, p1409, ea107, eb107⟩ := c3_elim hm107
          have e107_0 : (node (node (node (node p1385 p1385) p1386) (node (node p1384 p1384) p1387)) (node (node p1385 p1385) p1386)) = v1 := by grind
          subst e107_0
          have e107_1 : p1384 = p1406 := by grind
          subst e107_1
          have e107_2 : p1385 = p1407 := by grind
          subst e107_2
          have e107_3 : p1386 = p1408 := by grind
          subst e107_3
          have e107_4 : p1387 = p1409 := by grind
          subst e107_4
          rw [op_c3 hn105 hn106 hm107]
          show v0 = (op (op (op (node (node (node (node p1385 p1385) p1386) (node (node p1384 p1384) p1387)) (node (node p1385 p1385) p1386)) (op (node v0 v0) (op p1385 p1385))) (node (node (node (node p1385 p1385) p1386) (node (node p1384 p1384) p1387)) (node (node p1385 p1385) p1386))) (node (node (node (node p1385 p1385) p1386) (node (node p1384 p1384) p1387)) (node (node p1385 p1385) p1386)))
          have hn108 : ¬ c1 p1385 p1385 := by
            intro h
            obtain ⟨p1421, p1422, p1423, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn109 : ¬ c2 p1385 p1385 := by
            intro h
            obtain ⟨p1424, p1425, p1426, p1427, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn110 : ¬ c3 p1385 p1385 := by
            intro h
            obtain ⟨p1428, p1429, p1430, p1431, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn111 : ¬ c4 p1385 p1385 := by
            intro h
            obtain ⟨p1432, p1433, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn108 hn109 hn110 hn111]
          show v0 = (op (op (op (node (node (node (node p1385 p1385) p1386) (node (node p1384 p1384) p1387)) (node (node p1385 p1385) p1386)) (op (node v0 v0) (node p1385 p1385))) (node (node (node (node p1385 p1385) p1386) (node (node p1384 p1384) p1387)) (node (node p1385 p1385) p1386))) (node (node (node (node p1385 p1385) p1386) (node (node p1384 p1384) p1387)) (node (node p1385 p1385) p1386)))
          have hn112 : ¬ c1 (node v0 v0) (node p1385 p1385) := by
            intro h
            obtain ⟨p1434, p1435, p1436, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn113 : ¬ c2 (node v0 v0) (node p1385 p1385) := by
            intro h
            obtain ⟨p1437, p1438, p1439, p1440, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn114 : ¬ c3 (node v0 v0) (node p1385 p1385) := by
            intro h
            obtain ⟨p1441, p1442, p1443, p1444, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn115 : ¬ c4 (node v0 v0) (node p1385 p1385) := by
            intro h
            obtain ⟨p1445, p1446, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn112 hn113 hn114 hn115]
          show v0 = (op (op (op (node (node (node (node p1385 p1385) p1386) (node (node p1384 p1384) p1387)) (node (node p1385 p1385) p1386)) (node (node v0 v0) (node p1385 p1385))) (node (node (node (node p1385 p1385) p1386) (node (node p1384 p1384) p1387)) (node (node p1385 p1385) p1386))) (node (node (node (node p1385 p1385) p1386) (node (node p1384 p1384) p1387)) (node (node p1385 p1385) p1386)))
          by_cases hm116 : c1 (node (node (node (node p1385 p1385) p1386) (node (node p1384 p1384) p1387)) (node (node p1385 p1385) p1386)) (node (node v0 v0) (node p1385 p1385))
          · obtain ⟨p1447, p1448, p1449, ea116, eb116⟩ := c1_elim hm116
            have e116_0 : p1385 = v0 := by grind
            subst e116_0
            have e116_1 : (node p1385 p1385) = p1386 := by grind
            subst e116_1
            have e116_2 : (node (node p1385 p1385) (node p1385 p1385)) = p1447 := by grind
            subst e116_2
            have e116_3 : p1384 = p1448 := by grind
            subst e116_3
            have e116_4 : p1387 = p1449 := by grind
            subst e116_4
            rw [op_c1 hm116]
            show p1385 = (op (op p1384 (node (node (node (node p1385 p1385) (node p1385 p1385)) (node (node p1384 p1384) p1387)) (node (node p1385 p1385) (node p1385 p1385)))) (node (node (node (node p1385 p1385) (node p1385 p1385)) (node (node p1384 p1384) p1387)) (node (node p1385 p1385) (node p1385 p1385))))
            have hn117 : ¬ c1 p1384 (node (node (node (node p1385 p1385) (node p1385 p1385)) (node (node p1384 p1384) p1387)) (node (node p1385 p1385) (node p1385 p1385))) := by
              intro h
              obtain ⟨p1460, p1461, p1462, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn118 : ¬ c2 p1384 (node (node (node (node p1385 p1385) (node p1385 p1385)) (node (node p1384 p1384) p1387)) (node (node p1385 p1385) (node p1385 p1385))) := by
              intro h
              obtain ⟨p1463, p1464, p1465, p1466, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn119 : ¬ c3 p1384 (node (node (node (node p1385 p1385) (node p1385 p1385)) (node (node p1384 p1384) p1387)) (node (node p1385 p1385) (node p1385 p1385))) := by
              intro h
              obtain ⟨p1467, p1468, p1469, p1470, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn120 : ¬ c4 p1384 (node (node (node (node p1385 p1385) (node p1385 p1385)) (node (node p1384 p1384) p1387)) (node (node p1385 p1385) (node p1385 p1385))) := by
              intro h
              obtain ⟨p1471, p1472, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn117 hn118 hn119 hn120]
            show p1385 = (op (node p1384 (node (node (node (node p1385 p1385) (node p1385 p1385)) (node (node p1384 p1384) p1387)) (node (node p1385 p1385) (node p1385 p1385)))) (node (node (node (node p1385 p1385) (node p1385 p1385)) (node (node p1384 p1384) p1387)) (node (node p1385 p1385) (node p1385 p1385))))
            have hn121 : ¬ c1 (node p1384 (node (node (node (node p1385 p1385) (node p1385 p1385)) (node (node p1384 p1384) p1387)) (node (node p1385 p1385) (node p1385 p1385)))) (node (node (node (node p1385 p1385) (node p1385 p1385)) (node (node p1384 p1384) p1387)) (node (node p1385 p1385) (node p1385 p1385))) := by
              intro h
              obtain ⟨p1473, p1474, p1475, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn122 : ¬ c2 (node p1384 (node (node (node (node p1385 p1385) (node p1385 p1385)) (node (node p1384 p1384) p1387)) (node (node p1385 p1385) (node p1385 p1385)))) (node (node (node (node p1385 p1385) (node p1385 p1385)) (node (node p1384 p1384) p1387)) (node (node p1385 p1385) (node p1385 p1385))) := by
              intro h
              obtain ⟨p1476, p1477, p1478, p1479, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hy123 : c3 (node p1384 (node (node (node (node p1385 p1385) (node p1385 p1385)) (node (node p1384 p1384) p1387)) (node (node p1385 p1385) (node p1385 p1385)))) (node (node (node (node p1385 p1385) (node p1385 p1385)) (node (node p1384 p1384) p1387)) (node (node p1385 p1385) (node p1385 p1385))) := c3_intro p1384 p1385 (node p1385 p1385) p1387
            rw [op_c3 hn121 hn122 hy123]
            show p1385 = p1385
            rfl
          · have hn124 : ¬ c2 (node (node (node (node p1385 p1385) p1386) (node (node p1384 p1384) p1387)) (node (node p1385 p1385) p1386)) (node (node v0 v0) (node p1385 p1385)) := by
              intro h
              obtain ⟨p1484, p1485, p1486, p1487, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn125 : ¬ c3 (node (node (node (node p1385 p1385) p1386) (node (node p1384 p1384) p1387)) (node (node p1385 p1385) p1386)) (node (node v0 v0) (node p1385 p1385)) := by
              intro h
              obtain ⟨p1488, p1489, p1490, p1491, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn126 : ¬ c4 (node (node (node (node p1385 p1385) p1386) (node (node p1384 p1384) p1387)) (node (node p1385 p1385) p1386)) (node (node v0 v0) (node p1385 p1385)) := by
              intro h
              obtain ⟨p1492, p1493, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hm116 hn124 hn125 hn126]
            show v0 = (op (op (node (node (node (node (node p1385 p1385) p1386) (node (node p1384 p1384) p1387)) (node (node p1385 p1385) p1386)) (node (node v0 v0) (node p1385 p1385))) (node (node (node (node p1385 p1385) p1386) (node (node p1384 p1384) p1387)) (node (node p1385 p1385) p1386))) (node (node (node (node p1385 p1385) p1386) (node (node p1384 p1384) p1387)) (node (node p1385 p1385) p1386)))
            have hn127 : ¬ c1 (node (node (node (node (node p1385 p1385) p1386) (node (node p1384 p1384) p1387)) (node (node p1385 p1385) p1386)) (node (node v0 v0) (node p1385 p1385))) (node (node (node (node p1385 p1385) p1386) (node (node p1384 p1384) p1387)) (node (node p1385 p1385) p1386)) := by
              intro h
              obtain ⟨p1494, p1495, p1496, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn128 : ¬ c2 (node (node (node (node (node p1385 p1385) p1386) (node (node p1384 p1384) p1387)) (node (node p1385 p1385) p1386)) (node (node v0 v0) (node p1385 p1385))) (node (node (node (node p1385 p1385) p1386) (node (node p1384 p1384) p1387)) (node (node p1385 p1385) p1386)) := by
              intro h
              obtain ⟨p1497, p1498, p1499, p1500, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn129 : ¬ c3 (node (node (node (node (node p1385 p1385) p1386) (node (node p1384 p1384) p1387)) (node (node p1385 p1385) p1386)) (node (node v0 v0) (node p1385 p1385))) (node (node (node (node p1385 p1385) p1386) (node (node p1384 p1384) p1387)) (node (node p1385 p1385) p1386)) := by
              intro h
              obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn130 : ¬ c4 (node (node (node (node (node p1385 p1385) p1386) (node (node p1384 p1384) p1387)) (node (node p1385 p1385) p1386)) (node (node v0 v0) (node p1385 p1385))) (node (node (node (node p1385 p1385) p1386) (node (node p1384 p1384) p1387)) (node (node p1385 p1385) p1386)) := by
              intro h
              obtain ⟨p1505, p1506, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn127 hn128 hn129 hn130]
            show v0 = (op (node (node (node (node (node (node p1385 p1385) p1386) (node (node p1384 p1384) p1387)) (node (node p1385 p1385) p1386)) (node (node v0 v0) (node p1385 p1385))) (node (node (node (node p1385 p1385) p1386) (node (node p1384 p1384) p1387)) (node (node p1385 p1385) p1386))) (node (node (node (node p1385 p1385) p1386) (node (node p1384 p1384) p1387)) (node (node p1385 p1385) p1386)))
            have hy131 : c1 (node (node (node (node (node (node p1385 p1385) p1386) (node (node p1384 p1384) p1387)) (node (node p1385 p1385) p1386)) (node (node v0 v0) (node p1385 p1385))) (node (node (node (node p1385 p1385) p1386) (node (node p1384 p1384) p1387)) (node (node p1385 p1385) p1386))) (node (node (node (node p1385 p1385) p1386) (node (node p1384 p1384) p1387)) (node (node p1385 p1385) p1386)) := c1_intro (node (node (node (node p1385 p1385) p1386) (node (node p1384 p1384) p1387)) (node (node p1385 p1385) p1386)) v0 (node p1385 p1385)
            rw [op_c1 hy131]
            show v0 = v0
            rfl
        · have hn132 : ¬ c4 (node p1384 (node (node (node (node p1385 p1385) p1386) (node (node p1384 p1384) p1387)) (node (node p1385 p1385) p1386))) v1 := by
            intro h
            obtain ⟨p1510, p1511, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn105 hn106 hm107 hn132]
          show v0 = (op (op (op v1 (op (node v0 v0) (op p1385 (node (node p1384 (node (node (node (node p1385 p1385) p1386) (node (node p1384 p1384) p1387)) (node (node p1385 p1385) p1386))) v1)))) v1) v1)
          have hn133 : ¬ c1 p1385 (node (node p1384 (node (node (node (node p1385 p1385) p1386) (node (node p1384 p1384) p1387)) (node (node p1385 p1385) p1386))) v1) := by
            intro h
            obtain ⟨p1512, p1513, p1514, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn134 : ¬ c2 p1385 (node (node p1384 (node (node (node (node p1385 p1385) p1386) (node (node p1384 p1384) p1387)) (node (node p1385 p1385) p1386))) v1) := by
            intro h
            obtain ⟨p1515, p1516, p1517, p1518, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn135 : ¬ c3 p1385 (node (node p1384 (node (node (node (node p1385 p1385) p1386) (node (node p1384 p1384) p1387)) (node (node p1385 p1385) p1386))) v1) := by
            intro h
            obtain ⟨p1519, p1520, p1521, p1522, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn136 : ¬ c4 p1385 (node (node p1384 (node (node (node (node p1385 p1385) p1386) (node (node p1384 p1384) p1387)) (node (node p1385 p1385) p1386))) v1) := by
            intro h
            obtain ⟨p1523, p1524, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn133 hn134 hn135 hn136]
          show v0 = (op (op (op v1 (op (node v0 v0) (node p1385 (node (node p1384 (node (node (node (node p1385 p1385) p1386) (node (node p1384 p1384) p1387)) (node (node p1385 p1385) p1386))) v1)))) v1) v1)
          have hn137 : ¬ c1 (node v0 v0) (node p1385 (node (node p1384 (node (node (node (node p1385 p1385) p1386) (node (node p1384 p1384) p1387)) (node (node p1385 p1385) p1386))) v1)) := by
            intro h
            obtain ⟨p1525, p1526, p1527, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn138 : ¬ c2 (node v0 v0) (node p1385 (node (node p1384 (node (node (node (node p1385 p1385) p1386) (node (node p1384 p1384) p1387)) (node (node p1385 p1385) p1386))) v1)) := by
            intro h
            obtain ⟨p1528, p1529, p1530, p1531, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn139 : ¬ c3 (node v0 v0) (node p1385 (node (node p1384 (node (node (node (node p1385 p1385) p1386) (node (node p1384 p1384) p1387)) (node (node p1385 p1385) p1386))) v1)) := by
            intro h
            obtain ⟨p1532, p1533, p1534, p1535, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn140 : ¬ c4 (node v0 v0) (node p1385 (node (node p1384 (node (node (node (node p1385 p1385) p1386) (node (node p1384 p1384) p1387)) (node (node p1385 p1385) p1386))) v1)) := by
            intro h
            obtain ⟨p1536, p1537, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn137 hn138 hn139 hn140]
          show v0 = (op (op (op v1 (node (node v0 v0) (node p1385 (node (node p1384 (node (node (node (node p1385 p1385) p1386) (node (node p1384 p1384) p1387)) (node (node p1385 p1385) p1386))) v1)))) v1) v1)
          have hn141 : ¬ c1 v1 (node (node v0 v0) (node p1385 (node (node p1384 (node (node (node (node p1385 p1385) p1386) (node (node p1384 p1384) p1387)) (node (node p1385 p1385) p1386))) v1))) := by
            intro h
            obtain ⟨p1538, p1539, p1540, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn142 : ¬ c2 v1 (node (node v0 v0) (node p1385 (node (node p1384 (node (node (node (node p1385 p1385) p1386) (node (node p1384 p1384) p1387)) (node (node p1385 p1385) p1386))) v1))) := by
            intro h
            obtain ⟨p1541, p1542, p1543, p1544, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn143 : ¬ c3 v1 (node (node v0 v0) (node p1385 (node (node p1384 (node (node (node (node p1385 p1385) p1386) (node (node p1384 p1384) p1387)) (node (node p1385 p1385) p1386))) v1))) := by
            intro h
            obtain ⟨p1545, p1546, p1547, p1548, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn144 : ¬ c4 v1 (node (node v0 v0) (node p1385 (node (node p1384 (node (node (node (node p1385 p1385) p1386) (node (node p1384 p1384) p1387)) (node (node p1385 p1385) p1386))) v1))) := by
            intro h
            obtain ⟨p1549, p1550, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn141 hn142 hn143 hn144]
          show v0 = (op (op (node v1 (node (node v0 v0) (node p1385 (node (node p1384 (node (node (node (node p1385 p1385) p1386) (node (node p1384 p1384) p1387)) (node (node p1385 p1385) p1386))) v1)))) v1) v1)
          have hn145 : ¬ c1 (node v1 (node (node v0 v0) (node p1385 (node (node p1384 (node (node (node (node p1385 p1385) p1386) (node (node p1384 p1384) p1387)) (node (node p1385 p1385) p1386))) v1)))) v1 := by
            intro h
            obtain ⟨p1551, p1552, p1553, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn146 : ¬ c2 (node v1 (node (node v0 v0) (node p1385 (node (node p1384 (node (node (node (node p1385 p1385) p1386) (node (node p1384 p1384) p1387)) (node (node p1385 p1385) p1386))) v1)))) v1 := by
            intro h
            obtain ⟨p1554, p1555, p1556, p1557, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn147 : ¬ c3 (node v1 (node (node v0 v0) (node p1385 (node (node p1384 (node (node (node (node p1385 p1385) p1386) (node (node p1384 p1384) p1387)) (node (node p1385 p1385) p1386))) v1)))) v1 := by
            intro h
            obtain ⟨p1558, p1559, p1560, p1561, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn148 : ¬ c4 (node v1 (node (node v0 v0) (node p1385 (node (node p1384 (node (node (node (node p1385 p1385) p1386) (node (node p1384 p1384) p1387)) (node (node p1385 p1385) p1386))) v1)))) v1 := by
            intro h
            obtain ⟨p1562, p1563, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn145 hn146 hn147 hn148]
          show v0 = (op (node (node v1 (node (node v0 v0) (node p1385 (node (node p1384 (node (node (node (node p1385 p1385) p1386) (node (node p1384 p1384) p1387)) (node (node p1385 p1385) p1386))) v1)))) v1) v1)
          have hy149 : c1 (node (node v1 (node (node v0 v0) (node p1385 (node (node p1384 (node (node (node (node p1385 p1385) p1386) (node (node p1384 p1384) p1387)) (node (node p1385 p1385) p1386))) v1)))) v1) v1 := c1_intro v1 v0 (node p1385 (node (node p1384 (node (node (node (node p1385 p1385) p1386) (node (node p1384 p1384) p1387)) (node (node p1385 p1385) p1386))) v1))
          rw [op_c1 hy149]
          show v0 = v0
          rfl
      · by_cases hm150 : c4 v2 v3
        · obtain ⟨p1567, p1568, ea150, eb150⟩ := c4_elim hm150
          have e150_0 : (node p1567 (node p1567 (node (node (node (node p1567 p1567) p1568) (node (node p1567 p1567) p1568)) (node (node p1567 p1567) p1568)))) = v2 := by grind
          subst e150_0
          have e150_1 : (node p1567 (node (node (node (node p1567 p1567) p1568) (node (node p1567 p1567) p1568)) (node (node p1567 p1567) p1568))) = v3 := by grind
          subst e150_1
          rw [op_c4 hm5 hm65 hm104 hm150]
          show v0 = (op (op (op v1 (op (node v0 v0) (op (node (node p1567 p1567) p1568) (op (node p1567 (node p1567 (node (node (node (node p1567 p1567) p1568) (node (node p1567 p1567) p1568)) (node (node p1567 p1567) p1568)))) v1)))) v1) v1)
          have hn151 : ¬ c1 (node p1567 (node p1567 (node (node (node (node p1567 p1567) p1568) (node (node p1567 p1567) p1568)) (node (node p1567 p1567) p1568)))) v1 := by
            intro h
            obtain ⟨p1582, p1583, p1584, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn152 : ¬ c2 (node p1567 (node p1567 (node (node (node (node p1567 p1567) p1568) (node (node p1567 p1567) p1568)) (node (node p1567 p1567) p1568)))) v1 := by
            intro h
            obtain ⟨p1585, p1586, p1587, p1588, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            have w := c2_intro p1567 p1567 (node (node p1567 p1567) (node (node p1567 p1567) p1588)) p1588
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn153 : ¬ c3 (node p1567 (node p1567 (node (node (node (node p1567 p1567) p1568) (node (node p1567 p1567) p1568)) (node (node p1567 p1567) p1568)))) v1 := by
            intro h
            obtain ⟨p1596, p1597, p1598, p1599, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          by_cases hm154 : c4 (node p1567 (node p1567 (node (node (node (node p1567 p1567) p1568) (node (node p1567 p1567) p1568)) (node (node p1567 p1567) p1568)))) v1
          · obtain ⟨p1600, p1601, ea154, eb154⟩ := c4_elim hm154
            have e154_0 : (node p1567 (node (node (node (node p1567 p1567) p1568) (node (node p1567 p1567) p1568)) (node (node p1567 p1567) p1568))) = v1 := by grind
            subst e154_0
            have e154_1 : p1567 = p1600 := by grind
            subst e154_1
            have e154_2 : p1568 = p1601 := by grind
            subst e154_2
            rw [op_c4 hn151 hn152 hn153 hm154]
            show v0 = (op (op (op (node p1567 (node (node (node (node p1567 p1567) p1568) (node (node p1567 p1567) p1568)) (node (node p1567 p1567) p1568))) (op (node v0 v0) (op (node (node p1567 p1567) p1568) (node (node p1567 p1567) p1568)))) (node p1567 (node (node (node (node p1567 p1567) p1568) (node (node p1567 p1567) p1568)) (node (node p1567 p1567) p1568)))) (node p1567 (node (node (node (node p1567 p1567) p1568) (node (node p1567 p1567) p1568)) (node (node p1567 p1567) p1568))))
            have hn155 : ¬ c1 (node (node p1567 p1567) p1568) (node (node p1567 p1567) p1568) := by
              intro h
              obtain ⟨p1615, p1616, p1617, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn156 : ¬ c2 (node (node p1567 p1567) p1568) (node (node p1567 p1567) p1568) := by
              intro h
              obtain ⟨p1618, p1619, p1620, p1621, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn157 : ¬ c3 (node (node p1567 p1567) p1568) (node (node p1567 p1567) p1568) := by
              intro h
              obtain ⟨p1622, p1623, p1624, p1625, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn158 : ¬ c4 (node (node p1567 p1567) p1568) (node (node p1567 p1567) p1568) := by
              intro h
              obtain ⟨p1626, p1627, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn155 hn156 hn157 hn158]
            show v0 = (op (op (op (node p1567 (node (node (node (node p1567 p1567) p1568) (node (node p1567 p1567) p1568)) (node (node p1567 p1567) p1568))) (op (node v0 v0) (node (node (node p1567 p1567) p1568) (node (node p1567 p1567) p1568)))) (node p1567 (node (node (node (node p1567 p1567) p1568) (node (node p1567 p1567) p1568)) (node (node p1567 p1567) p1568)))) (node p1567 (node (node (node (node p1567 p1567) p1568) (node (node p1567 p1567) p1568)) (node (node p1567 p1567) p1568))))
            have hn159 : ¬ c1 (node v0 v0) (node (node (node p1567 p1567) p1568) (node (node p1567 p1567) p1568)) := by
              intro h
              obtain ⟨p1628, p1629, p1630, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn160 : ¬ c2 (node v0 v0) (node (node (node p1567 p1567) p1568) (node (node p1567 p1567) p1568)) := by
              intro h
              obtain ⟨p1631, p1632, p1633, p1634, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn161 : ¬ c3 (node v0 v0) (node (node (node p1567 p1567) p1568) (node (node p1567 p1567) p1568)) := by
              intro h
              obtain ⟨p1635, p1636, p1637, p1638, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn162 : ¬ c4 (node v0 v0) (node (node (node p1567 p1567) p1568) (node (node p1567 p1567) p1568)) := by
              intro h
              obtain ⟨p1639, p1640, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn159 hn160 hn161 hn162]
            show v0 = (op (op (op (node p1567 (node (node (node (node p1567 p1567) p1568) (node (node p1567 p1567) p1568)) (node (node p1567 p1567) p1568))) (node (node v0 v0) (node (node (node p1567 p1567) p1568) (node (node p1567 p1567) p1568)))) (node p1567 (node (node (node (node p1567 p1567) p1568) (node (node p1567 p1567) p1568)) (node (node p1567 p1567) p1568)))) (node p1567 (node (node (node (node p1567 p1567) p1568) (node (node p1567 p1567) p1568)) (node (node p1567 p1567) p1568))))
            have hn163 : ¬ c1 (node p1567 (node (node (node (node p1567 p1567) p1568) (node (node p1567 p1567) p1568)) (node (node p1567 p1567) p1568))) (node (node v0 v0) (node (node (node p1567 p1567) p1568) (node (node p1567 p1567) p1568))) := by
              intro h
              obtain ⟨p1641, p1642, p1643, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn164 : ¬ c2 (node p1567 (node (node (node (node p1567 p1567) p1568) (node (node p1567 p1567) p1568)) (node (node p1567 p1567) p1568))) (node (node v0 v0) (node (node (node p1567 p1567) p1568) (node (node p1567 p1567) p1568))) := by
              intro h
              obtain ⟨p1644, p1645, p1646, p1647, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn165 : ¬ c3 (node p1567 (node (node (node (node p1567 p1567) p1568) (node (node p1567 p1567) p1568)) (node (node p1567 p1567) p1568))) (node (node v0 v0) (node (node (node p1567 p1567) p1568) (node (node p1567 p1567) p1568))) := by
              intro h
              obtain ⟨p1648, p1649, p1650, p1651, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn166 : ¬ c4 (node p1567 (node (node (node (node p1567 p1567) p1568) (node (node p1567 p1567) p1568)) (node (node p1567 p1567) p1568))) (node (node v0 v0) (node (node (node p1567 p1567) p1568) (node (node p1567 p1567) p1568))) := by
              intro h
              obtain ⟨p1652, p1653, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn163 hn164 hn165 hn166]
            show v0 = (op (op (node (node p1567 (node (node (node (node p1567 p1567) p1568) (node (node p1567 p1567) p1568)) (node (node p1567 p1567) p1568))) (node (node v0 v0) (node (node (node p1567 p1567) p1568) (node (node p1567 p1567) p1568)))) (node p1567 (node (node (node (node p1567 p1567) p1568) (node (node p1567 p1567) p1568)) (node (node p1567 p1567) p1568)))) (node p1567 (node (node (node (node p1567 p1567) p1568) (node (node p1567 p1567) p1568)) (node (node p1567 p1567) p1568))))
            have hn167 : ¬ c1 (node (node p1567 (node (node (node (node p1567 p1567) p1568) (node (node p1567 p1567) p1568)) (node (node p1567 p1567) p1568))) (node (node v0 v0) (node (node (node p1567 p1567) p1568) (node (node p1567 p1567) p1568)))) (node p1567 (node (node (node (node p1567 p1567) p1568) (node (node p1567 p1567) p1568)) (node (node p1567 p1567) p1568))) := by
              intro h
              obtain ⟨p1654, p1655, p1656, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn168 : ¬ c2 (node (node p1567 (node (node (node (node p1567 p1567) p1568) (node (node p1567 p1567) p1568)) (node (node p1567 p1567) p1568))) (node (node v0 v0) (node (node (node p1567 p1567) p1568) (node (node p1567 p1567) p1568)))) (node p1567 (node (node (node (node p1567 p1567) p1568) (node (node p1567 p1567) p1568)) (node (node p1567 p1567) p1568))) := by
              intro h
              obtain ⟨p1657, p1658, p1659, p1660, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn169 : ¬ c3 (node (node p1567 (node (node (node (node p1567 p1567) p1568) (node (node p1567 p1567) p1568)) (node (node p1567 p1567) p1568))) (node (node v0 v0) (node (node (node p1567 p1567) p1568) (node (node p1567 p1567) p1568)))) (node p1567 (node (node (node (node p1567 p1567) p1568) (node (node p1567 p1567) p1568)) (node (node p1567 p1567) p1568))) := by
              intro h
              obtain ⟨p1661, p1662, p1663, p1664, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn170 : ¬ c4 (node (node p1567 (node (node (node (node p1567 p1567) p1568) (node (node p1567 p1567) p1568)) (node (node p1567 p1567) p1568))) (node (node v0 v0) (node (node (node p1567 p1567) p1568) (node (node p1567 p1567) p1568)))) (node p1567 (node (node (node (node p1567 p1567) p1568) (node (node p1567 p1567) p1568)) (node (node p1567 p1567) p1568))) := by
              intro h
              obtain ⟨p1665, p1666, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn167 hn168 hn169 hn170]
            show v0 = (op (node (node (node p1567 (node (node (node (node p1567 p1567) p1568) (node (node p1567 p1567) p1568)) (node (node p1567 p1567) p1568))) (node (node v0 v0) (node (node (node p1567 p1567) p1568) (node (node p1567 p1567) p1568)))) (node p1567 (node (node (node (node p1567 p1567) p1568) (node (node p1567 p1567) p1568)) (node (node p1567 p1567) p1568)))) (node p1567 (node (node (node (node p1567 p1567) p1568) (node (node p1567 p1567) p1568)) (node (node p1567 p1567) p1568))))
            have hy171 : c1 (node (node (node p1567 (node (node (node (node p1567 p1567) p1568) (node (node p1567 p1567) p1568)) (node (node p1567 p1567) p1568))) (node (node v0 v0) (node (node (node p1567 p1567) p1568) (node (node p1567 p1567) p1568)))) (node p1567 (node (node (node (node p1567 p1567) p1568) (node (node p1567 p1567) p1568)) (node (node p1567 p1567) p1568)))) (node p1567 (node (node (node (node p1567 p1567) p1568) (node (node p1567 p1567) p1568)) (node (node p1567 p1567) p1568))) := c1_intro (node p1567 (node (node (node (node p1567 p1567) p1568) (node (node p1567 p1567) p1568)) (node (node p1567 p1567) p1568))) v0 (node (node (node p1567 p1567) p1568) (node (node p1567 p1567) p1568))
            rw [op_c1 hy171]
            show v0 = v0
            rfl
          · rw [op_free hn151 hn152 hn153 hm154]
            show v0 = (op (op (op v1 (op (node v0 v0) (op (node (node p1567 p1567) p1568) (node (node p1567 (node p1567 (node (node (node (node p1567 p1567) p1568) (node (node p1567 p1567) p1568)) (node (node p1567 p1567) p1568)))) v1)))) v1) v1)
            have hn172 : ¬ c1 (node (node p1567 p1567) p1568) (node (node p1567 (node p1567 (node (node (node (node p1567 p1567) p1568) (node (node p1567 p1567) p1568)) (node (node p1567 p1567) p1568)))) v1) := by
              intro h
              obtain ⟨p1670, p1671, p1672, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn173 : ¬ c2 (node (node p1567 p1567) p1568) (node (node p1567 (node p1567 (node (node (node (node p1567 p1567) p1568) (node (node p1567 p1567) p1568)) (node (node p1567 p1567) p1568)))) v1) := by
              intro h
              obtain ⟨p1673, p1674, p1675, p1676, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn174 : ¬ c3 (node (node p1567 p1567) p1568) (node (node p1567 (node p1567 (node (node (node (node p1567 p1567) p1568) (node (node p1567 p1567) p1568)) (node (node p1567 p1567) p1568)))) v1) := by
              intro h
              obtain ⟨p1677, p1678, p1679, p1680, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn175 : ¬ c4 (node (node p1567 p1567) p1568) (node (node p1567 (node p1567 (node (node (node (node p1567 p1567) p1568) (node (node p1567 p1567) p1568)) (node (node p1567 p1567) p1568)))) v1) := by
              intro h
              obtain ⟨p1681, p1682, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn172 hn173 hn174 hn175]
            show v0 = (op (op (op v1 (op (node v0 v0) (node (node (node p1567 p1567) p1568) (node (node p1567 (node p1567 (node (node (node (node p1567 p1567) p1568) (node (node p1567 p1567) p1568)) (node (node p1567 p1567) p1568)))) v1)))) v1) v1)
            have hn176 : ¬ c1 (node v0 v0) (node (node (node p1567 p1567) p1568) (node (node p1567 (node p1567 (node (node (node (node p1567 p1567) p1568) (node (node p1567 p1567) p1568)) (node (node p1567 p1567) p1568)))) v1)) := by
              intro h
              obtain ⟨p1683, p1684, p1685, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn177 : ¬ c2 (node v0 v0) (node (node (node p1567 p1567) p1568) (node (node p1567 (node p1567 (node (node (node (node p1567 p1567) p1568) (node (node p1567 p1567) p1568)) (node (node p1567 p1567) p1568)))) v1)) := by
              intro h
              obtain ⟨p1686, p1687, p1688, p1689, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn178 : ¬ c3 (node v0 v0) (node (node (node p1567 p1567) p1568) (node (node p1567 (node p1567 (node (node (node (node p1567 p1567) p1568) (node (node p1567 p1567) p1568)) (node (node p1567 p1567) p1568)))) v1)) := by
              intro h
              obtain ⟨p1690, p1691, p1692, p1693, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn179 : ¬ c4 (node v0 v0) (node (node (node p1567 p1567) p1568) (node (node p1567 (node p1567 (node (node (node (node p1567 p1567) p1568) (node (node p1567 p1567) p1568)) (node (node p1567 p1567) p1568)))) v1)) := by
              intro h
              obtain ⟨p1694, p1695, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn176 hn177 hn178 hn179]
            show v0 = (op (op (op v1 (node (node v0 v0) (node (node (node p1567 p1567) p1568) (node (node p1567 (node p1567 (node (node (node (node p1567 p1567) p1568) (node (node p1567 p1567) p1568)) (node (node p1567 p1567) p1568)))) v1)))) v1) v1)
            have hn180 : ¬ c1 v1 (node (node v0 v0) (node (node (node p1567 p1567) p1568) (node (node p1567 (node p1567 (node (node (node (node p1567 p1567) p1568) (node (node p1567 p1567) p1568)) (node (node p1567 p1567) p1568)))) v1))) := by
              intro h
              obtain ⟨p1696, p1697, p1698, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn181 : ¬ c2 v1 (node (node v0 v0) (node (node (node p1567 p1567) p1568) (node (node p1567 (node p1567 (node (node (node (node p1567 p1567) p1568) (node (node p1567 p1567) p1568)) (node (node p1567 p1567) p1568)))) v1))) := by
              intro h
              obtain ⟨p1699, p1700, p1701, p1702, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn182 : ¬ c3 v1 (node (node v0 v0) (node (node (node p1567 p1567) p1568) (node (node p1567 (node p1567 (node (node (node (node p1567 p1567) p1568) (node (node p1567 p1567) p1568)) (node (node p1567 p1567) p1568)))) v1))) := by
              intro h
              obtain ⟨p1703, p1704, p1705, p1706, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn183 : ¬ c4 v1 (node (node v0 v0) (node (node (node p1567 p1567) p1568) (node (node p1567 (node p1567 (node (node (node (node p1567 p1567) p1568) (node (node p1567 p1567) p1568)) (node (node p1567 p1567) p1568)))) v1))) := by
              intro h
              obtain ⟨p1707, p1708, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn180 hn181 hn182 hn183]
            show v0 = (op (op (node v1 (node (node v0 v0) (node (node (node p1567 p1567) p1568) (node (node p1567 (node p1567 (node (node (node (node p1567 p1567) p1568) (node (node p1567 p1567) p1568)) (node (node p1567 p1567) p1568)))) v1)))) v1) v1)
            have hn184 : ¬ c1 (node v1 (node (node v0 v0) (node (node (node p1567 p1567) p1568) (node (node p1567 (node p1567 (node (node (node (node p1567 p1567) p1568) (node (node p1567 p1567) p1568)) (node (node p1567 p1567) p1568)))) v1)))) v1 := by
              intro h
              obtain ⟨p1709, p1710, p1711, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn185 : ¬ c2 (node v1 (node (node v0 v0) (node (node (node p1567 p1567) p1568) (node (node p1567 (node p1567 (node (node (node (node p1567 p1567) p1568) (node (node p1567 p1567) p1568)) (node (node p1567 p1567) p1568)))) v1)))) v1 := by
              intro h
              obtain ⟨p1712, p1713, p1714, p1715, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn186 : ¬ c3 (node v1 (node (node v0 v0) (node (node (node p1567 p1567) p1568) (node (node p1567 (node p1567 (node (node (node (node p1567 p1567) p1568) (node (node p1567 p1567) p1568)) (node (node p1567 p1567) p1568)))) v1)))) v1 := by
              intro h
              obtain ⟨p1716, p1717, p1718, p1719, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn187 : ¬ c4 (node v1 (node (node v0 v0) (node (node (node p1567 p1567) p1568) (node (node p1567 (node p1567 (node (node (node (node p1567 p1567) p1568) (node (node p1567 p1567) p1568)) (node (node p1567 p1567) p1568)))) v1)))) v1 := by
              intro h
              obtain ⟨p1720, p1721, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn184 hn185 hn186 hn187]
            show v0 = (op (node (node v1 (node (node v0 v0) (node (node (node p1567 p1567) p1568) (node (node p1567 (node p1567 (node (node (node (node p1567 p1567) p1568) (node (node p1567 p1567) p1568)) (node (node p1567 p1567) p1568)))) v1)))) v1) v1)
            have hy188 : c1 (node (node v1 (node (node v0 v0) (node (node (node p1567 p1567) p1568) (node (node p1567 (node p1567 (node (node (node (node p1567 p1567) p1568) (node (node p1567 p1567) p1568)) (node (node p1567 p1567) p1568)))) v1)))) v1) v1 := c1_intro v1 v0 (node (node (node p1567 p1567) p1568) (node (node p1567 (node p1567 (node (node (node (node p1567 p1567) p1568) (node (node p1567 p1567) p1568)) (node (node p1567 p1567) p1568)))) v1))
            rw [op_c1 hy188]
            show v0 = v0
            rfl
        · rw [op_free hm5 hm65 hm104 hm150]
          show v0 = (op (op (op v1 (op (node v0 v0) (op (node v2 v3) (op v2 v1)))) v1) v1)
          by_cases hm189 : c1 v2 v1
          · obtain ⟨p1725, p1726, p1727, ea189, eb189⟩ := c1_elim hm189
            have e189_0 : (node (node v1 (node (node p1726 p1726) p1727)) v1) = v2 := by grind
            subst e189_0
            have e189_1 : v1 = p1725 := by grind
            subst e189_1
            rw [op_c1 hm189]
            show v0 = (op (op (op v1 (op (node v0 v0) (op (node (node (node v1 (node (node p1726 p1726) p1727)) v1) v3) p1726))) v1) v1)
            have hn190 : ¬ c1 (node (node (node v1 (node (node p1726 p1726) p1727)) v1) v3) p1726 := by
              intro h
              obtain ⟨p1744, p1745, p1746, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn191 : ¬ c2 (node (node (node v1 (node (node p1726 p1726) p1727)) v1) v3) p1726 := by
              intro h
              obtain ⟨p1747, p1748, p1749, p1750, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn192 : ¬ c3 (node (node (node v1 (node (node p1726 p1726) p1727)) v1) v3) p1726 := by
              intro h
              obtain ⟨p1751, p1752, p1753, p1754, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn193 : ¬ c4 (node (node (node v1 (node (node p1726 p1726) p1727)) v1) v3) p1726 := by
              intro h
              obtain ⟨p1755, p1756, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn190 hn191 hn192 hn193]
            show v0 = (op (op (op v1 (op (node v0 v0) (node (node (node (node v1 (node (node p1726 p1726) p1727)) v1) v3) p1726))) v1) v1)
            have hn194 : ¬ c1 (node v0 v0) (node (node (node (node v1 (node (node p1726 p1726) p1727)) v1) v3) p1726) := by
              intro h
              obtain ⟨p1757, p1758, p1759, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn195 : ¬ c2 (node v0 v0) (node (node (node (node v1 (node (node p1726 p1726) p1727)) v1) v3) p1726) := by
              intro h
              obtain ⟨p1760, p1761, p1762, p1763, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn196 : ¬ c3 (node v0 v0) (node (node (node (node v1 (node (node p1726 p1726) p1727)) v1) v3) p1726) := by
              intro h
              obtain ⟨p1764, p1765, p1766, p1767, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn197 : ¬ c4 (node v0 v0) (node (node (node (node v1 (node (node p1726 p1726) p1727)) v1) v3) p1726) := by
              intro h
              obtain ⟨p1768, p1769, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn194 hn195 hn196 hn197]
            show v0 = (op (op (op v1 (node (node v0 v0) (node (node (node (node v1 (node (node p1726 p1726) p1727)) v1) v3) p1726))) v1) v1)
            have hn198 : ¬ c1 v1 (node (node v0 v0) (node (node (node (node v1 (node (node p1726 p1726) p1727)) v1) v3) p1726)) := by
              intro h
              obtain ⟨p1770, p1771, p1772, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn199 : ¬ c2 v1 (node (node v0 v0) (node (node (node (node v1 (node (node p1726 p1726) p1727)) v1) v3) p1726)) := by
              intro h
              obtain ⟨p1773, p1774, p1775, p1776, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn200 : ¬ c3 v1 (node (node v0 v0) (node (node (node (node v1 (node (node p1726 p1726) p1727)) v1) v3) p1726)) := by
              intro h
              obtain ⟨p1777, p1778, p1779, p1780, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn201 : ¬ c4 v1 (node (node v0 v0) (node (node (node (node v1 (node (node p1726 p1726) p1727)) v1) v3) p1726)) := by
              intro h
              obtain ⟨p1781, p1782, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn198 hn199 hn200 hn201]
            show v0 = (op (op (node v1 (node (node v0 v0) (node (node (node (node v1 (node (node p1726 p1726) p1727)) v1) v3) p1726))) v1) v1)
            have hn202 : ¬ c1 (node v1 (node (node v0 v0) (node (node (node (node v1 (node (node p1726 p1726) p1727)) v1) v3) p1726))) v1 := by
              intro h
              obtain ⟨p1783, p1784, p1785, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn203 : ¬ c2 (node v1 (node (node v0 v0) (node (node (node (node v1 (node (node p1726 p1726) p1727)) v1) v3) p1726))) v1 := by
              intro h
              obtain ⟨p1786, p1787, p1788, p1789, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn204 : ¬ c3 (node v1 (node (node v0 v0) (node (node (node (node v1 (node (node p1726 p1726) p1727)) v1) v3) p1726))) v1 := by
              intro h
              obtain ⟨p1790, p1791, p1792, p1793, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn205 : ¬ c4 (node v1 (node (node v0 v0) (node (node (node (node v1 (node (node p1726 p1726) p1727)) v1) v3) p1726))) v1 := by
              intro h
              obtain ⟨p1794, p1795, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn202 hn203 hn204 hn205]
            show v0 = (op (node (node v1 (node (node v0 v0) (node (node (node (node v1 (node (node p1726 p1726) p1727)) v1) v3) p1726))) v1) v1)
            have hy206 : c1 (node (node v1 (node (node v0 v0) (node (node (node (node v1 (node (node p1726 p1726) p1727)) v1) v3) p1726))) v1) v1 := c1_intro v1 v0 (node (node (node (node v1 (node (node p1726 p1726) p1727)) v1) v3) p1726)
            rw [op_c1 hy206]
            show v0 = v0
            rfl
          · by_cases hm207 : c2 v2 v1
            · obtain ⟨p1799, p1800, p1801, p1802, ea207, eb207⟩ := c2_elim hm207
              have e207_0 : (node p1800 (node (node p1801 p1801) (node (node p1799 p1799) (node (node p1800 p1800) p1802)))) = v1 := by grind
              subst e207_0
              have e207_1 : (node p1799 (node p1800 (node (node p1801 p1801) (node (node p1799 p1799) (node (node p1800 p1800) p1802))))) = v2 := by grind
              subst e207_1
              rw [op_c2 hm189 hm207]
              show v0 = (op (op (op (node p1800 (node (node p1801 p1801) (node (node p1799 p1799) (node (node p1800 p1800) p1802)))) (op (node v0 v0) (op (node (node p1799 (node p1800 (node (node p1801 p1801) (node (node p1799 p1799) (node (node p1800 p1800) p1802))))) v3) p1801))) (node p1800 (node (node p1801 p1801) (node (node p1799 p1799) (node (node p1800 p1800) p1802))))) (node p1800 (node (node p1801 p1801) (node (node p1799 p1799) (node (node p1800 p1800) p1802)))))
              by_cases hm208 : c1 (node (node p1799 (node p1800 (node (node p1801 p1801) (node (node p1799 p1799) (node (node p1800 p1800) p1802))))) v3) p1801
              · obtain ⟨p1823, p1824, p1825, ea208, eb208⟩ := c1_elim hm208
                have e208_0 : p1799 = v3 := by grind
                subst e208_0
                have e208_1 : (node p1824 p1824) = p1800 := by grind
                subst e208_1
                have e208_2 : p1799 = p1801 := by grind
                subst e208_2
                have e208_3 : p1799 = p1823 := by grind
                subst e208_3
                have e208_4 : (node (node p1799 p1799) (node (node p1799 p1799) (node (node (node p1824 p1824) (node p1824 p1824)) p1802))) = p1825 := by grind
                subst e208_4
                rw [op_c1 hm208]
                show v0 = (op (op (op (node (node p1824 p1824) (node (node p1799 p1799) (node (node p1799 p1799) (node (node (node p1824 p1824) (node p1824 p1824)) p1802)))) (op (node v0 v0) p1824)) (node (node p1824 p1824) (node (node p1799 p1799) (node (node p1799 p1799) (node (node (node p1824 p1824) (node p1824 p1824)) p1802))))) (node (node p1824 p1824) (node (node p1799 p1799) (node (node p1799 p1799) (node (node (node p1824 p1824) (node p1824 p1824)) p1802)))))
                have hn209 : ¬ c1 (node v0 v0) p1824 := by
                  intro h
                  obtain ⟨p1845, p1846, p1847, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn210 : ¬ c2 (node v0 v0) p1824 := by
                  intro h
                  obtain ⟨p1848, p1849, p1850, p1851, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn211 : ¬ c3 (node v0 v0) p1824 := by
                  intro h
                  obtain ⟨p1852, p1853, p1854, p1855, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn212 : ¬ c4 (node v0 v0) p1824 := by
                  intro h
                  obtain ⟨p1856, p1857, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                rw [op_free hn209 hn210 hn211 hn212]
                show v0 = (op (op (op (node (node p1824 p1824) (node (node p1799 p1799) (node (node p1799 p1799) (node (node (node p1824 p1824) (node p1824 p1824)) p1802)))) (node (node v0 v0) p1824)) (node (node p1824 p1824) (node (node p1799 p1799) (node (node p1799 p1799) (node (node (node p1824 p1824) (node p1824 p1824)) p1802))))) (node (node p1824 p1824) (node (node p1799 p1799) (node (node p1799 p1799) (node (node (node p1824 p1824) (node p1824 p1824)) p1802)))))
                have hn213 : ¬ c1 (node (node p1824 p1824) (node (node p1799 p1799) (node (node p1799 p1799) (node (node (node p1824 p1824) (node p1824 p1824)) p1802)))) (node (node v0 v0) p1824) := by
                  intro h
                  obtain ⟨p1858, p1859, p1860, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn214 : ¬ c2 (node (node p1824 p1824) (node (node p1799 p1799) (node (node p1799 p1799) (node (node (node p1824 p1824) (node p1824 p1824)) p1802)))) (node (node v0 v0) p1824) := by
                  intro h
                  obtain ⟨p1861, p1862, p1863, p1864, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn215 : ¬ c3 (node (node p1824 p1824) (node (node p1799 p1799) (node (node p1799 p1799) (node (node (node p1824 p1824) (node p1824 p1824)) p1802)))) (node (node v0 v0) p1824) := by
                  intro h
                  obtain ⟨p1865, p1866, p1867, p1868, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn216 : ¬ c4 (node (node p1824 p1824) (node (node p1799 p1799) (node (node p1799 p1799) (node (node (node p1824 p1824) (node p1824 p1824)) p1802)))) (node (node v0 v0) p1824) := by
                  intro h
                  obtain ⟨p1869, p1870, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                rw [op_free hn213 hn214 hn215 hn216]
                show v0 = (op (op (node (node (node p1824 p1824) (node (node p1799 p1799) (node (node p1799 p1799) (node (node (node p1824 p1824) (node p1824 p1824)) p1802)))) (node (node v0 v0) p1824)) (node (node p1824 p1824) (node (node p1799 p1799) (node (node p1799 p1799) (node (node (node p1824 p1824) (node p1824 p1824)) p1802))))) (node (node p1824 p1824) (node (node p1799 p1799) (node (node p1799 p1799) (node (node (node p1824 p1824) (node p1824 p1824)) p1802)))))
                have hn217 : ¬ c1 (node (node (node p1824 p1824) (node (node p1799 p1799) (node (node p1799 p1799) (node (node (node p1824 p1824) (node p1824 p1824)) p1802)))) (node (node v0 v0) p1824)) (node (node p1824 p1824) (node (node p1799 p1799) (node (node p1799 p1799) (node (node (node p1824 p1824) (node p1824 p1824)) p1802)))) := by
                  intro h
                  obtain ⟨p1871, p1872, p1873, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn218 : ¬ c2 (node (node (node p1824 p1824) (node (node p1799 p1799) (node (node p1799 p1799) (node (node (node p1824 p1824) (node p1824 p1824)) p1802)))) (node (node v0 v0) p1824)) (node (node p1824 p1824) (node (node p1799 p1799) (node (node p1799 p1799) (node (node (node p1824 p1824) (node p1824 p1824)) p1802)))) := by
                  intro h
                  obtain ⟨p1874, p1875, p1876, p1877, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn219 : ¬ c3 (node (node (node p1824 p1824) (node (node p1799 p1799) (node (node p1799 p1799) (node (node (node p1824 p1824) (node p1824 p1824)) p1802)))) (node (node v0 v0) p1824)) (node (node p1824 p1824) (node (node p1799 p1799) (node (node p1799 p1799) (node (node (node p1824 p1824) (node p1824 p1824)) p1802)))) := by
                  intro h
                  obtain ⟨p1878, p1879, p1880, p1881, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn220 : ¬ c4 (node (node (node p1824 p1824) (node (node p1799 p1799) (node (node p1799 p1799) (node (node (node p1824 p1824) (node p1824 p1824)) p1802)))) (node (node v0 v0) p1824)) (node (node p1824 p1824) (node (node p1799 p1799) (node (node p1799 p1799) (node (node (node p1824 p1824) (node p1824 p1824)) p1802)))) := by
                  intro h
                  obtain ⟨p1882, p1883, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                rw [op_free hn217 hn218 hn219 hn220]
                show v0 = (op (node (node (node (node p1824 p1824) (node (node p1799 p1799) (node (node p1799 p1799) (node (node (node p1824 p1824) (node p1824 p1824)) p1802)))) (node (node v0 v0) p1824)) (node (node p1824 p1824) (node (node p1799 p1799) (node (node p1799 p1799) (node (node (node p1824 p1824) (node p1824 p1824)) p1802))))) (node (node p1824 p1824) (node (node p1799 p1799) (node (node p1799 p1799) (node (node (node p1824 p1824) (node p1824 p1824)) p1802)))))
                have hy221 : c1 (node (node (node (node p1824 p1824) (node (node p1799 p1799) (node (node p1799 p1799) (node (node (node p1824 p1824) (node p1824 p1824)) p1802)))) (node (node v0 v0) p1824)) (node (node p1824 p1824) (node (node p1799 p1799) (node (node p1799 p1799) (node (node (node p1824 p1824) (node p1824 p1824)) p1802))))) (node (node p1824 p1824) (node (node p1799 p1799) (node (node p1799 p1799) (node (node (node p1824 p1824) (node p1824 p1824)) p1802)))) := c1_intro (node (node p1824 p1824) (node (node p1799 p1799) (node (node p1799 p1799) (node (node (node p1824 p1824) (node p1824 p1824)) p1802)))) v0 p1824
                rw [op_c1 hy221]
                show v0 = v0
                rfl
              · have hn222 : ¬ c2 (node (node p1799 (node p1800 (node (node p1801 p1801) (node (node p1799 p1799) (node (node p1800 p1800) p1802))))) v3) p1801 := by
                  intro h
                  obtain ⟨p1887, p1888, p1889, p1890, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn223 : ¬ c3 (node (node p1799 (node p1800 (node (node p1801 p1801) (node (node p1799 p1799) (node (node p1800 p1800) p1802))))) v3) p1801 := by
                  intro h
                  obtain ⟨p1891, p1892, p1893, p1894, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn224 : ¬ c4 (node (node p1799 (node p1800 (node (node p1801 p1801) (node (node p1799 p1799) (node (node p1800 p1800) p1802))))) v3) p1801 := by
                  intro h
                  obtain ⟨p1895, p1896, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                rw [op_free hm208 hn222 hn223 hn224]
                show v0 = (op (op (op (node p1800 (node (node p1801 p1801) (node (node p1799 p1799) (node (node p1800 p1800) p1802)))) (op (node v0 v0) (node (node (node p1799 (node p1800 (node (node p1801 p1801) (node (node p1799 p1799) (node (node p1800 p1800) p1802))))) v3) p1801))) (node p1800 (node (node p1801 p1801) (node (node p1799 p1799) (node (node p1800 p1800) p1802))))) (node p1800 (node (node p1801 p1801) (node (node p1799 p1799) (node (node p1800 p1800) p1802)))))
                have hn225 : ¬ c1 (node v0 v0) (node (node (node p1799 (node p1800 (node (node p1801 p1801) (node (node p1799 p1799) (node (node p1800 p1800) p1802))))) v3) p1801) := by
                  intro h
                  obtain ⟨p1897, p1898, p1899, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn226 : ¬ c2 (node v0 v0) (node (node (node p1799 (node p1800 (node (node p1801 p1801) (node (node p1799 p1799) (node (node p1800 p1800) p1802))))) v3) p1801) := by
                  intro h
                  obtain ⟨p1900, p1901, p1902, p1903, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn227 : ¬ c3 (node v0 v0) (node (node (node p1799 (node p1800 (node (node p1801 p1801) (node (node p1799 p1799) (node (node p1800 p1800) p1802))))) v3) p1801) := by
                  intro h
                  obtain ⟨p1904, p1905, p1906, p1907, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn228 : ¬ c4 (node v0 v0) (node (node (node p1799 (node p1800 (node (node p1801 p1801) (node (node p1799 p1799) (node (node p1800 p1800) p1802))))) v3) p1801) := by
                  intro h
                  obtain ⟨p1908, p1909, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                rw [op_free hn225 hn226 hn227 hn228]
                show v0 = (op (op (op (node p1800 (node (node p1801 p1801) (node (node p1799 p1799) (node (node p1800 p1800) p1802)))) (node (node v0 v0) (node (node (node p1799 (node p1800 (node (node p1801 p1801) (node (node p1799 p1799) (node (node p1800 p1800) p1802))))) v3) p1801))) (node p1800 (node (node p1801 p1801) (node (node p1799 p1799) (node (node p1800 p1800) p1802))))) (node p1800 (node (node p1801 p1801) (node (node p1799 p1799) (node (node p1800 p1800) p1802)))))
                have hn229 : ¬ c1 (node p1800 (node (node p1801 p1801) (node (node p1799 p1799) (node (node p1800 p1800) p1802)))) (node (node v0 v0) (node (node (node p1799 (node p1800 (node (node p1801 p1801) (node (node p1799 p1799) (node (node p1800 p1800) p1802))))) v3) p1801)) := by
                  intro h
                  obtain ⟨p1910, p1911, p1912, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn230 : ¬ c2 (node p1800 (node (node p1801 p1801) (node (node p1799 p1799) (node (node p1800 p1800) p1802)))) (node (node v0 v0) (node (node (node p1799 (node p1800 (node (node p1801 p1801) (node (node p1799 p1799) (node (node p1800 p1800) p1802))))) v3) p1801)) := by
                  intro h
                  obtain ⟨p1913, p1914, p1915, p1916, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn231 : ¬ c3 (node p1800 (node (node p1801 p1801) (node (node p1799 p1799) (node (node p1800 p1800) p1802)))) (node (node v0 v0) (node (node (node p1799 (node p1800 (node (node p1801 p1801) (node (node p1799 p1799) (node (node p1800 p1800) p1802))))) v3) p1801)) := by
                  intro h
                  obtain ⟨p1917, p1918, p1919, p1920, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn232 : ¬ c4 (node p1800 (node (node p1801 p1801) (node (node p1799 p1799) (node (node p1800 p1800) p1802)))) (node (node v0 v0) (node (node (node p1799 (node p1800 (node (node p1801 p1801) (node (node p1799 p1799) (node (node p1800 p1800) p1802))))) v3) p1801)) := by
                  intro h
                  obtain ⟨p1921, p1922, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                rw [op_free hn229 hn230 hn231 hn232]
                show v0 = (op (op (node (node p1800 (node (node p1801 p1801) (node (node p1799 p1799) (node (node p1800 p1800) p1802)))) (node (node v0 v0) (node (node (node p1799 (node p1800 (node (node p1801 p1801) (node (node p1799 p1799) (node (node p1800 p1800) p1802))))) v3) p1801))) (node p1800 (node (node p1801 p1801) (node (node p1799 p1799) (node (node p1800 p1800) p1802))))) (node p1800 (node (node p1801 p1801) (node (node p1799 p1799) (node (node p1800 p1800) p1802)))))
                have hn233 : ¬ c1 (node (node p1800 (node (node p1801 p1801) (node (node p1799 p1799) (node (node p1800 p1800) p1802)))) (node (node v0 v0) (node (node (node p1799 (node p1800 (node (node p1801 p1801) (node (node p1799 p1799) (node (node p1800 p1800) p1802))))) v3) p1801))) (node p1800 (node (node p1801 p1801) (node (node p1799 p1799) (node (node p1800 p1800) p1802)))) := by
                  intro h
                  obtain ⟨p1923, p1924, p1925, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn234 : ¬ c2 (node (node p1800 (node (node p1801 p1801) (node (node p1799 p1799) (node (node p1800 p1800) p1802)))) (node (node v0 v0) (node (node (node p1799 (node p1800 (node (node p1801 p1801) (node (node p1799 p1799) (node (node p1800 p1800) p1802))))) v3) p1801))) (node p1800 (node (node p1801 p1801) (node (node p1799 p1799) (node (node p1800 p1800) p1802)))) := by
                  intro h
                  obtain ⟨p1926, p1927, p1928, p1929, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn235 : ¬ c3 (node (node p1800 (node (node p1801 p1801) (node (node p1799 p1799) (node (node p1800 p1800) p1802)))) (node (node v0 v0) (node (node (node p1799 (node p1800 (node (node p1801 p1801) (node (node p1799 p1799) (node (node p1800 p1800) p1802))))) v3) p1801))) (node p1800 (node (node p1801 p1801) (node (node p1799 p1799) (node (node p1800 p1800) p1802)))) := by
                  intro h
                  obtain ⟨p1930, p1931, p1932, p1933, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn236 : ¬ c4 (node (node p1800 (node (node p1801 p1801) (node (node p1799 p1799) (node (node p1800 p1800) p1802)))) (node (node v0 v0) (node (node (node p1799 (node p1800 (node (node p1801 p1801) (node (node p1799 p1799) (node (node p1800 p1800) p1802))))) v3) p1801))) (node p1800 (node (node p1801 p1801) (node (node p1799 p1799) (node (node p1800 p1800) p1802)))) := by
                  intro h
                  obtain ⟨p1934, p1935, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                rw [op_free hn233 hn234 hn235 hn236]
                show v0 = (op (node (node (node p1800 (node (node p1801 p1801) (node (node p1799 p1799) (node (node p1800 p1800) p1802)))) (node (node v0 v0) (node (node (node p1799 (node p1800 (node (node p1801 p1801) (node (node p1799 p1799) (node (node p1800 p1800) p1802))))) v3) p1801))) (node p1800 (node (node p1801 p1801) (node (node p1799 p1799) (node (node p1800 p1800) p1802))))) (node p1800 (node (node p1801 p1801) (node (node p1799 p1799) (node (node p1800 p1800) p1802)))))
                have hy237 : c1 (node (node (node p1800 (node (node p1801 p1801) (node (node p1799 p1799) (node (node p1800 p1800) p1802)))) (node (node v0 v0) (node (node (node p1799 (node p1800 (node (node p1801 p1801) (node (node p1799 p1799) (node (node p1800 p1800) p1802))))) v3) p1801))) (node p1800 (node (node p1801 p1801) (node (node p1799 p1799) (node (node p1800 p1800) p1802))))) (node p1800 (node (node p1801 p1801) (node (node p1799 p1799) (node (node p1800 p1800) p1802)))) := c1_intro (node p1800 (node (node p1801 p1801) (node (node p1799 p1799) (node (node p1800 p1800) p1802)))) v0 (node (node (node p1799 (node p1800 (node (node p1801 p1801) (node (node p1799 p1799) (node (node p1800 p1800) p1802))))) v3) p1801)
                rw [op_c1 hy237]
                show v0 = v0
                rfl
            · by_cases hm238 : c3 v2 v1
              · obtain ⟨p1939, p1940, p1941, p1942, ea238, eb238⟩ := c3_elim hm238
                have e238_0 : (node (node (node (node p1940 p1940) p1941) (node (node p1939 p1939) p1942)) (node (node p1940 p1940) p1941)) = v1 := by grind
                subst e238_0
                have e238_1 : (node p1939 (node (node (node (node p1940 p1940) p1941) (node (node p1939 p1939) p1942)) (node (node p1940 p1940) p1941))) = v2 := by grind
                subst e238_1
                rw [op_c3 hm189 hm207 hm238]
                show v0 = (op (op (op (node (node (node (node p1940 p1940) p1941) (node (node p1939 p1939) p1942)) (node (node p1940 p1940) p1941)) (op (node v0 v0) (op (node (node p1939 (node (node (node (node p1940 p1940) p1941) (node (node p1939 p1939) p1942)) (node (node p1940 p1940) p1941))) v3) p1940))) (node (node (node (node p1940 p1940) p1941) (node (node p1939 p1939) p1942)) (node (node p1940 p1940) p1941))) (node (node (node (node p1940 p1940) p1941) (node (node p1939 p1939) p1942)) (node (node p1940 p1940) p1941)))
                by_cases hm239 : c1 (node (node p1939 (node (node (node (node p1940 p1940) p1941) (node (node p1939 p1939) p1942)) (node (node p1940 p1940) p1941))) v3) p1940
                · obtain ⟨p1967, p1968, p1969, ea239, eb239⟩ := c1_elim hm239
                  have e239_0 : v3 = p1939 := by grind
                  subst e239_0
                  have e239_1 : v3 = p1940 := by grind
                  subst e239_1
                  have e239_2 : p1941 = p1942 := by grind
                  subst e239_2
                  have e239_3 : v3 = p1967 := by grind
                  subst e239_3
                  have e239_4 : (node (node v3 v3) p1941) = p1968 := by grind
                  subst e239_4
                  have e239_5 : (node (node v3 v3) p1941) = p1969 := by grind
                  subst e239_5
                  rw [op_c1 hm239]
                  show v0 = (op (op (op (node (node (node (node v3 v3) p1941) (node (node v3 v3) p1941)) (node (node v3 v3) p1941)) (op (node v0 v0) (node (node v3 v3) p1941))) (node (node (node (node v3 v3) p1941) (node (node v3 v3) p1941)) (node (node v3 v3) p1941))) (node (node (node (node v3 v3) p1941) (node (node v3 v3) p1941)) (node (node v3 v3) p1941)))
                  have hn240 : ¬ c1 (node v0 v0) (node (node v3 v3) p1941) := by
                    intro h
                    obtain ⟨p1993, p1994, p1995, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn241 : ¬ c2 (node v0 v0) (node (node v3 v3) p1941) := by
                    intro h
                    obtain ⟨p1996, p1997, p1998, p1999, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn242 : ¬ c3 (node v0 v0) (node (node v3 v3) p1941) := by
                    intro h
                    obtain ⟨p2000, p2001, p2002, p2003, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn243 : ¬ c4 (node v0 v0) (node (node v3 v3) p1941) := by
                    intro h
                    obtain ⟨p2004, p2005, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  rw [op_free hn240 hn241 hn242 hn243]
                  show v0 = (op (op (op (node (node (node (node v3 v3) p1941) (node (node v3 v3) p1941)) (node (node v3 v3) p1941)) (node (node v0 v0) (node (node v3 v3) p1941))) (node (node (node (node v3 v3) p1941) (node (node v3 v3) p1941)) (node (node v3 v3) p1941))) (node (node (node (node v3 v3) p1941) (node (node v3 v3) p1941)) (node (node v3 v3) p1941)))
                  have hn244 : ¬ c1 (node (node (node (node v3 v3) p1941) (node (node v3 v3) p1941)) (node (node v3 v3) p1941)) (node (node v0 v0) (node (node v3 v3) p1941)) := by
                    intro h
                    obtain ⟨p2006, p2007, p2008, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn245 : ¬ c2 (node (node (node (node v3 v3) p1941) (node (node v3 v3) p1941)) (node (node v3 v3) p1941)) (node (node v0 v0) (node (node v3 v3) p1941)) := by
                    intro h
                    obtain ⟨p2009, p2010, p2011, p2012, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn246 : ¬ c3 (node (node (node (node v3 v3) p1941) (node (node v3 v3) p1941)) (node (node v3 v3) p1941)) (node (node v0 v0) (node (node v3 v3) p1941)) := by
                    intro h
                    obtain ⟨p2013, p2014, p2015, p2016, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn247 : ¬ c4 (node (node (node (node v3 v3) p1941) (node (node v3 v3) p1941)) (node (node v3 v3) p1941)) (node (node v0 v0) (node (node v3 v3) p1941)) := by
                    intro h
                    obtain ⟨p2017, p2018, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  rw [op_free hn244 hn245 hn246 hn247]
                  show v0 = (op (op (node (node (node (node (node v3 v3) p1941) (node (node v3 v3) p1941)) (node (node v3 v3) p1941)) (node (node v0 v0) (node (node v3 v3) p1941))) (node (node (node (node v3 v3) p1941) (node (node v3 v3) p1941)) (node (node v3 v3) p1941))) (node (node (node (node v3 v3) p1941) (node (node v3 v3) p1941)) (node (node v3 v3) p1941)))
                  have hn248 : ¬ c1 (node (node (node (node (node v3 v3) p1941) (node (node v3 v3) p1941)) (node (node v3 v3) p1941)) (node (node v0 v0) (node (node v3 v3) p1941))) (node (node (node (node v3 v3) p1941) (node (node v3 v3) p1941)) (node (node v3 v3) p1941)) := by
                    intro h
                    obtain ⟨p2019, p2020, p2021, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn249 : ¬ c2 (node (node (node (node (node v3 v3) p1941) (node (node v3 v3) p1941)) (node (node v3 v3) p1941)) (node (node v0 v0) (node (node v3 v3) p1941))) (node (node (node (node v3 v3) p1941) (node (node v3 v3) p1941)) (node (node v3 v3) p1941)) := by
                    intro h
                    obtain ⟨p2022, p2023, p2024, p2025, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn250 : ¬ c3 (node (node (node (node (node v3 v3) p1941) (node (node v3 v3) p1941)) (node (node v3 v3) p1941)) (node (node v0 v0) (node (node v3 v3) p1941))) (node (node (node (node v3 v3) p1941) (node (node v3 v3) p1941)) (node (node v3 v3) p1941)) := by
                    intro h
                    obtain ⟨p2026, p2027, p2028, p2029, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn251 : ¬ c4 (node (node (node (node (node v3 v3) p1941) (node (node v3 v3) p1941)) (node (node v3 v3) p1941)) (node (node v0 v0) (node (node v3 v3) p1941))) (node (node (node (node v3 v3) p1941) (node (node v3 v3) p1941)) (node (node v3 v3) p1941)) := by
                    intro h
                    obtain ⟨p2030, p2031, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  rw [op_free hn248 hn249 hn250 hn251]
                  show v0 = (op (node (node (node (node (node (node v3 v3) p1941) (node (node v3 v3) p1941)) (node (node v3 v3) p1941)) (node (node v0 v0) (node (node v3 v3) p1941))) (node (node (node (node v3 v3) p1941) (node (node v3 v3) p1941)) (node (node v3 v3) p1941))) (node (node (node (node v3 v3) p1941) (node (node v3 v3) p1941)) (node (node v3 v3) p1941)))
                  have hy252 : c1 (node (node (node (node (node (node v3 v3) p1941) (node (node v3 v3) p1941)) (node (node v3 v3) p1941)) (node (node v0 v0) (node (node v3 v3) p1941))) (node (node (node (node v3 v3) p1941) (node (node v3 v3) p1941)) (node (node v3 v3) p1941))) (node (node (node (node v3 v3) p1941) (node (node v3 v3) p1941)) (node (node v3 v3) p1941)) := c1_intro (node (node (node (node v3 v3) p1941) (node (node v3 v3) p1941)) (node (node v3 v3) p1941)) v0 (node (node v3 v3) p1941)
                  rw [op_c1 hy252]
                  show v0 = v0
                  rfl
                · have hn253 : ¬ c2 (node (node p1939 (node (node (node (node p1940 p1940) p1941) (node (node p1939 p1939) p1942)) (node (node p1940 p1940) p1941))) v3) p1940 := by
                    intro h
                    obtain ⟨p2035, p2036, p2037, p2038, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn254 : ¬ c3 (node (node p1939 (node (node (node (node p1940 p1940) p1941) (node (node p1939 p1939) p1942)) (node (node p1940 p1940) p1941))) v3) p1940 := by
                    intro h
                    obtain ⟨p2039, p2040, p2041, p2042, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn255 : ¬ c4 (node (node p1939 (node (node (node (node p1940 p1940) p1941) (node (node p1939 p1939) p1942)) (node (node p1940 p1940) p1941))) v3) p1940 := by
                    intro h
                    obtain ⟨p2043, p2044, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  rw [op_free hm239 hn253 hn254 hn255]
                  show v0 = (op (op (op (node (node (node (node p1940 p1940) p1941) (node (node p1939 p1939) p1942)) (node (node p1940 p1940) p1941)) (op (node v0 v0) (node (node (node p1939 (node (node (node (node p1940 p1940) p1941) (node (node p1939 p1939) p1942)) (node (node p1940 p1940) p1941))) v3) p1940))) (node (node (node (node p1940 p1940) p1941) (node (node p1939 p1939) p1942)) (node (node p1940 p1940) p1941))) (node (node (node (node p1940 p1940) p1941) (node (node p1939 p1939) p1942)) (node (node p1940 p1940) p1941)))
                  have hn256 : ¬ c1 (node v0 v0) (node (node (node p1939 (node (node (node (node p1940 p1940) p1941) (node (node p1939 p1939) p1942)) (node (node p1940 p1940) p1941))) v3) p1940) := by
                    intro h
                    obtain ⟨p2045, p2046, p2047, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn257 : ¬ c2 (node v0 v0) (node (node (node p1939 (node (node (node (node p1940 p1940) p1941) (node (node p1939 p1939) p1942)) (node (node p1940 p1940) p1941))) v3) p1940) := by
                    intro h
                    obtain ⟨p2048, p2049, p2050, p2051, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn258 : ¬ c3 (node v0 v0) (node (node (node p1939 (node (node (node (node p1940 p1940) p1941) (node (node p1939 p1939) p1942)) (node (node p1940 p1940) p1941))) v3) p1940) := by
                    intro h
                    obtain ⟨p2052, p2053, p2054, p2055, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn259 : ¬ c4 (node v0 v0) (node (node (node p1939 (node (node (node (node p1940 p1940) p1941) (node (node p1939 p1939) p1942)) (node (node p1940 p1940) p1941))) v3) p1940) := by
                    intro h
                    obtain ⟨p2056, p2057, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  rw [op_free hn256 hn257 hn258 hn259]
                  show v0 = (op (op (op (node (node (node (node p1940 p1940) p1941) (node (node p1939 p1939) p1942)) (node (node p1940 p1940) p1941)) (node (node v0 v0) (node (node (node p1939 (node (node (node (node p1940 p1940) p1941) (node (node p1939 p1939) p1942)) (node (node p1940 p1940) p1941))) v3) p1940))) (node (node (node (node p1940 p1940) p1941) (node (node p1939 p1939) p1942)) (node (node p1940 p1940) p1941))) (node (node (node (node p1940 p1940) p1941) (node (node p1939 p1939) p1942)) (node (node p1940 p1940) p1941)))
                  have hn260 : ¬ c1 (node (node (node (node p1940 p1940) p1941) (node (node p1939 p1939) p1942)) (node (node p1940 p1940) p1941)) (node (node v0 v0) (node (node (node p1939 (node (node (node (node p1940 p1940) p1941) (node (node p1939 p1939) p1942)) (node (node p1940 p1940) p1941))) v3) p1940)) := by
                    intro h
                    obtain ⟨p2058, p2059, p2060, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn261 : ¬ c2 (node (node (node (node p1940 p1940) p1941) (node (node p1939 p1939) p1942)) (node (node p1940 p1940) p1941)) (node (node v0 v0) (node (node (node p1939 (node (node (node (node p1940 p1940) p1941) (node (node p1939 p1939) p1942)) (node (node p1940 p1940) p1941))) v3) p1940)) := by
                    intro h
                    obtain ⟨p2061, p2062, p2063, p2064, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn262 : ¬ c3 (node (node (node (node p1940 p1940) p1941) (node (node p1939 p1939) p1942)) (node (node p1940 p1940) p1941)) (node (node v0 v0) (node (node (node p1939 (node (node (node (node p1940 p1940) p1941) (node (node p1939 p1939) p1942)) (node (node p1940 p1940) p1941))) v3) p1940)) := by
                    intro h
                    obtain ⟨p2065, p2066, p2067, p2068, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn263 : ¬ c4 (node (node (node (node p1940 p1940) p1941) (node (node p1939 p1939) p1942)) (node (node p1940 p1940) p1941)) (node (node v0 v0) (node (node (node p1939 (node (node (node (node p1940 p1940) p1941) (node (node p1939 p1939) p1942)) (node (node p1940 p1940) p1941))) v3) p1940)) := by
                    intro h
                    obtain ⟨p2069, p2070, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  rw [op_free hn260 hn261 hn262 hn263]
                  show v0 = (op (op (node (node (node (node (node p1940 p1940) p1941) (node (node p1939 p1939) p1942)) (node (node p1940 p1940) p1941)) (node (node v0 v0) (node (node (node p1939 (node (node (node (node p1940 p1940) p1941) (node (node p1939 p1939) p1942)) (node (node p1940 p1940) p1941))) v3) p1940))) (node (node (node (node p1940 p1940) p1941) (node (node p1939 p1939) p1942)) (node (node p1940 p1940) p1941))) (node (node (node (node p1940 p1940) p1941) (node (node p1939 p1939) p1942)) (node (node p1940 p1940) p1941)))
                  have hn264 : ¬ c1 (node (node (node (node (node p1940 p1940) p1941) (node (node p1939 p1939) p1942)) (node (node p1940 p1940) p1941)) (node (node v0 v0) (node (node (node p1939 (node (node (node (node p1940 p1940) p1941) (node (node p1939 p1939) p1942)) (node (node p1940 p1940) p1941))) v3) p1940))) (node (node (node (node p1940 p1940) p1941) (node (node p1939 p1939) p1942)) (node (node p1940 p1940) p1941)) := by
                    intro h
                    obtain ⟨p2071, p2072, p2073, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn265 : ¬ c2 (node (node (node (node (node p1940 p1940) p1941) (node (node p1939 p1939) p1942)) (node (node p1940 p1940) p1941)) (node (node v0 v0) (node (node (node p1939 (node (node (node (node p1940 p1940) p1941) (node (node p1939 p1939) p1942)) (node (node p1940 p1940) p1941))) v3) p1940))) (node (node (node (node p1940 p1940) p1941) (node (node p1939 p1939) p1942)) (node (node p1940 p1940) p1941)) := by
                    intro h
                    obtain ⟨p2074, p2075, p2076, p2077, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn266 : ¬ c3 (node (node (node (node (node p1940 p1940) p1941) (node (node p1939 p1939) p1942)) (node (node p1940 p1940) p1941)) (node (node v0 v0) (node (node (node p1939 (node (node (node (node p1940 p1940) p1941) (node (node p1939 p1939) p1942)) (node (node p1940 p1940) p1941))) v3) p1940))) (node (node (node (node p1940 p1940) p1941) (node (node p1939 p1939) p1942)) (node (node p1940 p1940) p1941)) := by
                    intro h
                    obtain ⟨p2078, p2079, p2080, p2081, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn267 : ¬ c4 (node (node (node (node (node p1940 p1940) p1941) (node (node p1939 p1939) p1942)) (node (node p1940 p1940) p1941)) (node (node v0 v0) (node (node (node p1939 (node (node (node (node p1940 p1940) p1941) (node (node p1939 p1939) p1942)) (node (node p1940 p1940) p1941))) v3) p1940))) (node (node (node (node p1940 p1940) p1941) (node (node p1939 p1939) p1942)) (node (node p1940 p1940) p1941)) := by
                    intro h
                    obtain ⟨p2082, p2083, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  rw [op_free hn264 hn265 hn266 hn267]
                  show v0 = (op (node (node (node (node (node (node p1940 p1940) p1941) (node (node p1939 p1939) p1942)) (node (node p1940 p1940) p1941)) (node (node v0 v0) (node (node (node p1939 (node (node (node (node p1940 p1940) p1941) (node (node p1939 p1939) p1942)) (node (node p1940 p1940) p1941))) v3) p1940))) (node (node (node (node p1940 p1940) p1941) (node (node p1939 p1939) p1942)) (node (node p1940 p1940) p1941))) (node (node (node (node p1940 p1940) p1941) (node (node p1939 p1939) p1942)) (node (node p1940 p1940) p1941)))
                  have hy268 : c1 (node (node (node (node (node (node p1940 p1940) p1941) (node (node p1939 p1939) p1942)) (node (node p1940 p1940) p1941)) (node (node v0 v0) (node (node (node p1939 (node (node (node (node p1940 p1940) p1941) (node (node p1939 p1939) p1942)) (node (node p1940 p1940) p1941))) v3) p1940))) (node (node (node (node p1940 p1940) p1941) (node (node p1939 p1939) p1942)) (node (node p1940 p1940) p1941))) (node (node (node (node p1940 p1940) p1941) (node (node p1939 p1939) p1942)) (node (node p1940 p1940) p1941)) := c1_intro (node (node (node (node p1940 p1940) p1941) (node (node p1939 p1939) p1942)) (node (node p1940 p1940) p1941)) v0 (node (node (node p1939 (node (node (node (node p1940 p1940) p1941) (node (node p1939 p1939) p1942)) (node (node p1940 p1940) p1941))) v3) p1940)
                  rw [op_c1 hy268]
                  show v0 = v0
                  rfl
              · by_cases hm269 : c4 v2 v1
                · obtain ⟨p2087, p2088, ea269, eb269⟩ := c4_elim hm269
                  have e269_0 : (node p2087 (node (node (node (node p2087 p2087) p2088) (node (node p2087 p2087) p2088)) (node (node p2087 p2087) p2088))) = v1 := by grind
                  subst e269_0
                  have e269_1 : (node p2087 (node p2087 (node (node (node (node p2087 p2087) p2088) (node (node p2087 p2087) p2088)) (node (node p2087 p2087) p2088)))) = v2 := by grind
                  subst e269_1
                  rw [op_c4 hm189 hm207 hm238 hm269]
                  show v0 = (op (op (op (node p2087 (node (node (node (node p2087 p2087) p2088) (node (node p2087 p2087) p2088)) (node (node p2087 p2087) p2088))) (op (node v0 v0) (op (node (node p2087 (node p2087 (node (node (node (node p2087 p2087) p2088) (node (node p2087 p2087) p2088)) (node (node p2087 p2087) p2088)))) v3) (node (node p2087 p2087) p2088)))) (node p2087 (node (node (node (node p2087 p2087) p2088) (node (node p2087 p2087) p2088)) (node (node p2087 p2087) p2088)))) (node p2087 (node (node (node (node p2087 p2087) p2088) (node (node p2087 p2087) p2088)) (node (node p2087 p2087) p2088))))
                  have hn270 : ¬ c1 (node (node p2087 (node p2087 (node (node (node (node p2087 p2087) p2088) (node (node p2087 p2087) p2088)) (node (node p2087 p2087) p2088)))) v3) (node (node p2087 p2087) p2088) := by
                    intro h
                    obtain ⟨p2115, p2116, p2117, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn271 : ¬ c2 (node (node p2087 (node p2087 (node (node (node (node p2087 p2087) p2088) (node (node p2087 p2087) p2088)) (node (node p2087 p2087) p2088)))) v3) (node (node p2087 p2087) p2088) := by
                    intro h
                    obtain ⟨p2118, p2119, p2120, p2121, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn272 : ¬ c3 (node (node p2087 (node p2087 (node (node (node (node p2087 p2087) p2088) (node (node p2087 p2087) p2088)) (node (node p2087 p2087) p2088)))) v3) (node (node p2087 p2087) p2088) := by
                    intro h
                    obtain ⟨p2122, p2123, p2124, p2125, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn273 : ¬ c4 (node (node p2087 (node p2087 (node (node (node (node p2087 p2087) p2088) (node (node p2087 p2087) p2088)) (node (node p2087 p2087) p2088)))) v3) (node (node p2087 p2087) p2088) := by
                    intro h
                    obtain ⟨p2126, p2127, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  rw [op_free hn270 hn271 hn272 hn273]
                  show v0 = (op (op (op (node p2087 (node (node (node (node p2087 p2087) p2088) (node (node p2087 p2087) p2088)) (node (node p2087 p2087) p2088))) (op (node v0 v0) (node (node (node p2087 (node p2087 (node (node (node (node p2087 p2087) p2088) (node (node p2087 p2087) p2088)) (node (node p2087 p2087) p2088)))) v3) (node (node p2087 p2087) p2088)))) (node p2087 (node (node (node (node p2087 p2087) p2088) (node (node p2087 p2087) p2088)) (node (node p2087 p2087) p2088)))) (node p2087 (node (node (node (node p2087 p2087) p2088) (node (node p2087 p2087) p2088)) (node (node p2087 p2087) p2088))))
                  have hn274 : ¬ c1 (node v0 v0) (node (node (node p2087 (node p2087 (node (node (node (node p2087 p2087) p2088) (node (node p2087 p2087) p2088)) (node (node p2087 p2087) p2088)))) v3) (node (node p2087 p2087) p2088)) := by
                    intro h
                    obtain ⟨p2128, p2129, p2130, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn275 : ¬ c2 (node v0 v0) (node (node (node p2087 (node p2087 (node (node (node (node p2087 p2087) p2088) (node (node p2087 p2087) p2088)) (node (node p2087 p2087) p2088)))) v3) (node (node p2087 p2087) p2088)) := by
                    intro h
                    obtain ⟨p2131, p2132, p2133, p2134, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn276 : ¬ c3 (node v0 v0) (node (node (node p2087 (node p2087 (node (node (node (node p2087 p2087) p2088) (node (node p2087 p2087) p2088)) (node (node p2087 p2087) p2088)))) v3) (node (node p2087 p2087) p2088)) := by
                    intro h
                    obtain ⟨p2135, p2136, p2137, p2138, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn277 : ¬ c4 (node v0 v0) (node (node (node p2087 (node p2087 (node (node (node (node p2087 p2087) p2088) (node (node p2087 p2087) p2088)) (node (node p2087 p2087) p2088)))) v3) (node (node p2087 p2087) p2088)) := by
                    intro h
                    obtain ⟨p2139, p2140, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  rw [op_free hn274 hn275 hn276 hn277]
                  show v0 = (op (op (op (node p2087 (node (node (node (node p2087 p2087) p2088) (node (node p2087 p2087) p2088)) (node (node p2087 p2087) p2088))) (node (node v0 v0) (node (node (node p2087 (node p2087 (node (node (node (node p2087 p2087) p2088) (node (node p2087 p2087) p2088)) (node (node p2087 p2087) p2088)))) v3) (node (node p2087 p2087) p2088)))) (node p2087 (node (node (node (node p2087 p2087) p2088) (node (node p2087 p2087) p2088)) (node (node p2087 p2087) p2088)))) (node p2087 (node (node (node (node p2087 p2087) p2088) (node (node p2087 p2087) p2088)) (node (node p2087 p2087) p2088))))
                  have hn278 : ¬ c1 (node p2087 (node (node (node (node p2087 p2087) p2088) (node (node p2087 p2087) p2088)) (node (node p2087 p2087) p2088))) (node (node v0 v0) (node (node (node p2087 (node p2087 (node (node (node (node p2087 p2087) p2088) (node (node p2087 p2087) p2088)) (node (node p2087 p2087) p2088)))) v3) (node (node p2087 p2087) p2088))) := by
                    intro h
                    obtain ⟨p2141, p2142, p2143, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn279 : ¬ c2 (node p2087 (node (node (node (node p2087 p2087) p2088) (node (node p2087 p2087) p2088)) (node (node p2087 p2087) p2088))) (node (node v0 v0) (node (node (node p2087 (node p2087 (node (node (node (node p2087 p2087) p2088) (node (node p2087 p2087) p2088)) (node (node p2087 p2087) p2088)))) v3) (node (node p2087 p2087) p2088))) := by
                    intro h
                    obtain ⟨p2144, p2145, p2146, p2147, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn280 : ¬ c3 (node p2087 (node (node (node (node p2087 p2087) p2088) (node (node p2087 p2087) p2088)) (node (node p2087 p2087) p2088))) (node (node v0 v0) (node (node (node p2087 (node p2087 (node (node (node (node p2087 p2087) p2088) (node (node p2087 p2087) p2088)) (node (node p2087 p2087) p2088)))) v3) (node (node p2087 p2087) p2088))) := by
                    intro h
                    obtain ⟨p2148, p2149, p2150, p2151, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn281 : ¬ c4 (node p2087 (node (node (node (node p2087 p2087) p2088) (node (node p2087 p2087) p2088)) (node (node p2087 p2087) p2088))) (node (node v0 v0) (node (node (node p2087 (node p2087 (node (node (node (node p2087 p2087) p2088) (node (node p2087 p2087) p2088)) (node (node p2087 p2087) p2088)))) v3) (node (node p2087 p2087) p2088))) := by
                    intro h
                    obtain ⟨p2152, p2153, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  rw [op_free hn278 hn279 hn280 hn281]
                  show v0 = (op (op (node (node p2087 (node (node (node (node p2087 p2087) p2088) (node (node p2087 p2087) p2088)) (node (node p2087 p2087) p2088))) (node (node v0 v0) (node (node (node p2087 (node p2087 (node (node (node (node p2087 p2087) p2088) (node (node p2087 p2087) p2088)) (node (node p2087 p2087) p2088)))) v3) (node (node p2087 p2087) p2088)))) (node p2087 (node (node (node (node p2087 p2087) p2088) (node (node p2087 p2087) p2088)) (node (node p2087 p2087) p2088)))) (node p2087 (node (node (node (node p2087 p2087) p2088) (node (node p2087 p2087) p2088)) (node (node p2087 p2087) p2088))))
                  have hn282 : ¬ c1 (node (node p2087 (node (node (node (node p2087 p2087) p2088) (node (node p2087 p2087) p2088)) (node (node p2087 p2087) p2088))) (node (node v0 v0) (node (node (node p2087 (node p2087 (node (node (node (node p2087 p2087) p2088) (node (node p2087 p2087) p2088)) (node (node p2087 p2087) p2088)))) v3) (node (node p2087 p2087) p2088)))) (node p2087 (node (node (node (node p2087 p2087) p2088) (node (node p2087 p2087) p2088)) (node (node p2087 p2087) p2088))) := by
                    intro h
                    obtain ⟨p2154, p2155, p2156, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn283 : ¬ c2 (node (node p2087 (node (node (node (node p2087 p2087) p2088) (node (node p2087 p2087) p2088)) (node (node p2087 p2087) p2088))) (node (node v0 v0) (node (node (node p2087 (node p2087 (node (node (node (node p2087 p2087) p2088) (node (node p2087 p2087) p2088)) (node (node p2087 p2087) p2088)))) v3) (node (node p2087 p2087) p2088)))) (node p2087 (node (node (node (node p2087 p2087) p2088) (node (node p2087 p2087) p2088)) (node (node p2087 p2087) p2088))) := by
                    intro h
                    obtain ⟨p2157, p2158, p2159, p2160, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn284 : ¬ c3 (node (node p2087 (node (node (node (node p2087 p2087) p2088) (node (node p2087 p2087) p2088)) (node (node p2087 p2087) p2088))) (node (node v0 v0) (node (node (node p2087 (node p2087 (node (node (node (node p2087 p2087) p2088) (node (node p2087 p2087) p2088)) (node (node p2087 p2087) p2088)))) v3) (node (node p2087 p2087) p2088)))) (node p2087 (node (node (node (node p2087 p2087) p2088) (node (node p2087 p2087) p2088)) (node (node p2087 p2087) p2088))) := by
                    intro h
                    obtain ⟨p2161, p2162, p2163, p2164, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn285 : ¬ c4 (node (node p2087 (node (node (node (node p2087 p2087) p2088) (node (node p2087 p2087) p2088)) (node (node p2087 p2087) p2088))) (node (node v0 v0) (node (node (node p2087 (node p2087 (node (node (node (node p2087 p2087) p2088) (node (node p2087 p2087) p2088)) (node (node p2087 p2087) p2088)))) v3) (node (node p2087 p2087) p2088)))) (node p2087 (node (node (node (node p2087 p2087) p2088) (node (node p2087 p2087) p2088)) (node (node p2087 p2087) p2088))) := by
                    intro h
                    obtain ⟨p2165, p2166, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  rw [op_free hn282 hn283 hn284 hn285]
                  show v0 = (op (node (node (node p2087 (node (node (node (node p2087 p2087) p2088) (node (node p2087 p2087) p2088)) (node (node p2087 p2087) p2088))) (node (node v0 v0) (node (node (node p2087 (node p2087 (node (node (node (node p2087 p2087) p2088) (node (node p2087 p2087) p2088)) (node (node p2087 p2087) p2088)))) v3) (node (node p2087 p2087) p2088)))) (node p2087 (node (node (node (node p2087 p2087) p2088) (node (node p2087 p2087) p2088)) (node (node p2087 p2087) p2088)))) (node p2087 (node (node (node (node p2087 p2087) p2088) (node (node p2087 p2087) p2088)) (node (node p2087 p2087) p2088))))
                  have hy286 : c1 (node (node (node p2087 (node (node (node (node p2087 p2087) p2088) (node (node p2087 p2087) p2088)) (node (node p2087 p2087) p2088))) (node (node v0 v0) (node (node (node p2087 (node p2087 (node (node (node (node p2087 p2087) p2088) (node (node p2087 p2087) p2088)) (node (node p2087 p2087) p2088)))) v3) (node (node p2087 p2087) p2088)))) (node p2087 (node (node (node (node p2087 p2087) p2088) (node (node p2087 p2087) p2088)) (node (node p2087 p2087) p2088)))) (node p2087 (node (node (node (node p2087 p2087) p2088) (node (node p2087 p2087) p2088)) (node (node p2087 p2087) p2088))) := c1_intro (node p2087 (node (node (node (node p2087 p2087) p2088) (node (node p2087 p2087) p2088)) (node (node p2087 p2087) p2088))) v0 (node (node (node p2087 (node p2087 (node (node (node (node p2087 p2087) p2088) (node (node p2087 p2087) p2088)) (node (node p2087 p2087) p2088)))) v3) (node (node p2087 p2087) p2088))
                  rw [op_c1 hy286]
                  show v0 = v0
                  rfl
                · rw [op_free hm189 hm207 hm238 hm269]
                  show v0 = (op (op (op v1 (op (node v0 v0) (op (node v2 v3) (node v2 v1)))) v1) v1)
                  have hn287 : ¬ c1 (node v2 v3) (node v2 v1) := by
                    intro h
                    obtain ⟨p2170, p2171, p2172, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  by_cases hm288 : c2 (node v2 v3) (node v2 v1)
                  · obtain ⟨p2173, p2174, p2175, p2176, ea288, eb288⟩ := c2_elim hm288
                    have e288_0 : (node (node p2175 p2175) (node (node v2 v2) (node (node v2 v2) p2176))) = v1 := by grind
                    subst e288_0
                    have e288_1 : (node v2 (node (node p2175 p2175) (node (node v2 v2) (node (node v2 v2) p2176)))) = v3 := by grind
                    subst e288_1
                    have e288_2 : v2 = p2173 := by grind
                    subst e288_2
                    have e288_3 : v2 = p2174 := by grind
                    subst e288_3
                    rw [op_c2 hn287 hm288]
                    show v0 = (op (op (op (node (node p2175 p2175) (node (node v2 v2) (node (node v2 v2) p2176))) (op (node v0 v0) p2175)) (node (node p2175 p2175) (node (node v2 v2) (node (node v2 v2) p2176)))) (node (node p2175 p2175) (node (node v2 v2) (node (node v2 v2) p2176))))
                    have hn289 : ¬ c1 (node v0 v0) p2175 := by
                      intro h
                      obtain ⟨p2207, p2208, p2209, ea, eb⟩ := c1_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn290 : ¬ c2 (node v0 v0) p2175 := by
                      intro h
                      obtain ⟨p2210, p2211, p2212, p2213, ea, eb⟩ := c2_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn291 : ¬ c3 (node v0 v0) p2175 := by
                      intro h
                      obtain ⟨p2214, p2215, p2216, p2217, ea, eb⟩ := c3_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn292 : ¬ c4 (node v0 v0) p2175 := by
                      intro h
                      obtain ⟨p2218, p2219, ea, eb⟩ := c4_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    rw [op_free hn289 hn290 hn291 hn292]
                    show v0 = (op (op (op (node (node p2175 p2175) (node (node v2 v2) (node (node v2 v2) p2176))) (node (node v0 v0) p2175)) (node (node p2175 p2175) (node (node v2 v2) (node (node v2 v2) p2176)))) (node (node p2175 p2175) (node (node v2 v2) (node (node v2 v2) p2176))))
                    have hn293 : ¬ c1 (node (node p2175 p2175) (node (node v2 v2) (node (node v2 v2) p2176))) (node (node v0 v0) p2175) := by
                      intro h
                      obtain ⟨p2220, p2221, p2222, ea, eb⟩ := c1_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn294 : ¬ c2 (node (node p2175 p2175) (node (node v2 v2) (node (node v2 v2) p2176))) (node (node v0 v0) p2175) := by
                      intro h
                      obtain ⟨p2223, p2224, p2225, p2226, ea, eb⟩ := c2_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn295 : ¬ c3 (node (node p2175 p2175) (node (node v2 v2) (node (node v2 v2) p2176))) (node (node v0 v0) p2175) := by
                      intro h
                      obtain ⟨p2227, p2228, p2229, p2230, ea, eb⟩ := c3_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn296 : ¬ c4 (node (node p2175 p2175) (node (node v2 v2) (node (node v2 v2) p2176))) (node (node v0 v0) p2175) := by
                      intro h
                      obtain ⟨p2231, p2232, ea, eb⟩ := c4_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    rw [op_free hn293 hn294 hn295 hn296]
                    show v0 = (op (op (node (node (node p2175 p2175) (node (node v2 v2) (node (node v2 v2) p2176))) (node (node v0 v0) p2175)) (node (node p2175 p2175) (node (node v2 v2) (node (node v2 v2) p2176)))) (node (node p2175 p2175) (node (node v2 v2) (node (node v2 v2) p2176))))
                    have hn297 : ¬ c1 (node (node (node p2175 p2175) (node (node v2 v2) (node (node v2 v2) p2176))) (node (node v0 v0) p2175)) (node (node p2175 p2175) (node (node v2 v2) (node (node v2 v2) p2176))) := by
                      intro h
                      obtain ⟨p2233, p2234, p2235, ea, eb⟩ := c1_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn298 : ¬ c2 (node (node (node p2175 p2175) (node (node v2 v2) (node (node v2 v2) p2176))) (node (node v0 v0) p2175)) (node (node p2175 p2175) (node (node v2 v2) (node (node v2 v2) p2176))) := by
                      intro h
                      obtain ⟨p2236, p2237, p2238, p2239, ea, eb⟩ := c2_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn299 : ¬ c3 (node (node (node p2175 p2175) (node (node v2 v2) (node (node v2 v2) p2176))) (node (node v0 v0) p2175)) (node (node p2175 p2175) (node (node v2 v2) (node (node v2 v2) p2176))) := by
                      intro h
                      obtain ⟨p2240, p2241, p2242, p2243, ea, eb⟩ := c3_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn300 : ¬ c4 (node (node (node p2175 p2175) (node (node v2 v2) (node (node v2 v2) p2176))) (node (node v0 v0) p2175)) (node (node p2175 p2175) (node (node v2 v2) (node (node v2 v2) p2176))) := by
                      intro h
                      obtain ⟨p2244, p2245, ea, eb⟩ := c4_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    rw [op_free hn297 hn298 hn299 hn300]
                    show v0 = (op (node (node (node (node p2175 p2175) (node (node v2 v2) (node (node v2 v2) p2176))) (node (node v0 v0) p2175)) (node (node p2175 p2175) (node (node v2 v2) (node (node v2 v2) p2176)))) (node (node p2175 p2175) (node (node v2 v2) (node (node v2 v2) p2176))))
                    have hy301 : c1 (node (node (node (node p2175 p2175) (node (node v2 v2) (node (node v2 v2) p2176))) (node (node v0 v0) p2175)) (node (node p2175 p2175) (node (node v2 v2) (node (node v2 v2) p2176)))) (node (node p2175 p2175) (node (node v2 v2) (node (node v2 v2) p2176))) := c1_intro (node (node p2175 p2175) (node (node v2 v2) (node (node v2 v2) p2176))) v0 p2175
                    rw [op_c1 hy301]
                    show v0 = v0
                    rfl
                  · have hn302 : ¬ c3 (node v2 v3) (node v2 v1) := by
                      intro h
                      obtain ⟨p2249, p2250, p2251, p2252, ea, eb⟩ := c3_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    by_cases hm303 : c4 (node v2 v3) (node v2 v1)
                    · obtain ⟨p2253, p2254, ea303, eb303⟩ := c4_elim hm303
                      have e303_0 : (node (node (node (node v2 v2) p2254) (node (node v2 v2) p2254)) (node (node v2 v2) p2254)) = v1 := by grind
                      subst e303_0
                      have e303_1 : (node v2 (node (node (node (node v2 v2) p2254) (node (node v2 v2) p2254)) (node (node v2 v2) p2254))) = v3 := by grind
                      subst e303_1
                      have e303_2 : v2 = p2253 := by grind
                      subst e303_2
                      rw [op_c4 hn287 hm288 hn302 hm303]
                      show v0 = (op (op (op (node (node (node (node v2 v2) p2254) (node (node v2 v2) p2254)) (node (node v2 v2) p2254)) (op (node v0 v0) (node (node v2 v2) p2254))) (node (node (node (node v2 v2) p2254) (node (node v2 v2) p2254)) (node (node v2 v2) p2254))) (node (node (node (node v2 v2) p2254) (node (node v2 v2) p2254)) (node (node v2 v2) p2254)))
                      have hn304 : ¬ c1 (node v0 v0) (node (node v2 v2) p2254) := by
                        intro h
                        obtain ⟨p2287, p2288, p2289, ea, eb⟩ := c1_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn305 : ¬ c2 (node v0 v0) (node (node v2 v2) p2254) := by
                        intro h
                        obtain ⟨p2290, p2291, p2292, p2293, ea, eb⟩ := c2_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn306 : ¬ c3 (node v0 v0) (node (node v2 v2) p2254) := by
                        intro h
                        obtain ⟨p2294, p2295, p2296, p2297, ea, eb⟩ := c3_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn307 : ¬ c4 (node v0 v0) (node (node v2 v2) p2254) := by
                        intro h
                        obtain ⟨p2298, p2299, ea, eb⟩ := c4_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      rw [op_free hn304 hn305 hn306 hn307]
                      show v0 = (op (op (op (node (node (node (node v2 v2) p2254) (node (node v2 v2) p2254)) (node (node v2 v2) p2254)) (node (node v0 v0) (node (node v2 v2) p2254))) (node (node (node (node v2 v2) p2254) (node (node v2 v2) p2254)) (node (node v2 v2) p2254))) (node (node (node (node v2 v2) p2254) (node (node v2 v2) p2254)) (node (node v2 v2) p2254)))
                      have hn308 : ¬ c1 (node (node (node (node v2 v2) p2254) (node (node v2 v2) p2254)) (node (node v2 v2) p2254)) (node (node v0 v0) (node (node v2 v2) p2254)) := by
                        intro h
                        obtain ⟨p2300, p2301, p2302, ea, eb⟩ := c1_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn309 : ¬ c2 (node (node (node (node v2 v2) p2254) (node (node v2 v2) p2254)) (node (node v2 v2) p2254)) (node (node v0 v0) (node (node v2 v2) p2254)) := by
                        intro h
                        obtain ⟨p2303, p2304, p2305, p2306, ea, eb⟩ := c2_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn310 : ¬ c3 (node (node (node (node v2 v2) p2254) (node (node v2 v2) p2254)) (node (node v2 v2) p2254)) (node (node v0 v0) (node (node v2 v2) p2254)) := by
                        intro h
                        obtain ⟨p2307, p2308, p2309, p2310, ea, eb⟩ := c3_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn311 : ¬ c4 (node (node (node (node v2 v2) p2254) (node (node v2 v2) p2254)) (node (node v2 v2) p2254)) (node (node v0 v0) (node (node v2 v2) p2254)) := by
                        intro h
                        obtain ⟨p2311, p2312, ea, eb⟩ := c4_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      rw [op_free hn308 hn309 hn310 hn311]
                      show v0 = (op (op (node (node (node (node (node v2 v2) p2254) (node (node v2 v2) p2254)) (node (node v2 v2) p2254)) (node (node v0 v0) (node (node v2 v2) p2254))) (node (node (node (node v2 v2) p2254) (node (node v2 v2) p2254)) (node (node v2 v2) p2254))) (node (node (node (node v2 v2) p2254) (node (node v2 v2) p2254)) (node (node v2 v2) p2254)))
                      have hn312 : ¬ c1 (node (node (node (node (node v2 v2) p2254) (node (node v2 v2) p2254)) (node (node v2 v2) p2254)) (node (node v0 v0) (node (node v2 v2) p2254))) (node (node (node (node v2 v2) p2254) (node (node v2 v2) p2254)) (node (node v2 v2) p2254)) := by
                        intro h
                        obtain ⟨p2313, p2314, p2315, ea, eb⟩ := c1_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn313 : ¬ c2 (node (node (node (node (node v2 v2) p2254) (node (node v2 v2) p2254)) (node (node v2 v2) p2254)) (node (node v0 v0) (node (node v2 v2) p2254))) (node (node (node (node v2 v2) p2254) (node (node v2 v2) p2254)) (node (node v2 v2) p2254)) := by
                        intro h
                        obtain ⟨p2316, p2317, p2318, p2319, ea, eb⟩ := c2_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn314 : ¬ c3 (node (node (node (node (node v2 v2) p2254) (node (node v2 v2) p2254)) (node (node v2 v2) p2254)) (node (node v0 v0) (node (node v2 v2) p2254))) (node (node (node (node v2 v2) p2254) (node (node v2 v2) p2254)) (node (node v2 v2) p2254)) := by
                        intro h
                        obtain ⟨p2320, p2321, p2322, p2323, ea, eb⟩ := c3_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn315 : ¬ c4 (node (node (node (node (node v2 v2) p2254) (node (node v2 v2) p2254)) (node (node v2 v2) p2254)) (node (node v0 v0) (node (node v2 v2) p2254))) (node (node (node (node v2 v2) p2254) (node (node v2 v2) p2254)) (node (node v2 v2) p2254)) := by
                        intro h
                        obtain ⟨p2324, p2325, ea, eb⟩ := c4_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      rw [op_free hn312 hn313 hn314 hn315]
                      show v0 = (op (node (node (node (node (node (node v2 v2) p2254) (node (node v2 v2) p2254)) (node (node v2 v2) p2254)) (node (node v0 v0) (node (node v2 v2) p2254))) (node (node (node (node v2 v2) p2254) (node (node v2 v2) p2254)) (node (node v2 v2) p2254))) (node (node (node (node v2 v2) p2254) (node (node v2 v2) p2254)) (node (node v2 v2) p2254)))
                      have hy316 : c1 (node (node (node (node (node (node v2 v2) p2254) (node (node v2 v2) p2254)) (node (node v2 v2) p2254)) (node (node v0 v0) (node (node v2 v2) p2254))) (node (node (node (node v2 v2) p2254) (node (node v2 v2) p2254)) (node (node v2 v2) p2254))) (node (node (node (node v2 v2) p2254) (node (node v2 v2) p2254)) (node (node v2 v2) p2254)) := c1_intro (node (node (node (node v2 v2) p2254) (node (node v2 v2) p2254)) (node (node v2 v2) p2254)) v0 (node (node v2 v2) p2254)
                      rw [op_c1 hy316]
                      show v0 = v0
                      rfl
                    · rw [op_free hn287 hm288 hn302 hm303]
                      show v0 = (op (op (op v1 (op (node v0 v0) (node (node v2 v3) (node v2 v1)))) v1) v1)
                      have hn317 : ¬ c1 (node v0 v0) (node (node v2 v3) (node v2 v1)) := by
                        intro h
                        obtain ⟨p2329, p2330, p2331, ea, eb⟩ := c1_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn318 : ¬ c2 (node v0 v0) (node (node v2 v3) (node v2 v1)) := by
                        intro h
                        obtain ⟨p2332, p2333, p2334, p2335, ea, eb⟩ := c2_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn319 : ¬ c3 (node v0 v0) (node (node v2 v3) (node v2 v1)) := by
                        intro h
                        obtain ⟨p2336, p2337, p2338, p2339, ea, eb⟩ := c3_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn320 : ¬ c4 (node v0 v0) (node (node v2 v3) (node v2 v1)) := by
                        intro h
                        obtain ⟨p2340, p2341, ea, eb⟩ := c4_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      rw [op_free hn317 hn318 hn319 hn320]
                      show v0 = (op (op (op v1 (node (node v0 v0) (node (node v2 v3) (node v2 v1)))) v1) v1)
                      have hn321 : ¬ c1 v1 (node (node v0 v0) (node (node v2 v3) (node v2 v1))) := by
                        intro h
                        obtain ⟨p2342, p2343, p2344, ea, eb⟩ := c1_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn322 : ¬ c2 v1 (node (node v0 v0) (node (node v2 v3) (node v2 v1))) := by
                        intro h
                        obtain ⟨p2345, p2346, p2347, p2348, ea, eb⟩ := c2_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn323 : ¬ c3 v1 (node (node v0 v0) (node (node v2 v3) (node v2 v1))) := by
                        intro h
                        obtain ⟨p2349, p2350, p2351, p2352, ea, eb⟩ := c3_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn324 : ¬ c4 v1 (node (node v0 v0) (node (node v2 v3) (node v2 v1))) := by
                        intro h
                        obtain ⟨p2353, p2354, ea, eb⟩ := c4_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      rw [op_free hn321 hn322 hn323 hn324]
                      show v0 = (op (op (node v1 (node (node v0 v0) (node (node v2 v3) (node v2 v1)))) v1) v1)
                      have hn325 : ¬ c1 (node v1 (node (node v0 v0) (node (node v2 v3) (node v2 v1)))) v1 := by
                        intro h
                        obtain ⟨p2355, p2356, p2357, ea, eb⟩ := c1_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn326 : ¬ c2 (node v1 (node (node v0 v0) (node (node v2 v3) (node v2 v1)))) v1 := by
                        intro h
                        obtain ⟨p2358, p2359, p2360, p2361, ea, eb⟩ := c2_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn327 : ¬ c3 (node v1 (node (node v0 v0) (node (node v2 v3) (node v2 v1)))) v1 := by
                        intro h
                        obtain ⟨p2362, p2363, p2364, p2365, ea, eb⟩ := c3_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn328 : ¬ c4 (node v1 (node (node v0 v0) (node (node v2 v3) (node v2 v1)))) v1 := by
                        intro h
                        obtain ⟨p2366, p2367, ea, eb⟩ := c4_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      rw [op_free hn325 hn326 hn327 hn328]
                      show v0 = (op (node (node v1 (node (node v0 v0) (node (node v2 v3) (node v2 v1)))) v1) v1)
                      have hy329 : c1 (node (node v1 (node (node v0 v0) (node (node v2 v3) (node v2 v1)))) v1) v1 := c1_intro v1 v0 (node (node v2 v3) (node v2 v1))
                      rw [op_c1 hy329]
                      show v0 = v0
                      rfl

end MDLab.TermModel.A1b71c950e1

#print axioms MDLab.TermModel.A1b71c950e1.law
