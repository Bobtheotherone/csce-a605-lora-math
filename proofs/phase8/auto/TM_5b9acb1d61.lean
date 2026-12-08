/-!
# A term model for  x = ((y*((x*x)*(y*(z*x))))*y)*y  (4 rules)

Written by p8/leanmodel9.py from the exact completion (p8/kb9.py) of the law.  Carrier: all binary trees;
product: the first rule whose left side the pair matches, else the node.  Core Lean 4, no imports.
-/

namespace MDLab.TermModel.A5b9acb1d61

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

theorem law (v0 v1 v2 : Tr) : v0 = (op (op (op v1 (op (op v0 v0) (op v1 (op v2 v0)))) v1) v1) := by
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
  show v0 = (op (op (op v1 (op (node v0 v0) (op v1 (op v2 v0)))) v1) v1)
  by_cases hm5 : c1 v2 v0
  · obtain ⟨p1013, p1014, p1015, ea5, eb5⟩ := c1_elim hm5
    have e5_0 : (node (node v0 (node (node p1014 p1014) p1015)) v0) = v2 := by grind
    subst e5_0
    have e5_1 : v0 = p1013 := by grind
    subst e5_1
    rw [op_c1 hm5]
    show v0 = (op (op (op v1 (op (node v0 v0) (op v1 p1014))) v1) v1)
    by_cases hm6 : c1 v1 p1014
    · obtain ⟨p1019, p1020, p1021, ea6, eb6⟩ := c1_elim hm6
      have e6_0 : (node (node p1014 (node (node p1020 p1020) p1021)) p1014) = v1 := by grind
      subst e6_0
      have e6_1 : p1014 = p1019 := by grind
      subst e6_1
      rw [op_c1 hm6]
      show v0 = (op (op (op (node (node p1014 (node (node p1020 p1020) p1021)) p1014) (op (node v0 v0) p1020)) (node (node p1014 (node (node p1020 p1020) p1021)) p1014)) (node (node p1014 (node (node p1020 p1020) p1021)) p1014))
      have hn7 : ¬ c1 (node v0 v0) p1020 := by
        intro h
        obtain ⟨p1025, p1026, p1027, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn8 : ¬ c2 (node v0 v0) p1020 := by
        intro h
        obtain ⟨p1028, p1029, p1030, p1031, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn9 : ¬ c3 (node v0 v0) p1020 := by
        intro h
        obtain ⟨p1032, p1033, p1034, p1035, ea, eb⟩ := c3_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn10 : ¬ c4 (node v0 v0) p1020 := by
        intro h
        obtain ⟨p1036, p1037, ea, eb⟩ := c4_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      rw [op_free hn7 hn8 hn9 hn10]
      show v0 = (op (op (op (node (node p1014 (node (node p1020 p1020) p1021)) p1014) (node (node v0 v0) p1020)) (node (node p1014 (node (node p1020 p1020) p1021)) p1014)) (node (node p1014 (node (node p1020 p1020) p1021)) p1014))
      by_cases hm11 : c1 (node (node p1014 (node (node p1020 p1020) p1021)) p1014) (node (node v0 v0) p1020)
      · obtain ⟨p1038, p1039, p1040, ea11, eb11⟩ := c1_elim hm11
        have e11_0 : (node (node v0 v0) p1020) = p1014 := by grind
        subst e11_0
        have e11_1 : (node (node v0 v0) p1020) = p1038 := by grind
        subst e11_1
        have e11_2 : p1020 = p1039 := by grind
        subst e11_2
        have e11_3 : p1021 = p1040 := by grind
        subst e11_3
        rw [op_c1 hm11]
        show v0 = (op (op p1020 (node (node (node (node v0 v0) p1020) (node (node p1020 p1020) p1021)) (node (node v0 v0) p1020))) (node (node (node (node v0 v0) p1020) (node (node p1020 p1020) p1021)) (node (node v0 v0) p1020)))
        have hn12 : ¬ c1 p1020 (node (node (node (node v0 v0) p1020) (node (node p1020 p1020) p1021)) (node (node v0 v0) p1020)) := by
          intro h
          obtain ⟨p1044, p1045, p1046, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn13 : ¬ c2 p1020 (node (node (node (node v0 v0) p1020) (node (node p1020 p1020) p1021)) (node (node v0 v0) p1020)) := by
          intro h
          obtain ⟨p1047, p1048, p1049, p1050, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn14 : ¬ c3 p1020 (node (node (node (node v0 v0) p1020) (node (node p1020 p1020) p1021)) (node (node v0 v0) p1020)) := by
          intro h
          obtain ⟨p1051, p1052, p1053, p1054, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn15 : ¬ c4 p1020 (node (node (node (node v0 v0) p1020) (node (node p1020 p1020) p1021)) (node (node v0 v0) p1020)) := by
          intro h
          obtain ⟨p1055, p1056, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn12 hn13 hn14 hn15]
        show v0 = (op (node p1020 (node (node (node (node v0 v0) p1020) (node (node p1020 p1020) p1021)) (node (node v0 v0) p1020))) (node (node (node (node v0 v0) p1020) (node (node p1020 p1020) p1021)) (node (node v0 v0) p1020)))
        have hn16 : ¬ c1 (node p1020 (node (node (node (node v0 v0) p1020) (node (node p1020 p1020) p1021)) (node (node v0 v0) p1020))) (node (node (node (node v0 v0) p1020) (node (node p1020 p1020) p1021)) (node (node v0 v0) p1020)) := by
          intro h
          obtain ⟨p1057, p1058, p1059, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn17 : ¬ c2 (node p1020 (node (node (node (node v0 v0) p1020) (node (node p1020 p1020) p1021)) (node (node v0 v0) p1020))) (node (node (node (node v0 v0) p1020) (node (node p1020 p1020) p1021)) (node (node v0 v0) p1020)) := by
          intro h
          obtain ⟨p1060, p1061, p1062, p1063, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hy18 : c3 (node p1020 (node (node (node (node v0 v0) p1020) (node (node p1020 p1020) p1021)) (node (node v0 v0) p1020))) (node (node (node (node v0 v0) p1020) (node (node p1020 p1020) p1021)) (node (node v0 v0) p1020)) := c3_intro p1020 v0 p1020 p1021
        rw [op_c3 hn16 hn17 hy18]
        show v0 = v0
        rfl
      · have hn19 : ¬ c2 (node (node p1014 (node (node p1020 p1020) p1021)) p1014) (node (node v0 v0) p1020) := by
          intro h
          obtain ⟨p1068, p1069, p1070, p1071, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn20 : ¬ c3 (node (node p1014 (node (node p1020 p1020) p1021)) p1014) (node (node v0 v0) p1020) := by
          intro h
          obtain ⟨p1072, p1073, p1074, p1075, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn21 : ¬ c4 (node (node p1014 (node (node p1020 p1020) p1021)) p1014) (node (node v0 v0) p1020) := by
          intro h
          obtain ⟨p1076, p1077, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hm11 hn19 hn20 hn21]
        show v0 = (op (op (node (node (node p1014 (node (node p1020 p1020) p1021)) p1014) (node (node v0 v0) p1020)) (node (node p1014 (node (node p1020 p1020) p1021)) p1014)) (node (node p1014 (node (node p1020 p1020) p1021)) p1014))
        have hn22 : ¬ c1 (node (node (node p1014 (node (node p1020 p1020) p1021)) p1014) (node (node v0 v0) p1020)) (node (node p1014 (node (node p1020 p1020) p1021)) p1014) := by
          intro h
          obtain ⟨p1078, p1079, p1080, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn23 : ¬ c2 (node (node (node p1014 (node (node p1020 p1020) p1021)) p1014) (node (node v0 v0) p1020)) (node (node p1014 (node (node p1020 p1020) p1021)) p1014) := by
          intro h
          obtain ⟨p1081, p1082, p1083, p1084, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn24 : ¬ c3 (node (node (node p1014 (node (node p1020 p1020) p1021)) p1014) (node (node v0 v0) p1020)) (node (node p1014 (node (node p1020 p1020) p1021)) p1014) := by
          intro h
          obtain ⟨p1085, p1086, p1087, p1088, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn25 : ¬ c4 (node (node (node p1014 (node (node p1020 p1020) p1021)) p1014) (node (node v0 v0) p1020)) (node (node p1014 (node (node p1020 p1020) p1021)) p1014) := by
          intro h
          obtain ⟨p1089, p1090, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn22 hn23 hn24 hn25]
        show v0 = (op (node (node (node (node p1014 (node (node p1020 p1020) p1021)) p1014) (node (node v0 v0) p1020)) (node (node p1014 (node (node p1020 p1020) p1021)) p1014)) (node (node p1014 (node (node p1020 p1020) p1021)) p1014))
        have hy26 : c1 (node (node (node (node p1014 (node (node p1020 p1020) p1021)) p1014) (node (node v0 v0) p1020)) (node (node p1014 (node (node p1020 p1020) p1021)) p1014)) (node (node p1014 (node (node p1020 p1020) p1021)) p1014) := c1_intro (node (node p1014 (node (node p1020 p1020) p1021)) p1014) v0 p1020
        rw [op_c1 hy26]
        show v0 = v0
        rfl
    · by_cases hm27 : c2 v1 p1014
      · obtain ⟨p1094, p1095, p1096, p1097, ea27, eb27⟩ := c2_elim hm27
        have e27_0 : (node p1094 (node p1095 (node (node p1096 p1096) (node (node p1094 p1094) (node (node p1095 p1095) p1097))))) = v1 := by grind
        subst e27_0
        have e27_1 : (node p1095 (node (node p1096 p1096) (node (node p1094 p1094) (node (node p1095 p1095) p1097)))) = p1014 := by grind
        subst e27_1
        rw [op_c2 hm6 hm27]
        show v0 = (op (op (op (node p1094 (node p1095 (node (node p1096 p1096) (node (node p1094 p1094) (node (node p1095 p1095) p1097))))) (op (node v0 v0) p1096)) (node p1094 (node p1095 (node (node p1096 p1096) (node (node p1094 p1094) (node (node p1095 p1095) p1097)))))) (node p1094 (node p1095 (node (node p1096 p1096) (node (node p1094 p1094) (node (node p1095 p1095) p1097))))))
        have hn28 : ¬ c1 (node v0 v0) p1096 := by
          intro h
          obtain ⟨p1105, p1106, p1107, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn29 : ¬ c2 (node v0 v0) p1096 := by
          intro h
          obtain ⟨p1108, p1109, p1110, p1111, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn30 : ¬ c3 (node v0 v0) p1096 := by
          intro h
          obtain ⟨p1112, p1113, p1114, p1115, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn31 : ¬ c4 (node v0 v0) p1096 := by
          intro h
          obtain ⟨p1116, p1117, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn28 hn29 hn30 hn31]
        show v0 = (op (op (op (node p1094 (node p1095 (node (node p1096 p1096) (node (node p1094 p1094) (node (node p1095 p1095) p1097))))) (node (node v0 v0) p1096)) (node p1094 (node p1095 (node (node p1096 p1096) (node (node p1094 p1094) (node (node p1095 p1095) p1097)))))) (node p1094 (node p1095 (node (node p1096 p1096) (node (node p1094 p1094) (node (node p1095 p1095) p1097))))))
        have hn32 : ¬ c1 (node p1094 (node p1095 (node (node p1096 p1096) (node (node p1094 p1094) (node (node p1095 p1095) p1097))))) (node (node v0 v0) p1096) := by
          intro h
          obtain ⟨p1118, p1119, p1120, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn33 : ¬ c2 (node p1094 (node p1095 (node (node p1096 p1096) (node (node p1094 p1094) (node (node p1095 p1095) p1097))))) (node (node v0 v0) p1096) := by
          intro h
          obtain ⟨p1121, p1122, p1123, p1124, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn34 : ¬ c3 (node p1094 (node p1095 (node (node p1096 p1096) (node (node p1094 p1094) (node (node p1095 p1095) p1097))))) (node (node v0 v0) p1096) := by
          intro h
          obtain ⟨p1125, p1126, p1127, p1128, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn35 : ¬ c4 (node p1094 (node p1095 (node (node p1096 p1096) (node (node p1094 p1094) (node (node p1095 p1095) p1097))))) (node (node v0 v0) p1096) := by
          intro h
          obtain ⟨p1129, p1130, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn32 hn33 hn34 hn35]
        show v0 = (op (op (node (node p1094 (node p1095 (node (node p1096 p1096) (node (node p1094 p1094) (node (node p1095 p1095) p1097))))) (node (node v0 v0) p1096)) (node p1094 (node p1095 (node (node p1096 p1096) (node (node p1094 p1094) (node (node p1095 p1095) p1097)))))) (node p1094 (node p1095 (node (node p1096 p1096) (node (node p1094 p1094) (node (node p1095 p1095) p1097))))))
        have hn36 : ¬ c1 (node (node p1094 (node p1095 (node (node p1096 p1096) (node (node p1094 p1094) (node (node p1095 p1095) p1097))))) (node (node v0 v0) p1096)) (node p1094 (node p1095 (node (node p1096 p1096) (node (node p1094 p1094) (node (node p1095 p1095) p1097))))) := by
          intro h
          obtain ⟨p1131, p1132, p1133, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn37 : ¬ c2 (node (node p1094 (node p1095 (node (node p1096 p1096) (node (node p1094 p1094) (node (node p1095 p1095) p1097))))) (node (node v0 v0) p1096)) (node p1094 (node p1095 (node (node p1096 p1096) (node (node p1094 p1094) (node (node p1095 p1095) p1097))))) := by
          intro h
          obtain ⟨p1134, p1135, p1136, p1137, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn38 : ¬ c3 (node (node p1094 (node p1095 (node (node p1096 p1096) (node (node p1094 p1094) (node (node p1095 p1095) p1097))))) (node (node v0 v0) p1096)) (node p1094 (node p1095 (node (node p1096 p1096) (node (node p1094 p1094) (node (node p1095 p1095) p1097))))) := by
          intro h
          obtain ⟨p1138, p1139, p1140, p1141, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn39 : ¬ c4 (node (node p1094 (node p1095 (node (node p1096 p1096) (node (node p1094 p1094) (node (node p1095 p1095) p1097))))) (node (node v0 v0) p1096)) (node p1094 (node p1095 (node (node p1096 p1096) (node (node p1094 p1094) (node (node p1095 p1095) p1097))))) := by
          intro h
          obtain ⟨p1142, p1143, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn36 hn37 hn38 hn39]
        show v0 = (op (node (node (node p1094 (node p1095 (node (node p1096 p1096) (node (node p1094 p1094) (node (node p1095 p1095) p1097))))) (node (node v0 v0) p1096)) (node p1094 (node p1095 (node (node p1096 p1096) (node (node p1094 p1094) (node (node p1095 p1095) p1097)))))) (node p1094 (node p1095 (node (node p1096 p1096) (node (node p1094 p1094) (node (node p1095 p1095) p1097))))))
        have hy40 : c1 (node (node (node p1094 (node p1095 (node (node p1096 p1096) (node (node p1094 p1094) (node (node p1095 p1095) p1097))))) (node (node v0 v0) p1096)) (node p1094 (node p1095 (node (node p1096 p1096) (node (node p1094 p1094) (node (node p1095 p1095) p1097)))))) (node p1094 (node p1095 (node (node p1096 p1096) (node (node p1094 p1094) (node (node p1095 p1095) p1097))))) := c1_intro (node p1094 (node p1095 (node (node p1096 p1096) (node (node p1094 p1094) (node (node p1095 p1095) p1097))))) v0 p1096
        rw [op_c1 hy40]
        show v0 = v0
        rfl
      · by_cases hm41 : c3 v1 p1014
        · obtain ⟨p1147, p1148, p1149, p1150, ea41, eb41⟩ := c3_elim hm41
          have e41_0 : (node p1147 (node (node (node (node p1148 p1148) p1149) (node (node p1147 p1147) p1150)) (node (node p1148 p1148) p1149))) = v1 := by grind
          subst e41_0
          have e41_1 : (node (node (node (node p1148 p1148) p1149) (node (node p1147 p1147) p1150)) (node (node p1148 p1148) p1149)) = p1014 := by grind
          subst e41_1
          rw [op_c3 hm6 hm27 hm41]
          show v0 = (op (op (op (node p1147 (node (node (node (node p1148 p1148) p1149) (node (node p1147 p1147) p1150)) (node (node p1148 p1148) p1149))) (op (node v0 v0) p1148)) (node p1147 (node (node (node (node p1148 p1148) p1149) (node (node p1147 p1147) p1150)) (node (node p1148 p1148) p1149)))) (node p1147 (node (node (node (node p1148 p1148) p1149) (node (node p1147 p1147) p1150)) (node (node p1148 p1148) p1149))))
          have hn42 : ¬ c1 (node v0 v0) p1148 := by
            intro h
            obtain ⟨p1162, p1163, p1164, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn43 : ¬ c2 (node v0 v0) p1148 := by
            intro h
            obtain ⟨p1165, p1166, p1167, p1168, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn44 : ¬ c3 (node v0 v0) p1148 := by
            intro h
            obtain ⟨p1169, p1170, p1171, p1172, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn45 : ¬ c4 (node v0 v0) p1148 := by
            intro h
            obtain ⟨p1173, p1174, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn42 hn43 hn44 hn45]
          show v0 = (op (op (op (node p1147 (node (node (node (node p1148 p1148) p1149) (node (node p1147 p1147) p1150)) (node (node p1148 p1148) p1149))) (node (node v0 v0) p1148)) (node p1147 (node (node (node (node p1148 p1148) p1149) (node (node p1147 p1147) p1150)) (node (node p1148 p1148) p1149)))) (node p1147 (node (node (node (node p1148 p1148) p1149) (node (node p1147 p1147) p1150)) (node (node p1148 p1148) p1149))))
          have hn46 : ¬ c1 (node p1147 (node (node (node (node p1148 p1148) p1149) (node (node p1147 p1147) p1150)) (node (node p1148 p1148) p1149))) (node (node v0 v0) p1148) := by
            intro h
            obtain ⟨p1175, p1176, p1177, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn47 : ¬ c2 (node p1147 (node (node (node (node p1148 p1148) p1149) (node (node p1147 p1147) p1150)) (node (node p1148 p1148) p1149))) (node (node v0 v0) p1148) := by
            intro h
            obtain ⟨p1178, p1179, p1180, p1181, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn48 : ¬ c3 (node p1147 (node (node (node (node p1148 p1148) p1149) (node (node p1147 p1147) p1150)) (node (node p1148 p1148) p1149))) (node (node v0 v0) p1148) := by
            intro h
            obtain ⟨p1182, p1183, p1184, p1185, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn49 : ¬ c4 (node p1147 (node (node (node (node p1148 p1148) p1149) (node (node p1147 p1147) p1150)) (node (node p1148 p1148) p1149))) (node (node v0 v0) p1148) := by
            intro h
            obtain ⟨p1186, p1187, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn46 hn47 hn48 hn49]
          show v0 = (op (op (node (node p1147 (node (node (node (node p1148 p1148) p1149) (node (node p1147 p1147) p1150)) (node (node p1148 p1148) p1149))) (node (node v0 v0) p1148)) (node p1147 (node (node (node (node p1148 p1148) p1149) (node (node p1147 p1147) p1150)) (node (node p1148 p1148) p1149)))) (node p1147 (node (node (node (node p1148 p1148) p1149) (node (node p1147 p1147) p1150)) (node (node p1148 p1148) p1149))))
          have hn50 : ¬ c1 (node (node p1147 (node (node (node (node p1148 p1148) p1149) (node (node p1147 p1147) p1150)) (node (node p1148 p1148) p1149))) (node (node v0 v0) p1148)) (node p1147 (node (node (node (node p1148 p1148) p1149) (node (node p1147 p1147) p1150)) (node (node p1148 p1148) p1149))) := by
            intro h
            obtain ⟨p1188, p1189, p1190, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn51 : ¬ c2 (node (node p1147 (node (node (node (node p1148 p1148) p1149) (node (node p1147 p1147) p1150)) (node (node p1148 p1148) p1149))) (node (node v0 v0) p1148)) (node p1147 (node (node (node (node p1148 p1148) p1149) (node (node p1147 p1147) p1150)) (node (node p1148 p1148) p1149))) := by
            intro h
            obtain ⟨p1191, p1192, p1193, p1194, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn52 : ¬ c3 (node (node p1147 (node (node (node (node p1148 p1148) p1149) (node (node p1147 p1147) p1150)) (node (node p1148 p1148) p1149))) (node (node v0 v0) p1148)) (node p1147 (node (node (node (node p1148 p1148) p1149) (node (node p1147 p1147) p1150)) (node (node p1148 p1148) p1149))) := by
            intro h
            obtain ⟨p1195, p1196, p1197, p1198, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn53 : ¬ c4 (node (node p1147 (node (node (node (node p1148 p1148) p1149) (node (node p1147 p1147) p1150)) (node (node p1148 p1148) p1149))) (node (node v0 v0) p1148)) (node p1147 (node (node (node (node p1148 p1148) p1149) (node (node p1147 p1147) p1150)) (node (node p1148 p1148) p1149))) := by
            intro h
            obtain ⟨p1199, p1200, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn50 hn51 hn52 hn53]
          show v0 = (op (node (node (node p1147 (node (node (node (node p1148 p1148) p1149) (node (node p1147 p1147) p1150)) (node (node p1148 p1148) p1149))) (node (node v0 v0) p1148)) (node p1147 (node (node (node (node p1148 p1148) p1149) (node (node p1147 p1147) p1150)) (node (node p1148 p1148) p1149)))) (node p1147 (node (node (node (node p1148 p1148) p1149) (node (node p1147 p1147) p1150)) (node (node p1148 p1148) p1149))))
          have hy54 : c1 (node (node (node p1147 (node (node (node (node p1148 p1148) p1149) (node (node p1147 p1147) p1150)) (node (node p1148 p1148) p1149))) (node (node v0 v0) p1148)) (node p1147 (node (node (node (node p1148 p1148) p1149) (node (node p1147 p1147) p1150)) (node (node p1148 p1148) p1149)))) (node p1147 (node (node (node (node p1148 p1148) p1149) (node (node p1147 p1147) p1150)) (node (node p1148 p1148) p1149))) := c1_intro (node p1147 (node (node (node (node p1148 p1148) p1149) (node (node p1147 p1147) p1150)) (node (node p1148 p1148) p1149))) v0 p1148
          rw [op_c1 hy54]
          show v0 = v0
          rfl
        · by_cases hm55 : c4 v1 p1014
          · obtain ⟨p1204, p1205, ea55, eb55⟩ := c4_elim hm55
            have e55_0 : (node p1204 (node p1204 (node (node (node (node p1204 p1204) p1205) (node (node p1204 p1204) p1205)) (node (node p1204 p1204) p1205)))) = v1 := by grind
            subst e55_0
            have e55_1 : (node p1204 (node (node (node (node p1204 p1204) p1205) (node (node p1204 p1204) p1205)) (node (node p1204 p1204) p1205))) = p1014 := by grind
            subst e55_1
            rw [op_c4 hm6 hm27 hm41 hm55]
            show v0 = (op (op (op (node p1204 (node p1204 (node (node (node (node p1204 p1204) p1205) (node (node p1204 p1204) p1205)) (node (node p1204 p1204) p1205)))) (op (node v0 v0) (node (node p1204 p1204) p1205))) (node p1204 (node p1204 (node (node (node (node p1204 p1204) p1205) (node (node p1204 p1204) p1205)) (node (node p1204 p1204) p1205))))) (node p1204 (node p1204 (node (node (node (node p1204 p1204) p1205) (node (node p1204 p1204) p1205)) (node (node p1204 p1204) p1205)))))
            have hn56 : ¬ c1 (node v0 v0) (node (node p1204 p1204) p1205) := by
              intro h
              obtain ⟨p1219, p1220, p1221, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn57 : ¬ c2 (node v0 v0) (node (node p1204 p1204) p1205) := by
              intro h
              obtain ⟨p1222, p1223, p1224, p1225, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn58 : ¬ c3 (node v0 v0) (node (node p1204 p1204) p1205) := by
              intro h
              obtain ⟨p1226, p1227, p1228, p1229, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn59 : ¬ c4 (node v0 v0) (node (node p1204 p1204) p1205) := by
              intro h
              obtain ⟨p1230, p1231, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn56 hn57 hn58 hn59]
            show v0 = (op (op (op (node p1204 (node p1204 (node (node (node (node p1204 p1204) p1205) (node (node p1204 p1204) p1205)) (node (node p1204 p1204) p1205)))) (node (node v0 v0) (node (node p1204 p1204) p1205))) (node p1204 (node p1204 (node (node (node (node p1204 p1204) p1205) (node (node p1204 p1204) p1205)) (node (node p1204 p1204) p1205))))) (node p1204 (node p1204 (node (node (node (node p1204 p1204) p1205) (node (node p1204 p1204) p1205)) (node (node p1204 p1204) p1205)))))
            have hn60 : ¬ c1 (node p1204 (node p1204 (node (node (node (node p1204 p1204) p1205) (node (node p1204 p1204) p1205)) (node (node p1204 p1204) p1205)))) (node (node v0 v0) (node (node p1204 p1204) p1205)) := by
              intro h
              obtain ⟨p1232, p1233, p1234, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn61 : ¬ c2 (node p1204 (node p1204 (node (node (node (node p1204 p1204) p1205) (node (node p1204 p1204) p1205)) (node (node p1204 p1204) p1205)))) (node (node v0 v0) (node (node p1204 p1204) p1205)) := by
              intro h
              obtain ⟨p1235, p1236, p1237, p1238, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn62 : ¬ c3 (node p1204 (node p1204 (node (node (node (node p1204 p1204) p1205) (node (node p1204 p1204) p1205)) (node (node p1204 p1204) p1205)))) (node (node v0 v0) (node (node p1204 p1204) p1205)) := by
              intro h
              obtain ⟨p1239, p1240, p1241, p1242, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn63 : ¬ c4 (node p1204 (node p1204 (node (node (node (node p1204 p1204) p1205) (node (node p1204 p1204) p1205)) (node (node p1204 p1204) p1205)))) (node (node v0 v0) (node (node p1204 p1204) p1205)) := by
              intro h
              obtain ⟨p1243, p1244, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn60 hn61 hn62 hn63]
            show v0 = (op (op (node (node p1204 (node p1204 (node (node (node (node p1204 p1204) p1205) (node (node p1204 p1204) p1205)) (node (node p1204 p1204) p1205)))) (node (node v0 v0) (node (node p1204 p1204) p1205))) (node p1204 (node p1204 (node (node (node (node p1204 p1204) p1205) (node (node p1204 p1204) p1205)) (node (node p1204 p1204) p1205))))) (node p1204 (node p1204 (node (node (node (node p1204 p1204) p1205) (node (node p1204 p1204) p1205)) (node (node p1204 p1204) p1205)))))
            have hn64 : ¬ c1 (node (node p1204 (node p1204 (node (node (node (node p1204 p1204) p1205) (node (node p1204 p1204) p1205)) (node (node p1204 p1204) p1205)))) (node (node v0 v0) (node (node p1204 p1204) p1205))) (node p1204 (node p1204 (node (node (node (node p1204 p1204) p1205) (node (node p1204 p1204) p1205)) (node (node p1204 p1204) p1205)))) := by
              intro h
              obtain ⟨p1245, p1246, p1247, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn65 : ¬ c2 (node (node p1204 (node p1204 (node (node (node (node p1204 p1204) p1205) (node (node p1204 p1204) p1205)) (node (node p1204 p1204) p1205)))) (node (node v0 v0) (node (node p1204 p1204) p1205))) (node p1204 (node p1204 (node (node (node (node p1204 p1204) p1205) (node (node p1204 p1204) p1205)) (node (node p1204 p1204) p1205)))) := by
              intro h
              obtain ⟨p1248, p1249, p1250, p1251, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn66 : ¬ c3 (node (node p1204 (node p1204 (node (node (node (node p1204 p1204) p1205) (node (node p1204 p1204) p1205)) (node (node p1204 p1204) p1205)))) (node (node v0 v0) (node (node p1204 p1204) p1205))) (node p1204 (node p1204 (node (node (node (node p1204 p1204) p1205) (node (node p1204 p1204) p1205)) (node (node p1204 p1204) p1205)))) := by
              intro h
              obtain ⟨p1252, p1253, p1254, p1255, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn67 : ¬ c4 (node (node p1204 (node p1204 (node (node (node (node p1204 p1204) p1205) (node (node p1204 p1204) p1205)) (node (node p1204 p1204) p1205)))) (node (node v0 v0) (node (node p1204 p1204) p1205))) (node p1204 (node p1204 (node (node (node (node p1204 p1204) p1205) (node (node p1204 p1204) p1205)) (node (node p1204 p1204) p1205)))) := by
              intro h
              obtain ⟨p1256, p1257, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn64 hn65 hn66 hn67]
            show v0 = (op (node (node (node p1204 (node p1204 (node (node (node (node p1204 p1204) p1205) (node (node p1204 p1204) p1205)) (node (node p1204 p1204) p1205)))) (node (node v0 v0) (node (node p1204 p1204) p1205))) (node p1204 (node p1204 (node (node (node (node p1204 p1204) p1205) (node (node p1204 p1204) p1205)) (node (node p1204 p1204) p1205))))) (node p1204 (node p1204 (node (node (node (node p1204 p1204) p1205) (node (node p1204 p1204) p1205)) (node (node p1204 p1204) p1205)))))
            have hy68 : c1 (node (node (node p1204 (node p1204 (node (node (node (node p1204 p1204) p1205) (node (node p1204 p1204) p1205)) (node (node p1204 p1204) p1205)))) (node (node v0 v0) (node (node p1204 p1204) p1205))) (node p1204 (node p1204 (node (node (node (node p1204 p1204) p1205) (node (node p1204 p1204) p1205)) (node (node p1204 p1204) p1205))))) (node p1204 (node p1204 (node (node (node (node p1204 p1204) p1205) (node (node p1204 p1204) p1205)) (node (node p1204 p1204) p1205)))) := c1_intro (node p1204 (node p1204 (node (node (node (node p1204 p1204) p1205) (node (node p1204 p1204) p1205)) (node (node p1204 p1204) p1205)))) v0 (node (node p1204 p1204) p1205)
            rw [op_c1 hy68]
            show v0 = v0
            rfl
          · rw [op_free hm6 hm27 hm41 hm55]
            show v0 = (op (op (op v1 (op (node v0 v0) (node v1 p1014))) v1) v1)
            have hn69 : ¬ c1 (node v0 v0) (node v1 p1014) := by
              intro h
              obtain ⟨p1261, p1262, p1263, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn70 : ¬ c2 (node v0 v0) (node v1 p1014) := by
              intro h
              obtain ⟨p1264, p1265, p1266, p1267, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn71 : ¬ c3 (node v0 v0) (node v1 p1014) := by
              intro h
              obtain ⟨p1268, p1269, p1270, p1271, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn72 : ¬ c4 (node v0 v0) (node v1 p1014) := by
              intro h
              obtain ⟨p1272, p1273, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn69 hn70 hn71 hn72]
            show v0 = (op (op (op v1 (node (node v0 v0) (node v1 p1014))) v1) v1)
            have hn73 : ¬ c1 v1 (node (node v0 v0) (node v1 p1014)) := by
              intro h
              obtain ⟨p1274, p1275, p1276, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn74 : ¬ c2 v1 (node (node v0 v0) (node v1 p1014)) := by
              intro h
              obtain ⟨p1277, p1278, p1279, p1280, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn75 : ¬ c3 v1 (node (node v0 v0) (node v1 p1014)) := by
              intro h
              obtain ⟨p1281, p1282, p1283, p1284, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn76 : ¬ c4 v1 (node (node v0 v0) (node v1 p1014)) := by
              intro h
              obtain ⟨p1285, p1286, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn73 hn74 hn75 hn76]
            show v0 = (op (op (node v1 (node (node v0 v0) (node v1 p1014))) v1) v1)
            have hn77 : ¬ c1 (node v1 (node (node v0 v0) (node v1 p1014))) v1 := by
              intro h
              obtain ⟨p1287, p1288, p1289, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn78 : ¬ c2 (node v1 (node (node v0 v0) (node v1 p1014))) v1 := by
              intro h
              obtain ⟨p1290, p1291, p1292, p1293, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn79 : ¬ c3 (node v1 (node (node v0 v0) (node v1 p1014))) v1 := by
              intro h
              obtain ⟨p1294, p1295, p1296, p1297, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn80 : ¬ c4 (node v1 (node (node v0 v0) (node v1 p1014))) v1 := by
              intro h
              obtain ⟨p1298, p1299, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn77 hn78 hn79 hn80]
            show v0 = (op (node (node v1 (node (node v0 v0) (node v1 p1014))) v1) v1)
            have hy81 : c1 (node (node v1 (node (node v0 v0) (node v1 p1014))) v1) v1 := c1_intro v1 v0 (node v1 p1014)
            rw [op_c1 hy81]
            show v0 = v0
            rfl
  · by_cases hm82 : c2 v2 v0
    · obtain ⟨p1303, p1304, p1305, p1306, ea82, eb82⟩ := c2_elim hm82
      have e82_0 : (node p1304 (node (node p1305 p1305) (node (node p1303 p1303) (node (node p1304 p1304) p1306)))) = v0 := by grind
      subst e82_0
      have e82_1 : (node p1303 (node p1304 (node (node p1305 p1305) (node (node p1303 p1303) (node (node p1304 p1304) p1306))))) = v2 := by grind
      subst e82_1
      rw [op_c2 hm5 hm82]
      show (node p1304 (node (node p1305 p1305) (node (node p1303 p1303) (node (node p1304 p1304) p1306)))) = (op (op (op v1 (op (node (node p1304 (node (node p1305 p1305) (node (node p1303 p1303) (node (node p1304 p1304) p1306)))) (node p1304 (node (node p1305 p1305) (node (node p1303 p1303) (node (node p1304 p1304) p1306))))) (op v1 p1305))) v1) v1)
      by_cases hm83 : c1 v1 p1305
      · obtain ⟨p1314, p1315, p1316, ea83, eb83⟩ := c1_elim hm83
        have e83_0 : (node (node p1305 (node (node p1315 p1315) p1316)) p1305) = v1 := by grind
        subst e83_0
        have e83_1 : p1305 = p1314 := by grind
        subst e83_1
        rw [op_c1 hm83]
        show (node p1304 (node (node p1305 p1305) (node (node p1303 p1303) (node (node p1304 p1304) p1306)))) = (op (op (op (node (node p1305 (node (node p1315 p1315) p1316)) p1305) (op (node (node p1304 (node (node p1305 p1305) (node (node p1303 p1303) (node (node p1304 p1304) p1306)))) (node p1304 (node (node p1305 p1305) (node (node p1303 p1303) (node (node p1304 p1304) p1306))))) p1315)) (node (node p1305 (node (node p1315 p1315) p1316)) p1305)) (node (node p1305 (node (node p1315 p1315) p1316)) p1305))
        have hn84 : ¬ c1 (node (node p1304 (node (node p1305 p1305) (node (node p1303 p1303) (node (node p1304 p1304) p1306)))) (node p1304 (node (node p1305 p1305) (node (node p1303 p1303) (node (node p1304 p1304) p1306))))) p1315 := by
          intro h
          obtain ⟨p1323, p1324, p1325, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn85 : ¬ c2 (node (node p1304 (node (node p1305 p1305) (node (node p1303 p1303) (node (node p1304 p1304) p1306)))) (node p1304 (node (node p1305 p1305) (node (node p1303 p1303) (node (node p1304 p1304) p1306))))) p1315 := by
          intro h
          obtain ⟨p1326, p1327, p1328, p1329, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn86 : ¬ c3 (node (node p1304 (node (node p1305 p1305) (node (node p1303 p1303) (node (node p1304 p1304) p1306)))) (node p1304 (node (node p1305 p1305) (node (node p1303 p1303) (node (node p1304 p1304) p1306))))) p1315 := by
          intro h
          obtain ⟨p1330, p1331, p1332, p1333, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn87 : ¬ c4 (node (node p1304 (node (node p1305 p1305) (node (node p1303 p1303) (node (node p1304 p1304) p1306)))) (node p1304 (node (node p1305 p1305) (node (node p1303 p1303) (node (node p1304 p1304) p1306))))) p1315 := by
          intro h
          obtain ⟨p1334, p1335, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn84 hn85 hn86 hn87]
        show (node p1304 (node (node p1305 p1305) (node (node p1303 p1303) (node (node p1304 p1304) p1306)))) = (op (op (op (node (node p1305 (node (node p1315 p1315) p1316)) p1305) (node (node (node p1304 (node (node p1305 p1305) (node (node p1303 p1303) (node (node p1304 p1304) p1306)))) (node p1304 (node (node p1305 p1305) (node (node p1303 p1303) (node (node p1304 p1304) p1306))))) p1315)) (node (node p1305 (node (node p1315 p1315) p1316)) p1305)) (node (node p1305 (node (node p1315 p1315) p1316)) p1305))
        have hn88 : ¬ c1 (node (node p1305 (node (node p1315 p1315) p1316)) p1305) (node (node (node p1304 (node (node p1305 p1305) (node (node p1303 p1303) (node (node p1304 p1304) p1306)))) (node p1304 (node (node p1305 p1305) (node (node p1303 p1303) (node (node p1304 p1304) p1306))))) p1315) := by
          intro h
          obtain ⟨p1336, p1337, p1338, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn89 : ¬ c2 (node (node p1305 (node (node p1315 p1315) p1316)) p1305) (node (node (node p1304 (node (node p1305 p1305) (node (node p1303 p1303) (node (node p1304 p1304) p1306)))) (node p1304 (node (node p1305 p1305) (node (node p1303 p1303) (node (node p1304 p1304) p1306))))) p1315) := by
          intro h
          obtain ⟨p1339, p1340, p1341, p1342, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn90 : ¬ c3 (node (node p1305 (node (node p1315 p1315) p1316)) p1305) (node (node (node p1304 (node (node p1305 p1305) (node (node p1303 p1303) (node (node p1304 p1304) p1306)))) (node p1304 (node (node p1305 p1305) (node (node p1303 p1303) (node (node p1304 p1304) p1306))))) p1315) := by
          intro h
          obtain ⟨p1343, p1344, p1345, p1346, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn91 : ¬ c4 (node (node p1305 (node (node p1315 p1315) p1316)) p1305) (node (node (node p1304 (node (node p1305 p1305) (node (node p1303 p1303) (node (node p1304 p1304) p1306)))) (node p1304 (node (node p1305 p1305) (node (node p1303 p1303) (node (node p1304 p1304) p1306))))) p1315) := by
          intro h
          obtain ⟨p1347, p1348, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn88 hn89 hn90 hn91]
        show (node p1304 (node (node p1305 p1305) (node (node p1303 p1303) (node (node p1304 p1304) p1306)))) = (op (op (node (node (node p1305 (node (node p1315 p1315) p1316)) p1305) (node (node (node p1304 (node (node p1305 p1305) (node (node p1303 p1303) (node (node p1304 p1304) p1306)))) (node p1304 (node (node p1305 p1305) (node (node p1303 p1303) (node (node p1304 p1304) p1306))))) p1315)) (node (node p1305 (node (node p1315 p1315) p1316)) p1305)) (node (node p1305 (node (node p1315 p1315) p1316)) p1305))
        have hn92 : ¬ c1 (node (node (node p1305 (node (node p1315 p1315) p1316)) p1305) (node (node (node p1304 (node (node p1305 p1305) (node (node p1303 p1303) (node (node p1304 p1304) p1306)))) (node p1304 (node (node p1305 p1305) (node (node p1303 p1303) (node (node p1304 p1304) p1306))))) p1315)) (node (node p1305 (node (node p1315 p1315) p1316)) p1305) := by
          intro h
          obtain ⟨p1349, p1350, p1351, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn93 : ¬ c2 (node (node (node p1305 (node (node p1315 p1315) p1316)) p1305) (node (node (node p1304 (node (node p1305 p1305) (node (node p1303 p1303) (node (node p1304 p1304) p1306)))) (node p1304 (node (node p1305 p1305) (node (node p1303 p1303) (node (node p1304 p1304) p1306))))) p1315)) (node (node p1305 (node (node p1315 p1315) p1316)) p1305) := by
          intro h
          obtain ⟨p1352, p1353, p1354, p1355, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn94 : ¬ c3 (node (node (node p1305 (node (node p1315 p1315) p1316)) p1305) (node (node (node p1304 (node (node p1305 p1305) (node (node p1303 p1303) (node (node p1304 p1304) p1306)))) (node p1304 (node (node p1305 p1305) (node (node p1303 p1303) (node (node p1304 p1304) p1306))))) p1315)) (node (node p1305 (node (node p1315 p1315) p1316)) p1305) := by
          intro h
          obtain ⟨p1356, p1357, p1358, p1359, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn95 : ¬ c4 (node (node (node p1305 (node (node p1315 p1315) p1316)) p1305) (node (node (node p1304 (node (node p1305 p1305) (node (node p1303 p1303) (node (node p1304 p1304) p1306)))) (node p1304 (node (node p1305 p1305) (node (node p1303 p1303) (node (node p1304 p1304) p1306))))) p1315)) (node (node p1305 (node (node p1315 p1315) p1316)) p1305) := by
          intro h
          obtain ⟨p1360, p1361, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn92 hn93 hn94 hn95]
        show (node p1304 (node (node p1305 p1305) (node (node p1303 p1303) (node (node p1304 p1304) p1306)))) = (op (node (node (node (node p1305 (node (node p1315 p1315) p1316)) p1305) (node (node (node p1304 (node (node p1305 p1305) (node (node p1303 p1303) (node (node p1304 p1304) p1306)))) (node p1304 (node (node p1305 p1305) (node (node p1303 p1303) (node (node p1304 p1304) p1306))))) p1315)) (node (node p1305 (node (node p1315 p1315) p1316)) p1305)) (node (node p1305 (node (node p1315 p1315) p1316)) p1305))
        have hy96 : c1 (node (node (node (node p1305 (node (node p1315 p1315) p1316)) p1305) (node (node (node p1304 (node (node p1305 p1305) (node (node p1303 p1303) (node (node p1304 p1304) p1306)))) (node p1304 (node (node p1305 p1305) (node (node p1303 p1303) (node (node p1304 p1304) p1306))))) p1315)) (node (node p1305 (node (node p1315 p1315) p1316)) p1305)) (node (node p1305 (node (node p1315 p1315) p1316)) p1305) := c1_intro (node (node p1305 (node (node p1315 p1315) p1316)) p1305) (node p1304 (node (node p1305 p1305) (node (node p1303 p1303) (node (node p1304 p1304) p1306)))) p1315
        rw [op_c1 hy96]
        show (node p1304 (node (node p1305 p1305) (node (node p1303 p1303) (node (node p1304 p1304) p1306)))) = (node p1304 (node (node p1305 p1305) (node (node p1303 p1303) (node (node p1304 p1304) p1306))))
        rfl
      · by_cases hm97 : c2 v1 p1305
        · obtain ⟨p1365, p1366, p1367, p1368, ea97, eb97⟩ := c2_elim hm97
          have e97_0 : (node p1365 (node p1366 (node (node p1367 p1367) (node (node p1365 p1365) (node (node p1366 p1366) p1368))))) = v1 := by grind
          subst e97_0
          have e97_1 : (node p1366 (node (node p1367 p1367) (node (node p1365 p1365) (node (node p1366 p1366) p1368)))) = p1305 := by grind
          subst e97_1
          rw [op_c2 hm83 hm97]
          show (node p1304 (node (node (node p1366 (node (node p1367 p1367) (node (node p1365 p1365) (node (node p1366 p1366) p1368)))) (node p1366 (node (node p1367 p1367) (node (node p1365 p1365) (node (node p1366 p1366) p1368))))) (node (node p1303 p1303) (node (node p1304 p1304) p1306)))) = (op (op (op (node p1365 (node p1366 (node (node p1367 p1367) (node (node p1365 p1365) (node (node p1366 p1366) p1368))))) (op (node (node p1304 (node (node (node p1366 (node (node p1367 p1367) (node (node p1365 p1365) (node (node p1366 p1366) p1368)))) (node p1366 (node (node p1367 p1367) (node (node p1365 p1365) (node (node p1366 p1366) p1368))))) (node (node p1303 p1303) (node (node p1304 p1304) p1306)))) (node p1304 (node (node (node p1366 (node (node p1367 p1367) (node (node p1365 p1365) (node (node p1366 p1366) p1368)))) (node p1366 (node (node p1367 p1367) (node (node p1365 p1365) (node (node p1366 p1366) p1368))))) (node (node p1303 p1303) (node (node p1304 p1304) p1306))))) p1367)) (node p1365 (node p1366 (node (node p1367 p1367) (node (node p1365 p1365) (node (node p1366 p1366) p1368)))))) (node p1365 (node p1366 (node (node p1367 p1367) (node (node p1365 p1365) (node (node p1366 p1366) p1368))))))
          have hn98 : ¬ c1 (node (node p1304 (node (node (node p1366 (node (node p1367 p1367) (node (node p1365 p1365) (node (node p1366 p1366) p1368)))) (node p1366 (node (node p1367 p1367) (node (node p1365 p1365) (node (node p1366 p1366) p1368))))) (node (node p1303 p1303) (node (node p1304 p1304) p1306)))) (node p1304 (node (node (node p1366 (node (node p1367 p1367) (node (node p1365 p1365) (node (node p1366 p1366) p1368)))) (node p1366 (node (node p1367 p1367) (node (node p1365 p1365) (node (node p1366 p1366) p1368))))) (node (node p1303 p1303) (node (node p1304 p1304) p1306))))) p1367 := by
            intro h
            obtain ⟨p1379, p1380, p1381, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn99 : ¬ c2 (node (node p1304 (node (node (node p1366 (node (node p1367 p1367) (node (node p1365 p1365) (node (node p1366 p1366) p1368)))) (node p1366 (node (node p1367 p1367) (node (node p1365 p1365) (node (node p1366 p1366) p1368))))) (node (node p1303 p1303) (node (node p1304 p1304) p1306)))) (node p1304 (node (node (node p1366 (node (node p1367 p1367) (node (node p1365 p1365) (node (node p1366 p1366) p1368)))) (node p1366 (node (node p1367 p1367) (node (node p1365 p1365) (node (node p1366 p1366) p1368))))) (node (node p1303 p1303) (node (node p1304 p1304) p1306))))) p1367 := by
            intro h
            obtain ⟨p1382, p1383, p1384, p1385, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn100 : ¬ c3 (node (node p1304 (node (node (node p1366 (node (node p1367 p1367) (node (node p1365 p1365) (node (node p1366 p1366) p1368)))) (node p1366 (node (node p1367 p1367) (node (node p1365 p1365) (node (node p1366 p1366) p1368))))) (node (node p1303 p1303) (node (node p1304 p1304) p1306)))) (node p1304 (node (node (node p1366 (node (node p1367 p1367) (node (node p1365 p1365) (node (node p1366 p1366) p1368)))) (node p1366 (node (node p1367 p1367) (node (node p1365 p1365) (node (node p1366 p1366) p1368))))) (node (node p1303 p1303) (node (node p1304 p1304) p1306))))) p1367 := by
            intro h
            obtain ⟨p1386, p1387, p1388, p1389, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn101 : ¬ c4 (node (node p1304 (node (node (node p1366 (node (node p1367 p1367) (node (node p1365 p1365) (node (node p1366 p1366) p1368)))) (node p1366 (node (node p1367 p1367) (node (node p1365 p1365) (node (node p1366 p1366) p1368))))) (node (node p1303 p1303) (node (node p1304 p1304) p1306)))) (node p1304 (node (node (node p1366 (node (node p1367 p1367) (node (node p1365 p1365) (node (node p1366 p1366) p1368)))) (node p1366 (node (node p1367 p1367) (node (node p1365 p1365) (node (node p1366 p1366) p1368))))) (node (node p1303 p1303) (node (node p1304 p1304) p1306))))) p1367 := by
            intro h
            obtain ⟨p1390, p1391, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn98 hn99 hn100 hn101]
          show (node p1304 (node (node (node p1366 (node (node p1367 p1367) (node (node p1365 p1365) (node (node p1366 p1366) p1368)))) (node p1366 (node (node p1367 p1367) (node (node p1365 p1365) (node (node p1366 p1366) p1368))))) (node (node p1303 p1303) (node (node p1304 p1304) p1306)))) = (op (op (op (node p1365 (node p1366 (node (node p1367 p1367) (node (node p1365 p1365) (node (node p1366 p1366) p1368))))) (node (node (node p1304 (node (node (node p1366 (node (node p1367 p1367) (node (node p1365 p1365) (node (node p1366 p1366) p1368)))) (node p1366 (node (node p1367 p1367) (node (node p1365 p1365) (node (node p1366 p1366) p1368))))) (node (node p1303 p1303) (node (node p1304 p1304) p1306)))) (node p1304 (node (node (node p1366 (node (node p1367 p1367) (node (node p1365 p1365) (node (node p1366 p1366) p1368)))) (node p1366 (node (node p1367 p1367) (node (node p1365 p1365) (node (node p1366 p1366) p1368))))) (node (node p1303 p1303) (node (node p1304 p1304) p1306))))) p1367)) (node p1365 (node p1366 (node (node p1367 p1367) (node (node p1365 p1365) (node (node p1366 p1366) p1368)))))) (node p1365 (node p1366 (node (node p1367 p1367) (node (node p1365 p1365) (node (node p1366 p1366) p1368))))))
          have hn102 : ¬ c1 (node p1365 (node p1366 (node (node p1367 p1367) (node (node p1365 p1365) (node (node p1366 p1366) p1368))))) (node (node (node p1304 (node (node (node p1366 (node (node p1367 p1367) (node (node p1365 p1365) (node (node p1366 p1366) p1368)))) (node p1366 (node (node p1367 p1367) (node (node p1365 p1365) (node (node p1366 p1366) p1368))))) (node (node p1303 p1303) (node (node p1304 p1304) p1306)))) (node p1304 (node (node (node p1366 (node (node p1367 p1367) (node (node p1365 p1365) (node (node p1366 p1366) p1368)))) (node p1366 (node (node p1367 p1367) (node (node p1365 p1365) (node (node p1366 p1366) p1368))))) (node (node p1303 p1303) (node (node p1304 p1304) p1306))))) p1367) := by
            intro h
            obtain ⟨p1392, p1393, p1394, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn103 : ¬ c2 (node p1365 (node p1366 (node (node p1367 p1367) (node (node p1365 p1365) (node (node p1366 p1366) p1368))))) (node (node (node p1304 (node (node (node p1366 (node (node p1367 p1367) (node (node p1365 p1365) (node (node p1366 p1366) p1368)))) (node p1366 (node (node p1367 p1367) (node (node p1365 p1365) (node (node p1366 p1366) p1368))))) (node (node p1303 p1303) (node (node p1304 p1304) p1306)))) (node p1304 (node (node (node p1366 (node (node p1367 p1367) (node (node p1365 p1365) (node (node p1366 p1366) p1368)))) (node p1366 (node (node p1367 p1367) (node (node p1365 p1365) (node (node p1366 p1366) p1368))))) (node (node p1303 p1303) (node (node p1304 p1304) p1306))))) p1367) := by
            intro h
            obtain ⟨p1395, p1396, p1397, p1398, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn104 : ¬ c3 (node p1365 (node p1366 (node (node p1367 p1367) (node (node p1365 p1365) (node (node p1366 p1366) p1368))))) (node (node (node p1304 (node (node (node p1366 (node (node p1367 p1367) (node (node p1365 p1365) (node (node p1366 p1366) p1368)))) (node p1366 (node (node p1367 p1367) (node (node p1365 p1365) (node (node p1366 p1366) p1368))))) (node (node p1303 p1303) (node (node p1304 p1304) p1306)))) (node p1304 (node (node (node p1366 (node (node p1367 p1367) (node (node p1365 p1365) (node (node p1366 p1366) p1368)))) (node p1366 (node (node p1367 p1367) (node (node p1365 p1365) (node (node p1366 p1366) p1368))))) (node (node p1303 p1303) (node (node p1304 p1304) p1306))))) p1367) := by
            intro h
            obtain ⟨p1399, p1400, p1401, p1402, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn105 : ¬ c4 (node p1365 (node p1366 (node (node p1367 p1367) (node (node p1365 p1365) (node (node p1366 p1366) p1368))))) (node (node (node p1304 (node (node (node p1366 (node (node p1367 p1367) (node (node p1365 p1365) (node (node p1366 p1366) p1368)))) (node p1366 (node (node p1367 p1367) (node (node p1365 p1365) (node (node p1366 p1366) p1368))))) (node (node p1303 p1303) (node (node p1304 p1304) p1306)))) (node p1304 (node (node (node p1366 (node (node p1367 p1367) (node (node p1365 p1365) (node (node p1366 p1366) p1368)))) (node p1366 (node (node p1367 p1367) (node (node p1365 p1365) (node (node p1366 p1366) p1368))))) (node (node p1303 p1303) (node (node p1304 p1304) p1306))))) p1367) := by
            intro h
            obtain ⟨p1403, p1404, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn102 hn103 hn104 hn105]
          show (node p1304 (node (node (node p1366 (node (node p1367 p1367) (node (node p1365 p1365) (node (node p1366 p1366) p1368)))) (node p1366 (node (node p1367 p1367) (node (node p1365 p1365) (node (node p1366 p1366) p1368))))) (node (node p1303 p1303) (node (node p1304 p1304) p1306)))) = (op (op (node (node p1365 (node p1366 (node (node p1367 p1367) (node (node p1365 p1365) (node (node p1366 p1366) p1368))))) (node (node (node p1304 (node (node (node p1366 (node (node p1367 p1367) (node (node p1365 p1365) (node (node p1366 p1366) p1368)))) (node p1366 (node (node p1367 p1367) (node (node p1365 p1365) (node (node p1366 p1366) p1368))))) (node (node p1303 p1303) (node (node p1304 p1304) p1306)))) (node p1304 (node (node (node p1366 (node (node p1367 p1367) (node (node p1365 p1365) (node (node p1366 p1366) p1368)))) (node p1366 (node (node p1367 p1367) (node (node p1365 p1365) (node (node p1366 p1366) p1368))))) (node (node p1303 p1303) (node (node p1304 p1304) p1306))))) p1367)) (node p1365 (node p1366 (node (node p1367 p1367) (node (node p1365 p1365) (node (node p1366 p1366) p1368)))))) (node p1365 (node p1366 (node (node p1367 p1367) (node (node p1365 p1365) (node (node p1366 p1366) p1368))))))
          have hn106 : ¬ c1 (node (node p1365 (node p1366 (node (node p1367 p1367) (node (node p1365 p1365) (node (node p1366 p1366) p1368))))) (node (node (node p1304 (node (node (node p1366 (node (node p1367 p1367) (node (node p1365 p1365) (node (node p1366 p1366) p1368)))) (node p1366 (node (node p1367 p1367) (node (node p1365 p1365) (node (node p1366 p1366) p1368))))) (node (node p1303 p1303) (node (node p1304 p1304) p1306)))) (node p1304 (node (node (node p1366 (node (node p1367 p1367) (node (node p1365 p1365) (node (node p1366 p1366) p1368)))) (node p1366 (node (node p1367 p1367) (node (node p1365 p1365) (node (node p1366 p1366) p1368))))) (node (node p1303 p1303) (node (node p1304 p1304) p1306))))) p1367)) (node p1365 (node p1366 (node (node p1367 p1367) (node (node p1365 p1365) (node (node p1366 p1366) p1368))))) := by
            intro h
            obtain ⟨p1405, p1406, p1407, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn107 : ¬ c2 (node (node p1365 (node p1366 (node (node p1367 p1367) (node (node p1365 p1365) (node (node p1366 p1366) p1368))))) (node (node (node p1304 (node (node (node p1366 (node (node p1367 p1367) (node (node p1365 p1365) (node (node p1366 p1366) p1368)))) (node p1366 (node (node p1367 p1367) (node (node p1365 p1365) (node (node p1366 p1366) p1368))))) (node (node p1303 p1303) (node (node p1304 p1304) p1306)))) (node p1304 (node (node (node p1366 (node (node p1367 p1367) (node (node p1365 p1365) (node (node p1366 p1366) p1368)))) (node p1366 (node (node p1367 p1367) (node (node p1365 p1365) (node (node p1366 p1366) p1368))))) (node (node p1303 p1303) (node (node p1304 p1304) p1306))))) p1367)) (node p1365 (node p1366 (node (node p1367 p1367) (node (node p1365 p1365) (node (node p1366 p1366) p1368))))) := by
            intro h
            obtain ⟨p1408, p1409, p1410, p1411, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn108 : ¬ c3 (node (node p1365 (node p1366 (node (node p1367 p1367) (node (node p1365 p1365) (node (node p1366 p1366) p1368))))) (node (node (node p1304 (node (node (node p1366 (node (node p1367 p1367) (node (node p1365 p1365) (node (node p1366 p1366) p1368)))) (node p1366 (node (node p1367 p1367) (node (node p1365 p1365) (node (node p1366 p1366) p1368))))) (node (node p1303 p1303) (node (node p1304 p1304) p1306)))) (node p1304 (node (node (node p1366 (node (node p1367 p1367) (node (node p1365 p1365) (node (node p1366 p1366) p1368)))) (node p1366 (node (node p1367 p1367) (node (node p1365 p1365) (node (node p1366 p1366) p1368))))) (node (node p1303 p1303) (node (node p1304 p1304) p1306))))) p1367)) (node p1365 (node p1366 (node (node p1367 p1367) (node (node p1365 p1365) (node (node p1366 p1366) p1368))))) := by
            intro h
            obtain ⟨p1412, p1413, p1414, p1415, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn109 : ¬ c4 (node (node p1365 (node p1366 (node (node p1367 p1367) (node (node p1365 p1365) (node (node p1366 p1366) p1368))))) (node (node (node p1304 (node (node (node p1366 (node (node p1367 p1367) (node (node p1365 p1365) (node (node p1366 p1366) p1368)))) (node p1366 (node (node p1367 p1367) (node (node p1365 p1365) (node (node p1366 p1366) p1368))))) (node (node p1303 p1303) (node (node p1304 p1304) p1306)))) (node p1304 (node (node (node p1366 (node (node p1367 p1367) (node (node p1365 p1365) (node (node p1366 p1366) p1368)))) (node p1366 (node (node p1367 p1367) (node (node p1365 p1365) (node (node p1366 p1366) p1368))))) (node (node p1303 p1303) (node (node p1304 p1304) p1306))))) p1367)) (node p1365 (node p1366 (node (node p1367 p1367) (node (node p1365 p1365) (node (node p1366 p1366) p1368))))) := by
            intro h
            obtain ⟨p1416, p1417, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn106 hn107 hn108 hn109]
          show (node p1304 (node (node (node p1366 (node (node p1367 p1367) (node (node p1365 p1365) (node (node p1366 p1366) p1368)))) (node p1366 (node (node p1367 p1367) (node (node p1365 p1365) (node (node p1366 p1366) p1368))))) (node (node p1303 p1303) (node (node p1304 p1304) p1306)))) = (op (node (node (node p1365 (node p1366 (node (node p1367 p1367) (node (node p1365 p1365) (node (node p1366 p1366) p1368))))) (node (node (node p1304 (node (node (node p1366 (node (node p1367 p1367) (node (node p1365 p1365) (node (node p1366 p1366) p1368)))) (node p1366 (node (node p1367 p1367) (node (node p1365 p1365) (node (node p1366 p1366) p1368))))) (node (node p1303 p1303) (node (node p1304 p1304) p1306)))) (node p1304 (node (node (node p1366 (node (node p1367 p1367) (node (node p1365 p1365) (node (node p1366 p1366) p1368)))) (node p1366 (node (node p1367 p1367) (node (node p1365 p1365) (node (node p1366 p1366) p1368))))) (node (node p1303 p1303) (node (node p1304 p1304) p1306))))) p1367)) (node p1365 (node p1366 (node (node p1367 p1367) (node (node p1365 p1365) (node (node p1366 p1366) p1368)))))) (node p1365 (node p1366 (node (node p1367 p1367) (node (node p1365 p1365) (node (node p1366 p1366) p1368))))))
          have hy110 : c1 (node (node (node p1365 (node p1366 (node (node p1367 p1367) (node (node p1365 p1365) (node (node p1366 p1366) p1368))))) (node (node (node p1304 (node (node (node p1366 (node (node p1367 p1367) (node (node p1365 p1365) (node (node p1366 p1366) p1368)))) (node p1366 (node (node p1367 p1367) (node (node p1365 p1365) (node (node p1366 p1366) p1368))))) (node (node p1303 p1303) (node (node p1304 p1304) p1306)))) (node p1304 (node (node (node p1366 (node (node p1367 p1367) (node (node p1365 p1365) (node (node p1366 p1366) p1368)))) (node p1366 (node (node p1367 p1367) (node (node p1365 p1365) (node (node p1366 p1366) p1368))))) (node (node p1303 p1303) (node (node p1304 p1304) p1306))))) p1367)) (node p1365 (node p1366 (node (node p1367 p1367) (node (node p1365 p1365) (node (node p1366 p1366) p1368)))))) (node p1365 (node p1366 (node (node p1367 p1367) (node (node p1365 p1365) (node (node p1366 p1366) p1368))))) := c1_intro (node p1365 (node p1366 (node (node p1367 p1367) (node (node p1365 p1365) (node (node p1366 p1366) p1368))))) (node p1304 (node (node (node p1366 (node (node p1367 p1367) (node (node p1365 p1365) (node (node p1366 p1366) p1368)))) (node p1366 (node (node p1367 p1367) (node (node p1365 p1365) (node (node p1366 p1366) p1368))))) (node (node p1303 p1303) (node (node p1304 p1304) p1306)))) p1367
          rw [op_c1 hy110]
          show (node p1304 (node (node (node p1366 (node (node p1367 p1367) (node (node p1365 p1365) (node (node p1366 p1366) p1368)))) (node p1366 (node (node p1367 p1367) (node (node p1365 p1365) (node (node p1366 p1366) p1368))))) (node (node p1303 p1303) (node (node p1304 p1304) p1306)))) = (node p1304 (node (node (node p1366 (node (node p1367 p1367) (node (node p1365 p1365) (node (node p1366 p1366) p1368)))) (node p1366 (node (node p1367 p1367) (node (node p1365 p1365) (node (node p1366 p1366) p1368))))) (node (node p1303 p1303) (node (node p1304 p1304) p1306))))
          rfl
        · by_cases hm111 : c3 v1 p1305
          · obtain ⟨p1421, p1422, p1423, p1424, ea111, eb111⟩ := c3_elim hm111
            have e111_0 : (node p1421 (node (node (node (node p1422 p1422) p1423) (node (node p1421 p1421) p1424)) (node (node p1422 p1422) p1423))) = v1 := by grind
            subst e111_0
            have e111_1 : (node (node (node (node p1422 p1422) p1423) (node (node p1421 p1421) p1424)) (node (node p1422 p1422) p1423)) = p1305 := by grind
            subst e111_1
            rw [op_c3 hm83 hm97 hm111]
            show (node p1304 (node (node (node (node (node (node p1422 p1422) p1423) (node (node p1421 p1421) p1424)) (node (node p1422 p1422) p1423)) (node (node (node (node p1422 p1422) p1423) (node (node p1421 p1421) p1424)) (node (node p1422 p1422) p1423))) (node (node p1303 p1303) (node (node p1304 p1304) p1306)))) = (op (op (op (node p1421 (node (node (node (node p1422 p1422) p1423) (node (node p1421 p1421) p1424)) (node (node p1422 p1422) p1423))) (op (node (node p1304 (node (node (node (node (node (node p1422 p1422) p1423) (node (node p1421 p1421) p1424)) (node (node p1422 p1422) p1423)) (node (node (node (node p1422 p1422) p1423) (node (node p1421 p1421) p1424)) (node (node p1422 p1422) p1423))) (node (node p1303 p1303) (node (node p1304 p1304) p1306)))) (node p1304 (node (node (node (node (node (node p1422 p1422) p1423) (node (node p1421 p1421) p1424)) (node (node p1422 p1422) p1423)) (node (node (node (node p1422 p1422) p1423) (node (node p1421 p1421) p1424)) (node (node p1422 p1422) p1423))) (node (node p1303 p1303) (node (node p1304 p1304) p1306))))) p1422)) (node p1421 (node (node (node (node p1422 p1422) p1423) (node (node p1421 p1421) p1424)) (node (node p1422 p1422) p1423)))) (node p1421 (node (node (node (node p1422 p1422) p1423) (node (node p1421 p1421) p1424)) (node (node p1422 p1422) p1423))))
            have hn112 : ¬ c1 (node (node p1304 (node (node (node (node (node (node p1422 p1422) p1423) (node (node p1421 p1421) p1424)) (node (node p1422 p1422) p1423)) (node (node (node (node p1422 p1422) p1423) (node (node p1421 p1421) p1424)) (node (node p1422 p1422) p1423))) (node (node p1303 p1303) (node (node p1304 p1304) p1306)))) (node p1304 (node (node (node (node (node (node p1422 p1422) p1423) (node (node p1421 p1421) p1424)) (node (node p1422 p1422) p1423)) (node (node (node (node p1422 p1422) p1423) (node (node p1421 p1421) p1424)) (node (node p1422 p1422) p1423))) (node (node p1303 p1303) (node (node p1304 p1304) p1306))))) p1422 := by
              intro h
              obtain ⟨p1439, p1440, p1441, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn113 : ¬ c2 (node (node p1304 (node (node (node (node (node (node p1422 p1422) p1423) (node (node p1421 p1421) p1424)) (node (node p1422 p1422) p1423)) (node (node (node (node p1422 p1422) p1423) (node (node p1421 p1421) p1424)) (node (node p1422 p1422) p1423))) (node (node p1303 p1303) (node (node p1304 p1304) p1306)))) (node p1304 (node (node (node (node (node (node p1422 p1422) p1423) (node (node p1421 p1421) p1424)) (node (node p1422 p1422) p1423)) (node (node (node (node p1422 p1422) p1423) (node (node p1421 p1421) p1424)) (node (node p1422 p1422) p1423))) (node (node p1303 p1303) (node (node p1304 p1304) p1306))))) p1422 := by
              intro h
              obtain ⟨p1442, p1443, p1444, p1445, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn114 : ¬ c3 (node (node p1304 (node (node (node (node (node (node p1422 p1422) p1423) (node (node p1421 p1421) p1424)) (node (node p1422 p1422) p1423)) (node (node (node (node p1422 p1422) p1423) (node (node p1421 p1421) p1424)) (node (node p1422 p1422) p1423))) (node (node p1303 p1303) (node (node p1304 p1304) p1306)))) (node p1304 (node (node (node (node (node (node p1422 p1422) p1423) (node (node p1421 p1421) p1424)) (node (node p1422 p1422) p1423)) (node (node (node (node p1422 p1422) p1423) (node (node p1421 p1421) p1424)) (node (node p1422 p1422) p1423))) (node (node p1303 p1303) (node (node p1304 p1304) p1306))))) p1422 := by
              intro h
              obtain ⟨p1446, p1447, p1448, p1449, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn115 : ¬ c4 (node (node p1304 (node (node (node (node (node (node p1422 p1422) p1423) (node (node p1421 p1421) p1424)) (node (node p1422 p1422) p1423)) (node (node (node (node p1422 p1422) p1423) (node (node p1421 p1421) p1424)) (node (node p1422 p1422) p1423))) (node (node p1303 p1303) (node (node p1304 p1304) p1306)))) (node p1304 (node (node (node (node (node (node p1422 p1422) p1423) (node (node p1421 p1421) p1424)) (node (node p1422 p1422) p1423)) (node (node (node (node p1422 p1422) p1423) (node (node p1421 p1421) p1424)) (node (node p1422 p1422) p1423))) (node (node p1303 p1303) (node (node p1304 p1304) p1306))))) p1422 := by
              intro h
              obtain ⟨p1450, p1451, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn112 hn113 hn114 hn115]
            show (node p1304 (node (node (node (node (node (node p1422 p1422) p1423) (node (node p1421 p1421) p1424)) (node (node p1422 p1422) p1423)) (node (node (node (node p1422 p1422) p1423) (node (node p1421 p1421) p1424)) (node (node p1422 p1422) p1423))) (node (node p1303 p1303) (node (node p1304 p1304) p1306)))) = (op (op (op (node p1421 (node (node (node (node p1422 p1422) p1423) (node (node p1421 p1421) p1424)) (node (node p1422 p1422) p1423))) (node (node (node p1304 (node (node (node (node (node (node p1422 p1422) p1423) (node (node p1421 p1421) p1424)) (node (node p1422 p1422) p1423)) (node (node (node (node p1422 p1422) p1423) (node (node p1421 p1421) p1424)) (node (node p1422 p1422) p1423))) (node (node p1303 p1303) (node (node p1304 p1304) p1306)))) (node p1304 (node (node (node (node (node (node p1422 p1422) p1423) (node (node p1421 p1421) p1424)) (node (node p1422 p1422) p1423)) (node (node (node (node p1422 p1422) p1423) (node (node p1421 p1421) p1424)) (node (node p1422 p1422) p1423))) (node (node p1303 p1303) (node (node p1304 p1304) p1306))))) p1422)) (node p1421 (node (node (node (node p1422 p1422) p1423) (node (node p1421 p1421) p1424)) (node (node p1422 p1422) p1423)))) (node p1421 (node (node (node (node p1422 p1422) p1423) (node (node p1421 p1421) p1424)) (node (node p1422 p1422) p1423))))
            have hn116 : ¬ c1 (node p1421 (node (node (node (node p1422 p1422) p1423) (node (node p1421 p1421) p1424)) (node (node p1422 p1422) p1423))) (node (node (node p1304 (node (node (node (node (node (node p1422 p1422) p1423) (node (node p1421 p1421) p1424)) (node (node p1422 p1422) p1423)) (node (node (node (node p1422 p1422) p1423) (node (node p1421 p1421) p1424)) (node (node p1422 p1422) p1423))) (node (node p1303 p1303) (node (node p1304 p1304) p1306)))) (node p1304 (node (node (node (node (node (node p1422 p1422) p1423) (node (node p1421 p1421) p1424)) (node (node p1422 p1422) p1423)) (node (node (node (node p1422 p1422) p1423) (node (node p1421 p1421) p1424)) (node (node p1422 p1422) p1423))) (node (node p1303 p1303) (node (node p1304 p1304) p1306))))) p1422) := by
              intro h
              obtain ⟨p1452, p1453, p1454, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn117 : ¬ c2 (node p1421 (node (node (node (node p1422 p1422) p1423) (node (node p1421 p1421) p1424)) (node (node p1422 p1422) p1423))) (node (node (node p1304 (node (node (node (node (node (node p1422 p1422) p1423) (node (node p1421 p1421) p1424)) (node (node p1422 p1422) p1423)) (node (node (node (node p1422 p1422) p1423) (node (node p1421 p1421) p1424)) (node (node p1422 p1422) p1423))) (node (node p1303 p1303) (node (node p1304 p1304) p1306)))) (node p1304 (node (node (node (node (node (node p1422 p1422) p1423) (node (node p1421 p1421) p1424)) (node (node p1422 p1422) p1423)) (node (node (node (node p1422 p1422) p1423) (node (node p1421 p1421) p1424)) (node (node p1422 p1422) p1423))) (node (node p1303 p1303) (node (node p1304 p1304) p1306))))) p1422) := by
              intro h
              obtain ⟨p1455, p1456, p1457, p1458, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn118 : ¬ c3 (node p1421 (node (node (node (node p1422 p1422) p1423) (node (node p1421 p1421) p1424)) (node (node p1422 p1422) p1423))) (node (node (node p1304 (node (node (node (node (node (node p1422 p1422) p1423) (node (node p1421 p1421) p1424)) (node (node p1422 p1422) p1423)) (node (node (node (node p1422 p1422) p1423) (node (node p1421 p1421) p1424)) (node (node p1422 p1422) p1423))) (node (node p1303 p1303) (node (node p1304 p1304) p1306)))) (node p1304 (node (node (node (node (node (node p1422 p1422) p1423) (node (node p1421 p1421) p1424)) (node (node p1422 p1422) p1423)) (node (node (node (node p1422 p1422) p1423) (node (node p1421 p1421) p1424)) (node (node p1422 p1422) p1423))) (node (node p1303 p1303) (node (node p1304 p1304) p1306))))) p1422) := by
              intro h
              obtain ⟨p1459, p1460, p1461, p1462, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn119 : ¬ c4 (node p1421 (node (node (node (node p1422 p1422) p1423) (node (node p1421 p1421) p1424)) (node (node p1422 p1422) p1423))) (node (node (node p1304 (node (node (node (node (node (node p1422 p1422) p1423) (node (node p1421 p1421) p1424)) (node (node p1422 p1422) p1423)) (node (node (node (node p1422 p1422) p1423) (node (node p1421 p1421) p1424)) (node (node p1422 p1422) p1423))) (node (node p1303 p1303) (node (node p1304 p1304) p1306)))) (node p1304 (node (node (node (node (node (node p1422 p1422) p1423) (node (node p1421 p1421) p1424)) (node (node p1422 p1422) p1423)) (node (node (node (node p1422 p1422) p1423) (node (node p1421 p1421) p1424)) (node (node p1422 p1422) p1423))) (node (node p1303 p1303) (node (node p1304 p1304) p1306))))) p1422) := by
              intro h
              obtain ⟨p1463, p1464, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn116 hn117 hn118 hn119]
            show (node p1304 (node (node (node (node (node (node p1422 p1422) p1423) (node (node p1421 p1421) p1424)) (node (node p1422 p1422) p1423)) (node (node (node (node p1422 p1422) p1423) (node (node p1421 p1421) p1424)) (node (node p1422 p1422) p1423))) (node (node p1303 p1303) (node (node p1304 p1304) p1306)))) = (op (op (node (node p1421 (node (node (node (node p1422 p1422) p1423) (node (node p1421 p1421) p1424)) (node (node p1422 p1422) p1423))) (node (node (node p1304 (node (node (node (node (node (node p1422 p1422) p1423) (node (node p1421 p1421) p1424)) (node (node p1422 p1422) p1423)) (node (node (node (node p1422 p1422) p1423) (node (node p1421 p1421) p1424)) (node (node p1422 p1422) p1423))) (node (node p1303 p1303) (node (node p1304 p1304) p1306)))) (node p1304 (node (node (node (node (node (node p1422 p1422) p1423) (node (node p1421 p1421) p1424)) (node (node p1422 p1422) p1423)) (node (node (node (node p1422 p1422) p1423) (node (node p1421 p1421) p1424)) (node (node p1422 p1422) p1423))) (node (node p1303 p1303) (node (node p1304 p1304) p1306))))) p1422)) (node p1421 (node (node (node (node p1422 p1422) p1423) (node (node p1421 p1421) p1424)) (node (node p1422 p1422) p1423)))) (node p1421 (node (node (node (node p1422 p1422) p1423) (node (node p1421 p1421) p1424)) (node (node p1422 p1422) p1423))))
            have hn120 : ¬ c1 (node (node p1421 (node (node (node (node p1422 p1422) p1423) (node (node p1421 p1421) p1424)) (node (node p1422 p1422) p1423))) (node (node (node p1304 (node (node (node (node (node (node p1422 p1422) p1423) (node (node p1421 p1421) p1424)) (node (node p1422 p1422) p1423)) (node (node (node (node p1422 p1422) p1423) (node (node p1421 p1421) p1424)) (node (node p1422 p1422) p1423))) (node (node p1303 p1303) (node (node p1304 p1304) p1306)))) (node p1304 (node (node (node (node (node (node p1422 p1422) p1423) (node (node p1421 p1421) p1424)) (node (node p1422 p1422) p1423)) (node (node (node (node p1422 p1422) p1423) (node (node p1421 p1421) p1424)) (node (node p1422 p1422) p1423))) (node (node p1303 p1303) (node (node p1304 p1304) p1306))))) p1422)) (node p1421 (node (node (node (node p1422 p1422) p1423) (node (node p1421 p1421) p1424)) (node (node p1422 p1422) p1423))) := by
              intro h
              obtain ⟨p1465, p1466, p1467, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn121 : ¬ c2 (node (node p1421 (node (node (node (node p1422 p1422) p1423) (node (node p1421 p1421) p1424)) (node (node p1422 p1422) p1423))) (node (node (node p1304 (node (node (node (node (node (node p1422 p1422) p1423) (node (node p1421 p1421) p1424)) (node (node p1422 p1422) p1423)) (node (node (node (node p1422 p1422) p1423) (node (node p1421 p1421) p1424)) (node (node p1422 p1422) p1423))) (node (node p1303 p1303) (node (node p1304 p1304) p1306)))) (node p1304 (node (node (node (node (node (node p1422 p1422) p1423) (node (node p1421 p1421) p1424)) (node (node p1422 p1422) p1423)) (node (node (node (node p1422 p1422) p1423) (node (node p1421 p1421) p1424)) (node (node p1422 p1422) p1423))) (node (node p1303 p1303) (node (node p1304 p1304) p1306))))) p1422)) (node p1421 (node (node (node (node p1422 p1422) p1423) (node (node p1421 p1421) p1424)) (node (node p1422 p1422) p1423))) := by
              intro h
              obtain ⟨p1468, p1469, p1470, p1471, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn122 : ¬ c3 (node (node p1421 (node (node (node (node p1422 p1422) p1423) (node (node p1421 p1421) p1424)) (node (node p1422 p1422) p1423))) (node (node (node p1304 (node (node (node (node (node (node p1422 p1422) p1423) (node (node p1421 p1421) p1424)) (node (node p1422 p1422) p1423)) (node (node (node (node p1422 p1422) p1423) (node (node p1421 p1421) p1424)) (node (node p1422 p1422) p1423))) (node (node p1303 p1303) (node (node p1304 p1304) p1306)))) (node p1304 (node (node (node (node (node (node p1422 p1422) p1423) (node (node p1421 p1421) p1424)) (node (node p1422 p1422) p1423)) (node (node (node (node p1422 p1422) p1423) (node (node p1421 p1421) p1424)) (node (node p1422 p1422) p1423))) (node (node p1303 p1303) (node (node p1304 p1304) p1306))))) p1422)) (node p1421 (node (node (node (node p1422 p1422) p1423) (node (node p1421 p1421) p1424)) (node (node p1422 p1422) p1423))) := by
              intro h
              obtain ⟨p1472, p1473, p1474, p1475, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn123 : ¬ c4 (node (node p1421 (node (node (node (node p1422 p1422) p1423) (node (node p1421 p1421) p1424)) (node (node p1422 p1422) p1423))) (node (node (node p1304 (node (node (node (node (node (node p1422 p1422) p1423) (node (node p1421 p1421) p1424)) (node (node p1422 p1422) p1423)) (node (node (node (node p1422 p1422) p1423) (node (node p1421 p1421) p1424)) (node (node p1422 p1422) p1423))) (node (node p1303 p1303) (node (node p1304 p1304) p1306)))) (node p1304 (node (node (node (node (node (node p1422 p1422) p1423) (node (node p1421 p1421) p1424)) (node (node p1422 p1422) p1423)) (node (node (node (node p1422 p1422) p1423) (node (node p1421 p1421) p1424)) (node (node p1422 p1422) p1423))) (node (node p1303 p1303) (node (node p1304 p1304) p1306))))) p1422)) (node p1421 (node (node (node (node p1422 p1422) p1423) (node (node p1421 p1421) p1424)) (node (node p1422 p1422) p1423))) := by
              intro h
              obtain ⟨p1476, p1477, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn120 hn121 hn122 hn123]
            show (node p1304 (node (node (node (node (node (node p1422 p1422) p1423) (node (node p1421 p1421) p1424)) (node (node p1422 p1422) p1423)) (node (node (node (node p1422 p1422) p1423) (node (node p1421 p1421) p1424)) (node (node p1422 p1422) p1423))) (node (node p1303 p1303) (node (node p1304 p1304) p1306)))) = (op (node (node (node p1421 (node (node (node (node p1422 p1422) p1423) (node (node p1421 p1421) p1424)) (node (node p1422 p1422) p1423))) (node (node (node p1304 (node (node (node (node (node (node p1422 p1422) p1423) (node (node p1421 p1421) p1424)) (node (node p1422 p1422) p1423)) (node (node (node (node p1422 p1422) p1423) (node (node p1421 p1421) p1424)) (node (node p1422 p1422) p1423))) (node (node p1303 p1303) (node (node p1304 p1304) p1306)))) (node p1304 (node (node (node (node (node (node p1422 p1422) p1423) (node (node p1421 p1421) p1424)) (node (node p1422 p1422) p1423)) (node (node (node (node p1422 p1422) p1423) (node (node p1421 p1421) p1424)) (node (node p1422 p1422) p1423))) (node (node p1303 p1303) (node (node p1304 p1304) p1306))))) p1422)) (node p1421 (node (node (node (node p1422 p1422) p1423) (node (node p1421 p1421) p1424)) (node (node p1422 p1422) p1423)))) (node p1421 (node (node (node (node p1422 p1422) p1423) (node (node p1421 p1421) p1424)) (node (node p1422 p1422) p1423))))
            have hy124 : c1 (node (node (node p1421 (node (node (node (node p1422 p1422) p1423) (node (node p1421 p1421) p1424)) (node (node p1422 p1422) p1423))) (node (node (node p1304 (node (node (node (node (node (node p1422 p1422) p1423) (node (node p1421 p1421) p1424)) (node (node p1422 p1422) p1423)) (node (node (node (node p1422 p1422) p1423) (node (node p1421 p1421) p1424)) (node (node p1422 p1422) p1423))) (node (node p1303 p1303) (node (node p1304 p1304) p1306)))) (node p1304 (node (node (node (node (node (node p1422 p1422) p1423) (node (node p1421 p1421) p1424)) (node (node p1422 p1422) p1423)) (node (node (node (node p1422 p1422) p1423) (node (node p1421 p1421) p1424)) (node (node p1422 p1422) p1423))) (node (node p1303 p1303) (node (node p1304 p1304) p1306))))) p1422)) (node p1421 (node (node (node (node p1422 p1422) p1423) (node (node p1421 p1421) p1424)) (node (node p1422 p1422) p1423)))) (node p1421 (node (node (node (node p1422 p1422) p1423) (node (node p1421 p1421) p1424)) (node (node p1422 p1422) p1423))) := c1_intro (node p1421 (node (node (node (node p1422 p1422) p1423) (node (node p1421 p1421) p1424)) (node (node p1422 p1422) p1423))) (node p1304 (node (node (node (node (node (node p1422 p1422) p1423) (node (node p1421 p1421) p1424)) (node (node p1422 p1422) p1423)) (node (node (node (node p1422 p1422) p1423) (node (node p1421 p1421) p1424)) (node (node p1422 p1422) p1423))) (node (node p1303 p1303) (node (node p1304 p1304) p1306)))) p1422
            rw [op_c1 hy124]
            show (node p1304 (node (node (node (node (node (node p1422 p1422) p1423) (node (node p1421 p1421) p1424)) (node (node p1422 p1422) p1423)) (node (node (node (node p1422 p1422) p1423) (node (node p1421 p1421) p1424)) (node (node p1422 p1422) p1423))) (node (node p1303 p1303) (node (node p1304 p1304) p1306)))) = (node p1304 (node (node (node (node (node (node p1422 p1422) p1423) (node (node p1421 p1421) p1424)) (node (node p1422 p1422) p1423)) (node (node (node (node p1422 p1422) p1423) (node (node p1421 p1421) p1424)) (node (node p1422 p1422) p1423))) (node (node p1303 p1303) (node (node p1304 p1304) p1306))))
            rfl
          · by_cases hm125 : c4 v1 p1305
            · obtain ⟨p1481, p1482, ea125, eb125⟩ := c4_elim hm125
              have e125_0 : (node p1481 (node p1481 (node (node (node (node p1481 p1481) p1482) (node (node p1481 p1481) p1482)) (node (node p1481 p1481) p1482)))) = v1 := by grind
              subst e125_0
              have e125_1 : (node p1481 (node (node (node (node p1481 p1481) p1482) (node (node p1481 p1481) p1482)) (node (node p1481 p1481) p1482))) = p1305 := by grind
              subst e125_1
              rw [op_c4 hm83 hm97 hm111 hm125]
              show (node p1304 (node (node (node p1481 (node (node (node (node p1481 p1481) p1482) (node (node p1481 p1481) p1482)) (node (node p1481 p1481) p1482))) (node p1481 (node (node (node (node p1481 p1481) p1482) (node (node p1481 p1481) p1482)) (node (node p1481 p1481) p1482)))) (node (node p1303 p1303) (node (node p1304 p1304) p1306)))) = (op (op (op (node p1481 (node p1481 (node (node (node (node p1481 p1481) p1482) (node (node p1481 p1481) p1482)) (node (node p1481 p1481) p1482)))) (op (node (node p1304 (node (node (node p1481 (node (node (node (node p1481 p1481) p1482) (node (node p1481 p1481) p1482)) (node (node p1481 p1481) p1482))) (node p1481 (node (node (node (node p1481 p1481) p1482) (node (node p1481 p1481) p1482)) (node (node p1481 p1481) p1482)))) (node (node p1303 p1303) (node (node p1304 p1304) p1306)))) (node p1304 (node (node (node p1481 (node (node (node (node p1481 p1481) p1482) (node (node p1481 p1481) p1482)) (node (node p1481 p1481) p1482))) (node p1481 (node (node (node (node p1481 p1481) p1482) (node (node p1481 p1481) p1482)) (node (node p1481 p1481) p1482)))) (node (node p1303 p1303) (node (node p1304 p1304) p1306))))) (node (node p1481 p1481) p1482))) (node p1481 (node p1481 (node (node (node (node p1481 p1481) p1482) (node (node p1481 p1481) p1482)) (node (node p1481 p1481) p1482))))) (node p1481 (node p1481 (node (node (node (node p1481 p1481) p1482) (node (node p1481 p1481) p1482)) (node (node p1481 p1481) p1482)))))
              have hn126 : ¬ c1 (node (node p1304 (node (node (node p1481 (node (node (node (node p1481 p1481) p1482) (node (node p1481 p1481) p1482)) (node (node p1481 p1481) p1482))) (node p1481 (node (node (node (node p1481 p1481) p1482) (node (node p1481 p1481) p1482)) (node (node p1481 p1481) p1482)))) (node (node p1303 p1303) (node (node p1304 p1304) p1306)))) (node p1304 (node (node (node p1481 (node (node (node (node p1481 p1481) p1482) (node (node p1481 p1481) p1482)) (node (node p1481 p1481) p1482))) (node p1481 (node (node (node (node p1481 p1481) p1482) (node (node p1481 p1481) p1482)) (node (node p1481 p1481) p1482)))) (node (node p1303 p1303) (node (node p1304 p1304) p1306))))) (node (node p1481 p1481) p1482) := by
                intro h
                obtain ⟨p1499, p1500, p1501, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn127 : ¬ c2 (node (node p1304 (node (node (node p1481 (node (node (node (node p1481 p1481) p1482) (node (node p1481 p1481) p1482)) (node (node p1481 p1481) p1482))) (node p1481 (node (node (node (node p1481 p1481) p1482) (node (node p1481 p1481) p1482)) (node (node p1481 p1481) p1482)))) (node (node p1303 p1303) (node (node p1304 p1304) p1306)))) (node p1304 (node (node (node p1481 (node (node (node (node p1481 p1481) p1482) (node (node p1481 p1481) p1482)) (node (node p1481 p1481) p1482))) (node p1481 (node (node (node (node p1481 p1481) p1482) (node (node p1481 p1481) p1482)) (node (node p1481 p1481) p1482)))) (node (node p1303 p1303) (node (node p1304 p1304) p1306))))) (node (node p1481 p1481) p1482) := by
                intro h
                obtain ⟨p1502, p1503, p1504, p1505, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn128 : ¬ c3 (node (node p1304 (node (node (node p1481 (node (node (node (node p1481 p1481) p1482) (node (node p1481 p1481) p1482)) (node (node p1481 p1481) p1482))) (node p1481 (node (node (node (node p1481 p1481) p1482) (node (node p1481 p1481) p1482)) (node (node p1481 p1481) p1482)))) (node (node p1303 p1303) (node (node p1304 p1304) p1306)))) (node p1304 (node (node (node p1481 (node (node (node (node p1481 p1481) p1482) (node (node p1481 p1481) p1482)) (node (node p1481 p1481) p1482))) (node p1481 (node (node (node (node p1481 p1481) p1482) (node (node p1481 p1481) p1482)) (node (node p1481 p1481) p1482)))) (node (node p1303 p1303) (node (node p1304 p1304) p1306))))) (node (node p1481 p1481) p1482) := by
                intro h
                obtain ⟨p1506, p1507, p1508, p1509, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn129 : ¬ c4 (node (node p1304 (node (node (node p1481 (node (node (node (node p1481 p1481) p1482) (node (node p1481 p1481) p1482)) (node (node p1481 p1481) p1482))) (node p1481 (node (node (node (node p1481 p1481) p1482) (node (node p1481 p1481) p1482)) (node (node p1481 p1481) p1482)))) (node (node p1303 p1303) (node (node p1304 p1304) p1306)))) (node p1304 (node (node (node p1481 (node (node (node (node p1481 p1481) p1482) (node (node p1481 p1481) p1482)) (node (node p1481 p1481) p1482))) (node p1481 (node (node (node (node p1481 p1481) p1482) (node (node p1481 p1481) p1482)) (node (node p1481 p1481) p1482)))) (node (node p1303 p1303) (node (node p1304 p1304) p1306))))) (node (node p1481 p1481) p1482) := by
                intro h
                obtain ⟨p1510, p1511, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn126 hn127 hn128 hn129]
              show (node p1304 (node (node (node p1481 (node (node (node (node p1481 p1481) p1482) (node (node p1481 p1481) p1482)) (node (node p1481 p1481) p1482))) (node p1481 (node (node (node (node p1481 p1481) p1482) (node (node p1481 p1481) p1482)) (node (node p1481 p1481) p1482)))) (node (node p1303 p1303) (node (node p1304 p1304) p1306)))) = (op (op (op (node p1481 (node p1481 (node (node (node (node p1481 p1481) p1482) (node (node p1481 p1481) p1482)) (node (node p1481 p1481) p1482)))) (node (node (node p1304 (node (node (node p1481 (node (node (node (node p1481 p1481) p1482) (node (node p1481 p1481) p1482)) (node (node p1481 p1481) p1482))) (node p1481 (node (node (node (node p1481 p1481) p1482) (node (node p1481 p1481) p1482)) (node (node p1481 p1481) p1482)))) (node (node p1303 p1303) (node (node p1304 p1304) p1306)))) (node p1304 (node (node (node p1481 (node (node (node (node p1481 p1481) p1482) (node (node p1481 p1481) p1482)) (node (node p1481 p1481) p1482))) (node p1481 (node (node (node (node p1481 p1481) p1482) (node (node p1481 p1481) p1482)) (node (node p1481 p1481) p1482)))) (node (node p1303 p1303) (node (node p1304 p1304) p1306))))) (node (node p1481 p1481) p1482))) (node p1481 (node p1481 (node (node (node (node p1481 p1481) p1482) (node (node p1481 p1481) p1482)) (node (node p1481 p1481) p1482))))) (node p1481 (node p1481 (node (node (node (node p1481 p1481) p1482) (node (node p1481 p1481) p1482)) (node (node p1481 p1481) p1482)))))
              have hn130 : ¬ c1 (node p1481 (node p1481 (node (node (node (node p1481 p1481) p1482) (node (node p1481 p1481) p1482)) (node (node p1481 p1481) p1482)))) (node (node (node p1304 (node (node (node p1481 (node (node (node (node p1481 p1481) p1482) (node (node p1481 p1481) p1482)) (node (node p1481 p1481) p1482))) (node p1481 (node (node (node (node p1481 p1481) p1482) (node (node p1481 p1481) p1482)) (node (node p1481 p1481) p1482)))) (node (node p1303 p1303) (node (node p1304 p1304) p1306)))) (node p1304 (node (node (node p1481 (node (node (node (node p1481 p1481) p1482) (node (node p1481 p1481) p1482)) (node (node p1481 p1481) p1482))) (node p1481 (node (node (node (node p1481 p1481) p1482) (node (node p1481 p1481) p1482)) (node (node p1481 p1481) p1482)))) (node (node p1303 p1303) (node (node p1304 p1304) p1306))))) (node (node p1481 p1481) p1482)) := by
                intro h
                obtain ⟨p1512, p1513, p1514, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn131 : ¬ c2 (node p1481 (node p1481 (node (node (node (node p1481 p1481) p1482) (node (node p1481 p1481) p1482)) (node (node p1481 p1481) p1482)))) (node (node (node p1304 (node (node (node p1481 (node (node (node (node p1481 p1481) p1482) (node (node p1481 p1481) p1482)) (node (node p1481 p1481) p1482))) (node p1481 (node (node (node (node p1481 p1481) p1482) (node (node p1481 p1481) p1482)) (node (node p1481 p1481) p1482)))) (node (node p1303 p1303) (node (node p1304 p1304) p1306)))) (node p1304 (node (node (node p1481 (node (node (node (node p1481 p1481) p1482) (node (node p1481 p1481) p1482)) (node (node p1481 p1481) p1482))) (node p1481 (node (node (node (node p1481 p1481) p1482) (node (node p1481 p1481) p1482)) (node (node p1481 p1481) p1482)))) (node (node p1303 p1303) (node (node p1304 p1304) p1306))))) (node (node p1481 p1481) p1482)) := by
                intro h
                obtain ⟨p1515, p1516, p1517, p1518, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn132 : ¬ c3 (node p1481 (node p1481 (node (node (node (node p1481 p1481) p1482) (node (node p1481 p1481) p1482)) (node (node p1481 p1481) p1482)))) (node (node (node p1304 (node (node (node p1481 (node (node (node (node p1481 p1481) p1482) (node (node p1481 p1481) p1482)) (node (node p1481 p1481) p1482))) (node p1481 (node (node (node (node p1481 p1481) p1482) (node (node p1481 p1481) p1482)) (node (node p1481 p1481) p1482)))) (node (node p1303 p1303) (node (node p1304 p1304) p1306)))) (node p1304 (node (node (node p1481 (node (node (node (node p1481 p1481) p1482) (node (node p1481 p1481) p1482)) (node (node p1481 p1481) p1482))) (node p1481 (node (node (node (node p1481 p1481) p1482) (node (node p1481 p1481) p1482)) (node (node p1481 p1481) p1482)))) (node (node p1303 p1303) (node (node p1304 p1304) p1306))))) (node (node p1481 p1481) p1482)) := by
                intro h
                obtain ⟨p1519, p1520, p1521, p1522, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn133 : ¬ c4 (node p1481 (node p1481 (node (node (node (node p1481 p1481) p1482) (node (node p1481 p1481) p1482)) (node (node p1481 p1481) p1482)))) (node (node (node p1304 (node (node (node p1481 (node (node (node (node p1481 p1481) p1482) (node (node p1481 p1481) p1482)) (node (node p1481 p1481) p1482))) (node p1481 (node (node (node (node p1481 p1481) p1482) (node (node p1481 p1481) p1482)) (node (node p1481 p1481) p1482)))) (node (node p1303 p1303) (node (node p1304 p1304) p1306)))) (node p1304 (node (node (node p1481 (node (node (node (node p1481 p1481) p1482) (node (node p1481 p1481) p1482)) (node (node p1481 p1481) p1482))) (node p1481 (node (node (node (node p1481 p1481) p1482) (node (node p1481 p1481) p1482)) (node (node p1481 p1481) p1482)))) (node (node p1303 p1303) (node (node p1304 p1304) p1306))))) (node (node p1481 p1481) p1482)) := by
                intro h
                obtain ⟨p1523, p1524, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn130 hn131 hn132 hn133]
              show (node p1304 (node (node (node p1481 (node (node (node (node p1481 p1481) p1482) (node (node p1481 p1481) p1482)) (node (node p1481 p1481) p1482))) (node p1481 (node (node (node (node p1481 p1481) p1482) (node (node p1481 p1481) p1482)) (node (node p1481 p1481) p1482)))) (node (node p1303 p1303) (node (node p1304 p1304) p1306)))) = (op (op (node (node p1481 (node p1481 (node (node (node (node p1481 p1481) p1482) (node (node p1481 p1481) p1482)) (node (node p1481 p1481) p1482)))) (node (node (node p1304 (node (node (node p1481 (node (node (node (node p1481 p1481) p1482) (node (node p1481 p1481) p1482)) (node (node p1481 p1481) p1482))) (node p1481 (node (node (node (node p1481 p1481) p1482) (node (node p1481 p1481) p1482)) (node (node p1481 p1481) p1482)))) (node (node p1303 p1303) (node (node p1304 p1304) p1306)))) (node p1304 (node (node (node p1481 (node (node (node (node p1481 p1481) p1482) (node (node p1481 p1481) p1482)) (node (node p1481 p1481) p1482))) (node p1481 (node (node (node (node p1481 p1481) p1482) (node (node p1481 p1481) p1482)) (node (node p1481 p1481) p1482)))) (node (node p1303 p1303) (node (node p1304 p1304) p1306))))) (node (node p1481 p1481) p1482))) (node p1481 (node p1481 (node (node (node (node p1481 p1481) p1482) (node (node p1481 p1481) p1482)) (node (node p1481 p1481) p1482))))) (node p1481 (node p1481 (node (node (node (node p1481 p1481) p1482) (node (node p1481 p1481) p1482)) (node (node p1481 p1481) p1482)))))
              have hn134 : ¬ c1 (node (node p1481 (node p1481 (node (node (node (node p1481 p1481) p1482) (node (node p1481 p1481) p1482)) (node (node p1481 p1481) p1482)))) (node (node (node p1304 (node (node (node p1481 (node (node (node (node p1481 p1481) p1482) (node (node p1481 p1481) p1482)) (node (node p1481 p1481) p1482))) (node p1481 (node (node (node (node p1481 p1481) p1482) (node (node p1481 p1481) p1482)) (node (node p1481 p1481) p1482)))) (node (node p1303 p1303) (node (node p1304 p1304) p1306)))) (node p1304 (node (node (node p1481 (node (node (node (node p1481 p1481) p1482) (node (node p1481 p1481) p1482)) (node (node p1481 p1481) p1482))) (node p1481 (node (node (node (node p1481 p1481) p1482) (node (node p1481 p1481) p1482)) (node (node p1481 p1481) p1482)))) (node (node p1303 p1303) (node (node p1304 p1304) p1306))))) (node (node p1481 p1481) p1482))) (node p1481 (node p1481 (node (node (node (node p1481 p1481) p1482) (node (node p1481 p1481) p1482)) (node (node p1481 p1481) p1482)))) := by
                intro h
                obtain ⟨p1525, p1526, p1527, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn135 : ¬ c2 (node (node p1481 (node p1481 (node (node (node (node p1481 p1481) p1482) (node (node p1481 p1481) p1482)) (node (node p1481 p1481) p1482)))) (node (node (node p1304 (node (node (node p1481 (node (node (node (node p1481 p1481) p1482) (node (node p1481 p1481) p1482)) (node (node p1481 p1481) p1482))) (node p1481 (node (node (node (node p1481 p1481) p1482) (node (node p1481 p1481) p1482)) (node (node p1481 p1481) p1482)))) (node (node p1303 p1303) (node (node p1304 p1304) p1306)))) (node p1304 (node (node (node p1481 (node (node (node (node p1481 p1481) p1482) (node (node p1481 p1481) p1482)) (node (node p1481 p1481) p1482))) (node p1481 (node (node (node (node p1481 p1481) p1482) (node (node p1481 p1481) p1482)) (node (node p1481 p1481) p1482)))) (node (node p1303 p1303) (node (node p1304 p1304) p1306))))) (node (node p1481 p1481) p1482))) (node p1481 (node p1481 (node (node (node (node p1481 p1481) p1482) (node (node p1481 p1481) p1482)) (node (node p1481 p1481) p1482)))) := by
                intro h
                obtain ⟨p1528, p1529, p1530, p1531, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn136 : ¬ c3 (node (node p1481 (node p1481 (node (node (node (node p1481 p1481) p1482) (node (node p1481 p1481) p1482)) (node (node p1481 p1481) p1482)))) (node (node (node p1304 (node (node (node p1481 (node (node (node (node p1481 p1481) p1482) (node (node p1481 p1481) p1482)) (node (node p1481 p1481) p1482))) (node p1481 (node (node (node (node p1481 p1481) p1482) (node (node p1481 p1481) p1482)) (node (node p1481 p1481) p1482)))) (node (node p1303 p1303) (node (node p1304 p1304) p1306)))) (node p1304 (node (node (node p1481 (node (node (node (node p1481 p1481) p1482) (node (node p1481 p1481) p1482)) (node (node p1481 p1481) p1482))) (node p1481 (node (node (node (node p1481 p1481) p1482) (node (node p1481 p1481) p1482)) (node (node p1481 p1481) p1482)))) (node (node p1303 p1303) (node (node p1304 p1304) p1306))))) (node (node p1481 p1481) p1482))) (node p1481 (node p1481 (node (node (node (node p1481 p1481) p1482) (node (node p1481 p1481) p1482)) (node (node p1481 p1481) p1482)))) := by
                intro h
                obtain ⟨p1532, p1533, p1534, p1535, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn137 : ¬ c4 (node (node p1481 (node p1481 (node (node (node (node p1481 p1481) p1482) (node (node p1481 p1481) p1482)) (node (node p1481 p1481) p1482)))) (node (node (node p1304 (node (node (node p1481 (node (node (node (node p1481 p1481) p1482) (node (node p1481 p1481) p1482)) (node (node p1481 p1481) p1482))) (node p1481 (node (node (node (node p1481 p1481) p1482) (node (node p1481 p1481) p1482)) (node (node p1481 p1481) p1482)))) (node (node p1303 p1303) (node (node p1304 p1304) p1306)))) (node p1304 (node (node (node p1481 (node (node (node (node p1481 p1481) p1482) (node (node p1481 p1481) p1482)) (node (node p1481 p1481) p1482))) (node p1481 (node (node (node (node p1481 p1481) p1482) (node (node p1481 p1481) p1482)) (node (node p1481 p1481) p1482)))) (node (node p1303 p1303) (node (node p1304 p1304) p1306))))) (node (node p1481 p1481) p1482))) (node p1481 (node p1481 (node (node (node (node p1481 p1481) p1482) (node (node p1481 p1481) p1482)) (node (node p1481 p1481) p1482)))) := by
                intro h
                obtain ⟨p1536, p1537, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn134 hn135 hn136 hn137]
              show (node p1304 (node (node (node p1481 (node (node (node (node p1481 p1481) p1482) (node (node p1481 p1481) p1482)) (node (node p1481 p1481) p1482))) (node p1481 (node (node (node (node p1481 p1481) p1482) (node (node p1481 p1481) p1482)) (node (node p1481 p1481) p1482)))) (node (node p1303 p1303) (node (node p1304 p1304) p1306)))) = (op (node (node (node p1481 (node p1481 (node (node (node (node p1481 p1481) p1482) (node (node p1481 p1481) p1482)) (node (node p1481 p1481) p1482)))) (node (node (node p1304 (node (node (node p1481 (node (node (node (node p1481 p1481) p1482) (node (node p1481 p1481) p1482)) (node (node p1481 p1481) p1482))) (node p1481 (node (node (node (node p1481 p1481) p1482) (node (node p1481 p1481) p1482)) (node (node p1481 p1481) p1482)))) (node (node p1303 p1303) (node (node p1304 p1304) p1306)))) (node p1304 (node (node (node p1481 (node (node (node (node p1481 p1481) p1482) (node (node p1481 p1481) p1482)) (node (node p1481 p1481) p1482))) (node p1481 (node (node (node (node p1481 p1481) p1482) (node (node p1481 p1481) p1482)) (node (node p1481 p1481) p1482)))) (node (node p1303 p1303) (node (node p1304 p1304) p1306))))) (node (node p1481 p1481) p1482))) (node p1481 (node p1481 (node (node (node (node p1481 p1481) p1482) (node (node p1481 p1481) p1482)) (node (node p1481 p1481) p1482))))) (node p1481 (node p1481 (node (node (node (node p1481 p1481) p1482) (node (node p1481 p1481) p1482)) (node (node p1481 p1481) p1482)))))
              have hy138 : c1 (node (node (node p1481 (node p1481 (node (node (node (node p1481 p1481) p1482) (node (node p1481 p1481) p1482)) (node (node p1481 p1481) p1482)))) (node (node (node p1304 (node (node (node p1481 (node (node (node (node p1481 p1481) p1482) (node (node p1481 p1481) p1482)) (node (node p1481 p1481) p1482))) (node p1481 (node (node (node (node p1481 p1481) p1482) (node (node p1481 p1481) p1482)) (node (node p1481 p1481) p1482)))) (node (node p1303 p1303) (node (node p1304 p1304) p1306)))) (node p1304 (node (node (node p1481 (node (node (node (node p1481 p1481) p1482) (node (node p1481 p1481) p1482)) (node (node p1481 p1481) p1482))) (node p1481 (node (node (node (node p1481 p1481) p1482) (node (node p1481 p1481) p1482)) (node (node p1481 p1481) p1482)))) (node (node p1303 p1303) (node (node p1304 p1304) p1306))))) (node (node p1481 p1481) p1482))) (node p1481 (node p1481 (node (node (node (node p1481 p1481) p1482) (node (node p1481 p1481) p1482)) (node (node p1481 p1481) p1482))))) (node p1481 (node p1481 (node (node (node (node p1481 p1481) p1482) (node (node p1481 p1481) p1482)) (node (node p1481 p1481) p1482)))) := c1_intro (node p1481 (node p1481 (node (node (node (node p1481 p1481) p1482) (node (node p1481 p1481) p1482)) (node (node p1481 p1481) p1482)))) (node p1304 (node (node (node p1481 (node (node (node (node p1481 p1481) p1482) (node (node p1481 p1481) p1482)) (node (node p1481 p1481) p1482))) (node p1481 (node (node (node (node p1481 p1481) p1482) (node (node p1481 p1481) p1482)) (node (node p1481 p1481) p1482)))) (node (node p1303 p1303) (node (node p1304 p1304) p1306)))) (node (node p1481 p1481) p1482)
              rw [op_c1 hy138]
              show (node p1304 (node (node (node p1481 (node (node (node (node p1481 p1481) p1482) (node (node p1481 p1481) p1482)) (node (node p1481 p1481) p1482))) (node p1481 (node (node (node (node p1481 p1481) p1482) (node (node p1481 p1481) p1482)) (node (node p1481 p1481) p1482)))) (node (node p1303 p1303) (node (node p1304 p1304) p1306)))) = (node p1304 (node (node (node p1481 (node (node (node (node p1481 p1481) p1482) (node (node p1481 p1481) p1482)) (node (node p1481 p1481) p1482))) (node p1481 (node (node (node (node p1481 p1481) p1482) (node (node p1481 p1481) p1482)) (node (node p1481 p1481) p1482)))) (node (node p1303 p1303) (node (node p1304 p1304) p1306))))
              rfl
            · rw [op_free hm83 hm97 hm111 hm125]
              show (node p1304 (node (node p1305 p1305) (node (node p1303 p1303) (node (node p1304 p1304) p1306)))) = (op (op (op v1 (op (node (node p1304 (node (node p1305 p1305) (node (node p1303 p1303) (node (node p1304 p1304) p1306)))) (node p1304 (node (node p1305 p1305) (node (node p1303 p1303) (node (node p1304 p1304) p1306))))) (node v1 p1305))) v1) v1)
              have hn139 : ¬ c1 (node (node p1304 (node (node p1305 p1305) (node (node p1303 p1303) (node (node p1304 p1304) p1306)))) (node p1304 (node (node p1305 p1305) (node (node p1303 p1303) (node (node p1304 p1304) p1306))))) (node v1 p1305) := by
                intro h
                obtain ⟨p1541, p1542, p1543, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn140 : ¬ c2 (node (node p1304 (node (node p1305 p1305) (node (node p1303 p1303) (node (node p1304 p1304) p1306)))) (node p1304 (node (node p1305 p1305) (node (node p1303 p1303) (node (node p1304 p1304) p1306))))) (node v1 p1305) := by
                intro h
                obtain ⟨p1544, p1545, p1546, p1547, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn141 : ¬ c3 (node (node p1304 (node (node p1305 p1305) (node (node p1303 p1303) (node (node p1304 p1304) p1306)))) (node p1304 (node (node p1305 p1305) (node (node p1303 p1303) (node (node p1304 p1304) p1306))))) (node v1 p1305) := by
                intro h
                obtain ⟨p1548, p1549, p1550, p1551, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn142 : ¬ c4 (node (node p1304 (node (node p1305 p1305) (node (node p1303 p1303) (node (node p1304 p1304) p1306)))) (node p1304 (node (node p1305 p1305) (node (node p1303 p1303) (node (node p1304 p1304) p1306))))) (node v1 p1305) := by
                intro h
                obtain ⟨p1552, p1553, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn139 hn140 hn141 hn142]
              show (node p1304 (node (node p1305 p1305) (node (node p1303 p1303) (node (node p1304 p1304) p1306)))) = (op (op (op v1 (node (node (node p1304 (node (node p1305 p1305) (node (node p1303 p1303) (node (node p1304 p1304) p1306)))) (node p1304 (node (node p1305 p1305) (node (node p1303 p1303) (node (node p1304 p1304) p1306))))) (node v1 p1305))) v1) v1)
              have hn143 : ¬ c1 v1 (node (node (node p1304 (node (node p1305 p1305) (node (node p1303 p1303) (node (node p1304 p1304) p1306)))) (node p1304 (node (node p1305 p1305) (node (node p1303 p1303) (node (node p1304 p1304) p1306))))) (node v1 p1305)) := by
                intro h
                obtain ⟨p1554, p1555, p1556, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn144 : ¬ c2 v1 (node (node (node p1304 (node (node p1305 p1305) (node (node p1303 p1303) (node (node p1304 p1304) p1306)))) (node p1304 (node (node p1305 p1305) (node (node p1303 p1303) (node (node p1304 p1304) p1306))))) (node v1 p1305)) := by
                intro h
                obtain ⟨p1557, p1558, p1559, p1560, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn145 : ¬ c3 v1 (node (node (node p1304 (node (node p1305 p1305) (node (node p1303 p1303) (node (node p1304 p1304) p1306)))) (node p1304 (node (node p1305 p1305) (node (node p1303 p1303) (node (node p1304 p1304) p1306))))) (node v1 p1305)) := by
                intro h
                obtain ⟨p1561, p1562, p1563, p1564, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn146 : ¬ c4 v1 (node (node (node p1304 (node (node p1305 p1305) (node (node p1303 p1303) (node (node p1304 p1304) p1306)))) (node p1304 (node (node p1305 p1305) (node (node p1303 p1303) (node (node p1304 p1304) p1306))))) (node v1 p1305)) := by
                intro h
                obtain ⟨p1565, p1566, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn143 hn144 hn145 hn146]
              show (node p1304 (node (node p1305 p1305) (node (node p1303 p1303) (node (node p1304 p1304) p1306)))) = (op (op (node v1 (node (node (node p1304 (node (node p1305 p1305) (node (node p1303 p1303) (node (node p1304 p1304) p1306)))) (node p1304 (node (node p1305 p1305) (node (node p1303 p1303) (node (node p1304 p1304) p1306))))) (node v1 p1305))) v1) v1)
              have hn147 : ¬ c1 (node v1 (node (node (node p1304 (node (node p1305 p1305) (node (node p1303 p1303) (node (node p1304 p1304) p1306)))) (node p1304 (node (node p1305 p1305) (node (node p1303 p1303) (node (node p1304 p1304) p1306))))) (node v1 p1305))) v1 := by
                intro h
                obtain ⟨p1567, p1568, p1569, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn148 : ¬ c2 (node v1 (node (node (node p1304 (node (node p1305 p1305) (node (node p1303 p1303) (node (node p1304 p1304) p1306)))) (node p1304 (node (node p1305 p1305) (node (node p1303 p1303) (node (node p1304 p1304) p1306))))) (node v1 p1305))) v1 := by
                intro h
                obtain ⟨p1570, p1571, p1572, p1573, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn149 : ¬ c3 (node v1 (node (node (node p1304 (node (node p1305 p1305) (node (node p1303 p1303) (node (node p1304 p1304) p1306)))) (node p1304 (node (node p1305 p1305) (node (node p1303 p1303) (node (node p1304 p1304) p1306))))) (node v1 p1305))) v1 := by
                intro h
                obtain ⟨p1574, p1575, p1576, p1577, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn150 : ¬ c4 (node v1 (node (node (node p1304 (node (node p1305 p1305) (node (node p1303 p1303) (node (node p1304 p1304) p1306)))) (node p1304 (node (node p1305 p1305) (node (node p1303 p1303) (node (node p1304 p1304) p1306))))) (node v1 p1305))) v1 := by
                intro h
                obtain ⟨p1578, p1579, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn147 hn148 hn149 hn150]
              show (node p1304 (node (node p1305 p1305) (node (node p1303 p1303) (node (node p1304 p1304) p1306)))) = (op (node (node v1 (node (node (node p1304 (node (node p1305 p1305) (node (node p1303 p1303) (node (node p1304 p1304) p1306)))) (node p1304 (node (node p1305 p1305) (node (node p1303 p1303) (node (node p1304 p1304) p1306))))) (node v1 p1305))) v1) v1)
              have hy151 : c1 (node (node v1 (node (node (node p1304 (node (node p1305 p1305) (node (node p1303 p1303) (node (node p1304 p1304) p1306)))) (node p1304 (node (node p1305 p1305) (node (node p1303 p1303) (node (node p1304 p1304) p1306))))) (node v1 p1305))) v1) v1 := c1_intro v1 (node p1304 (node (node p1305 p1305) (node (node p1303 p1303) (node (node p1304 p1304) p1306)))) (node v1 p1305)
              rw [op_c1 hy151]
              show (node p1304 (node (node p1305 p1305) (node (node p1303 p1303) (node (node p1304 p1304) p1306)))) = (node p1304 (node (node p1305 p1305) (node (node p1303 p1303) (node (node p1304 p1304) p1306))))
              rfl
    · by_cases hm152 : c3 v2 v0
      · obtain ⟨p1583, p1584, p1585, p1586, ea152, eb152⟩ := c3_elim hm152
        have e152_0 : (node (node (node (node p1584 p1584) p1585) (node (node p1583 p1583) p1586)) (node (node p1584 p1584) p1585)) = v0 := by grind
        subst e152_0
        have e152_1 : (node p1583 (node (node (node (node p1584 p1584) p1585) (node (node p1583 p1583) p1586)) (node (node p1584 p1584) p1585))) = v2 := by grind
        subst e152_1
        rw [op_c3 hm5 hm82 hm152]
        show (node (node (node (node p1584 p1584) p1585) (node (node p1583 p1583) p1586)) (node (node p1584 p1584) p1585)) = (op (op (op v1 (op (node (node (node (node (node p1584 p1584) p1585) (node (node p1583 p1583) p1586)) (node (node p1584 p1584) p1585)) (node (node (node (node p1584 p1584) p1585) (node (node p1583 p1583) p1586)) (node (node p1584 p1584) p1585))) (op v1 p1584))) v1) v1)
        by_cases hm153 : c1 v1 p1584
        · obtain ⟨p1598, p1599, p1600, ea153, eb153⟩ := c1_elim hm153
          have e153_0 : (node (node p1584 (node (node p1599 p1599) p1600)) p1584) = v1 := by grind
          subst e153_0
          have e153_1 : p1584 = p1598 := by grind
          subst e153_1
          rw [op_c1 hm153]
          show (node (node (node (node p1584 p1584) p1585) (node (node p1583 p1583) p1586)) (node (node p1584 p1584) p1585)) = (op (op (op (node (node p1584 (node (node p1599 p1599) p1600)) p1584) (op (node (node (node (node (node p1584 p1584) p1585) (node (node p1583 p1583) p1586)) (node (node p1584 p1584) p1585)) (node (node (node (node p1584 p1584) p1585) (node (node p1583 p1583) p1586)) (node (node p1584 p1584) p1585))) p1599)) (node (node p1584 (node (node p1599 p1599) p1600)) p1584)) (node (node p1584 (node (node p1599 p1599) p1600)) p1584))
          have hn154 : ¬ c1 (node (node (node (node (node p1584 p1584) p1585) (node (node p1583 p1583) p1586)) (node (node p1584 p1584) p1585)) (node (node (node (node p1584 p1584) p1585) (node (node p1583 p1583) p1586)) (node (node p1584 p1584) p1585))) p1599 := by
            intro h
            obtain ⟨p1611, p1612, p1613, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn155 : ¬ c2 (node (node (node (node (node p1584 p1584) p1585) (node (node p1583 p1583) p1586)) (node (node p1584 p1584) p1585)) (node (node (node (node p1584 p1584) p1585) (node (node p1583 p1583) p1586)) (node (node p1584 p1584) p1585))) p1599 := by
            intro h
            obtain ⟨p1614, p1615, p1616, p1617, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn156 : ¬ c3 (node (node (node (node (node p1584 p1584) p1585) (node (node p1583 p1583) p1586)) (node (node p1584 p1584) p1585)) (node (node (node (node p1584 p1584) p1585) (node (node p1583 p1583) p1586)) (node (node p1584 p1584) p1585))) p1599 := by
            intro h
            obtain ⟨p1618, p1619, p1620, p1621, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn157 : ¬ c4 (node (node (node (node (node p1584 p1584) p1585) (node (node p1583 p1583) p1586)) (node (node p1584 p1584) p1585)) (node (node (node (node p1584 p1584) p1585) (node (node p1583 p1583) p1586)) (node (node p1584 p1584) p1585))) p1599 := by
            intro h
            obtain ⟨p1622, p1623, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn154 hn155 hn156 hn157]
          show (node (node (node (node p1584 p1584) p1585) (node (node p1583 p1583) p1586)) (node (node p1584 p1584) p1585)) = (op (op (op (node (node p1584 (node (node p1599 p1599) p1600)) p1584) (node (node (node (node (node (node p1584 p1584) p1585) (node (node p1583 p1583) p1586)) (node (node p1584 p1584) p1585)) (node (node (node (node p1584 p1584) p1585) (node (node p1583 p1583) p1586)) (node (node p1584 p1584) p1585))) p1599)) (node (node p1584 (node (node p1599 p1599) p1600)) p1584)) (node (node p1584 (node (node p1599 p1599) p1600)) p1584))
          have hn158 : ¬ c1 (node (node p1584 (node (node p1599 p1599) p1600)) p1584) (node (node (node (node (node (node p1584 p1584) p1585) (node (node p1583 p1583) p1586)) (node (node p1584 p1584) p1585)) (node (node (node (node p1584 p1584) p1585) (node (node p1583 p1583) p1586)) (node (node p1584 p1584) p1585))) p1599) := by
            intro h
            obtain ⟨p1624, p1625, p1626, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn159 : ¬ c2 (node (node p1584 (node (node p1599 p1599) p1600)) p1584) (node (node (node (node (node (node p1584 p1584) p1585) (node (node p1583 p1583) p1586)) (node (node p1584 p1584) p1585)) (node (node (node (node p1584 p1584) p1585) (node (node p1583 p1583) p1586)) (node (node p1584 p1584) p1585))) p1599) := by
            intro h
            obtain ⟨p1627, p1628, p1629, p1630, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn160 : ¬ c3 (node (node p1584 (node (node p1599 p1599) p1600)) p1584) (node (node (node (node (node (node p1584 p1584) p1585) (node (node p1583 p1583) p1586)) (node (node p1584 p1584) p1585)) (node (node (node (node p1584 p1584) p1585) (node (node p1583 p1583) p1586)) (node (node p1584 p1584) p1585))) p1599) := by
            intro h
            obtain ⟨p1631, p1632, p1633, p1634, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn161 : ¬ c4 (node (node p1584 (node (node p1599 p1599) p1600)) p1584) (node (node (node (node (node (node p1584 p1584) p1585) (node (node p1583 p1583) p1586)) (node (node p1584 p1584) p1585)) (node (node (node (node p1584 p1584) p1585) (node (node p1583 p1583) p1586)) (node (node p1584 p1584) p1585))) p1599) := by
            intro h
            obtain ⟨p1635, p1636, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn158 hn159 hn160 hn161]
          show (node (node (node (node p1584 p1584) p1585) (node (node p1583 p1583) p1586)) (node (node p1584 p1584) p1585)) = (op (op (node (node (node p1584 (node (node p1599 p1599) p1600)) p1584) (node (node (node (node (node (node p1584 p1584) p1585) (node (node p1583 p1583) p1586)) (node (node p1584 p1584) p1585)) (node (node (node (node p1584 p1584) p1585) (node (node p1583 p1583) p1586)) (node (node p1584 p1584) p1585))) p1599)) (node (node p1584 (node (node p1599 p1599) p1600)) p1584)) (node (node p1584 (node (node p1599 p1599) p1600)) p1584))
          have hn162 : ¬ c1 (node (node (node p1584 (node (node p1599 p1599) p1600)) p1584) (node (node (node (node (node (node p1584 p1584) p1585) (node (node p1583 p1583) p1586)) (node (node p1584 p1584) p1585)) (node (node (node (node p1584 p1584) p1585) (node (node p1583 p1583) p1586)) (node (node p1584 p1584) p1585))) p1599)) (node (node p1584 (node (node p1599 p1599) p1600)) p1584) := by
            intro h
            obtain ⟨p1637, p1638, p1639, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn163 : ¬ c2 (node (node (node p1584 (node (node p1599 p1599) p1600)) p1584) (node (node (node (node (node (node p1584 p1584) p1585) (node (node p1583 p1583) p1586)) (node (node p1584 p1584) p1585)) (node (node (node (node p1584 p1584) p1585) (node (node p1583 p1583) p1586)) (node (node p1584 p1584) p1585))) p1599)) (node (node p1584 (node (node p1599 p1599) p1600)) p1584) := by
            intro h
            obtain ⟨p1640, p1641, p1642, p1643, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn164 : ¬ c3 (node (node (node p1584 (node (node p1599 p1599) p1600)) p1584) (node (node (node (node (node (node p1584 p1584) p1585) (node (node p1583 p1583) p1586)) (node (node p1584 p1584) p1585)) (node (node (node (node p1584 p1584) p1585) (node (node p1583 p1583) p1586)) (node (node p1584 p1584) p1585))) p1599)) (node (node p1584 (node (node p1599 p1599) p1600)) p1584) := by
            intro h
            obtain ⟨p1644, p1645, p1646, p1647, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn165 : ¬ c4 (node (node (node p1584 (node (node p1599 p1599) p1600)) p1584) (node (node (node (node (node (node p1584 p1584) p1585) (node (node p1583 p1583) p1586)) (node (node p1584 p1584) p1585)) (node (node (node (node p1584 p1584) p1585) (node (node p1583 p1583) p1586)) (node (node p1584 p1584) p1585))) p1599)) (node (node p1584 (node (node p1599 p1599) p1600)) p1584) := by
            intro h
            obtain ⟨p1648, p1649, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn162 hn163 hn164 hn165]
          show (node (node (node (node p1584 p1584) p1585) (node (node p1583 p1583) p1586)) (node (node p1584 p1584) p1585)) = (op (node (node (node (node p1584 (node (node p1599 p1599) p1600)) p1584) (node (node (node (node (node (node p1584 p1584) p1585) (node (node p1583 p1583) p1586)) (node (node p1584 p1584) p1585)) (node (node (node (node p1584 p1584) p1585) (node (node p1583 p1583) p1586)) (node (node p1584 p1584) p1585))) p1599)) (node (node p1584 (node (node p1599 p1599) p1600)) p1584)) (node (node p1584 (node (node p1599 p1599) p1600)) p1584))
          have hy166 : c1 (node (node (node (node p1584 (node (node p1599 p1599) p1600)) p1584) (node (node (node (node (node (node p1584 p1584) p1585) (node (node p1583 p1583) p1586)) (node (node p1584 p1584) p1585)) (node (node (node (node p1584 p1584) p1585) (node (node p1583 p1583) p1586)) (node (node p1584 p1584) p1585))) p1599)) (node (node p1584 (node (node p1599 p1599) p1600)) p1584)) (node (node p1584 (node (node p1599 p1599) p1600)) p1584) := c1_intro (node (node p1584 (node (node p1599 p1599) p1600)) p1584) (node (node (node (node p1584 p1584) p1585) (node (node p1583 p1583) p1586)) (node (node p1584 p1584) p1585)) p1599
          rw [op_c1 hy166]
          show (node (node (node (node p1584 p1584) p1585) (node (node p1583 p1583) p1586)) (node (node p1584 p1584) p1585)) = (node (node (node (node p1584 p1584) p1585) (node (node p1583 p1583) p1586)) (node (node p1584 p1584) p1585))
          rfl
        · by_cases hm167 : c2 v1 p1584
          · obtain ⟨p1653, p1654, p1655, p1656, ea167, eb167⟩ := c2_elim hm167
            have e167_0 : (node p1653 (node p1654 (node (node p1655 p1655) (node (node p1653 p1653) (node (node p1654 p1654) p1656))))) = v1 := by grind
            subst e167_0
            have e167_1 : (node p1654 (node (node p1655 p1655) (node (node p1653 p1653) (node (node p1654 p1654) p1656)))) = p1584 := by grind
            subst e167_1
            rw [op_c2 hm153 hm167]
            show (node (node (node (node (node p1654 (node (node p1655 p1655) (node (node p1653 p1653) (node (node p1654 p1654) p1656)))) (node p1654 (node (node p1655 p1655) (node (node p1653 p1653) (node (node p1654 p1654) p1656))))) p1585) (node (node p1583 p1583) p1586)) (node (node (node p1654 (node (node p1655 p1655) (node (node p1653 p1653) (node (node p1654 p1654) p1656)))) (node p1654 (node (node p1655 p1655) (node (node p1653 p1653) (node (node p1654 p1654) p1656))))) p1585)) = (op (op (op (node p1653 (node p1654 (node (node p1655 p1655) (node (node p1653 p1653) (node (node p1654 p1654) p1656))))) (op (node (node (node (node (node (node p1654 (node (node p1655 p1655) (node (node p1653 p1653) (node (node p1654 p1654) p1656)))) (node p1654 (node (node p1655 p1655) (node (node p1653 p1653) (node (node p1654 p1654) p1656))))) p1585) (node (node p1583 p1583) p1586)) (node (node (node p1654 (node (node p1655 p1655) (node (node p1653 p1653) (node (node p1654 p1654) p1656)))) (node p1654 (node (node p1655 p1655) (node (node p1653 p1653) (node (node p1654 p1654) p1656))))) p1585)) (node (node (node (node (node p1654 (node (node p1655 p1655) (node (node p1653 p1653) (node (node p1654 p1654) p1656)))) (node p1654 (node (node p1655 p1655) (node (node p1653 p1653) (node (node p1654 p1654) p1656))))) p1585) (node (node p1583 p1583) p1586)) (node (node (node p1654 (node (node p1655 p1655) (node (node p1653 p1653) (node (node p1654 p1654) p1656)))) (node p1654 (node (node p1655 p1655) (node (node p1653 p1653) (node (node p1654 p1654) p1656))))) p1585))) p1655)) (node p1653 (node p1654 (node (node p1655 p1655) (node (node p1653 p1653) (node (node p1654 p1654) p1656)))))) (node p1653 (node p1654 (node (node p1655 p1655) (node (node p1653 p1653) (node (node p1654 p1654) p1656))))))
            have hn168 : ¬ c1 (node (node (node (node (node (node p1654 (node (node p1655 p1655) (node (node p1653 p1653) (node (node p1654 p1654) p1656)))) (node p1654 (node (node p1655 p1655) (node (node p1653 p1653) (node (node p1654 p1654) p1656))))) p1585) (node (node p1583 p1583) p1586)) (node (node (node p1654 (node (node p1655 p1655) (node (node p1653 p1653) (node (node p1654 p1654) p1656)))) (node p1654 (node (node p1655 p1655) (node (node p1653 p1653) (node (node p1654 p1654) p1656))))) p1585)) (node (node (node (node (node p1654 (node (node p1655 p1655) (node (node p1653 p1653) (node (node p1654 p1654) p1656)))) (node p1654 (node (node p1655 p1655) (node (node p1653 p1653) (node (node p1654 p1654) p1656))))) p1585) (node (node p1583 p1583) p1586)) (node (node (node p1654 (node (node p1655 p1655) (node (node p1653 p1653) (node (node p1654 p1654) p1656)))) (node p1654 (node (node p1655 p1655) (node (node p1653 p1653) (node (node p1654 p1654) p1656))))) p1585))) p1655 := by
              intro h
              obtain ⟨p1671, p1672, p1673, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn169 : ¬ c2 (node (node (node (node (node (node p1654 (node (node p1655 p1655) (node (node p1653 p1653) (node (node p1654 p1654) p1656)))) (node p1654 (node (node p1655 p1655) (node (node p1653 p1653) (node (node p1654 p1654) p1656))))) p1585) (node (node p1583 p1583) p1586)) (node (node (node p1654 (node (node p1655 p1655) (node (node p1653 p1653) (node (node p1654 p1654) p1656)))) (node p1654 (node (node p1655 p1655) (node (node p1653 p1653) (node (node p1654 p1654) p1656))))) p1585)) (node (node (node (node (node p1654 (node (node p1655 p1655) (node (node p1653 p1653) (node (node p1654 p1654) p1656)))) (node p1654 (node (node p1655 p1655) (node (node p1653 p1653) (node (node p1654 p1654) p1656))))) p1585) (node (node p1583 p1583) p1586)) (node (node (node p1654 (node (node p1655 p1655) (node (node p1653 p1653) (node (node p1654 p1654) p1656)))) (node p1654 (node (node p1655 p1655) (node (node p1653 p1653) (node (node p1654 p1654) p1656))))) p1585))) p1655 := by
              intro h
              obtain ⟨p1674, p1675, p1676, p1677, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn170 : ¬ c3 (node (node (node (node (node (node p1654 (node (node p1655 p1655) (node (node p1653 p1653) (node (node p1654 p1654) p1656)))) (node p1654 (node (node p1655 p1655) (node (node p1653 p1653) (node (node p1654 p1654) p1656))))) p1585) (node (node p1583 p1583) p1586)) (node (node (node p1654 (node (node p1655 p1655) (node (node p1653 p1653) (node (node p1654 p1654) p1656)))) (node p1654 (node (node p1655 p1655) (node (node p1653 p1653) (node (node p1654 p1654) p1656))))) p1585)) (node (node (node (node (node p1654 (node (node p1655 p1655) (node (node p1653 p1653) (node (node p1654 p1654) p1656)))) (node p1654 (node (node p1655 p1655) (node (node p1653 p1653) (node (node p1654 p1654) p1656))))) p1585) (node (node p1583 p1583) p1586)) (node (node (node p1654 (node (node p1655 p1655) (node (node p1653 p1653) (node (node p1654 p1654) p1656)))) (node p1654 (node (node p1655 p1655) (node (node p1653 p1653) (node (node p1654 p1654) p1656))))) p1585))) p1655 := by
              intro h
              obtain ⟨p1678, p1679, p1680, p1681, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn171 : ¬ c4 (node (node (node (node (node (node p1654 (node (node p1655 p1655) (node (node p1653 p1653) (node (node p1654 p1654) p1656)))) (node p1654 (node (node p1655 p1655) (node (node p1653 p1653) (node (node p1654 p1654) p1656))))) p1585) (node (node p1583 p1583) p1586)) (node (node (node p1654 (node (node p1655 p1655) (node (node p1653 p1653) (node (node p1654 p1654) p1656)))) (node p1654 (node (node p1655 p1655) (node (node p1653 p1653) (node (node p1654 p1654) p1656))))) p1585)) (node (node (node (node (node p1654 (node (node p1655 p1655) (node (node p1653 p1653) (node (node p1654 p1654) p1656)))) (node p1654 (node (node p1655 p1655) (node (node p1653 p1653) (node (node p1654 p1654) p1656))))) p1585) (node (node p1583 p1583) p1586)) (node (node (node p1654 (node (node p1655 p1655) (node (node p1653 p1653) (node (node p1654 p1654) p1656)))) (node p1654 (node (node p1655 p1655) (node (node p1653 p1653) (node (node p1654 p1654) p1656))))) p1585))) p1655 := by
              intro h
              obtain ⟨p1682, p1683, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn168 hn169 hn170 hn171]
            show (node (node (node (node (node p1654 (node (node p1655 p1655) (node (node p1653 p1653) (node (node p1654 p1654) p1656)))) (node p1654 (node (node p1655 p1655) (node (node p1653 p1653) (node (node p1654 p1654) p1656))))) p1585) (node (node p1583 p1583) p1586)) (node (node (node p1654 (node (node p1655 p1655) (node (node p1653 p1653) (node (node p1654 p1654) p1656)))) (node p1654 (node (node p1655 p1655) (node (node p1653 p1653) (node (node p1654 p1654) p1656))))) p1585)) = (op (op (op (node p1653 (node p1654 (node (node p1655 p1655) (node (node p1653 p1653) (node (node p1654 p1654) p1656))))) (node (node (node (node (node (node (node p1654 (node (node p1655 p1655) (node (node p1653 p1653) (node (node p1654 p1654) p1656)))) (node p1654 (node (node p1655 p1655) (node (node p1653 p1653) (node (node p1654 p1654) p1656))))) p1585) (node (node p1583 p1583) p1586)) (node (node (node p1654 (node (node p1655 p1655) (node (node p1653 p1653) (node (node p1654 p1654) p1656)))) (node p1654 (node (node p1655 p1655) (node (node p1653 p1653) (node (node p1654 p1654) p1656))))) p1585)) (node (node (node (node (node p1654 (node (node p1655 p1655) (node (node p1653 p1653) (node (node p1654 p1654) p1656)))) (node p1654 (node (node p1655 p1655) (node (node p1653 p1653) (node (node p1654 p1654) p1656))))) p1585) (node (node p1583 p1583) p1586)) (node (node (node p1654 (node (node p1655 p1655) (node (node p1653 p1653) (node (node p1654 p1654) p1656)))) (node p1654 (node (node p1655 p1655) (node (node p1653 p1653) (node (node p1654 p1654) p1656))))) p1585))) p1655)) (node p1653 (node p1654 (node (node p1655 p1655) (node (node p1653 p1653) (node (node p1654 p1654) p1656)))))) (node p1653 (node p1654 (node (node p1655 p1655) (node (node p1653 p1653) (node (node p1654 p1654) p1656))))))
            have hn172 : ¬ c1 (node p1653 (node p1654 (node (node p1655 p1655) (node (node p1653 p1653) (node (node p1654 p1654) p1656))))) (node (node (node (node (node (node (node p1654 (node (node p1655 p1655) (node (node p1653 p1653) (node (node p1654 p1654) p1656)))) (node p1654 (node (node p1655 p1655) (node (node p1653 p1653) (node (node p1654 p1654) p1656))))) p1585) (node (node p1583 p1583) p1586)) (node (node (node p1654 (node (node p1655 p1655) (node (node p1653 p1653) (node (node p1654 p1654) p1656)))) (node p1654 (node (node p1655 p1655) (node (node p1653 p1653) (node (node p1654 p1654) p1656))))) p1585)) (node (node (node (node (node p1654 (node (node p1655 p1655) (node (node p1653 p1653) (node (node p1654 p1654) p1656)))) (node p1654 (node (node p1655 p1655) (node (node p1653 p1653) (node (node p1654 p1654) p1656))))) p1585) (node (node p1583 p1583) p1586)) (node (node (node p1654 (node (node p1655 p1655) (node (node p1653 p1653) (node (node p1654 p1654) p1656)))) (node p1654 (node (node p1655 p1655) (node (node p1653 p1653) (node (node p1654 p1654) p1656))))) p1585))) p1655) := by
              intro h
              obtain ⟨p1684, p1685, p1686, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn173 : ¬ c2 (node p1653 (node p1654 (node (node p1655 p1655) (node (node p1653 p1653) (node (node p1654 p1654) p1656))))) (node (node (node (node (node (node (node p1654 (node (node p1655 p1655) (node (node p1653 p1653) (node (node p1654 p1654) p1656)))) (node p1654 (node (node p1655 p1655) (node (node p1653 p1653) (node (node p1654 p1654) p1656))))) p1585) (node (node p1583 p1583) p1586)) (node (node (node p1654 (node (node p1655 p1655) (node (node p1653 p1653) (node (node p1654 p1654) p1656)))) (node p1654 (node (node p1655 p1655) (node (node p1653 p1653) (node (node p1654 p1654) p1656))))) p1585)) (node (node (node (node (node p1654 (node (node p1655 p1655) (node (node p1653 p1653) (node (node p1654 p1654) p1656)))) (node p1654 (node (node p1655 p1655) (node (node p1653 p1653) (node (node p1654 p1654) p1656))))) p1585) (node (node p1583 p1583) p1586)) (node (node (node p1654 (node (node p1655 p1655) (node (node p1653 p1653) (node (node p1654 p1654) p1656)))) (node p1654 (node (node p1655 p1655) (node (node p1653 p1653) (node (node p1654 p1654) p1656))))) p1585))) p1655) := by
              intro h
              obtain ⟨p1687, p1688, p1689, p1690, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn174 : ¬ c3 (node p1653 (node p1654 (node (node p1655 p1655) (node (node p1653 p1653) (node (node p1654 p1654) p1656))))) (node (node (node (node (node (node (node p1654 (node (node p1655 p1655) (node (node p1653 p1653) (node (node p1654 p1654) p1656)))) (node p1654 (node (node p1655 p1655) (node (node p1653 p1653) (node (node p1654 p1654) p1656))))) p1585) (node (node p1583 p1583) p1586)) (node (node (node p1654 (node (node p1655 p1655) (node (node p1653 p1653) (node (node p1654 p1654) p1656)))) (node p1654 (node (node p1655 p1655) (node (node p1653 p1653) (node (node p1654 p1654) p1656))))) p1585)) (node (node (node (node (node p1654 (node (node p1655 p1655) (node (node p1653 p1653) (node (node p1654 p1654) p1656)))) (node p1654 (node (node p1655 p1655) (node (node p1653 p1653) (node (node p1654 p1654) p1656))))) p1585) (node (node p1583 p1583) p1586)) (node (node (node p1654 (node (node p1655 p1655) (node (node p1653 p1653) (node (node p1654 p1654) p1656)))) (node p1654 (node (node p1655 p1655) (node (node p1653 p1653) (node (node p1654 p1654) p1656))))) p1585))) p1655) := by
              intro h
              obtain ⟨p1691, p1692, p1693, p1694, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn175 : ¬ c4 (node p1653 (node p1654 (node (node p1655 p1655) (node (node p1653 p1653) (node (node p1654 p1654) p1656))))) (node (node (node (node (node (node (node p1654 (node (node p1655 p1655) (node (node p1653 p1653) (node (node p1654 p1654) p1656)))) (node p1654 (node (node p1655 p1655) (node (node p1653 p1653) (node (node p1654 p1654) p1656))))) p1585) (node (node p1583 p1583) p1586)) (node (node (node p1654 (node (node p1655 p1655) (node (node p1653 p1653) (node (node p1654 p1654) p1656)))) (node p1654 (node (node p1655 p1655) (node (node p1653 p1653) (node (node p1654 p1654) p1656))))) p1585)) (node (node (node (node (node p1654 (node (node p1655 p1655) (node (node p1653 p1653) (node (node p1654 p1654) p1656)))) (node p1654 (node (node p1655 p1655) (node (node p1653 p1653) (node (node p1654 p1654) p1656))))) p1585) (node (node p1583 p1583) p1586)) (node (node (node p1654 (node (node p1655 p1655) (node (node p1653 p1653) (node (node p1654 p1654) p1656)))) (node p1654 (node (node p1655 p1655) (node (node p1653 p1653) (node (node p1654 p1654) p1656))))) p1585))) p1655) := by
              intro h
              obtain ⟨p1695, p1696, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn172 hn173 hn174 hn175]
            show (node (node (node (node (node p1654 (node (node p1655 p1655) (node (node p1653 p1653) (node (node p1654 p1654) p1656)))) (node p1654 (node (node p1655 p1655) (node (node p1653 p1653) (node (node p1654 p1654) p1656))))) p1585) (node (node p1583 p1583) p1586)) (node (node (node p1654 (node (node p1655 p1655) (node (node p1653 p1653) (node (node p1654 p1654) p1656)))) (node p1654 (node (node p1655 p1655) (node (node p1653 p1653) (node (node p1654 p1654) p1656))))) p1585)) = (op (op (node (node p1653 (node p1654 (node (node p1655 p1655) (node (node p1653 p1653) (node (node p1654 p1654) p1656))))) (node (node (node (node (node (node (node p1654 (node (node p1655 p1655) (node (node p1653 p1653) (node (node p1654 p1654) p1656)))) (node p1654 (node (node p1655 p1655) (node (node p1653 p1653) (node (node p1654 p1654) p1656))))) p1585) (node (node p1583 p1583) p1586)) (node (node (node p1654 (node (node p1655 p1655) (node (node p1653 p1653) (node (node p1654 p1654) p1656)))) (node p1654 (node (node p1655 p1655) (node (node p1653 p1653) (node (node p1654 p1654) p1656))))) p1585)) (node (node (node (node (node p1654 (node (node p1655 p1655) (node (node p1653 p1653) (node (node p1654 p1654) p1656)))) (node p1654 (node (node p1655 p1655) (node (node p1653 p1653) (node (node p1654 p1654) p1656))))) p1585) (node (node p1583 p1583) p1586)) (node (node (node p1654 (node (node p1655 p1655) (node (node p1653 p1653) (node (node p1654 p1654) p1656)))) (node p1654 (node (node p1655 p1655) (node (node p1653 p1653) (node (node p1654 p1654) p1656))))) p1585))) p1655)) (node p1653 (node p1654 (node (node p1655 p1655) (node (node p1653 p1653) (node (node p1654 p1654) p1656)))))) (node p1653 (node p1654 (node (node p1655 p1655) (node (node p1653 p1653) (node (node p1654 p1654) p1656))))))
            have hn176 : ¬ c1 (node (node p1653 (node p1654 (node (node p1655 p1655) (node (node p1653 p1653) (node (node p1654 p1654) p1656))))) (node (node (node (node (node (node (node p1654 (node (node p1655 p1655) (node (node p1653 p1653) (node (node p1654 p1654) p1656)))) (node p1654 (node (node p1655 p1655) (node (node p1653 p1653) (node (node p1654 p1654) p1656))))) p1585) (node (node p1583 p1583) p1586)) (node (node (node p1654 (node (node p1655 p1655) (node (node p1653 p1653) (node (node p1654 p1654) p1656)))) (node p1654 (node (node p1655 p1655) (node (node p1653 p1653) (node (node p1654 p1654) p1656))))) p1585)) (node (node (node (node (node p1654 (node (node p1655 p1655) (node (node p1653 p1653) (node (node p1654 p1654) p1656)))) (node p1654 (node (node p1655 p1655) (node (node p1653 p1653) (node (node p1654 p1654) p1656))))) p1585) (node (node p1583 p1583) p1586)) (node (node (node p1654 (node (node p1655 p1655) (node (node p1653 p1653) (node (node p1654 p1654) p1656)))) (node p1654 (node (node p1655 p1655) (node (node p1653 p1653) (node (node p1654 p1654) p1656))))) p1585))) p1655)) (node p1653 (node p1654 (node (node p1655 p1655) (node (node p1653 p1653) (node (node p1654 p1654) p1656))))) := by
              intro h
              obtain ⟨p1697, p1698, p1699, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn177 : ¬ c2 (node (node p1653 (node p1654 (node (node p1655 p1655) (node (node p1653 p1653) (node (node p1654 p1654) p1656))))) (node (node (node (node (node (node (node p1654 (node (node p1655 p1655) (node (node p1653 p1653) (node (node p1654 p1654) p1656)))) (node p1654 (node (node p1655 p1655) (node (node p1653 p1653) (node (node p1654 p1654) p1656))))) p1585) (node (node p1583 p1583) p1586)) (node (node (node p1654 (node (node p1655 p1655) (node (node p1653 p1653) (node (node p1654 p1654) p1656)))) (node p1654 (node (node p1655 p1655) (node (node p1653 p1653) (node (node p1654 p1654) p1656))))) p1585)) (node (node (node (node (node p1654 (node (node p1655 p1655) (node (node p1653 p1653) (node (node p1654 p1654) p1656)))) (node p1654 (node (node p1655 p1655) (node (node p1653 p1653) (node (node p1654 p1654) p1656))))) p1585) (node (node p1583 p1583) p1586)) (node (node (node p1654 (node (node p1655 p1655) (node (node p1653 p1653) (node (node p1654 p1654) p1656)))) (node p1654 (node (node p1655 p1655) (node (node p1653 p1653) (node (node p1654 p1654) p1656))))) p1585))) p1655)) (node p1653 (node p1654 (node (node p1655 p1655) (node (node p1653 p1653) (node (node p1654 p1654) p1656))))) := by
              intro h
              obtain ⟨p1700, p1701, p1702, p1703, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn178 : ¬ c3 (node (node p1653 (node p1654 (node (node p1655 p1655) (node (node p1653 p1653) (node (node p1654 p1654) p1656))))) (node (node (node (node (node (node (node p1654 (node (node p1655 p1655) (node (node p1653 p1653) (node (node p1654 p1654) p1656)))) (node p1654 (node (node p1655 p1655) (node (node p1653 p1653) (node (node p1654 p1654) p1656))))) p1585) (node (node p1583 p1583) p1586)) (node (node (node p1654 (node (node p1655 p1655) (node (node p1653 p1653) (node (node p1654 p1654) p1656)))) (node p1654 (node (node p1655 p1655) (node (node p1653 p1653) (node (node p1654 p1654) p1656))))) p1585)) (node (node (node (node (node p1654 (node (node p1655 p1655) (node (node p1653 p1653) (node (node p1654 p1654) p1656)))) (node p1654 (node (node p1655 p1655) (node (node p1653 p1653) (node (node p1654 p1654) p1656))))) p1585) (node (node p1583 p1583) p1586)) (node (node (node p1654 (node (node p1655 p1655) (node (node p1653 p1653) (node (node p1654 p1654) p1656)))) (node p1654 (node (node p1655 p1655) (node (node p1653 p1653) (node (node p1654 p1654) p1656))))) p1585))) p1655)) (node p1653 (node p1654 (node (node p1655 p1655) (node (node p1653 p1653) (node (node p1654 p1654) p1656))))) := by
              intro h
              obtain ⟨p1704, p1705, p1706, p1707, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn179 : ¬ c4 (node (node p1653 (node p1654 (node (node p1655 p1655) (node (node p1653 p1653) (node (node p1654 p1654) p1656))))) (node (node (node (node (node (node (node p1654 (node (node p1655 p1655) (node (node p1653 p1653) (node (node p1654 p1654) p1656)))) (node p1654 (node (node p1655 p1655) (node (node p1653 p1653) (node (node p1654 p1654) p1656))))) p1585) (node (node p1583 p1583) p1586)) (node (node (node p1654 (node (node p1655 p1655) (node (node p1653 p1653) (node (node p1654 p1654) p1656)))) (node p1654 (node (node p1655 p1655) (node (node p1653 p1653) (node (node p1654 p1654) p1656))))) p1585)) (node (node (node (node (node p1654 (node (node p1655 p1655) (node (node p1653 p1653) (node (node p1654 p1654) p1656)))) (node p1654 (node (node p1655 p1655) (node (node p1653 p1653) (node (node p1654 p1654) p1656))))) p1585) (node (node p1583 p1583) p1586)) (node (node (node p1654 (node (node p1655 p1655) (node (node p1653 p1653) (node (node p1654 p1654) p1656)))) (node p1654 (node (node p1655 p1655) (node (node p1653 p1653) (node (node p1654 p1654) p1656))))) p1585))) p1655)) (node p1653 (node p1654 (node (node p1655 p1655) (node (node p1653 p1653) (node (node p1654 p1654) p1656))))) := by
              intro h
              obtain ⟨p1708, p1709, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn176 hn177 hn178 hn179]
            show (node (node (node (node (node p1654 (node (node p1655 p1655) (node (node p1653 p1653) (node (node p1654 p1654) p1656)))) (node p1654 (node (node p1655 p1655) (node (node p1653 p1653) (node (node p1654 p1654) p1656))))) p1585) (node (node p1583 p1583) p1586)) (node (node (node p1654 (node (node p1655 p1655) (node (node p1653 p1653) (node (node p1654 p1654) p1656)))) (node p1654 (node (node p1655 p1655) (node (node p1653 p1653) (node (node p1654 p1654) p1656))))) p1585)) = (op (node (node (node p1653 (node p1654 (node (node p1655 p1655) (node (node p1653 p1653) (node (node p1654 p1654) p1656))))) (node (node (node (node (node (node (node p1654 (node (node p1655 p1655) (node (node p1653 p1653) (node (node p1654 p1654) p1656)))) (node p1654 (node (node p1655 p1655) (node (node p1653 p1653) (node (node p1654 p1654) p1656))))) p1585) (node (node p1583 p1583) p1586)) (node (node (node p1654 (node (node p1655 p1655) (node (node p1653 p1653) (node (node p1654 p1654) p1656)))) (node p1654 (node (node p1655 p1655) (node (node p1653 p1653) (node (node p1654 p1654) p1656))))) p1585)) (node (node (node (node (node p1654 (node (node p1655 p1655) (node (node p1653 p1653) (node (node p1654 p1654) p1656)))) (node p1654 (node (node p1655 p1655) (node (node p1653 p1653) (node (node p1654 p1654) p1656))))) p1585) (node (node p1583 p1583) p1586)) (node (node (node p1654 (node (node p1655 p1655) (node (node p1653 p1653) (node (node p1654 p1654) p1656)))) (node p1654 (node (node p1655 p1655) (node (node p1653 p1653) (node (node p1654 p1654) p1656))))) p1585))) p1655)) (node p1653 (node p1654 (node (node p1655 p1655) (node (node p1653 p1653) (node (node p1654 p1654) p1656)))))) (node p1653 (node p1654 (node (node p1655 p1655) (node (node p1653 p1653) (node (node p1654 p1654) p1656))))))
            have hy180 : c1 (node (node (node p1653 (node p1654 (node (node p1655 p1655) (node (node p1653 p1653) (node (node p1654 p1654) p1656))))) (node (node (node (node (node (node (node p1654 (node (node p1655 p1655) (node (node p1653 p1653) (node (node p1654 p1654) p1656)))) (node p1654 (node (node p1655 p1655) (node (node p1653 p1653) (node (node p1654 p1654) p1656))))) p1585) (node (node p1583 p1583) p1586)) (node (node (node p1654 (node (node p1655 p1655) (node (node p1653 p1653) (node (node p1654 p1654) p1656)))) (node p1654 (node (node p1655 p1655) (node (node p1653 p1653) (node (node p1654 p1654) p1656))))) p1585)) (node (node (node (node (node p1654 (node (node p1655 p1655) (node (node p1653 p1653) (node (node p1654 p1654) p1656)))) (node p1654 (node (node p1655 p1655) (node (node p1653 p1653) (node (node p1654 p1654) p1656))))) p1585) (node (node p1583 p1583) p1586)) (node (node (node p1654 (node (node p1655 p1655) (node (node p1653 p1653) (node (node p1654 p1654) p1656)))) (node p1654 (node (node p1655 p1655) (node (node p1653 p1653) (node (node p1654 p1654) p1656))))) p1585))) p1655)) (node p1653 (node p1654 (node (node p1655 p1655) (node (node p1653 p1653) (node (node p1654 p1654) p1656)))))) (node p1653 (node p1654 (node (node p1655 p1655) (node (node p1653 p1653) (node (node p1654 p1654) p1656))))) := c1_intro (node p1653 (node p1654 (node (node p1655 p1655) (node (node p1653 p1653) (node (node p1654 p1654) p1656))))) (node (node (node (node (node p1654 (node (node p1655 p1655) (node (node p1653 p1653) (node (node p1654 p1654) p1656)))) (node p1654 (node (node p1655 p1655) (node (node p1653 p1653) (node (node p1654 p1654) p1656))))) p1585) (node (node p1583 p1583) p1586)) (node (node (node p1654 (node (node p1655 p1655) (node (node p1653 p1653) (node (node p1654 p1654) p1656)))) (node p1654 (node (node p1655 p1655) (node (node p1653 p1653) (node (node p1654 p1654) p1656))))) p1585)) p1655
            rw [op_c1 hy180]
            show (node (node (node (node (node p1654 (node (node p1655 p1655) (node (node p1653 p1653) (node (node p1654 p1654) p1656)))) (node p1654 (node (node p1655 p1655) (node (node p1653 p1653) (node (node p1654 p1654) p1656))))) p1585) (node (node p1583 p1583) p1586)) (node (node (node p1654 (node (node p1655 p1655) (node (node p1653 p1653) (node (node p1654 p1654) p1656)))) (node p1654 (node (node p1655 p1655) (node (node p1653 p1653) (node (node p1654 p1654) p1656))))) p1585)) = (node (node (node (node (node p1654 (node (node p1655 p1655) (node (node p1653 p1653) (node (node p1654 p1654) p1656)))) (node p1654 (node (node p1655 p1655) (node (node p1653 p1653) (node (node p1654 p1654) p1656))))) p1585) (node (node p1583 p1583) p1586)) (node (node (node p1654 (node (node p1655 p1655) (node (node p1653 p1653) (node (node p1654 p1654) p1656)))) (node p1654 (node (node p1655 p1655) (node (node p1653 p1653) (node (node p1654 p1654) p1656))))) p1585))
            rfl
          · by_cases hm181 : c3 v1 p1584
            · obtain ⟨p1713, p1714, p1715, p1716, ea181, eb181⟩ := c3_elim hm181
              have e181_0 : (node p1713 (node (node (node (node p1714 p1714) p1715) (node (node p1713 p1713) p1716)) (node (node p1714 p1714) p1715))) = v1 := by grind
              subst e181_0
              have e181_1 : (node (node (node (node p1714 p1714) p1715) (node (node p1713 p1713) p1716)) (node (node p1714 p1714) p1715)) = p1584 := by grind
              subst e181_1
              rw [op_c3 hm153 hm167 hm181]
              show (node (node (node (node (node (node (node (node p1714 p1714) p1715) (node (node p1713 p1713) p1716)) (node (node p1714 p1714) p1715)) (node (node (node (node p1714 p1714) p1715) (node (node p1713 p1713) p1716)) (node (node p1714 p1714) p1715))) p1585) (node (node p1583 p1583) p1586)) (node (node (node (node (node (node p1714 p1714) p1715) (node (node p1713 p1713) p1716)) (node (node p1714 p1714) p1715)) (node (node (node (node p1714 p1714) p1715) (node (node p1713 p1713) p1716)) (node (node p1714 p1714) p1715))) p1585)) = (op (op (op (node p1713 (node (node (node (node p1714 p1714) p1715) (node (node p1713 p1713) p1716)) (node (node p1714 p1714) p1715))) (op (node (node (node (node (node (node (node (node (node p1714 p1714) p1715) (node (node p1713 p1713) p1716)) (node (node p1714 p1714) p1715)) (node (node (node (node p1714 p1714) p1715) (node (node p1713 p1713) p1716)) (node (node p1714 p1714) p1715))) p1585) (node (node p1583 p1583) p1586)) (node (node (node (node (node (node p1714 p1714) p1715) (node (node p1713 p1713) p1716)) (node (node p1714 p1714) p1715)) (node (node (node (node p1714 p1714) p1715) (node (node p1713 p1713) p1716)) (node (node p1714 p1714) p1715))) p1585)) (node (node (node (node (node (node (node (node p1714 p1714) p1715) (node (node p1713 p1713) p1716)) (node (node p1714 p1714) p1715)) (node (node (node (node p1714 p1714) p1715) (node (node p1713 p1713) p1716)) (node (node p1714 p1714) p1715))) p1585) (node (node p1583 p1583) p1586)) (node (node (node (node (node (node p1714 p1714) p1715) (node (node p1713 p1713) p1716)) (node (node p1714 p1714) p1715)) (node (node (node (node p1714 p1714) p1715) (node (node p1713 p1713) p1716)) (node (node p1714 p1714) p1715))) p1585))) p1714)) (node p1713 (node (node (node (node p1714 p1714) p1715) (node (node p1713 p1713) p1716)) (node (node p1714 p1714) p1715)))) (node p1713 (node (node (node (node p1714 p1714) p1715) (node (node p1713 p1713) p1716)) (node (node p1714 p1714) p1715))))
              have hn182 : ¬ c1 (node (node (node (node (node (node (node (node (node p1714 p1714) p1715) (node (node p1713 p1713) p1716)) (node (node p1714 p1714) p1715)) (node (node (node (node p1714 p1714) p1715) (node (node p1713 p1713) p1716)) (node (node p1714 p1714) p1715))) p1585) (node (node p1583 p1583) p1586)) (node (node (node (node (node (node p1714 p1714) p1715) (node (node p1713 p1713) p1716)) (node (node p1714 p1714) p1715)) (node (node (node (node p1714 p1714) p1715) (node (node p1713 p1713) p1716)) (node (node p1714 p1714) p1715))) p1585)) (node (node (node (node (node (node (node (node p1714 p1714) p1715) (node (node p1713 p1713) p1716)) (node (node p1714 p1714) p1715)) (node (node (node (node p1714 p1714) p1715) (node (node p1713 p1713) p1716)) (node (node p1714 p1714) p1715))) p1585) (node (node p1583 p1583) p1586)) (node (node (node (node (node (node p1714 p1714) p1715) (node (node p1713 p1713) p1716)) (node (node p1714 p1714) p1715)) (node (node (node (node p1714 p1714) p1715) (node (node p1713 p1713) p1716)) (node (node p1714 p1714) p1715))) p1585))) p1714 := by
                intro h
                obtain ⟨p1735, p1736, p1737, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn183 : ¬ c2 (node (node (node (node (node (node (node (node (node p1714 p1714) p1715) (node (node p1713 p1713) p1716)) (node (node p1714 p1714) p1715)) (node (node (node (node p1714 p1714) p1715) (node (node p1713 p1713) p1716)) (node (node p1714 p1714) p1715))) p1585) (node (node p1583 p1583) p1586)) (node (node (node (node (node (node p1714 p1714) p1715) (node (node p1713 p1713) p1716)) (node (node p1714 p1714) p1715)) (node (node (node (node p1714 p1714) p1715) (node (node p1713 p1713) p1716)) (node (node p1714 p1714) p1715))) p1585)) (node (node (node (node (node (node (node (node p1714 p1714) p1715) (node (node p1713 p1713) p1716)) (node (node p1714 p1714) p1715)) (node (node (node (node p1714 p1714) p1715) (node (node p1713 p1713) p1716)) (node (node p1714 p1714) p1715))) p1585) (node (node p1583 p1583) p1586)) (node (node (node (node (node (node p1714 p1714) p1715) (node (node p1713 p1713) p1716)) (node (node p1714 p1714) p1715)) (node (node (node (node p1714 p1714) p1715) (node (node p1713 p1713) p1716)) (node (node p1714 p1714) p1715))) p1585))) p1714 := by
                intro h
                obtain ⟨p1738, p1739, p1740, p1741, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn184 : ¬ c3 (node (node (node (node (node (node (node (node (node p1714 p1714) p1715) (node (node p1713 p1713) p1716)) (node (node p1714 p1714) p1715)) (node (node (node (node p1714 p1714) p1715) (node (node p1713 p1713) p1716)) (node (node p1714 p1714) p1715))) p1585) (node (node p1583 p1583) p1586)) (node (node (node (node (node (node p1714 p1714) p1715) (node (node p1713 p1713) p1716)) (node (node p1714 p1714) p1715)) (node (node (node (node p1714 p1714) p1715) (node (node p1713 p1713) p1716)) (node (node p1714 p1714) p1715))) p1585)) (node (node (node (node (node (node (node (node p1714 p1714) p1715) (node (node p1713 p1713) p1716)) (node (node p1714 p1714) p1715)) (node (node (node (node p1714 p1714) p1715) (node (node p1713 p1713) p1716)) (node (node p1714 p1714) p1715))) p1585) (node (node p1583 p1583) p1586)) (node (node (node (node (node (node p1714 p1714) p1715) (node (node p1713 p1713) p1716)) (node (node p1714 p1714) p1715)) (node (node (node (node p1714 p1714) p1715) (node (node p1713 p1713) p1716)) (node (node p1714 p1714) p1715))) p1585))) p1714 := by
                intro h
                obtain ⟨p1742, p1743, p1744, p1745, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn185 : ¬ c4 (node (node (node (node (node (node (node (node (node p1714 p1714) p1715) (node (node p1713 p1713) p1716)) (node (node p1714 p1714) p1715)) (node (node (node (node p1714 p1714) p1715) (node (node p1713 p1713) p1716)) (node (node p1714 p1714) p1715))) p1585) (node (node p1583 p1583) p1586)) (node (node (node (node (node (node p1714 p1714) p1715) (node (node p1713 p1713) p1716)) (node (node p1714 p1714) p1715)) (node (node (node (node p1714 p1714) p1715) (node (node p1713 p1713) p1716)) (node (node p1714 p1714) p1715))) p1585)) (node (node (node (node (node (node (node (node p1714 p1714) p1715) (node (node p1713 p1713) p1716)) (node (node p1714 p1714) p1715)) (node (node (node (node p1714 p1714) p1715) (node (node p1713 p1713) p1716)) (node (node p1714 p1714) p1715))) p1585) (node (node p1583 p1583) p1586)) (node (node (node (node (node (node p1714 p1714) p1715) (node (node p1713 p1713) p1716)) (node (node p1714 p1714) p1715)) (node (node (node (node p1714 p1714) p1715) (node (node p1713 p1713) p1716)) (node (node p1714 p1714) p1715))) p1585))) p1714 := by
                intro h
                obtain ⟨p1746, p1747, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn182 hn183 hn184 hn185]
              show (node (node (node (node (node (node (node (node p1714 p1714) p1715) (node (node p1713 p1713) p1716)) (node (node p1714 p1714) p1715)) (node (node (node (node p1714 p1714) p1715) (node (node p1713 p1713) p1716)) (node (node p1714 p1714) p1715))) p1585) (node (node p1583 p1583) p1586)) (node (node (node (node (node (node p1714 p1714) p1715) (node (node p1713 p1713) p1716)) (node (node p1714 p1714) p1715)) (node (node (node (node p1714 p1714) p1715) (node (node p1713 p1713) p1716)) (node (node p1714 p1714) p1715))) p1585)) = (op (op (op (node p1713 (node (node (node (node p1714 p1714) p1715) (node (node p1713 p1713) p1716)) (node (node p1714 p1714) p1715))) (node (node (node (node (node (node (node (node (node (node p1714 p1714) p1715) (node (node p1713 p1713) p1716)) (node (node p1714 p1714) p1715)) (node (node (node (node p1714 p1714) p1715) (node (node p1713 p1713) p1716)) (node (node p1714 p1714) p1715))) p1585) (node (node p1583 p1583) p1586)) (node (node (node (node (node (node p1714 p1714) p1715) (node (node p1713 p1713) p1716)) (node (node p1714 p1714) p1715)) (node (node (node (node p1714 p1714) p1715) (node (node p1713 p1713) p1716)) (node (node p1714 p1714) p1715))) p1585)) (node (node (node (node (node (node (node (node p1714 p1714) p1715) (node (node p1713 p1713) p1716)) (node (node p1714 p1714) p1715)) (node (node (node (node p1714 p1714) p1715) (node (node p1713 p1713) p1716)) (node (node p1714 p1714) p1715))) p1585) (node (node p1583 p1583) p1586)) (node (node (node (node (node (node p1714 p1714) p1715) (node (node p1713 p1713) p1716)) (node (node p1714 p1714) p1715)) (node (node (node (node p1714 p1714) p1715) (node (node p1713 p1713) p1716)) (node (node p1714 p1714) p1715))) p1585))) p1714)) (node p1713 (node (node (node (node p1714 p1714) p1715) (node (node p1713 p1713) p1716)) (node (node p1714 p1714) p1715)))) (node p1713 (node (node (node (node p1714 p1714) p1715) (node (node p1713 p1713) p1716)) (node (node p1714 p1714) p1715))))
              have hn186 : ¬ c1 (node p1713 (node (node (node (node p1714 p1714) p1715) (node (node p1713 p1713) p1716)) (node (node p1714 p1714) p1715))) (node (node (node (node (node (node (node (node (node (node p1714 p1714) p1715) (node (node p1713 p1713) p1716)) (node (node p1714 p1714) p1715)) (node (node (node (node p1714 p1714) p1715) (node (node p1713 p1713) p1716)) (node (node p1714 p1714) p1715))) p1585) (node (node p1583 p1583) p1586)) (node (node (node (node (node (node p1714 p1714) p1715) (node (node p1713 p1713) p1716)) (node (node p1714 p1714) p1715)) (node (node (node (node p1714 p1714) p1715) (node (node p1713 p1713) p1716)) (node (node p1714 p1714) p1715))) p1585)) (node (node (node (node (node (node (node (node p1714 p1714) p1715) (node (node p1713 p1713) p1716)) (node (node p1714 p1714) p1715)) (node (node (node (node p1714 p1714) p1715) (node (node p1713 p1713) p1716)) (node (node p1714 p1714) p1715))) p1585) (node (node p1583 p1583) p1586)) (node (node (node (node (node (node p1714 p1714) p1715) (node (node p1713 p1713) p1716)) (node (node p1714 p1714) p1715)) (node (node (node (node p1714 p1714) p1715) (node (node p1713 p1713) p1716)) (node (node p1714 p1714) p1715))) p1585))) p1714) := by
                intro h
                obtain ⟨p1748, p1749, p1750, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn187 : ¬ c2 (node p1713 (node (node (node (node p1714 p1714) p1715) (node (node p1713 p1713) p1716)) (node (node p1714 p1714) p1715))) (node (node (node (node (node (node (node (node (node (node p1714 p1714) p1715) (node (node p1713 p1713) p1716)) (node (node p1714 p1714) p1715)) (node (node (node (node p1714 p1714) p1715) (node (node p1713 p1713) p1716)) (node (node p1714 p1714) p1715))) p1585) (node (node p1583 p1583) p1586)) (node (node (node (node (node (node p1714 p1714) p1715) (node (node p1713 p1713) p1716)) (node (node p1714 p1714) p1715)) (node (node (node (node p1714 p1714) p1715) (node (node p1713 p1713) p1716)) (node (node p1714 p1714) p1715))) p1585)) (node (node (node (node (node (node (node (node p1714 p1714) p1715) (node (node p1713 p1713) p1716)) (node (node p1714 p1714) p1715)) (node (node (node (node p1714 p1714) p1715) (node (node p1713 p1713) p1716)) (node (node p1714 p1714) p1715))) p1585) (node (node p1583 p1583) p1586)) (node (node (node (node (node (node p1714 p1714) p1715) (node (node p1713 p1713) p1716)) (node (node p1714 p1714) p1715)) (node (node (node (node p1714 p1714) p1715) (node (node p1713 p1713) p1716)) (node (node p1714 p1714) p1715))) p1585))) p1714) := by
                intro h
                obtain ⟨p1751, p1752, p1753, p1754, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn188 : ¬ c3 (node p1713 (node (node (node (node p1714 p1714) p1715) (node (node p1713 p1713) p1716)) (node (node p1714 p1714) p1715))) (node (node (node (node (node (node (node (node (node (node p1714 p1714) p1715) (node (node p1713 p1713) p1716)) (node (node p1714 p1714) p1715)) (node (node (node (node p1714 p1714) p1715) (node (node p1713 p1713) p1716)) (node (node p1714 p1714) p1715))) p1585) (node (node p1583 p1583) p1586)) (node (node (node (node (node (node p1714 p1714) p1715) (node (node p1713 p1713) p1716)) (node (node p1714 p1714) p1715)) (node (node (node (node p1714 p1714) p1715) (node (node p1713 p1713) p1716)) (node (node p1714 p1714) p1715))) p1585)) (node (node (node (node (node (node (node (node p1714 p1714) p1715) (node (node p1713 p1713) p1716)) (node (node p1714 p1714) p1715)) (node (node (node (node p1714 p1714) p1715) (node (node p1713 p1713) p1716)) (node (node p1714 p1714) p1715))) p1585) (node (node p1583 p1583) p1586)) (node (node (node (node (node (node p1714 p1714) p1715) (node (node p1713 p1713) p1716)) (node (node p1714 p1714) p1715)) (node (node (node (node p1714 p1714) p1715) (node (node p1713 p1713) p1716)) (node (node p1714 p1714) p1715))) p1585))) p1714) := by
                intro h
                obtain ⟨p1755, p1756, p1757, p1758, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn189 : ¬ c4 (node p1713 (node (node (node (node p1714 p1714) p1715) (node (node p1713 p1713) p1716)) (node (node p1714 p1714) p1715))) (node (node (node (node (node (node (node (node (node (node p1714 p1714) p1715) (node (node p1713 p1713) p1716)) (node (node p1714 p1714) p1715)) (node (node (node (node p1714 p1714) p1715) (node (node p1713 p1713) p1716)) (node (node p1714 p1714) p1715))) p1585) (node (node p1583 p1583) p1586)) (node (node (node (node (node (node p1714 p1714) p1715) (node (node p1713 p1713) p1716)) (node (node p1714 p1714) p1715)) (node (node (node (node p1714 p1714) p1715) (node (node p1713 p1713) p1716)) (node (node p1714 p1714) p1715))) p1585)) (node (node (node (node (node (node (node (node p1714 p1714) p1715) (node (node p1713 p1713) p1716)) (node (node p1714 p1714) p1715)) (node (node (node (node p1714 p1714) p1715) (node (node p1713 p1713) p1716)) (node (node p1714 p1714) p1715))) p1585) (node (node p1583 p1583) p1586)) (node (node (node (node (node (node p1714 p1714) p1715) (node (node p1713 p1713) p1716)) (node (node p1714 p1714) p1715)) (node (node (node (node p1714 p1714) p1715) (node (node p1713 p1713) p1716)) (node (node p1714 p1714) p1715))) p1585))) p1714) := by
                intro h
                obtain ⟨p1759, p1760, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn186 hn187 hn188 hn189]
              show (node (node (node (node (node (node (node (node p1714 p1714) p1715) (node (node p1713 p1713) p1716)) (node (node p1714 p1714) p1715)) (node (node (node (node p1714 p1714) p1715) (node (node p1713 p1713) p1716)) (node (node p1714 p1714) p1715))) p1585) (node (node p1583 p1583) p1586)) (node (node (node (node (node (node p1714 p1714) p1715) (node (node p1713 p1713) p1716)) (node (node p1714 p1714) p1715)) (node (node (node (node p1714 p1714) p1715) (node (node p1713 p1713) p1716)) (node (node p1714 p1714) p1715))) p1585)) = (op (op (node (node p1713 (node (node (node (node p1714 p1714) p1715) (node (node p1713 p1713) p1716)) (node (node p1714 p1714) p1715))) (node (node (node (node (node (node (node (node (node (node p1714 p1714) p1715) (node (node p1713 p1713) p1716)) (node (node p1714 p1714) p1715)) (node (node (node (node p1714 p1714) p1715) (node (node p1713 p1713) p1716)) (node (node p1714 p1714) p1715))) p1585) (node (node p1583 p1583) p1586)) (node (node (node (node (node (node p1714 p1714) p1715) (node (node p1713 p1713) p1716)) (node (node p1714 p1714) p1715)) (node (node (node (node p1714 p1714) p1715) (node (node p1713 p1713) p1716)) (node (node p1714 p1714) p1715))) p1585)) (node (node (node (node (node (node (node (node p1714 p1714) p1715) (node (node p1713 p1713) p1716)) (node (node p1714 p1714) p1715)) (node (node (node (node p1714 p1714) p1715) (node (node p1713 p1713) p1716)) (node (node p1714 p1714) p1715))) p1585) (node (node p1583 p1583) p1586)) (node (node (node (node (node (node p1714 p1714) p1715) (node (node p1713 p1713) p1716)) (node (node p1714 p1714) p1715)) (node (node (node (node p1714 p1714) p1715) (node (node p1713 p1713) p1716)) (node (node p1714 p1714) p1715))) p1585))) p1714)) (node p1713 (node (node (node (node p1714 p1714) p1715) (node (node p1713 p1713) p1716)) (node (node p1714 p1714) p1715)))) (node p1713 (node (node (node (node p1714 p1714) p1715) (node (node p1713 p1713) p1716)) (node (node p1714 p1714) p1715))))
              have hn190 : ¬ c1 (node (node p1713 (node (node (node (node p1714 p1714) p1715) (node (node p1713 p1713) p1716)) (node (node p1714 p1714) p1715))) (node (node (node (node (node (node (node (node (node (node p1714 p1714) p1715) (node (node p1713 p1713) p1716)) (node (node p1714 p1714) p1715)) (node (node (node (node p1714 p1714) p1715) (node (node p1713 p1713) p1716)) (node (node p1714 p1714) p1715))) p1585) (node (node p1583 p1583) p1586)) (node (node (node (node (node (node p1714 p1714) p1715) (node (node p1713 p1713) p1716)) (node (node p1714 p1714) p1715)) (node (node (node (node p1714 p1714) p1715) (node (node p1713 p1713) p1716)) (node (node p1714 p1714) p1715))) p1585)) (node (node (node (node (node (node (node (node p1714 p1714) p1715) (node (node p1713 p1713) p1716)) (node (node p1714 p1714) p1715)) (node (node (node (node p1714 p1714) p1715) (node (node p1713 p1713) p1716)) (node (node p1714 p1714) p1715))) p1585) (node (node p1583 p1583) p1586)) (node (node (node (node (node (node p1714 p1714) p1715) (node (node p1713 p1713) p1716)) (node (node p1714 p1714) p1715)) (node (node (node (node p1714 p1714) p1715) (node (node p1713 p1713) p1716)) (node (node p1714 p1714) p1715))) p1585))) p1714)) (node p1713 (node (node (node (node p1714 p1714) p1715) (node (node p1713 p1713) p1716)) (node (node p1714 p1714) p1715))) := by
                intro h
                obtain ⟨p1761, p1762, p1763, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn191 : ¬ c2 (node (node p1713 (node (node (node (node p1714 p1714) p1715) (node (node p1713 p1713) p1716)) (node (node p1714 p1714) p1715))) (node (node (node (node (node (node (node (node (node (node p1714 p1714) p1715) (node (node p1713 p1713) p1716)) (node (node p1714 p1714) p1715)) (node (node (node (node p1714 p1714) p1715) (node (node p1713 p1713) p1716)) (node (node p1714 p1714) p1715))) p1585) (node (node p1583 p1583) p1586)) (node (node (node (node (node (node p1714 p1714) p1715) (node (node p1713 p1713) p1716)) (node (node p1714 p1714) p1715)) (node (node (node (node p1714 p1714) p1715) (node (node p1713 p1713) p1716)) (node (node p1714 p1714) p1715))) p1585)) (node (node (node (node (node (node (node (node p1714 p1714) p1715) (node (node p1713 p1713) p1716)) (node (node p1714 p1714) p1715)) (node (node (node (node p1714 p1714) p1715) (node (node p1713 p1713) p1716)) (node (node p1714 p1714) p1715))) p1585) (node (node p1583 p1583) p1586)) (node (node (node (node (node (node p1714 p1714) p1715) (node (node p1713 p1713) p1716)) (node (node p1714 p1714) p1715)) (node (node (node (node p1714 p1714) p1715) (node (node p1713 p1713) p1716)) (node (node p1714 p1714) p1715))) p1585))) p1714)) (node p1713 (node (node (node (node p1714 p1714) p1715) (node (node p1713 p1713) p1716)) (node (node p1714 p1714) p1715))) := by
                intro h
                obtain ⟨p1764, p1765, p1766, p1767, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn192 : ¬ c3 (node (node p1713 (node (node (node (node p1714 p1714) p1715) (node (node p1713 p1713) p1716)) (node (node p1714 p1714) p1715))) (node (node (node (node (node (node (node (node (node (node p1714 p1714) p1715) (node (node p1713 p1713) p1716)) (node (node p1714 p1714) p1715)) (node (node (node (node p1714 p1714) p1715) (node (node p1713 p1713) p1716)) (node (node p1714 p1714) p1715))) p1585) (node (node p1583 p1583) p1586)) (node (node (node (node (node (node p1714 p1714) p1715) (node (node p1713 p1713) p1716)) (node (node p1714 p1714) p1715)) (node (node (node (node p1714 p1714) p1715) (node (node p1713 p1713) p1716)) (node (node p1714 p1714) p1715))) p1585)) (node (node (node (node (node (node (node (node p1714 p1714) p1715) (node (node p1713 p1713) p1716)) (node (node p1714 p1714) p1715)) (node (node (node (node p1714 p1714) p1715) (node (node p1713 p1713) p1716)) (node (node p1714 p1714) p1715))) p1585) (node (node p1583 p1583) p1586)) (node (node (node (node (node (node p1714 p1714) p1715) (node (node p1713 p1713) p1716)) (node (node p1714 p1714) p1715)) (node (node (node (node p1714 p1714) p1715) (node (node p1713 p1713) p1716)) (node (node p1714 p1714) p1715))) p1585))) p1714)) (node p1713 (node (node (node (node p1714 p1714) p1715) (node (node p1713 p1713) p1716)) (node (node p1714 p1714) p1715))) := by
                intro h
                obtain ⟨p1768, p1769, p1770, p1771, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn193 : ¬ c4 (node (node p1713 (node (node (node (node p1714 p1714) p1715) (node (node p1713 p1713) p1716)) (node (node p1714 p1714) p1715))) (node (node (node (node (node (node (node (node (node (node p1714 p1714) p1715) (node (node p1713 p1713) p1716)) (node (node p1714 p1714) p1715)) (node (node (node (node p1714 p1714) p1715) (node (node p1713 p1713) p1716)) (node (node p1714 p1714) p1715))) p1585) (node (node p1583 p1583) p1586)) (node (node (node (node (node (node p1714 p1714) p1715) (node (node p1713 p1713) p1716)) (node (node p1714 p1714) p1715)) (node (node (node (node p1714 p1714) p1715) (node (node p1713 p1713) p1716)) (node (node p1714 p1714) p1715))) p1585)) (node (node (node (node (node (node (node (node p1714 p1714) p1715) (node (node p1713 p1713) p1716)) (node (node p1714 p1714) p1715)) (node (node (node (node p1714 p1714) p1715) (node (node p1713 p1713) p1716)) (node (node p1714 p1714) p1715))) p1585) (node (node p1583 p1583) p1586)) (node (node (node (node (node (node p1714 p1714) p1715) (node (node p1713 p1713) p1716)) (node (node p1714 p1714) p1715)) (node (node (node (node p1714 p1714) p1715) (node (node p1713 p1713) p1716)) (node (node p1714 p1714) p1715))) p1585))) p1714)) (node p1713 (node (node (node (node p1714 p1714) p1715) (node (node p1713 p1713) p1716)) (node (node p1714 p1714) p1715))) := by
                intro h
                obtain ⟨p1772, p1773, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn190 hn191 hn192 hn193]
              show (node (node (node (node (node (node (node (node p1714 p1714) p1715) (node (node p1713 p1713) p1716)) (node (node p1714 p1714) p1715)) (node (node (node (node p1714 p1714) p1715) (node (node p1713 p1713) p1716)) (node (node p1714 p1714) p1715))) p1585) (node (node p1583 p1583) p1586)) (node (node (node (node (node (node p1714 p1714) p1715) (node (node p1713 p1713) p1716)) (node (node p1714 p1714) p1715)) (node (node (node (node p1714 p1714) p1715) (node (node p1713 p1713) p1716)) (node (node p1714 p1714) p1715))) p1585)) = (op (node (node (node p1713 (node (node (node (node p1714 p1714) p1715) (node (node p1713 p1713) p1716)) (node (node p1714 p1714) p1715))) (node (node (node (node (node (node (node (node (node (node p1714 p1714) p1715) (node (node p1713 p1713) p1716)) (node (node p1714 p1714) p1715)) (node (node (node (node p1714 p1714) p1715) (node (node p1713 p1713) p1716)) (node (node p1714 p1714) p1715))) p1585) (node (node p1583 p1583) p1586)) (node (node (node (node (node (node p1714 p1714) p1715) (node (node p1713 p1713) p1716)) (node (node p1714 p1714) p1715)) (node (node (node (node p1714 p1714) p1715) (node (node p1713 p1713) p1716)) (node (node p1714 p1714) p1715))) p1585)) (node (node (node (node (node (node (node (node p1714 p1714) p1715) (node (node p1713 p1713) p1716)) (node (node p1714 p1714) p1715)) (node (node (node (node p1714 p1714) p1715) (node (node p1713 p1713) p1716)) (node (node p1714 p1714) p1715))) p1585) (node (node p1583 p1583) p1586)) (node (node (node (node (node (node p1714 p1714) p1715) (node (node p1713 p1713) p1716)) (node (node p1714 p1714) p1715)) (node (node (node (node p1714 p1714) p1715) (node (node p1713 p1713) p1716)) (node (node p1714 p1714) p1715))) p1585))) p1714)) (node p1713 (node (node (node (node p1714 p1714) p1715) (node (node p1713 p1713) p1716)) (node (node p1714 p1714) p1715)))) (node p1713 (node (node (node (node p1714 p1714) p1715) (node (node p1713 p1713) p1716)) (node (node p1714 p1714) p1715))))
              have hy194 : c1 (node (node (node p1713 (node (node (node (node p1714 p1714) p1715) (node (node p1713 p1713) p1716)) (node (node p1714 p1714) p1715))) (node (node (node (node (node (node (node (node (node (node p1714 p1714) p1715) (node (node p1713 p1713) p1716)) (node (node p1714 p1714) p1715)) (node (node (node (node p1714 p1714) p1715) (node (node p1713 p1713) p1716)) (node (node p1714 p1714) p1715))) p1585) (node (node p1583 p1583) p1586)) (node (node (node (node (node (node p1714 p1714) p1715) (node (node p1713 p1713) p1716)) (node (node p1714 p1714) p1715)) (node (node (node (node p1714 p1714) p1715) (node (node p1713 p1713) p1716)) (node (node p1714 p1714) p1715))) p1585)) (node (node (node (node (node (node (node (node p1714 p1714) p1715) (node (node p1713 p1713) p1716)) (node (node p1714 p1714) p1715)) (node (node (node (node p1714 p1714) p1715) (node (node p1713 p1713) p1716)) (node (node p1714 p1714) p1715))) p1585) (node (node p1583 p1583) p1586)) (node (node (node (node (node (node p1714 p1714) p1715) (node (node p1713 p1713) p1716)) (node (node p1714 p1714) p1715)) (node (node (node (node p1714 p1714) p1715) (node (node p1713 p1713) p1716)) (node (node p1714 p1714) p1715))) p1585))) p1714)) (node p1713 (node (node (node (node p1714 p1714) p1715) (node (node p1713 p1713) p1716)) (node (node p1714 p1714) p1715)))) (node p1713 (node (node (node (node p1714 p1714) p1715) (node (node p1713 p1713) p1716)) (node (node p1714 p1714) p1715))) := c1_intro (node p1713 (node (node (node (node p1714 p1714) p1715) (node (node p1713 p1713) p1716)) (node (node p1714 p1714) p1715))) (node (node (node (node (node (node (node (node p1714 p1714) p1715) (node (node p1713 p1713) p1716)) (node (node p1714 p1714) p1715)) (node (node (node (node p1714 p1714) p1715) (node (node p1713 p1713) p1716)) (node (node p1714 p1714) p1715))) p1585) (node (node p1583 p1583) p1586)) (node (node (node (node (node (node p1714 p1714) p1715) (node (node p1713 p1713) p1716)) (node (node p1714 p1714) p1715)) (node (node (node (node p1714 p1714) p1715) (node (node p1713 p1713) p1716)) (node (node p1714 p1714) p1715))) p1585)) p1714
              rw [op_c1 hy194]
              show (node (node (node (node (node (node (node (node p1714 p1714) p1715) (node (node p1713 p1713) p1716)) (node (node p1714 p1714) p1715)) (node (node (node (node p1714 p1714) p1715) (node (node p1713 p1713) p1716)) (node (node p1714 p1714) p1715))) p1585) (node (node p1583 p1583) p1586)) (node (node (node (node (node (node p1714 p1714) p1715) (node (node p1713 p1713) p1716)) (node (node p1714 p1714) p1715)) (node (node (node (node p1714 p1714) p1715) (node (node p1713 p1713) p1716)) (node (node p1714 p1714) p1715))) p1585)) = (node (node (node (node (node (node (node (node p1714 p1714) p1715) (node (node p1713 p1713) p1716)) (node (node p1714 p1714) p1715)) (node (node (node (node p1714 p1714) p1715) (node (node p1713 p1713) p1716)) (node (node p1714 p1714) p1715))) p1585) (node (node p1583 p1583) p1586)) (node (node (node (node (node (node p1714 p1714) p1715) (node (node p1713 p1713) p1716)) (node (node p1714 p1714) p1715)) (node (node (node (node p1714 p1714) p1715) (node (node p1713 p1713) p1716)) (node (node p1714 p1714) p1715))) p1585))
              rfl
            · by_cases hm195 : c4 v1 p1584
              · obtain ⟨p1777, p1778, ea195, eb195⟩ := c4_elim hm195
                have e195_0 : (node p1777 (node p1777 (node (node (node (node p1777 p1777) p1778) (node (node p1777 p1777) p1778)) (node (node p1777 p1777) p1778)))) = v1 := by grind
                subst e195_0
                have e195_1 : (node p1777 (node (node (node (node p1777 p1777) p1778) (node (node p1777 p1777) p1778)) (node (node p1777 p1777) p1778))) = p1584 := by grind
                subst e195_1
                rw [op_c4 hm153 hm167 hm181 hm195]
                show (node (node (node (node (node p1777 (node (node (node (node p1777 p1777) p1778) (node (node p1777 p1777) p1778)) (node (node p1777 p1777) p1778))) (node p1777 (node (node (node (node p1777 p1777) p1778) (node (node p1777 p1777) p1778)) (node (node p1777 p1777) p1778)))) p1585) (node (node p1583 p1583) p1586)) (node (node (node p1777 (node (node (node (node p1777 p1777) p1778) (node (node p1777 p1777) p1778)) (node (node p1777 p1777) p1778))) (node p1777 (node (node (node (node p1777 p1777) p1778) (node (node p1777 p1777) p1778)) (node (node p1777 p1777) p1778)))) p1585)) = (op (op (op (node p1777 (node p1777 (node (node (node (node p1777 p1777) p1778) (node (node p1777 p1777) p1778)) (node (node p1777 p1777) p1778)))) (op (node (node (node (node (node (node p1777 (node (node (node (node p1777 p1777) p1778) (node (node p1777 p1777) p1778)) (node (node p1777 p1777) p1778))) (node p1777 (node (node (node (node p1777 p1777) p1778) (node (node p1777 p1777) p1778)) (node (node p1777 p1777) p1778)))) p1585) (node (node p1583 p1583) p1586)) (node (node (node p1777 (node (node (node (node p1777 p1777) p1778) (node (node p1777 p1777) p1778)) (node (node p1777 p1777) p1778))) (node p1777 (node (node (node (node p1777 p1777) p1778) (node (node p1777 p1777) p1778)) (node (node p1777 p1777) p1778)))) p1585)) (node (node (node (node (node p1777 (node (node (node (node p1777 p1777) p1778) (node (node p1777 p1777) p1778)) (node (node p1777 p1777) p1778))) (node p1777 (node (node (node (node p1777 p1777) p1778) (node (node p1777 p1777) p1778)) (node (node p1777 p1777) p1778)))) p1585) (node (node p1583 p1583) p1586)) (node (node (node p1777 (node (node (node (node p1777 p1777) p1778) (node (node p1777 p1777) p1778)) (node (node p1777 p1777) p1778))) (node p1777 (node (node (node (node p1777 p1777) p1778) (node (node p1777 p1777) p1778)) (node (node p1777 p1777) p1778)))) p1585))) (node (node p1777 p1777) p1778))) (node p1777 (node p1777 (node (node (node (node p1777 p1777) p1778) (node (node p1777 p1777) p1778)) (node (node p1777 p1777) p1778))))) (node p1777 (node p1777 (node (node (node (node p1777 p1777) p1778) (node (node p1777 p1777) p1778)) (node (node p1777 p1777) p1778)))))
                have hn196 : ¬ c1 (node (node (node (node (node (node p1777 (node (node (node (node p1777 p1777) p1778) (node (node p1777 p1777) p1778)) (node (node p1777 p1777) p1778))) (node p1777 (node (node (node (node p1777 p1777) p1778) (node (node p1777 p1777) p1778)) (node (node p1777 p1777) p1778)))) p1585) (node (node p1583 p1583) p1586)) (node (node (node p1777 (node (node (node (node p1777 p1777) p1778) (node (node p1777 p1777) p1778)) (node (node p1777 p1777) p1778))) (node p1777 (node (node (node (node p1777 p1777) p1778) (node (node p1777 p1777) p1778)) (node (node p1777 p1777) p1778)))) p1585)) (node (node (node (node (node p1777 (node (node (node (node p1777 p1777) p1778) (node (node p1777 p1777) p1778)) (node (node p1777 p1777) p1778))) (node p1777 (node (node (node (node p1777 p1777) p1778) (node (node p1777 p1777) p1778)) (node (node p1777 p1777) p1778)))) p1585) (node (node p1583 p1583) p1586)) (node (node (node p1777 (node (node (node (node p1777 p1777) p1778) (node (node p1777 p1777) p1778)) (node (node p1777 p1777) p1778))) (node p1777 (node (node (node (node p1777 p1777) p1778) (node (node p1777 p1777) p1778)) (node (node p1777 p1777) p1778)))) p1585))) (node (node p1777 p1777) p1778) := by
                  intro h
                  obtain ⟨p1799, p1800, p1801, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn197 : ¬ c2 (node (node (node (node (node (node p1777 (node (node (node (node p1777 p1777) p1778) (node (node p1777 p1777) p1778)) (node (node p1777 p1777) p1778))) (node p1777 (node (node (node (node p1777 p1777) p1778) (node (node p1777 p1777) p1778)) (node (node p1777 p1777) p1778)))) p1585) (node (node p1583 p1583) p1586)) (node (node (node p1777 (node (node (node (node p1777 p1777) p1778) (node (node p1777 p1777) p1778)) (node (node p1777 p1777) p1778))) (node p1777 (node (node (node (node p1777 p1777) p1778) (node (node p1777 p1777) p1778)) (node (node p1777 p1777) p1778)))) p1585)) (node (node (node (node (node p1777 (node (node (node (node p1777 p1777) p1778) (node (node p1777 p1777) p1778)) (node (node p1777 p1777) p1778))) (node p1777 (node (node (node (node p1777 p1777) p1778) (node (node p1777 p1777) p1778)) (node (node p1777 p1777) p1778)))) p1585) (node (node p1583 p1583) p1586)) (node (node (node p1777 (node (node (node (node p1777 p1777) p1778) (node (node p1777 p1777) p1778)) (node (node p1777 p1777) p1778))) (node p1777 (node (node (node (node p1777 p1777) p1778) (node (node p1777 p1777) p1778)) (node (node p1777 p1777) p1778)))) p1585))) (node (node p1777 p1777) p1778) := by
                  intro h
                  obtain ⟨p1802, p1803, p1804, p1805, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn198 : ¬ c3 (node (node (node (node (node (node p1777 (node (node (node (node p1777 p1777) p1778) (node (node p1777 p1777) p1778)) (node (node p1777 p1777) p1778))) (node p1777 (node (node (node (node p1777 p1777) p1778) (node (node p1777 p1777) p1778)) (node (node p1777 p1777) p1778)))) p1585) (node (node p1583 p1583) p1586)) (node (node (node p1777 (node (node (node (node p1777 p1777) p1778) (node (node p1777 p1777) p1778)) (node (node p1777 p1777) p1778))) (node p1777 (node (node (node (node p1777 p1777) p1778) (node (node p1777 p1777) p1778)) (node (node p1777 p1777) p1778)))) p1585)) (node (node (node (node (node p1777 (node (node (node (node p1777 p1777) p1778) (node (node p1777 p1777) p1778)) (node (node p1777 p1777) p1778))) (node p1777 (node (node (node (node p1777 p1777) p1778) (node (node p1777 p1777) p1778)) (node (node p1777 p1777) p1778)))) p1585) (node (node p1583 p1583) p1586)) (node (node (node p1777 (node (node (node (node p1777 p1777) p1778) (node (node p1777 p1777) p1778)) (node (node p1777 p1777) p1778))) (node p1777 (node (node (node (node p1777 p1777) p1778) (node (node p1777 p1777) p1778)) (node (node p1777 p1777) p1778)))) p1585))) (node (node p1777 p1777) p1778) := by
                  intro h
                  obtain ⟨p1806, p1807, p1808, p1809, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn199 : ¬ c4 (node (node (node (node (node (node p1777 (node (node (node (node p1777 p1777) p1778) (node (node p1777 p1777) p1778)) (node (node p1777 p1777) p1778))) (node p1777 (node (node (node (node p1777 p1777) p1778) (node (node p1777 p1777) p1778)) (node (node p1777 p1777) p1778)))) p1585) (node (node p1583 p1583) p1586)) (node (node (node p1777 (node (node (node (node p1777 p1777) p1778) (node (node p1777 p1777) p1778)) (node (node p1777 p1777) p1778))) (node p1777 (node (node (node (node p1777 p1777) p1778) (node (node p1777 p1777) p1778)) (node (node p1777 p1777) p1778)))) p1585)) (node (node (node (node (node p1777 (node (node (node (node p1777 p1777) p1778) (node (node p1777 p1777) p1778)) (node (node p1777 p1777) p1778))) (node p1777 (node (node (node (node p1777 p1777) p1778) (node (node p1777 p1777) p1778)) (node (node p1777 p1777) p1778)))) p1585) (node (node p1583 p1583) p1586)) (node (node (node p1777 (node (node (node (node p1777 p1777) p1778) (node (node p1777 p1777) p1778)) (node (node p1777 p1777) p1778))) (node p1777 (node (node (node (node p1777 p1777) p1778) (node (node p1777 p1777) p1778)) (node (node p1777 p1777) p1778)))) p1585))) (node (node p1777 p1777) p1778) := by
                  intro h
                  obtain ⟨p1810, p1811, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                rw [op_free hn196 hn197 hn198 hn199]
                show (node (node (node (node (node p1777 (node (node (node (node p1777 p1777) p1778) (node (node p1777 p1777) p1778)) (node (node p1777 p1777) p1778))) (node p1777 (node (node (node (node p1777 p1777) p1778) (node (node p1777 p1777) p1778)) (node (node p1777 p1777) p1778)))) p1585) (node (node p1583 p1583) p1586)) (node (node (node p1777 (node (node (node (node p1777 p1777) p1778) (node (node p1777 p1777) p1778)) (node (node p1777 p1777) p1778))) (node p1777 (node (node (node (node p1777 p1777) p1778) (node (node p1777 p1777) p1778)) (node (node p1777 p1777) p1778)))) p1585)) = (op (op (op (node p1777 (node p1777 (node (node (node (node p1777 p1777) p1778) (node (node p1777 p1777) p1778)) (node (node p1777 p1777) p1778)))) (node (node (node (node (node (node (node p1777 (node (node (node (node p1777 p1777) p1778) (node (node p1777 p1777) p1778)) (node (node p1777 p1777) p1778))) (node p1777 (node (node (node (node p1777 p1777) p1778) (node (node p1777 p1777) p1778)) (node (node p1777 p1777) p1778)))) p1585) (node (node p1583 p1583) p1586)) (node (node (node p1777 (node (node (node (node p1777 p1777) p1778) (node (node p1777 p1777) p1778)) (node (node p1777 p1777) p1778))) (node p1777 (node (node (node (node p1777 p1777) p1778) (node (node p1777 p1777) p1778)) (node (node p1777 p1777) p1778)))) p1585)) (node (node (node (node (node p1777 (node (node (node (node p1777 p1777) p1778) (node (node p1777 p1777) p1778)) (node (node p1777 p1777) p1778))) (node p1777 (node (node (node (node p1777 p1777) p1778) (node (node p1777 p1777) p1778)) (node (node p1777 p1777) p1778)))) p1585) (node (node p1583 p1583) p1586)) (node (node (node p1777 (node (node (node (node p1777 p1777) p1778) (node (node p1777 p1777) p1778)) (node (node p1777 p1777) p1778))) (node p1777 (node (node (node (node p1777 p1777) p1778) (node (node p1777 p1777) p1778)) (node (node p1777 p1777) p1778)))) p1585))) (node (node p1777 p1777) p1778))) (node p1777 (node p1777 (node (node (node (node p1777 p1777) p1778) (node (node p1777 p1777) p1778)) (node (node p1777 p1777) p1778))))) (node p1777 (node p1777 (node (node (node (node p1777 p1777) p1778) (node (node p1777 p1777) p1778)) (node (node p1777 p1777) p1778)))))
                have hn200 : ¬ c1 (node p1777 (node p1777 (node (node (node (node p1777 p1777) p1778) (node (node p1777 p1777) p1778)) (node (node p1777 p1777) p1778)))) (node (node (node (node (node (node (node p1777 (node (node (node (node p1777 p1777) p1778) (node (node p1777 p1777) p1778)) (node (node p1777 p1777) p1778))) (node p1777 (node (node (node (node p1777 p1777) p1778) (node (node p1777 p1777) p1778)) (node (node p1777 p1777) p1778)))) p1585) (node (node p1583 p1583) p1586)) (node (node (node p1777 (node (node (node (node p1777 p1777) p1778) (node (node p1777 p1777) p1778)) (node (node p1777 p1777) p1778))) (node p1777 (node (node (node (node p1777 p1777) p1778) (node (node p1777 p1777) p1778)) (node (node p1777 p1777) p1778)))) p1585)) (node (node (node (node (node p1777 (node (node (node (node p1777 p1777) p1778) (node (node p1777 p1777) p1778)) (node (node p1777 p1777) p1778))) (node p1777 (node (node (node (node p1777 p1777) p1778) (node (node p1777 p1777) p1778)) (node (node p1777 p1777) p1778)))) p1585) (node (node p1583 p1583) p1586)) (node (node (node p1777 (node (node (node (node p1777 p1777) p1778) (node (node p1777 p1777) p1778)) (node (node p1777 p1777) p1778))) (node p1777 (node (node (node (node p1777 p1777) p1778) (node (node p1777 p1777) p1778)) (node (node p1777 p1777) p1778)))) p1585))) (node (node p1777 p1777) p1778)) := by
                  intro h
                  obtain ⟨p1812, p1813, p1814, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn201 : ¬ c2 (node p1777 (node p1777 (node (node (node (node p1777 p1777) p1778) (node (node p1777 p1777) p1778)) (node (node p1777 p1777) p1778)))) (node (node (node (node (node (node (node p1777 (node (node (node (node p1777 p1777) p1778) (node (node p1777 p1777) p1778)) (node (node p1777 p1777) p1778))) (node p1777 (node (node (node (node p1777 p1777) p1778) (node (node p1777 p1777) p1778)) (node (node p1777 p1777) p1778)))) p1585) (node (node p1583 p1583) p1586)) (node (node (node p1777 (node (node (node (node p1777 p1777) p1778) (node (node p1777 p1777) p1778)) (node (node p1777 p1777) p1778))) (node p1777 (node (node (node (node p1777 p1777) p1778) (node (node p1777 p1777) p1778)) (node (node p1777 p1777) p1778)))) p1585)) (node (node (node (node (node p1777 (node (node (node (node p1777 p1777) p1778) (node (node p1777 p1777) p1778)) (node (node p1777 p1777) p1778))) (node p1777 (node (node (node (node p1777 p1777) p1778) (node (node p1777 p1777) p1778)) (node (node p1777 p1777) p1778)))) p1585) (node (node p1583 p1583) p1586)) (node (node (node p1777 (node (node (node (node p1777 p1777) p1778) (node (node p1777 p1777) p1778)) (node (node p1777 p1777) p1778))) (node p1777 (node (node (node (node p1777 p1777) p1778) (node (node p1777 p1777) p1778)) (node (node p1777 p1777) p1778)))) p1585))) (node (node p1777 p1777) p1778)) := by
                  intro h
                  obtain ⟨p1815, p1816, p1817, p1818, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn202 : ¬ c3 (node p1777 (node p1777 (node (node (node (node p1777 p1777) p1778) (node (node p1777 p1777) p1778)) (node (node p1777 p1777) p1778)))) (node (node (node (node (node (node (node p1777 (node (node (node (node p1777 p1777) p1778) (node (node p1777 p1777) p1778)) (node (node p1777 p1777) p1778))) (node p1777 (node (node (node (node p1777 p1777) p1778) (node (node p1777 p1777) p1778)) (node (node p1777 p1777) p1778)))) p1585) (node (node p1583 p1583) p1586)) (node (node (node p1777 (node (node (node (node p1777 p1777) p1778) (node (node p1777 p1777) p1778)) (node (node p1777 p1777) p1778))) (node p1777 (node (node (node (node p1777 p1777) p1778) (node (node p1777 p1777) p1778)) (node (node p1777 p1777) p1778)))) p1585)) (node (node (node (node (node p1777 (node (node (node (node p1777 p1777) p1778) (node (node p1777 p1777) p1778)) (node (node p1777 p1777) p1778))) (node p1777 (node (node (node (node p1777 p1777) p1778) (node (node p1777 p1777) p1778)) (node (node p1777 p1777) p1778)))) p1585) (node (node p1583 p1583) p1586)) (node (node (node p1777 (node (node (node (node p1777 p1777) p1778) (node (node p1777 p1777) p1778)) (node (node p1777 p1777) p1778))) (node p1777 (node (node (node (node p1777 p1777) p1778) (node (node p1777 p1777) p1778)) (node (node p1777 p1777) p1778)))) p1585))) (node (node p1777 p1777) p1778)) := by
                  intro h
                  obtain ⟨p1819, p1820, p1821, p1822, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn203 : ¬ c4 (node p1777 (node p1777 (node (node (node (node p1777 p1777) p1778) (node (node p1777 p1777) p1778)) (node (node p1777 p1777) p1778)))) (node (node (node (node (node (node (node p1777 (node (node (node (node p1777 p1777) p1778) (node (node p1777 p1777) p1778)) (node (node p1777 p1777) p1778))) (node p1777 (node (node (node (node p1777 p1777) p1778) (node (node p1777 p1777) p1778)) (node (node p1777 p1777) p1778)))) p1585) (node (node p1583 p1583) p1586)) (node (node (node p1777 (node (node (node (node p1777 p1777) p1778) (node (node p1777 p1777) p1778)) (node (node p1777 p1777) p1778))) (node p1777 (node (node (node (node p1777 p1777) p1778) (node (node p1777 p1777) p1778)) (node (node p1777 p1777) p1778)))) p1585)) (node (node (node (node (node p1777 (node (node (node (node p1777 p1777) p1778) (node (node p1777 p1777) p1778)) (node (node p1777 p1777) p1778))) (node p1777 (node (node (node (node p1777 p1777) p1778) (node (node p1777 p1777) p1778)) (node (node p1777 p1777) p1778)))) p1585) (node (node p1583 p1583) p1586)) (node (node (node p1777 (node (node (node (node p1777 p1777) p1778) (node (node p1777 p1777) p1778)) (node (node p1777 p1777) p1778))) (node p1777 (node (node (node (node p1777 p1777) p1778) (node (node p1777 p1777) p1778)) (node (node p1777 p1777) p1778)))) p1585))) (node (node p1777 p1777) p1778)) := by
                  intro h
                  obtain ⟨p1823, p1824, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                rw [op_free hn200 hn201 hn202 hn203]
                show (node (node (node (node (node p1777 (node (node (node (node p1777 p1777) p1778) (node (node p1777 p1777) p1778)) (node (node p1777 p1777) p1778))) (node p1777 (node (node (node (node p1777 p1777) p1778) (node (node p1777 p1777) p1778)) (node (node p1777 p1777) p1778)))) p1585) (node (node p1583 p1583) p1586)) (node (node (node p1777 (node (node (node (node p1777 p1777) p1778) (node (node p1777 p1777) p1778)) (node (node p1777 p1777) p1778))) (node p1777 (node (node (node (node p1777 p1777) p1778) (node (node p1777 p1777) p1778)) (node (node p1777 p1777) p1778)))) p1585)) = (op (op (node (node p1777 (node p1777 (node (node (node (node p1777 p1777) p1778) (node (node p1777 p1777) p1778)) (node (node p1777 p1777) p1778)))) (node (node (node (node (node (node (node p1777 (node (node (node (node p1777 p1777) p1778) (node (node p1777 p1777) p1778)) (node (node p1777 p1777) p1778))) (node p1777 (node (node (node (node p1777 p1777) p1778) (node (node p1777 p1777) p1778)) (node (node p1777 p1777) p1778)))) p1585) (node (node p1583 p1583) p1586)) (node (node (node p1777 (node (node (node (node p1777 p1777) p1778) (node (node p1777 p1777) p1778)) (node (node p1777 p1777) p1778))) (node p1777 (node (node (node (node p1777 p1777) p1778) (node (node p1777 p1777) p1778)) (node (node p1777 p1777) p1778)))) p1585)) (node (node (node (node (node p1777 (node (node (node (node p1777 p1777) p1778) (node (node p1777 p1777) p1778)) (node (node p1777 p1777) p1778))) (node p1777 (node (node (node (node p1777 p1777) p1778) (node (node p1777 p1777) p1778)) (node (node p1777 p1777) p1778)))) p1585) (node (node p1583 p1583) p1586)) (node (node (node p1777 (node (node (node (node p1777 p1777) p1778) (node (node p1777 p1777) p1778)) (node (node p1777 p1777) p1778))) (node p1777 (node (node (node (node p1777 p1777) p1778) (node (node p1777 p1777) p1778)) (node (node p1777 p1777) p1778)))) p1585))) (node (node p1777 p1777) p1778))) (node p1777 (node p1777 (node (node (node (node p1777 p1777) p1778) (node (node p1777 p1777) p1778)) (node (node p1777 p1777) p1778))))) (node p1777 (node p1777 (node (node (node (node p1777 p1777) p1778) (node (node p1777 p1777) p1778)) (node (node p1777 p1777) p1778)))))
                have hn204 : ¬ c1 (node (node p1777 (node p1777 (node (node (node (node p1777 p1777) p1778) (node (node p1777 p1777) p1778)) (node (node p1777 p1777) p1778)))) (node (node (node (node (node (node (node p1777 (node (node (node (node p1777 p1777) p1778) (node (node p1777 p1777) p1778)) (node (node p1777 p1777) p1778))) (node p1777 (node (node (node (node p1777 p1777) p1778) (node (node p1777 p1777) p1778)) (node (node p1777 p1777) p1778)))) p1585) (node (node p1583 p1583) p1586)) (node (node (node p1777 (node (node (node (node p1777 p1777) p1778) (node (node p1777 p1777) p1778)) (node (node p1777 p1777) p1778))) (node p1777 (node (node (node (node p1777 p1777) p1778) (node (node p1777 p1777) p1778)) (node (node p1777 p1777) p1778)))) p1585)) (node (node (node (node (node p1777 (node (node (node (node p1777 p1777) p1778) (node (node p1777 p1777) p1778)) (node (node p1777 p1777) p1778))) (node p1777 (node (node (node (node p1777 p1777) p1778) (node (node p1777 p1777) p1778)) (node (node p1777 p1777) p1778)))) p1585) (node (node p1583 p1583) p1586)) (node (node (node p1777 (node (node (node (node p1777 p1777) p1778) (node (node p1777 p1777) p1778)) (node (node p1777 p1777) p1778))) (node p1777 (node (node (node (node p1777 p1777) p1778) (node (node p1777 p1777) p1778)) (node (node p1777 p1777) p1778)))) p1585))) (node (node p1777 p1777) p1778))) (node p1777 (node p1777 (node (node (node (node p1777 p1777) p1778) (node (node p1777 p1777) p1778)) (node (node p1777 p1777) p1778)))) := by
                  intro h
                  obtain ⟨p1825, p1826, p1827, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn205 : ¬ c2 (node (node p1777 (node p1777 (node (node (node (node p1777 p1777) p1778) (node (node p1777 p1777) p1778)) (node (node p1777 p1777) p1778)))) (node (node (node (node (node (node (node p1777 (node (node (node (node p1777 p1777) p1778) (node (node p1777 p1777) p1778)) (node (node p1777 p1777) p1778))) (node p1777 (node (node (node (node p1777 p1777) p1778) (node (node p1777 p1777) p1778)) (node (node p1777 p1777) p1778)))) p1585) (node (node p1583 p1583) p1586)) (node (node (node p1777 (node (node (node (node p1777 p1777) p1778) (node (node p1777 p1777) p1778)) (node (node p1777 p1777) p1778))) (node p1777 (node (node (node (node p1777 p1777) p1778) (node (node p1777 p1777) p1778)) (node (node p1777 p1777) p1778)))) p1585)) (node (node (node (node (node p1777 (node (node (node (node p1777 p1777) p1778) (node (node p1777 p1777) p1778)) (node (node p1777 p1777) p1778))) (node p1777 (node (node (node (node p1777 p1777) p1778) (node (node p1777 p1777) p1778)) (node (node p1777 p1777) p1778)))) p1585) (node (node p1583 p1583) p1586)) (node (node (node p1777 (node (node (node (node p1777 p1777) p1778) (node (node p1777 p1777) p1778)) (node (node p1777 p1777) p1778))) (node p1777 (node (node (node (node p1777 p1777) p1778) (node (node p1777 p1777) p1778)) (node (node p1777 p1777) p1778)))) p1585))) (node (node p1777 p1777) p1778))) (node p1777 (node p1777 (node (node (node (node p1777 p1777) p1778) (node (node p1777 p1777) p1778)) (node (node p1777 p1777) p1778)))) := by
                  intro h
                  obtain ⟨p1828, p1829, p1830, p1831, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn206 : ¬ c3 (node (node p1777 (node p1777 (node (node (node (node p1777 p1777) p1778) (node (node p1777 p1777) p1778)) (node (node p1777 p1777) p1778)))) (node (node (node (node (node (node (node p1777 (node (node (node (node p1777 p1777) p1778) (node (node p1777 p1777) p1778)) (node (node p1777 p1777) p1778))) (node p1777 (node (node (node (node p1777 p1777) p1778) (node (node p1777 p1777) p1778)) (node (node p1777 p1777) p1778)))) p1585) (node (node p1583 p1583) p1586)) (node (node (node p1777 (node (node (node (node p1777 p1777) p1778) (node (node p1777 p1777) p1778)) (node (node p1777 p1777) p1778))) (node p1777 (node (node (node (node p1777 p1777) p1778) (node (node p1777 p1777) p1778)) (node (node p1777 p1777) p1778)))) p1585)) (node (node (node (node (node p1777 (node (node (node (node p1777 p1777) p1778) (node (node p1777 p1777) p1778)) (node (node p1777 p1777) p1778))) (node p1777 (node (node (node (node p1777 p1777) p1778) (node (node p1777 p1777) p1778)) (node (node p1777 p1777) p1778)))) p1585) (node (node p1583 p1583) p1586)) (node (node (node p1777 (node (node (node (node p1777 p1777) p1778) (node (node p1777 p1777) p1778)) (node (node p1777 p1777) p1778))) (node p1777 (node (node (node (node p1777 p1777) p1778) (node (node p1777 p1777) p1778)) (node (node p1777 p1777) p1778)))) p1585))) (node (node p1777 p1777) p1778))) (node p1777 (node p1777 (node (node (node (node p1777 p1777) p1778) (node (node p1777 p1777) p1778)) (node (node p1777 p1777) p1778)))) := by
                  intro h
                  obtain ⟨p1832, p1833, p1834, p1835, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn207 : ¬ c4 (node (node p1777 (node p1777 (node (node (node (node p1777 p1777) p1778) (node (node p1777 p1777) p1778)) (node (node p1777 p1777) p1778)))) (node (node (node (node (node (node (node p1777 (node (node (node (node p1777 p1777) p1778) (node (node p1777 p1777) p1778)) (node (node p1777 p1777) p1778))) (node p1777 (node (node (node (node p1777 p1777) p1778) (node (node p1777 p1777) p1778)) (node (node p1777 p1777) p1778)))) p1585) (node (node p1583 p1583) p1586)) (node (node (node p1777 (node (node (node (node p1777 p1777) p1778) (node (node p1777 p1777) p1778)) (node (node p1777 p1777) p1778))) (node p1777 (node (node (node (node p1777 p1777) p1778) (node (node p1777 p1777) p1778)) (node (node p1777 p1777) p1778)))) p1585)) (node (node (node (node (node p1777 (node (node (node (node p1777 p1777) p1778) (node (node p1777 p1777) p1778)) (node (node p1777 p1777) p1778))) (node p1777 (node (node (node (node p1777 p1777) p1778) (node (node p1777 p1777) p1778)) (node (node p1777 p1777) p1778)))) p1585) (node (node p1583 p1583) p1586)) (node (node (node p1777 (node (node (node (node p1777 p1777) p1778) (node (node p1777 p1777) p1778)) (node (node p1777 p1777) p1778))) (node p1777 (node (node (node (node p1777 p1777) p1778) (node (node p1777 p1777) p1778)) (node (node p1777 p1777) p1778)))) p1585))) (node (node p1777 p1777) p1778))) (node p1777 (node p1777 (node (node (node (node p1777 p1777) p1778) (node (node p1777 p1777) p1778)) (node (node p1777 p1777) p1778)))) := by
                  intro h
                  obtain ⟨p1836, p1837, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                rw [op_free hn204 hn205 hn206 hn207]
                show (node (node (node (node (node p1777 (node (node (node (node p1777 p1777) p1778) (node (node p1777 p1777) p1778)) (node (node p1777 p1777) p1778))) (node p1777 (node (node (node (node p1777 p1777) p1778) (node (node p1777 p1777) p1778)) (node (node p1777 p1777) p1778)))) p1585) (node (node p1583 p1583) p1586)) (node (node (node p1777 (node (node (node (node p1777 p1777) p1778) (node (node p1777 p1777) p1778)) (node (node p1777 p1777) p1778))) (node p1777 (node (node (node (node p1777 p1777) p1778) (node (node p1777 p1777) p1778)) (node (node p1777 p1777) p1778)))) p1585)) = (op (node (node (node p1777 (node p1777 (node (node (node (node p1777 p1777) p1778) (node (node p1777 p1777) p1778)) (node (node p1777 p1777) p1778)))) (node (node (node (node (node (node (node p1777 (node (node (node (node p1777 p1777) p1778) (node (node p1777 p1777) p1778)) (node (node p1777 p1777) p1778))) (node p1777 (node (node (node (node p1777 p1777) p1778) (node (node p1777 p1777) p1778)) (node (node p1777 p1777) p1778)))) p1585) (node (node p1583 p1583) p1586)) (node (node (node p1777 (node (node (node (node p1777 p1777) p1778) (node (node p1777 p1777) p1778)) (node (node p1777 p1777) p1778))) (node p1777 (node (node (node (node p1777 p1777) p1778) (node (node p1777 p1777) p1778)) (node (node p1777 p1777) p1778)))) p1585)) (node (node (node (node (node p1777 (node (node (node (node p1777 p1777) p1778) (node (node p1777 p1777) p1778)) (node (node p1777 p1777) p1778))) (node p1777 (node (node (node (node p1777 p1777) p1778) (node (node p1777 p1777) p1778)) (node (node p1777 p1777) p1778)))) p1585) (node (node p1583 p1583) p1586)) (node (node (node p1777 (node (node (node (node p1777 p1777) p1778) (node (node p1777 p1777) p1778)) (node (node p1777 p1777) p1778))) (node p1777 (node (node (node (node p1777 p1777) p1778) (node (node p1777 p1777) p1778)) (node (node p1777 p1777) p1778)))) p1585))) (node (node p1777 p1777) p1778))) (node p1777 (node p1777 (node (node (node (node p1777 p1777) p1778) (node (node p1777 p1777) p1778)) (node (node p1777 p1777) p1778))))) (node p1777 (node p1777 (node (node (node (node p1777 p1777) p1778) (node (node p1777 p1777) p1778)) (node (node p1777 p1777) p1778)))))
                have hy208 : c1 (node (node (node p1777 (node p1777 (node (node (node (node p1777 p1777) p1778) (node (node p1777 p1777) p1778)) (node (node p1777 p1777) p1778)))) (node (node (node (node (node (node (node p1777 (node (node (node (node p1777 p1777) p1778) (node (node p1777 p1777) p1778)) (node (node p1777 p1777) p1778))) (node p1777 (node (node (node (node p1777 p1777) p1778) (node (node p1777 p1777) p1778)) (node (node p1777 p1777) p1778)))) p1585) (node (node p1583 p1583) p1586)) (node (node (node p1777 (node (node (node (node p1777 p1777) p1778) (node (node p1777 p1777) p1778)) (node (node p1777 p1777) p1778))) (node p1777 (node (node (node (node p1777 p1777) p1778) (node (node p1777 p1777) p1778)) (node (node p1777 p1777) p1778)))) p1585)) (node (node (node (node (node p1777 (node (node (node (node p1777 p1777) p1778) (node (node p1777 p1777) p1778)) (node (node p1777 p1777) p1778))) (node p1777 (node (node (node (node p1777 p1777) p1778) (node (node p1777 p1777) p1778)) (node (node p1777 p1777) p1778)))) p1585) (node (node p1583 p1583) p1586)) (node (node (node p1777 (node (node (node (node p1777 p1777) p1778) (node (node p1777 p1777) p1778)) (node (node p1777 p1777) p1778))) (node p1777 (node (node (node (node p1777 p1777) p1778) (node (node p1777 p1777) p1778)) (node (node p1777 p1777) p1778)))) p1585))) (node (node p1777 p1777) p1778))) (node p1777 (node p1777 (node (node (node (node p1777 p1777) p1778) (node (node p1777 p1777) p1778)) (node (node p1777 p1777) p1778))))) (node p1777 (node p1777 (node (node (node (node p1777 p1777) p1778) (node (node p1777 p1777) p1778)) (node (node p1777 p1777) p1778)))) := c1_intro (node p1777 (node p1777 (node (node (node (node p1777 p1777) p1778) (node (node p1777 p1777) p1778)) (node (node p1777 p1777) p1778)))) (node (node (node (node (node p1777 (node (node (node (node p1777 p1777) p1778) (node (node p1777 p1777) p1778)) (node (node p1777 p1777) p1778))) (node p1777 (node (node (node (node p1777 p1777) p1778) (node (node p1777 p1777) p1778)) (node (node p1777 p1777) p1778)))) p1585) (node (node p1583 p1583) p1586)) (node (node (node p1777 (node (node (node (node p1777 p1777) p1778) (node (node p1777 p1777) p1778)) (node (node p1777 p1777) p1778))) (node p1777 (node (node (node (node p1777 p1777) p1778) (node (node p1777 p1777) p1778)) (node (node p1777 p1777) p1778)))) p1585)) (node (node p1777 p1777) p1778)
                rw [op_c1 hy208]
                show (node (node (node (node (node p1777 (node (node (node (node p1777 p1777) p1778) (node (node p1777 p1777) p1778)) (node (node p1777 p1777) p1778))) (node p1777 (node (node (node (node p1777 p1777) p1778) (node (node p1777 p1777) p1778)) (node (node p1777 p1777) p1778)))) p1585) (node (node p1583 p1583) p1586)) (node (node (node p1777 (node (node (node (node p1777 p1777) p1778) (node (node p1777 p1777) p1778)) (node (node p1777 p1777) p1778))) (node p1777 (node (node (node (node p1777 p1777) p1778) (node (node p1777 p1777) p1778)) (node (node p1777 p1777) p1778)))) p1585)) = (node (node (node (node (node p1777 (node (node (node (node p1777 p1777) p1778) (node (node p1777 p1777) p1778)) (node (node p1777 p1777) p1778))) (node p1777 (node (node (node (node p1777 p1777) p1778) (node (node p1777 p1777) p1778)) (node (node p1777 p1777) p1778)))) p1585) (node (node p1583 p1583) p1586)) (node (node (node p1777 (node (node (node (node p1777 p1777) p1778) (node (node p1777 p1777) p1778)) (node (node p1777 p1777) p1778))) (node p1777 (node (node (node (node p1777 p1777) p1778) (node (node p1777 p1777) p1778)) (node (node p1777 p1777) p1778)))) p1585))
                rfl
              · rw [op_free hm153 hm167 hm181 hm195]
                show (node (node (node (node p1584 p1584) p1585) (node (node p1583 p1583) p1586)) (node (node p1584 p1584) p1585)) = (op (op (op v1 (op (node (node (node (node (node p1584 p1584) p1585) (node (node p1583 p1583) p1586)) (node (node p1584 p1584) p1585)) (node (node (node (node p1584 p1584) p1585) (node (node p1583 p1583) p1586)) (node (node p1584 p1584) p1585))) (node v1 p1584))) v1) v1)
                have hn209 : ¬ c1 (node (node (node (node (node p1584 p1584) p1585) (node (node p1583 p1583) p1586)) (node (node p1584 p1584) p1585)) (node (node (node (node p1584 p1584) p1585) (node (node p1583 p1583) p1586)) (node (node p1584 p1584) p1585))) (node v1 p1584) := by
                  intro h
                  obtain ⟨p1841, p1842, p1843, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn210 : ¬ c2 (node (node (node (node (node p1584 p1584) p1585) (node (node p1583 p1583) p1586)) (node (node p1584 p1584) p1585)) (node (node (node (node p1584 p1584) p1585) (node (node p1583 p1583) p1586)) (node (node p1584 p1584) p1585))) (node v1 p1584) := by
                  intro h
                  obtain ⟨p1844, p1845, p1846, p1847, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn211 : ¬ c3 (node (node (node (node (node p1584 p1584) p1585) (node (node p1583 p1583) p1586)) (node (node p1584 p1584) p1585)) (node (node (node (node p1584 p1584) p1585) (node (node p1583 p1583) p1586)) (node (node p1584 p1584) p1585))) (node v1 p1584) := by
                  intro h
                  obtain ⟨p1848, p1849, p1850, p1851, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn212 : ¬ c4 (node (node (node (node (node p1584 p1584) p1585) (node (node p1583 p1583) p1586)) (node (node p1584 p1584) p1585)) (node (node (node (node p1584 p1584) p1585) (node (node p1583 p1583) p1586)) (node (node p1584 p1584) p1585))) (node v1 p1584) := by
                  intro h
                  obtain ⟨p1852, p1853, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                rw [op_free hn209 hn210 hn211 hn212]
                show (node (node (node (node p1584 p1584) p1585) (node (node p1583 p1583) p1586)) (node (node p1584 p1584) p1585)) = (op (op (op v1 (node (node (node (node (node (node p1584 p1584) p1585) (node (node p1583 p1583) p1586)) (node (node p1584 p1584) p1585)) (node (node (node (node p1584 p1584) p1585) (node (node p1583 p1583) p1586)) (node (node p1584 p1584) p1585))) (node v1 p1584))) v1) v1)
                have hn213 : ¬ c1 v1 (node (node (node (node (node (node p1584 p1584) p1585) (node (node p1583 p1583) p1586)) (node (node p1584 p1584) p1585)) (node (node (node (node p1584 p1584) p1585) (node (node p1583 p1583) p1586)) (node (node p1584 p1584) p1585))) (node v1 p1584)) := by
                  intro h
                  obtain ⟨p1854, p1855, p1856, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn214 : ¬ c2 v1 (node (node (node (node (node (node p1584 p1584) p1585) (node (node p1583 p1583) p1586)) (node (node p1584 p1584) p1585)) (node (node (node (node p1584 p1584) p1585) (node (node p1583 p1583) p1586)) (node (node p1584 p1584) p1585))) (node v1 p1584)) := by
                  intro h
                  obtain ⟨p1857, p1858, p1859, p1860, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn215 : ¬ c3 v1 (node (node (node (node (node (node p1584 p1584) p1585) (node (node p1583 p1583) p1586)) (node (node p1584 p1584) p1585)) (node (node (node (node p1584 p1584) p1585) (node (node p1583 p1583) p1586)) (node (node p1584 p1584) p1585))) (node v1 p1584)) := by
                  intro h
                  obtain ⟨p1861, p1862, p1863, p1864, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn216 : ¬ c4 v1 (node (node (node (node (node (node p1584 p1584) p1585) (node (node p1583 p1583) p1586)) (node (node p1584 p1584) p1585)) (node (node (node (node p1584 p1584) p1585) (node (node p1583 p1583) p1586)) (node (node p1584 p1584) p1585))) (node v1 p1584)) := by
                  intro h
                  obtain ⟨p1865, p1866, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                rw [op_free hn213 hn214 hn215 hn216]
                show (node (node (node (node p1584 p1584) p1585) (node (node p1583 p1583) p1586)) (node (node p1584 p1584) p1585)) = (op (op (node v1 (node (node (node (node (node (node p1584 p1584) p1585) (node (node p1583 p1583) p1586)) (node (node p1584 p1584) p1585)) (node (node (node (node p1584 p1584) p1585) (node (node p1583 p1583) p1586)) (node (node p1584 p1584) p1585))) (node v1 p1584))) v1) v1)
                have hn217 : ¬ c1 (node v1 (node (node (node (node (node (node p1584 p1584) p1585) (node (node p1583 p1583) p1586)) (node (node p1584 p1584) p1585)) (node (node (node (node p1584 p1584) p1585) (node (node p1583 p1583) p1586)) (node (node p1584 p1584) p1585))) (node v1 p1584))) v1 := by
                  intro h
                  obtain ⟨p1867, p1868, p1869, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn218 : ¬ c2 (node v1 (node (node (node (node (node (node p1584 p1584) p1585) (node (node p1583 p1583) p1586)) (node (node p1584 p1584) p1585)) (node (node (node (node p1584 p1584) p1585) (node (node p1583 p1583) p1586)) (node (node p1584 p1584) p1585))) (node v1 p1584))) v1 := by
                  intro h
                  obtain ⟨p1870, p1871, p1872, p1873, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn219 : ¬ c3 (node v1 (node (node (node (node (node (node p1584 p1584) p1585) (node (node p1583 p1583) p1586)) (node (node p1584 p1584) p1585)) (node (node (node (node p1584 p1584) p1585) (node (node p1583 p1583) p1586)) (node (node p1584 p1584) p1585))) (node v1 p1584))) v1 := by
                  intro h
                  obtain ⟨p1874, p1875, p1876, p1877, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn220 : ¬ c4 (node v1 (node (node (node (node (node (node p1584 p1584) p1585) (node (node p1583 p1583) p1586)) (node (node p1584 p1584) p1585)) (node (node (node (node p1584 p1584) p1585) (node (node p1583 p1583) p1586)) (node (node p1584 p1584) p1585))) (node v1 p1584))) v1 := by
                  intro h
                  obtain ⟨p1878, p1879, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                rw [op_free hn217 hn218 hn219 hn220]
                show (node (node (node (node p1584 p1584) p1585) (node (node p1583 p1583) p1586)) (node (node p1584 p1584) p1585)) = (op (node (node v1 (node (node (node (node (node (node p1584 p1584) p1585) (node (node p1583 p1583) p1586)) (node (node p1584 p1584) p1585)) (node (node (node (node p1584 p1584) p1585) (node (node p1583 p1583) p1586)) (node (node p1584 p1584) p1585))) (node v1 p1584))) v1) v1)
                have hy221 : c1 (node (node v1 (node (node (node (node (node (node p1584 p1584) p1585) (node (node p1583 p1583) p1586)) (node (node p1584 p1584) p1585)) (node (node (node (node p1584 p1584) p1585) (node (node p1583 p1583) p1586)) (node (node p1584 p1584) p1585))) (node v1 p1584))) v1) v1 := c1_intro v1 (node (node (node (node p1584 p1584) p1585) (node (node p1583 p1583) p1586)) (node (node p1584 p1584) p1585)) (node v1 p1584)
                rw [op_c1 hy221]
                show (node (node (node (node p1584 p1584) p1585) (node (node p1583 p1583) p1586)) (node (node p1584 p1584) p1585)) = (node (node (node (node p1584 p1584) p1585) (node (node p1583 p1583) p1586)) (node (node p1584 p1584) p1585))
                rfl
      · by_cases hm222 : c4 v2 v0
        · obtain ⟨p1883, p1884, ea222, eb222⟩ := c4_elim hm222
          have e222_0 : (node p1883 (node (node (node (node p1883 p1883) p1884) (node (node p1883 p1883) p1884)) (node (node p1883 p1883) p1884))) = v0 := by grind
          subst e222_0
          have e222_1 : (node p1883 (node p1883 (node (node (node (node p1883 p1883) p1884) (node (node p1883 p1883) p1884)) (node (node p1883 p1883) p1884)))) = v2 := by grind
          subst e222_1
          rw [op_c4 hm5 hm82 hm152 hm222]
          show (node p1883 (node (node (node (node p1883 p1883) p1884) (node (node p1883 p1883) p1884)) (node (node p1883 p1883) p1884))) = (op (op (op v1 (op (node (node p1883 (node (node (node (node p1883 p1883) p1884) (node (node p1883 p1883) p1884)) (node (node p1883 p1883) p1884))) (node p1883 (node (node (node (node p1883 p1883) p1884) (node (node p1883 p1883) p1884)) (node (node p1883 p1883) p1884)))) (op v1 (node (node p1883 p1883) p1884)))) v1) v1)
          by_cases hm223 : c1 v1 (node (node p1883 p1883) p1884)
          · obtain ⟨p1898, p1899, p1900, ea223, eb223⟩ := c1_elim hm223
            have e223_0 : (node (node (node (node p1883 p1883) p1884) (node (node p1899 p1899) p1900)) (node (node p1883 p1883) p1884)) = v1 := by grind
            subst e223_0
            have e223_1 : (node (node p1883 p1883) p1884) = p1898 := by grind
            subst e223_1
            rw [op_c1 hm223]
            show (node p1883 (node (node (node (node p1883 p1883) p1884) (node (node p1883 p1883) p1884)) (node (node p1883 p1883) p1884))) = (op (op (op (node (node (node (node p1883 p1883) p1884) (node (node p1899 p1899) p1900)) (node (node p1883 p1883) p1884)) (op (node (node p1883 (node (node (node (node p1883 p1883) p1884) (node (node p1883 p1883) p1884)) (node (node p1883 p1883) p1884))) (node p1883 (node (node (node (node p1883 p1883) p1884) (node (node p1883 p1883) p1884)) (node (node p1883 p1883) p1884)))) p1899)) (node (node (node (node p1883 p1883) p1884) (node (node p1899 p1899) p1900)) (node (node p1883 p1883) p1884))) (node (node (node (node p1883 p1883) p1884) (node (node p1899 p1899) p1900)) (node (node p1883 p1883) p1884)))
            have hn224 : ¬ c1 (node (node p1883 (node (node (node (node p1883 p1883) p1884) (node (node p1883 p1883) p1884)) (node (node p1883 p1883) p1884))) (node p1883 (node (node (node (node p1883 p1883) p1884) (node (node p1883 p1883) p1884)) (node (node p1883 p1883) p1884)))) p1899 := by
              intro h
              obtain ⟨p1915, p1916, p1917, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn225 : ¬ c2 (node (node p1883 (node (node (node (node p1883 p1883) p1884) (node (node p1883 p1883) p1884)) (node (node p1883 p1883) p1884))) (node p1883 (node (node (node (node p1883 p1883) p1884) (node (node p1883 p1883) p1884)) (node (node p1883 p1883) p1884)))) p1899 := by
              intro h
              obtain ⟨p1918, p1919, p1920, p1921, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn226 : ¬ c3 (node (node p1883 (node (node (node (node p1883 p1883) p1884) (node (node p1883 p1883) p1884)) (node (node p1883 p1883) p1884))) (node p1883 (node (node (node (node p1883 p1883) p1884) (node (node p1883 p1883) p1884)) (node (node p1883 p1883) p1884)))) p1899 := by
              intro h
              obtain ⟨p1922, p1923, p1924, p1925, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn227 : ¬ c4 (node (node p1883 (node (node (node (node p1883 p1883) p1884) (node (node p1883 p1883) p1884)) (node (node p1883 p1883) p1884))) (node p1883 (node (node (node (node p1883 p1883) p1884) (node (node p1883 p1883) p1884)) (node (node p1883 p1883) p1884)))) p1899 := by
              intro h
              obtain ⟨p1926, p1927, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn224 hn225 hn226 hn227]
            show (node p1883 (node (node (node (node p1883 p1883) p1884) (node (node p1883 p1883) p1884)) (node (node p1883 p1883) p1884))) = (op (op (op (node (node (node (node p1883 p1883) p1884) (node (node p1899 p1899) p1900)) (node (node p1883 p1883) p1884)) (node (node (node p1883 (node (node (node (node p1883 p1883) p1884) (node (node p1883 p1883) p1884)) (node (node p1883 p1883) p1884))) (node p1883 (node (node (node (node p1883 p1883) p1884) (node (node p1883 p1883) p1884)) (node (node p1883 p1883) p1884)))) p1899)) (node (node (node (node p1883 p1883) p1884) (node (node p1899 p1899) p1900)) (node (node p1883 p1883) p1884))) (node (node (node (node p1883 p1883) p1884) (node (node p1899 p1899) p1900)) (node (node p1883 p1883) p1884)))
            have hn228 : ¬ c1 (node (node (node (node p1883 p1883) p1884) (node (node p1899 p1899) p1900)) (node (node p1883 p1883) p1884)) (node (node (node p1883 (node (node (node (node p1883 p1883) p1884) (node (node p1883 p1883) p1884)) (node (node p1883 p1883) p1884))) (node p1883 (node (node (node (node p1883 p1883) p1884) (node (node p1883 p1883) p1884)) (node (node p1883 p1883) p1884)))) p1899) := by
              intro h
              obtain ⟨p1928, p1929, p1930, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn229 : ¬ c2 (node (node (node (node p1883 p1883) p1884) (node (node p1899 p1899) p1900)) (node (node p1883 p1883) p1884)) (node (node (node p1883 (node (node (node (node p1883 p1883) p1884) (node (node p1883 p1883) p1884)) (node (node p1883 p1883) p1884))) (node p1883 (node (node (node (node p1883 p1883) p1884) (node (node p1883 p1883) p1884)) (node (node p1883 p1883) p1884)))) p1899) := by
              intro h
              obtain ⟨p1931, p1932, p1933, p1934, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn230 : ¬ c3 (node (node (node (node p1883 p1883) p1884) (node (node p1899 p1899) p1900)) (node (node p1883 p1883) p1884)) (node (node (node p1883 (node (node (node (node p1883 p1883) p1884) (node (node p1883 p1883) p1884)) (node (node p1883 p1883) p1884))) (node p1883 (node (node (node (node p1883 p1883) p1884) (node (node p1883 p1883) p1884)) (node (node p1883 p1883) p1884)))) p1899) := by
              intro h
              obtain ⟨p1935, p1936, p1937, p1938, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn231 : ¬ c4 (node (node (node (node p1883 p1883) p1884) (node (node p1899 p1899) p1900)) (node (node p1883 p1883) p1884)) (node (node (node p1883 (node (node (node (node p1883 p1883) p1884) (node (node p1883 p1883) p1884)) (node (node p1883 p1883) p1884))) (node p1883 (node (node (node (node p1883 p1883) p1884) (node (node p1883 p1883) p1884)) (node (node p1883 p1883) p1884)))) p1899) := by
              intro h
              obtain ⟨p1939, p1940, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn228 hn229 hn230 hn231]
            show (node p1883 (node (node (node (node p1883 p1883) p1884) (node (node p1883 p1883) p1884)) (node (node p1883 p1883) p1884))) = (op (op (node (node (node (node (node p1883 p1883) p1884) (node (node p1899 p1899) p1900)) (node (node p1883 p1883) p1884)) (node (node (node p1883 (node (node (node (node p1883 p1883) p1884) (node (node p1883 p1883) p1884)) (node (node p1883 p1883) p1884))) (node p1883 (node (node (node (node p1883 p1883) p1884) (node (node p1883 p1883) p1884)) (node (node p1883 p1883) p1884)))) p1899)) (node (node (node (node p1883 p1883) p1884) (node (node p1899 p1899) p1900)) (node (node p1883 p1883) p1884))) (node (node (node (node p1883 p1883) p1884) (node (node p1899 p1899) p1900)) (node (node p1883 p1883) p1884)))
            have hn232 : ¬ c1 (node (node (node (node (node p1883 p1883) p1884) (node (node p1899 p1899) p1900)) (node (node p1883 p1883) p1884)) (node (node (node p1883 (node (node (node (node p1883 p1883) p1884) (node (node p1883 p1883) p1884)) (node (node p1883 p1883) p1884))) (node p1883 (node (node (node (node p1883 p1883) p1884) (node (node p1883 p1883) p1884)) (node (node p1883 p1883) p1884)))) p1899)) (node (node (node (node p1883 p1883) p1884) (node (node p1899 p1899) p1900)) (node (node p1883 p1883) p1884)) := by
              intro h
              obtain ⟨p1941, p1942, p1943, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn233 : ¬ c2 (node (node (node (node (node p1883 p1883) p1884) (node (node p1899 p1899) p1900)) (node (node p1883 p1883) p1884)) (node (node (node p1883 (node (node (node (node p1883 p1883) p1884) (node (node p1883 p1883) p1884)) (node (node p1883 p1883) p1884))) (node p1883 (node (node (node (node p1883 p1883) p1884) (node (node p1883 p1883) p1884)) (node (node p1883 p1883) p1884)))) p1899)) (node (node (node (node p1883 p1883) p1884) (node (node p1899 p1899) p1900)) (node (node p1883 p1883) p1884)) := by
              intro h
              obtain ⟨p1944, p1945, p1946, p1947, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn234 : ¬ c3 (node (node (node (node (node p1883 p1883) p1884) (node (node p1899 p1899) p1900)) (node (node p1883 p1883) p1884)) (node (node (node p1883 (node (node (node (node p1883 p1883) p1884) (node (node p1883 p1883) p1884)) (node (node p1883 p1883) p1884))) (node p1883 (node (node (node (node p1883 p1883) p1884) (node (node p1883 p1883) p1884)) (node (node p1883 p1883) p1884)))) p1899)) (node (node (node (node p1883 p1883) p1884) (node (node p1899 p1899) p1900)) (node (node p1883 p1883) p1884)) := by
              intro h
              obtain ⟨p1948, p1949, p1950, p1951, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn235 : ¬ c4 (node (node (node (node (node p1883 p1883) p1884) (node (node p1899 p1899) p1900)) (node (node p1883 p1883) p1884)) (node (node (node p1883 (node (node (node (node p1883 p1883) p1884) (node (node p1883 p1883) p1884)) (node (node p1883 p1883) p1884))) (node p1883 (node (node (node (node p1883 p1883) p1884) (node (node p1883 p1883) p1884)) (node (node p1883 p1883) p1884)))) p1899)) (node (node (node (node p1883 p1883) p1884) (node (node p1899 p1899) p1900)) (node (node p1883 p1883) p1884)) := by
              intro h
              obtain ⟨p1952, p1953, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn232 hn233 hn234 hn235]
            show (node p1883 (node (node (node (node p1883 p1883) p1884) (node (node p1883 p1883) p1884)) (node (node p1883 p1883) p1884))) = (op (node (node (node (node (node (node p1883 p1883) p1884) (node (node p1899 p1899) p1900)) (node (node p1883 p1883) p1884)) (node (node (node p1883 (node (node (node (node p1883 p1883) p1884) (node (node p1883 p1883) p1884)) (node (node p1883 p1883) p1884))) (node p1883 (node (node (node (node p1883 p1883) p1884) (node (node p1883 p1883) p1884)) (node (node p1883 p1883) p1884)))) p1899)) (node (node (node (node p1883 p1883) p1884) (node (node p1899 p1899) p1900)) (node (node p1883 p1883) p1884))) (node (node (node (node p1883 p1883) p1884) (node (node p1899 p1899) p1900)) (node (node p1883 p1883) p1884)))
            have hy236 : c1 (node (node (node (node (node (node p1883 p1883) p1884) (node (node p1899 p1899) p1900)) (node (node p1883 p1883) p1884)) (node (node (node p1883 (node (node (node (node p1883 p1883) p1884) (node (node p1883 p1883) p1884)) (node (node p1883 p1883) p1884))) (node p1883 (node (node (node (node p1883 p1883) p1884) (node (node p1883 p1883) p1884)) (node (node p1883 p1883) p1884)))) p1899)) (node (node (node (node p1883 p1883) p1884) (node (node p1899 p1899) p1900)) (node (node p1883 p1883) p1884))) (node (node (node (node p1883 p1883) p1884) (node (node p1899 p1899) p1900)) (node (node p1883 p1883) p1884)) := c1_intro (node (node (node (node p1883 p1883) p1884) (node (node p1899 p1899) p1900)) (node (node p1883 p1883) p1884)) (node p1883 (node (node (node (node p1883 p1883) p1884) (node (node p1883 p1883) p1884)) (node (node p1883 p1883) p1884))) p1899
            rw [op_c1 hy236]
            show (node p1883 (node (node (node (node p1883 p1883) p1884) (node (node p1883 p1883) p1884)) (node (node p1883 p1883) p1884))) = (node p1883 (node (node (node (node p1883 p1883) p1884) (node (node p1883 p1883) p1884)) (node (node p1883 p1883) p1884)))
            rfl
          · by_cases hm237 : c2 v1 (node (node p1883 p1883) p1884)
            · obtain ⟨p1957, p1958, p1959, p1960, ea237, eb237⟩ := c2_elim hm237
              have e237_0 : (node p1957 (node (node p1883 p1883) (node (node p1959 p1959) (node (node p1957 p1957) (node (node (node p1883 p1883) (node p1883 p1883)) p1960))))) = v1 := by grind
              subst e237_0
              have e237_1 : (node (node p1959 p1959) (node (node p1957 p1957) (node (node (node p1883 p1883) (node p1883 p1883)) p1960))) = p1884 := by grind
              subst e237_1
              have e237_2 : (node p1883 p1883) = p1958 := by grind
              subst e237_2
              rw [op_c2 hm223 hm237]
              show (node p1883 (node (node (node (node p1883 p1883) (node (node p1959 p1959) (node (node p1957 p1957) (node (node (node p1883 p1883) (node p1883 p1883)) p1960)))) (node (node p1883 p1883) (node (node p1959 p1959) (node (node p1957 p1957) (node (node (node p1883 p1883) (node p1883 p1883)) p1960))))) (node (node p1883 p1883) (node (node p1959 p1959) (node (node p1957 p1957) (node (node (node p1883 p1883) (node p1883 p1883)) p1960)))))) = (op (op (op (node p1957 (node (node p1883 p1883) (node (node p1959 p1959) (node (node p1957 p1957) (node (node (node p1883 p1883) (node p1883 p1883)) p1960))))) (op (node (node p1883 (node (node (node (node p1883 p1883) (node (node p1959 p1959) (node (node p1957 p1957) (node (node (node p1883 p1883) (node p1883 p1883)) p1960)))) (node (node p1883 p1883) (node (node p1959 p1959) (node (node p1957 p1957) (node (node (node p1883 p1883) (node p1883 p1883)) p1960))))) (node (node p1883 p1883) (node (node p1959 p1959) (node (node p1957 p1957) (node (node (node p1883 p1883) (node p1883 p1883)) p1960)))))) (node p1883 (node (node (node (node p1883 p1883) (node (node p1959 p1959) (node (node p1957 p1957) (node (node (node p1883 p1883) (node p1883 p1883)) p1960)))) (node (node p1883 p1883) (node (node p1959 p1959) (node (node p1957 p1957) (node (node (node p1883 p1883) (node p1883 p1883)) p1960))))) (node (node p1883 p1883) (node (node p1959 p1959) (node (node p1957 p1957) (node (node (node p1883 p1883) (node p1883 p1883)) p1960))))))) p1959)) (node p1957 (node (node p1883 p1883) (node (node p1959 p1959) (node (node p1957 p1957) (node (node (node p1883 p1883) (node p1883 p1883)) p1960)))))) (node p1957 (node (node p1883 p1883) (node (node p1959 p1959) (node (node p1957 p1957) (node (node (node p1883 p1883) (node p1883 p1883)) p1960))))))
              have hn238 : ¬ c1 (node (node p1883 (node (node (node (node p1883 p1883) (node (node p1959 p1959) (node (node p1957 p1957) (node (node (node p1883 p1883) (node p1883 p1883)) p1960)))) (node (node p1883 p1883) (node (node p1959 p1959) (node (node p1957 p1957) (node (node (node p1883 p1883) (node p1883 p1883)) p1960))))) (node (node p1883 p1883) (node (node p1959 p1959) (node (node p1957 p1957) (node (node (node p1883 p1883) (node p1883 p1883)) p1960)))))) (node p1883 (node (node (node (node p1883 p1883) (node (node p1959 p1959) (node (node p1957 p1957) (node (node (node p1883 p1883) (node p1883 p1883)) p1960)))) (node (node p1883 p1883) (node (node p1959 p1959) (node (node p1957 p1957) (node (node (node p1883 p1883) (node p1883 p1883)) p1960))))) (node (node p1883 p1883) (node (node p1959 p1959) (node (node p1957 p1957) (node (node (node p1883 p1883) (node p1883 p1883)) p1960))))))) p1959 := by
                intro h
                obtain ⟨p1979, p1980, p1981, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn239 : ¬ c2 (node (node p1883 (node (node (node (node p1883 p1883) (node (node p1959 p1959) (node (node p1957 p1957) (node (node (node p1883 p1883) (node p1883 p1883)) p1960)))) (node (node p1883 p1883) (node (node p1959 p1959) (node (node p1957 p1957) (node (node (node p1883 p1883) (node p1883 p1883)) p1960))))) (node (node p1883 p1883) (node (node p1959 p1959) (node (node p1957 p1957) (node (node (node p1883 p1883) (node p1883 p1883)) p1960)))))) (node p1883 (node (node (node (node p1883 p1883) (node (node p1959 p1959) (node (node p1957 p1957) (node (node (node p1883 p1883) (node p1883 p1883)) p1960)))) (node (node p1883 p1883) (node (node p1959 p1959) (node (node p1957 p1957) (node (node (node p1883 p1883) (node p1883 p1883)) p1960))))) (node (node p1883 p1883) (node (node p1959 p1959) (node (node p1957 p1957) (node (node (node p1883 p1883) (node p1883 p1883)) p1960))))))) p1959 := by
                intro h
                obtain ⟨p1982, p1983, p1984, p1985, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn240 : ¬ c3 (node (node p1883 (node (node (node (node p1883 p1883) (node (node p1959 p1959) (node (node p1957 p1957) (node (node (node p1883 p1883) (node p1883 p1883)) p1960)))) (node (node p1883 p1883) (node (node p1959 p1959) (node (node p1957 p1957) (node (node (node p1883 p1883) (node p1883 p1883)) p1960))))) (node (node p1883 p1883) (node (node p1959 p1959) (node (node p1957 p1957) (node (node (node p1883 p1883) (node p1883 p1883)) p1960)))))) (node p1883 (node (node (node (node p1883 p1883) (node (node p1959 p1959) (node (node p1957 p1957) (node (node (node p1883 p1883) (node p1883 p1883)) p1960)))) (node (node p1883 p1883) (node (node p1959 p1959) (node (node p1957 p1957) (node (node (node p1883 p1883) (node p1883 p1883)) p1960))))) (node (node p1883 p1883) (node (node p1959 p1959) (node (node p1957 p1957) (node (node (node p1883 p1883) (node p1883 p1883)) p1960))))))) p1959 := by
                intro h
                obtain ⟨p1986, p1987, p1988, p1989, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn241 : ¬ c4 (node (node p1883 (node (node (node (node p1883 p1883) (node (node p1959 p1959) (node (node p1957 p1957) (node (node (node p1883 p1883) (node p1883 p1883)) p1960)))) (node (node p1883 p1883) (node (node p1959 p1959) (node (node p1957 p1957) (node (node (node p1883 p1883) (node p1883 p1883)) p1960))))) (node (node p1883 p1883) (node (node p1959 p1959) (node (node p1957 p1957) (node (node (node p1883 p1883) (node p1883 p1883)) p1960)))))) (node p1883 (node (node (node (node p1883 p1883) (node (node p1959 p1959) (node (node p1957 p1957) (node (node (node p1883 p1883) (node p1883 p1883)) p1960)))) (node (node p1883 p1883) (node (node p1959 p1959) (node (node p1957 p1957) (node (node (node p1883 p1883) (node p1883 p1883)) p1960))))) (node (node p1883 p1883) (node (node p1959 p1959) (node (node p1957 p1957) (node (node (node p1883 p1883) (node p1883 p1883)) p1960))))))) p1959 := by
                intro h
                obtain ⟨p1990, p1991, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn238 hn239 hn240 hn241]
              show (node p1883 (node (node (node (node p1883 p1883) (node (node p1959 p1959) (node (node p1957 p1957) (node (node (node p1883 p1883) (node p1883 p1883)) p1960)))) (node (node p1883 p1883) (node (node p1959 p1959) (node (node p1957 p1957) (node (node (node p1883 p1883) (node p1883 p1883)) p1960))))) (node (node p1883 p1883) (node (node p1959 p1959) (node (node p1957 p1957) (node (node (node p1883 p1883) (node p1883 p1883)) p1960)))))) = (op (op (op (node p1957 (node (node p1883 p1883) (node (node p1959 p1959) (node (node p1957 p1957) (node (node (node p1883 p1883) (node p1883 p1883)) p1960))))) (node (node (node p1883 (node (node (node (node p1883 p1883) (node (node p1959 p1959) (node (node p1957 p1957) (node (node (node p1883 p1883) (node p1883 p1883)) p1960)))) (node (node p1883 p1883) (node (node p1959 p1959) (node (node p1957 p1957) (node (node (node p1883 p1883) (node p1883 p1883)) p1960))))) (node (node p1883 p1883) (node (node p1959 p1959) (node (node p1957 p1957) (node (node (node p1883 p1883) (node p1883 p1883)) p1960)))))) (node p1883 (node (node (node (node p1883 p1883) (node (node p1959 p1959) (node (node p1957 p1957) (node (node (node p1883 p1883) (node p1883 p1883)) p1960)))) (node (node p1883 p1883) (node (node p1959 p1959) (node (node p1957 p1957) (node (node (node p1883 p1883) (node p1883 p1883)) p1960))))) (node (node p1883 p1883) (node (node p1959 p1959) (node (node p1957 p1957) (node (node (node p1883 p1883) (node p1883 p1883)) p1960))))))) p1959)) (node p1957 (node (node p1883 p1883) (node (node p1959 p1959) (node (node p1957 p1957) (node (node (node p1883 p1883) (node p1883 p1883)) p1960)))))) (node p1957 (node (node p1883 p1883) (node (node p1959 p1959) (node (node p1957 p1957) (node (node (node p1883 p1883) (node p1883 p1883)) p1960))))))
              have hn242 : ¬ c1 (node p1957 (node (node p1883 p1883) (node (node p1959 p1959) (node (node p1957 p1957) (node (node (node p1883 p1883) (node p1883 p1883)) p1960))))) (node (node (node p1883 (node (node (node (node p1883 p1883) (node (node p1959 p1959) (node (node p1957 p1957) (node (node (node p1883 p1883) (node p1883 p1883)) p1960)))) (node (node p1883 p1883) (node (node p1959 p1959) (node (node p1957 p1957) (node (node (node p1883 p1883) (node p1883 p1883)) p1960))))) (node (node p1883 p1883) (node (node p1959 p1959) (node (node p1957 p1957) (node (node (node p1883 p1883) (node p1883 p1883)) p1960)))))) (node p1883 (node (node (node (node p1883 p1883) (node (node p1959 p1959) (node (node p1957 p1957) (node (node (node p1883 p1883) (node p1883 p1883)) p1960)))) (node (node p1883 p1883) (node (node p1959 p1959) (node (node p1957 p1957) (node (node (node p1883 p1883) (node p1883 p1883)) p1960))))) (node (node p1883 p1883) (node (node p1959 p1959) (node (node p1957 p1957) (node (node (node p1883 p1883) (node p1883 p1883)) p1960))))))) p1959) := by
                intro h
                obtain ⟨p1992, p1993, p1994, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn243 : ¬ c2 (node p1957 (node (node p1883 p1883) (node (node p1959 p1959) (node (node p1957 p1957) (node (node (node p1883 p1883) (node p1883 p1883)) p1960))))) (node (node (node p1883 (node (node (node (node p1883 p1883) (node (node p1959 p1959) (node (node p1957 p1957) (node (node (node p1883 p1883) (node p1883 p1883)) p1960)))) (node (node p1883 p1883) (node (node p1959 p1959) (node (node p1957 p1957) (node (node (node p1883 p1883) (node p1883 p1883)) p1960))))) (node (node p1883 p1883) (node (node p1959 p1959) (node (node p1957 p1957) (node (node (node p1883 p1883) (node p1883 p1883)) p1960)))))) (node p1883 (node (node (node (node p1883 p1883) (node (node p1959 p1959) (node (node p1957 p1957) (node (node (node p1883 p1883) (node p1883 p1883)) p1960)))) (node (node p1883 p1883) (node (node p1959 p1959) (node (node p1957 p1957) (node (node (node p1883 p1883) (node p1883 p1883)) p1960))))) (node (node p1883 p1883) (node (node p1959 p1959) (node (node p1957 p1957) (node (node (node p1883 p1883) (node p1883 p1883)) p1960))))))) p1959) := by
                intro h
                obtain ⟨p1995, p1996, p1997, p1998, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn244 : ¬ c3 (node p1957 (node (node p1883 p1883) (node (node p1959 p1959) (node (node p1957 p1957) (node (node (node p1883 p1883) (node p1883 p1883)) p1960))))) (node (node (node p1883 (node (node (node (node p1883 p1883) (node (node p1959 p1959) (node (node p1957 p1957) (node (node (node p1883 p1883) (node p1883 p1883)) p1960)))) (node (node p1883 p1883) (node (node p1959 p1959) (node (node p1957 p1957) (node (node (node p1883 p1883) (node p1883 p1883)) p1960))))) (node (node p1883 p1883) (node (node p1959 p1959) (node (node p1957 p1957) (node (node (node p1883 p1883) (node p1883 p1883)) p1960)))))) (node p1883 (node (node (node (node p1883 p1883) (node (node p1959 p1959) (node (node p1957 p1957) (node (node (node p1883 p1883) (node p1883 p1883)) p1960)))) (node (node p1883 p1883) (node (node p1959 p1959) (node (node p1957 p1957) (node (node (node p1883 p1883) (node p1883 p1883)) p1960))))) (node (node p1883 p1883) (node (node p1959 p1959) (node (node p1957 p1957) (node (node (node p1883 p1883) (node p1883 p1883)) p1960))))))) p1959) := by
                intro h
                obtain ⟨p1999, p2000, p2001, p2002, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn245 : ¬ c4 (node p1957 (node (node p1883 p1883) (node (node p1959 p1959) (node (node p1957 p1957) (node (node (node p1883 p1883) (node p1883 p1883)) p1960))))) (node (node (node p1883 (node (node (node (node p1883 p1883) (node (node p1959 p1959) (node (node p1957 p1957) (node (node (node p1883 p1883) (node p1883 p1883)) p1960)))) (node (node p1883 p1883) (node (node p1959 p1959) (node (node p1957 p1957) (node (node (node p1883 p1883) (node p1883 p1883)) p1960))))) (node (node p1883 p1883) (node (node p1959 p1959) (node (node p1957 p1957) (node (node (node p1883 p1883) (node p1883 p1883)) p1960)))))) (node p1883 (node (node (node (node p1883 p1883) (node (node p1959 p1959) (node (node p1957 p1957) (node (node (node p1883 p1883) (node p1883 p1883)) p1960)))) (node (node p1883 p1883) (node (node p1959 p1959) (node (node p1957 p1957) (node (node (node p1883 p1883) (node p1883 p1883)) p1960))))) (node (node p1883 p1883) (node (node p1959 p1959) (node (node p1957 p1957) (node (node (node p1883 p1883) (node p1883 p1883)) p1960))))))) p1959) := by
                intro h
                obtain ⟨p2003, p2004, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn242 hn243 hn244 hn245]
              show (node p1883 (node (node (node (node p1883 p1883) (node (node p1959 p1959) (node (node p1957 p1957) (node (node (node p1883 p1883) (node p1883 p1883)) p1960)))) (node (node p1883 p1883) (node (node p1959 p1959) (node (node p1957 p1957) (node (node (node p1883 p1883) (node p1883 p1883)) p1960))))) (node (node p1883 p1883) (node (node p1959 p1959) (node (node p1957 p1957) (node (node (node p1883 p1883) (node p1883 p1883)) p1960)))))) = (op (op (node (node p1957 (node (node p1883 p1883) (node (node p1959 p1959) (node (node p1957 p1957) (node (node (node p1883 p1883) (node p1883 p1883)) p1960))))) (node (node (node p1883 (node (node (node (node p1883 p1883) (node (node p1959 p1959) (node (node p1957 p1957) (node (node (node p1883 p1883) (node p1883 p1883)) p1960)))) (node (node p1883 p1883) (node (node p1959 p1959) (node (node p1957 p1957) (node (node (node p1883 p1883) (node p1883 p1883)) p1960))))) (node (node p1883 p1883) (node (node p1959 p1959) (node (node p1957 p1957) (node (node (node p1883 p1883) (node p1883 p1883)) p1960)))))) (node p1883 (node (node (node (node p1883 p1883) (node (node p1959 p1959) (node (node p1957 p1957) (node (node (node p1883 p1883) (node p1883 p1883)) p1960)))) (node (node p1883 p1883) (node (node p1959 p1959) (node (node p1957 p1957) (node (node (node p1883 p1883) (node p1883 p1883)) p1960))))) (node (node p1883 p1883) (node (node p1959 p1959) (node (node p1957 p1957) (node (node (node p1883 p1883) (node p1883 p1883)) p1960))))))) p1959)) (node p1957 (node (node p1883 p1883) (node (node p1959 p1959) (node (node p1957 p1957) (node (node (node p1883 p1883) (node p1883 p1883)) p1960)))))) (node p1957 (node (node p1883 p1883) (node (node p1959 p1959) (node (node p1957 p1957) (node (node (node p1883 p1883) (node p1883 p1883)) p1960))))))
              have hn246 : ¬ c1 (node (node p1957 (node (node p1883 p1883) (node (node p1959 p1959) (node (node p1957 p1957) (node (node (node p1883 p1883) (node p1883 p1883)) p1960))))) (node (node (node p1883 (node (node (node (node p1883 p1883) (node (node p1959 p1959) (node (node p1957 p1957) (node (node (node p1883 p1883) (node p1883 p1883)) p1960)))) (node (node p1883 p1883) (node (node p1959 p1959) (node (node p1957 p1957) (node (node (node p1883 p1883) (node p1883 p1883)) p1960))))) (node (node p1883 p1883) (node (node p1959 p1959) (node (node p1957 p1957) (node (node (node p1883 p1883) (node p1883 p1883)) p1960)))))) (node p1883 (node (node (node (node p1883 p1883) (node (node p1959 p1959) (node (node p1957 p1957) (node (node (node p1883 p1883) (node p1883 p1883)) p1960)))) (node (node p1883 p1883) (node (node p1959 p1959) (node (node p1957 p1957) (node (node (node p1883 p1883) (node p1883 p1883)) p1960))))) (node (node p1883 p1883) (node (node p1959 p1959) (node (node p1957 p1957) (node (node (node p1883 p1883) (node p1883 p1883)) p1960))))))) p1959)) (node p1957 (node (node p1883 p1883) (node (node p1959 p1959) (node (node p1957 p1957) (node (node (node p1883 p1883) (node p1883 p1883)) p1960))))) := by
                intro h
                obtain ⟨p2005, p2006, p2007, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn247 : ¬ c2 (node (node p1957 (node (node p1883 p1883) (node (node p1959 p1959) (node (node p1957 p1957) (node (node (node p1883 p1883) (node p1883 p1883)) p1960))))) (node (node (node p1883 (node (node (node (node p1883 p1883) (node (node p1959 p1959) (node (node p1957 p1957) (node (node (node p1883 p1883) (node p1883 p1883)) p1960)))) (node (node p1883 p1883) (node (node p1959 p1959) (node (node p1957 p1957) (node (node (node p1883 p1883) (node p1883 p1883)) p1960))))) (node (node p1883 p1883) (node (node p1959 p1959) (node (node p1957 p1957) (node (node (node p1883 p1883) (node p1883 p1883)) p1960)))))) (node p1883 (node (node (node (node p1883 p1883) (node (node p1959 p1959) (node (node p1957 p1957) (node (node (node p1883 p1883) (node p1883 p1883)) p1960)))) (node (node p1883 p1883) (node (node p1959 p1959) (node (node p1957 p1957) (node (node (node p1883 p1883) (node p1883 p1883)) p1960))))) (node (node p1883 p1883) (node (node p1959 p1959) (node (node p1957 p1957) (node (node (node p1883 p1883) (node p1883 p1883)) p1960))))))) p1959)) (node p1957 (node (node p1883 p1883) (node (node p1959 p1959) (node (node p1957 p1957) (node (node (node p1883 p1883) (node p1883 p1883)) p1960))))) := by
                intro h
                obtain ⟨p2008, p2009, p2010, p2011, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn248 : ¬ c3 (node (node p1957 (node (node p1883 p1883) (node (node p1959 p1959) (node (node p1957 p1957) (node (node (node p1883 p1883) (node p1883 p1883)) p1960))))) (node (node (node p1883 (node (node (node (node p1883 p1883) (node (node p1959 p1959) (node (node p1957 p1957) (node (node (node p1883 p1883) (node p1883 p1883)) p1960)))) (node (node p1883 p1883) (node (node p1959 p1959) (node (node p1957 p1957) (node (node (node p1883 p1883) (node p1883 p1883)) p1960))))) (node (node p1883 p1883) (node (node p1959 p1959) (node (node p1957 p1957) (node (node (node p1883 p1883) (node p1883 p1883)) p1960)))))) (node p1883 (node (node (node (node p1883 p1883) (node (node p1959 p1959) (node (node p1957 p1957) (node (node (node p1883 p1883) (node p1883 p1883)) p1960)))) (node (node p1883 p1883) (node (node p1959 p1959) (node (node p1957 p1957) (node (node (node p1883 p1883) (node p1883 p1883)) p1960))))) (node (node p1883 p1883) (node (node p1959 p1959) (node (node p1957 p1957) (node (node (node p1883 p1883) (node p1883 p1883)) p1960))))))) p1959)) (node p1957 (node (node p1883 p1883) (node (node p1959 p1959) (node (node p1957 p1957) (node (node (node p1883 p1883) (node p1883 p1883)) p1960))))) := by
                intro h
                obtain ⟨p2012, p2013, p2014, p2015, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn249 : ¬ c4 (node (node p1957 (node (node p1883 p1883) (node (node p1959 p1959) (node (node p1957 p1957) (node (node (node p1883 p1883) (node p1883 p1883)) p1960))))) (node (node (node p1883 (node (node (node (node p1883 p1883) (node (node p1959 p1959) (node (node p1957 p1957) (node (node (node p1883 p1883) (node p1883 p1883)) p1960)))) (node (node p1883 p1883) (node (node p1959 p1959) (node (node p1957 p1957) (node (node (node p1883 p1883) (node p1883 p1883)) p1960))))) (node (node p1883 p1883) (node (node p1959 p1959) (node (node p1957 p1957) (node (node (node p1883 p1883) (node p1883 p1883)) p1960)))))) (node p1883 (node (node (node (node p1883 p1883) (node (node p1959 p1959) (node (node p1957 p1957) (node (node (node p1883 p1883) (node p1883 p1883)) p1960)))) (node (node p1883 p1883) (node (node p1959 p1959) (node (node p1957 p1957) (node (node (node p1883 p1883) (node p1883 p1883)) p1960))))) (node (node p1883 p1883) (node (node p1959 p1959) (node (node p1957 p1957) (node (node (node p1883 p1883) (node p1883 p1883)) p1960))))))) p1959)) (node p1957 (node (node p1883 p1883) (node (node p1959 p1959) (node (node p1957 p1957) (node (node (node p1883 p1883) (node p1883 p1883)) p1960))))) := by
                intro h
                obtain ⟨p2016, p2017, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn246 hn247 hn248 hn249]
              show (node p1883 (node (node (node (node p1883 p1883) (node (node p1959 p1959) (node (node p1957 p1957) (node (node (node p1883 p1883) (node p1883 p1883)) p1960)))) (node (node p1883 p1883) (node (node p1959 p1959) (node (node p1957 p1957) (node (node (node p1883 p1883) (node p1883 p1883)) p1960))))) (node (node p1883 p1883) (node (node p1959 p1959) (node (node p1957 p1957) (node (node (node p1883 p1883) (node p1883 p1883)) p1960)))))) = (op (node (node (node p1957 (node (node p1883 p1883) (node (node p1959 p1959) (node (node p1957 p1957) (node (node (node p1883 p1883) (node p1883 p1883)) p1960))))) (node (node (node p1883 (node (node (node (node p1883 p1883) (node (node p1959 p1959) (node (node p1957 p1957) (node (node (node p1883 p1883) (node p1883 p1883)) p1960)))) (node (node p1883 p1883) (node (node p1959 p1959) (node (node p1957 p1957) (node (node (node p1883 p1883) (node p1883 p1883)) p1960))))) (node (node p1883 p1883) (node (node p1959 p1959) (node (node p1957 p1957) (node (node (node p1883 p1883) (node p1883 p1883)) p1960)))))) (node p1883 (node (node (node (node p1883 p1883) (node (node p1959 p1959) (node (node p1957 p1957) (node (node (node p1883 p1883) (node p1883 p1883)) p1960)))) (node (node p1883 p1883) (node (node p1959 p1959) (node (node p1957 p1957) (node (node (node p1883 p1883) (node p1883 p1883)) p1960))))) (node (node p1883 p1883) (node (node p1959 p1959) (node (node p1957 p1957) (node (node (node p1883 p1883) (node p1883 p1883)) p1960))))))) p1959)) (node p1957 (node (node p1883 p1883) (node (node p1959 p1959) (node (node p1957 p1957) (node (node (node p1883 p1883) (node p1883 p1883)) p1960)))))) (node p1957 (node (node p1883 p1883) (node (node p1959 p1959) (node (node p1957 p1957) (node (node (node p1883 p1883) (node p1883 p1883)) p1960))))))
              have hy250 : c1 (node (node (node p1957 (node (node p1883 p1883) (node (node p1959 p1959) (node (node p1957 p1957) (node (node (node p1883 p1883) (node p1883 p1883)) p1960))))) (node (node (node p1883 (node (node (node (node p1883 p1883) (node (node p1959 p1959) (node (node p1957 p1957) (node (node (node p1883 p1883) (node p1883 p1883)) p1960)))) (node (node p1883 p1883) (node (node p1959 p1959) (node (node p1957 p1957) (node (node (node p1883 p1883) (node p1883 p1883)) p1960))))) (node (node p1883 p1883) (node (node p1959 p1959) (node (node p1957 p1957) (node (node (node p1883 p1883) (node p1883 p1883)) p1960)))))) (node p1883 (node (node (node (node p1883 p1883) (node (node p1959 p1959) (node (node p1957 p1957) (node (node (node p1883 p1883) (node p1883 p1883)) p1960)))) (node (node p1883 p1883) (node (node p1959 p1959) (node (node p1957 p1957) (node (node (node p1883 p1883) (node p1883 p1883)) p1960))))) (node (node p1883 p1883) (node (node p1959 p1959) (node (node p1957 p1957) (node (node (node p1883 p1883) (node p1883 p1883)) p1960))))))) p1959)) (node p1957 (node (node p1883 p1883) (node (node p1959 p1959) (node (node p1957 p1957) (node (node (node p1883 p1883) (node p1883 p1883)) p1960)))))) (node p1957 (node (node p1883 p1883) (node (node p1959 p1959) (node (node p1957 p1957) (node (node (node p1883 p1883) (node p1883 p1883)) p1960))))) := c1_intro (node p1957 (node (node p1883 p1883) (node (node p1959 p1959) (node (node p1957 p1957) (node (node (node p1883 p1883) (node p1883 p1883)) p1960))))) (node p1883 (node (node (node (node p1883 p1883) (node (node p1959 p1959) (node (node p1957 p1957) (node (node (node p1883 p1883) (node p1883 p1883)) p1960)))) (node (node p1883 p1883) (node (node p1959 p1959) (node (node p1957 p1957) (node (node (node p1883 p1883) (node p1883 p1883)) p1960))))) (node (node p1883 p1883) (node (node p1959 p1959) (node (node p1957 p1957) (node (node (node p1883 p1883) (node p1883 p1883)) p1960)))))) p1959
              rw [op_c1 hy250]
              show (node p1883 (node (node (node (node p1883 p1883) (node (node p1959 p1959) (node (node p1957 p1957) (node (node (node p1883 p1883) (node p1883 p1883)) p1960)))) (node (node p1883 p1883) (node (node p1959 p1959) (node (node p1957 p1957) (node (node (node p1883 p1883) (node p1883 p1883)) p1960))))) (node (node p1883 p1883) (node (node p1959 p1959) (node (node p1957 p1957) (node (node (node p1883 p1883) (node p1883 p1883)) p1960)))))) = (node p1883 (node (node (node (node p1883 p1883) (node (node p1959 p1959) (node (node p1957 p1957) (node (node (node p1883 p1883) (node p1883 p1883)) p1960)))) (node (node p1883 p1883) (node (node p1959 p1959) (node (node p1957 p1957) (node (node (node p1883 p1883) (node p1883 p1883)) p1960))))) (node (node p1883 p1883) (node (node p1959 p1959) (node (node p1957 p1957) (node (node (node p1883 p1883) (node p1883 p1883)) p1960))))))
              rfl
            · by_cases hm251 : c3 v1 (node (node p1883 p1883) p1884)
              · obtain ⟨p2021, p2022, p2023, p2024, ea251, eb251⟩ := c3_elim hm251
                have e251_0 : (node p2021 (node (node (node (node p2021 p2021) p2024) (node (node p2021 p2021) p2024)) (node (node p2021 p2021) p2024))) = v1 := by grind
                subst e251_0
                have e251_1 : (node (node p2021 p2021) p2024) = p1883 := by grind
                subst e251_1
                have e251_2 : (node (node p2021 p2021) p2024) = p1884 := by grind
                subst e251_2
                have e251_3 : p2021 = p2022 := by grind
                subst e251_3
                have e251_4 : p2024 = p2023 := by grind
                subst e251_4
                rw [op_c3 hm223 hm237 hm251]
                show (node (node (node p2021 p2021) p2024) (node (node (node (node (node (node p2021 p2021) p2024) (node (node p2021 p2021) p2024)) (node (node p2021 p2021) p2024)) (node (node (node (node p2021 p2021) p2024) (node (node p2021 p2021) p2024)) (node (node p2021 p2021) p2024))) (node (node (node (node p2021 p2021) p2024) (node (node p2021 p2021) p2024)) (node (node p2021 p2021) p2024)))) = (op (op (op (node p2021 (node (node (node (node p2021 p2021) p2024) (node (node p2021 p2021) p2024)) (node (node p2021 p2021) p2024))) (op (node (node (node (node p2021 p2021) p2024) (node (node (node (node (node (node p2021 p2021) p2024) (node (node p2021 p2021) p2024)) (node (node p2021 p2021) p2024)) (node (node (node (node p2021 p2021) p2024) (node (node p2021 p2021) p2024)) (node (node p2021 p2021) p2024))) (node (node (node (node p2021 p2021) p2024) (node (node p2021 p2021) p2024)) (node (node p2021 p2021) p2024)))) (node (node (node p2021 p2021) p2024) (node (node (node (node (node (node p2021 p2021) p2024) (node (node p2021 p2021) p2024)) (node (node p2021 p2021) p2024)) (node (node (node (node p2021 p2021) p2024) (node (node p2021 p2021) p2024)) (node (node p2021 p2021) p2024))) (node (node (node (node p2021 p2021) p2024) (node (node p2021 p2021) p2024)) (node (node p2021 p2021) p2024))))) p2021)) (node p2021 (node (node (node (node p2021 p2021) p2024) (node (node p2021 p2021) p2024)) (node (node p2021 p2021) p2024)))) (node p2021 (node (node (node (node p2021 p2021) p2024) (node (node p2021 p2021) p2024)) (node (node p2021 p2021) p2024))))
                have hn252 : ¬ c1 (node (node (node (node p2021 p2021) p2024) (node (node (node (node (node (node p2021 p2021) p2024) (node (node p2021 p2021) p2024)) (node (node p2021 p2021) p2024)) (node (node (node (node p2021 p2021) p2024) (node (node p2021 p2021) p2024)) (node (node p2021 p2021) p2024))) (node (node (node (node p2021 p2021) p2024) (node (node p2021 p2021) p2024)) (node (node p2021 p2021) p2024)))) (node (node (node p2021 p2021) p2024) (node (node (node (node (node (node p2021 p2021) p2024) (node (node p2021 p2021) p2024)) (node (node p2021 p2021) p2024)) (node (node (node (node p2021 p2021) p2024) (node (node p2021 p2021) p2024)) (node (node p2021 p2021) p2024))) (node (node (node (node p2021 p2021) p2024) (node (node p2021 p2021) p2024)) (node (node p2021 p2021) p2024))))) p2021 := by
                  intro h
                  obtain ⟨p2047, p2048, p2049, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn253 : ¬ c2 (node (node (node (node p2021 p2021) p2024) (node (node (node (node (node (node p2021 p2021) p2024) (node (node p2021 p2021) p2024)) (node (node p2021 p2021) p2024)) (node (node (node (node p2021 p2021) p2024) (node (node p2021 p2021) p2024)) (node (node p2021 p2021) p2024))) (node (node (node (node p2021 p2021) p2024) (node (node p2021 p2021) p2024)) (node (node p2021 p2021) p2024)))) (node (node (node p2021 p2021) p2024) (node (node (node (node (node (node p2021 p2021) p2024) (node (node p2021 p2021) p2024)) (node (node p2021 p2021) p2024)) (node (node (node (node p2021 p2021) p2024) (node (node p2021 p2021) p2024)) (node (node p2021 p2021) p2024))) (node (node (node (node p2021 p2021) p2024) (node (node p2021 p2021) p2024)) (node (node p2021 p2021) p2024))))) p2021 := by
                  intro h
                  obtain ⟨p2050, p2051, p2052, p2053, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn254 : ¬ c3 (node (node (node (node p2021 p2021) p2024) (node (node (node (node (node (node p2021 p2021) p2024) (node (node p2021 p2021) p2024)) (node (node p2021 p2021) p2024)) (node (node (node (node p2021 p2021) p2024) (node (node p2021 p2021) p2024)) (node (node p2021 p2021) p2024))) (node (node (node (node p2021 p2021) p2024) (node (node p2021 p2021) p2024)) (node (node p2021 p2021) p2024)))) (node (node (node p2021 p2021) p2024) (node (node (node (node (node (node p2021 p2021) p2024) (node (node p2021 p2021) p2024)) (node (node p2021 p2021) p2024)) (node (node (node (node p2021 p2021) p2024) (node (node p2021 p2021) p2024)) (node (node p2021 p2021) p2024))) (node (node (node (node p2021 p2021) p2024) (node (node p2021 p2021) p2024)) (node (node p2021 p2021) p2024))))) p2021 := by
                  intro h
                  obtain ⟨p2054, p2055, p2056, p2057, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn255 : ¬ c4 (node (node (node (node p2021 p2021) p2024) (node (node (node (node (node (node p2021 p2021) p2024) (node (node p2021 p2021) p2024)) (node (node p2021 p2021) p2024)) (node (node (node (node p2021 p2021) p2024) (node (node p2021 p2021) p2024)) (node (node p2021 p2021) p2024))) (node (node (node (node p2021 p2021) p2024) (node (node p2021 p2021) p2024)) (node (node p2021 p2021) p2024)))) (node (node (node p2021 p2021) p2024) (node (node (node (node (node (node p2021 p2021) p2024) (node (node p2021 p2021) p2024)) (node (node p2021 p2021) p2024)) (node (node (node (node p2021 p2021) p2024) (node (node p2021 p2021) p2024)) (node (node p2021 p2021) p2024))) (node (node (node (node p2021 p2021) p2024) (node (node p2021 p2021) p2024)) (node (node p2021 p2021) p2024))))) p2021 := by
                  intro h
                  obtain ⟨p2058, p2059, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                rw [op_free hn252 hn253 hn254 hn255]
                show (node (node (node p2021 p2021) p2024) (node (node (node (node (node (node p2021 p2021) p2024) (node (node p2021 p2021) p2024)) (node (node p2021 p2021) p2024)) (node (node (node (node p2021 p2021) p2024) (node (node p2021 p2021) p2024)) (node (node p2021 p2021) p2024))) (node (node (node (node p2021 p2021) p2024) (node (node p2021 p2021) p2024)) (node (node p2021 p2021) p2024)))) = (op (op (op (node p2021 (node (node (node (node p2021 p2021) p2024) (node (node p2021 p2021) p2024)) (node (node p2021 p2021) p2024))) (node (node (node (node (node p2021 p2021) p2024) (node (node (node (node (node (node p2021 p2021) p2024) (node (node p2021 p2021) p2024)) (node (node p2021 p2021) p2024)) (node (node (node (node p2021 p2021) p2024) (node (node p2021 p2021) p2024)) (node (node p2021 p2021) p2024))) (node (node (node (node p2021 p2021) p2024) (node (node p2021 p2021) p2024)) (node (node p2021 p2021) p2024)))) (node (node (node p2021 p2021) p2024) (node (node (node (node (node (node p2021 p2021) p2024) (node (node p2021 p2021) p2024)) (node (node p2021 p2021) p2024)) (node (node (node (node p2021 p2021) p2024) (node (node p2021 p2021) p2024)) (node (node p2021 p2021) p2024))) (node (node (node (node p2021 p2021) p2024) (node (node p2021 p2021) p2024)) (node (node p2021 p2021) p2024))))) p2021)) (node p2021 (node (node (node (node p2021 p2021) p2024) (node (node p2021 p2021) p2024)) (node (node p2021 p2021) p2024)))) (node p2021 (node (node (node (node p2021 p2021) p2024) (node (node p2021 p2021) p2024)) (node (node p2021 p2021) p2024))))
                have hn256 : ¬ c1 (node p2021 (node (node (node (node p2021 p2021) p2024) (node (node p2021 p2021) p2024)) (node (node p2021 p2021) p2024))) (node (node (node (node (node p2021 p2021) p2024) (node (node (node (node (node (node p2021 p2021) p2024) (node (node p2021 p2021) p2024)) (node (node p2021 p2021) p2024)) (node (node (node (node p2021 p2021) p2024) (node (node p2021 p2021) p2024)) (node (node p2021 p2021) p2024))) (node (node (node (node p2021 p2021) p2024) (node (node p2021 p2021) p2024)) (node (node p2021 p2021) p2024)))) (node (node (node p2021 p2021) p2024) (node (node (node (node (node (node p2021 p2021) p2024) (node (node p2021 p2021) p2024)) (node (node p2021 p2021) p2024)) (node (node (node (node p2021 p2021) p2024) (node (node p2021 p2021) p2024)) (node (node p2021 p2021) p2024))) (node (node (node (node p2021 p2021) p2024) (node (node p2021 p2021) p2024)) (node (node p2021 p2021) p2024))))) p2021) := by
                  intro h
                  obtain ⟨p2060, p2061, p2062, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn257 : ¬ c2 (node p2021 (node (node (node (node p2021 p2021) p2024) (node (node p2021 p2021) p2024)) (node (node p2021 p2021) p2024))) (node (node (node (node (node p2021 p2021) p2024) (node (node (node (node (node (node p2021 p2021) p2024) (node (node p2021 p2021) p2024)) (node (node p2021 p2021) p2024)) (node (node (node (node p2021 p2021) p2024) (node (node p2021 p2021) p2024)) (node (node p2021 p2021) p2024))) (node (node (node (node p2021 p2021) p2024) (node (node p2021 p2021) p2024)) (node (node p2021 p2021) p2024)))) (node (node (node p2021 p2021) p2024) (node (node (node (node (node (node p2021 p2021) p2024) (node (node p2021 p2021) p2024)) (node (node p2021 p2021) p2024)) (node (node (node (node p2021 p2021) p2024) (node (node p2021 p2021) p2024)) (node (node p2021 p2021) p2024))) (node (node (node (node p2021 p2021) p2024) (node (node p2021 p2021) p2024)) (node (node p2021 p2021) p2024))))) p2021) := by
                  intro h
                  obtain ⟨p2063, p2064, p2065, p2066, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn258 : ¬ c3 (node p2021 (node (node (node (node p2021 p2021) p2024) (node (node p2021 p2021) p2024)) (node (node p2021 p2021) p2024))) (node (node (node (node (node p2021 p2021) p2024) (node (node (node (node (node (node p2021 p2021) p2024) (node (node p2021 p2021) p2024)) (node (node p2021 p2021) p2024)) (node (node (node (node p2021 p2021) p2024) (node (node p2021 p2021) p2024)) (node (node p2021 p2021) p2024))) (node (node (node (node p2021 p2021) p2024) (node (node p2021 p2021) p2024)) (node (node p2021 p2021) p2024)))) (node (node (node p2021 p2021) p2024) (node (node (node (node (node (node p2021 p2021) p2024) (node (node p2021 p2021) p2024)) (node (node p2021 p2021) p2024)) (node (node (node (node p2021 p2021) p2024) (node (node p2021 p2021) p2024)) (node (node p2021 p2021) p2024))) (node (node (node (node p2021 p2021) p2024) (node (node p2021 p2021) p2024)) (node (node p2021 p2021) p2024))))) p2021) := by
                  intro h
                  obtain ⟨p2067, p2068, p2069, p2070, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn259 : ¬ c4 (node p2021 (node (node (node (node p2021 p2021) p2024) (node (node p2021 p2021) p2024)) (node (node p2021 p2021) p2024))) (node (node (node (node (node p2021 p2021) p2024) (node (node (node (node (node (node p2021 p2021) p2024) (node (node p2021 p2021) p2024)) (node (node p2021 p2021) p2024)) (node (node (node (node p2021 p2021) p2024) (node (node p2021 p2021) p2024)) (node (node p2021 p2021) p2024))) (node (node (node (node p2021 p2021) p2024) (node (node p2021 p2021) p2024)) (node (node p2021 p2021) p2024)))) (node (node (node p2021 p2021) p2024) (node (node (node (node (node (node p2021 p2021) p2024) (node (node p2021 p2021) p2024)) (node (node p2021 p2021) p2024)) (node (node (node (node p2021 p2021) p2024) (node (node p2021 p2021) p2024)) (node (node p2021 p2021) p2024))) (node (node (node (node p2021 p2021) p2024) (node (node p2021 p2021) p2024)) (node (node p2021 p2021) p2024))))) p2021) := by
                  intro h
                  obtain ⟨p2071, p2072, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                rw [op_free hn256 hn257 hn258 hn259]
                show (node (node (node p2021 p2021) p2024) (node (node (node (node (node (node p2021 p2021) p2024) (node (node p2021 p2021) p2024)) (node (node p2021 p2021) p2024)) (node (node (node (node p2021 p2021) p2024) (node (node p2021 p2021) p2024)) (node (node p2021 p2021) p2024))) (node (node (node (node p2021 p2021) p2024) (node (node p2021 p2021) p2024)) (node (node p2021 p2021) p2024)))) = (op (op (node (node p2021 (node (node (node (node p2021 p2021) p2024) (node (node p2021 p2021) p2024)) (node (node p2021 p2021) p2024))) (node (node (node (node (node p2021 p2021) p2024) (node (node (node (node (node (node p2021 p2021) p2024) (node (node p2021 p2021) p2024)) (node (node p2021 p2021) p2024)) (node (node (node (node p2021 p2021) p2024) (node (node p2021 p2021) p2024)) (node (node p2021 p2021) p2024))) (node (node (node (node p2021 p2021) p2024) (node (node p2021 p2021) p2024)) (node (node p2021 p2021) p2024)))) (node (node (node p2021 p2021) p2024) (node (node (node (node (node (node p2021 p2021) p2024) (node (node p2021 p2021) p2024)) (node (node p2021 p2021) p2024)) (node (node (node (node p2021 p2021) p2024) (node (node p2021 p2021) p2024)) (node (node p2021 p2021) p2024))) (node (node (node (node p2021 p2021) p2024) (node (node p2021 p2021) p2024)) (node (node p2021 p2021) p2024))))) p2021)) (node p2021 (node (node (node (node p2021 p2021) p2024) (node (node p2021 p2021) p2024)) (node (node p2021 p2021) p2024)))) (node p2021 (node (node (node (node p2021 p2021) p2024) (node (node p2021 p2021) p2024)) (node (node p2021 p2021) p2024))))
                have hn260 : ¬ c1 (node (node p2021 (node (node (node (node p2021 p2021) p2024) (node (node p2021 p2021) p2024)) (node (node p2021 p2021) p2024))) (node (node (node (node (node p2021 p2021) p2024) (node (node (node (node (node (node p2021 p2021) p2024) (node (node p2021 p2021) p2024)) (node (node p2021 p2021) p2024)) (node (node (node (node p2021 p2021) p2024) (node (node p2021 p2021) p2024)) (node (node p2021 p2021) p2024))) (node (node (node (node p2021 p2021) p2024) (node (node p2021 p2021) p2024)) (node (node p2021 p2021) p2024)))) (node (node (node p2021 p2021) p2024) (node (node (node (node (node (node p2021 p2021) p2024) (node (node p2021 p2021) p2024)) (node (node p2021 p2021) p2024)) (node (node (node (node p2021 p2021) p2024) (node (node p2021 p2021) p2024)) (node (node p2021 p2021) p2024))) (node (node (node (node p2021 p2021) p2024) (node (node p2021 p2021) p2024)) (node (node p2021 p2021) p2024))))) p2021)) (node p2021 (node (node (node (node p2021 p2021) p2024) (node (node p2021 p2021) p2024)) (node (node p2021 p2021) p2024))) := by
                  intro h
                  obtain ⟨p2073, p2074, p2075, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn261 : ¬ c2 (node (node p2021 (node (node (node (node p2021 p2021) p2024) (node (node p2021 p2021) p2024)) (node (node p2021 p2021) p2024))) (node (node (node (node (node p2021 p2021) p2024) (node (node (node (node (node (node p2021 p2021) p2024) (node (node p2021 p2021) p2024)) (node (node p2021 p2021) p2024)) (node (node (node (node p2021 p2021) p2024) (node (node p2021 p2021) p2024)) (node (node p2021 p2021) p2024))) (node (node (node (node p2021 p2021) p2024) (node (node p2021 p2021) p2024)) (node (node p2021 p2021) p2024)))) (node (node (node p2021 p2021) p2024) (node (node (node (node (node (node p2021 p2021) p2024) (node (node p2021 p2021) p2024)) (node (node p2021 p2021) p2024)) (node (node (node (node p2021 p2021) p2024) (node (node p2021 p2021) p2024)) (node (node p2021 p2021) p2024))) (node (node (node (node p2021 p2021) p2024) (node (node p2021 p2021) p2024)) (node (node p2021 p2021) p2024))))) p2021)) (node p2021 (node (node (node (node p2021 p2021) p2024) (node (node p2021 p2021) p2024)) (node (node p2021 p2021) p2024))) := by
                  intro h
                  obtain ⟨p2076, p2077, p2078, p2079, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn262 : ¬ c3 (node (node p2021 (node (node (node (node p2021 p2021) p2024) (node (node p2021 p2021) p2024)) (node (node p2021 p2021) p2024))) (node (node (node (node (node p2021 p2021) p2024) (node (node (node (node (node (node p2021 p2021) p2024) (node (node p2021 p2021) p2024)) (node (node p2021 p2021) p2024)) (node (node (node (node p2021 p2021) p2024) (node (node p2021 p2021) p2024)) (node (node p2021 p2021) p2024))) (node (node (node (node p2021 p2021) p2024) (node (node p2021 p2021) p2024)) (node (node p2021 p2021) p2024)))) (node (node (node p2021 p2021) p2024) (node (node (node (node (node (node p2021 p2021) p2024) (node (node p2021 p2021) p2024)) (node (node p2021 p2021) p2024)) (node (node (node (node p2021 p2021) p2024) (node (node p2021 p2021) p2024)) (node (node p2021 p2021) p2024))) (node (node (node (node p2021 p2021) p2024) (node (node p2021 p2021) p2024)) (node (node p2021 p2021) p2024))))) p2021)) (node p2021 (node (node (node (node p2021 p2021) p2024) (node (node p2021 p2021) p2024)) (node (node p2021 p2021) p2024))) := by
                  intro h
                  obtain ⟨p2080, p2081, p2082, p2083, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn263 : ¬ c4 (node (node p2021 (node (node (node (node p2021 p2021) p2024) (node (node p2021 p2021) p2024)) (node (node p2021 p2021) p2024))) (node (node (node (node (node p2021 p2021) p2024) (node (node (node (node (node (node p2021 p2021) p2024) (node (node p2021 p2021) p2024)) (node (node p2021 p2021) p2024)) (node (node (node (node p2021 p2021) p2024) (node (node p2021 p2021) p2024)) (node (node p2021 p2021) p2024))) (node (node (node (node p2021 p2021) p2024) (node (node p2021 p2021) p2024)) (node (node p2021 p2021) p2024)))) (node (node (node p2021 p2021) p2024) (node (node (node (node (node (node p2021 p2021) p2024) (node (node p2021 p2021) p2024)) (node (node p2021 p2021) p2024)) (node (node (node (node p2021 p2021) p2024) (node (node p2021 p2021) p2024)) (node (node p2021 p2021) p2024))) (node (node (node (node p2021 p2021) p2024) (node (node p2021 p2021) p2024)) (node (node p2021 p2021) p2024))))) p2021)) (node p2021 (node (node (node (node p2021 p2021) p2024) (node (node p2021 p2021) p2024)) (node (node p2021 p2021) p2024))) := by
                  intro h
                  obtain ⟨p2084, p2085, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                rw [op_free hn260 hn261 hn262 hn263]
                show (node (node (node p2021 p2021) p2024) (node (node (node (node (node (node p2021 p2021) p2024) (node (node p2021 p2021) p2024)) (node (node p2021 p2021) p2024)) (node (node (node (node p2021 p2021) p2024) (node (node p2021 p2021) p2024)) (node (node p2021 p2021) p2024))) (node (node (node (node p2021 p2021) p2024) (node (node p2021 p2021) p2024)) (node (node p2021 p2021) p2024)))) = (op (node (node (node p2021 (node (node (node (node p2021 p2021) p2024) (node (node p2021 p2021) p2024)) (node (node p2021 p2021) p2024))) (node (node (node (node (node p2021 p2021) p2024) (node (node (node (node (node (node p2021 p2021) p2024) (node (node p2021 p2021) p2024)) (node (node p2021 p2021) p2024)) (node (node (node (node p2021 p2021) p2024) (node (node p2021 p2021) p2024)) (node (node p2021 p2021) p2024))) (node (node (node (node p2021 p2021) p2024) (node (node p2021 p2021) p2024)) (node (node p2021 p2021) p2024)))) (node (node (node p2021 p2021) p2024) (node (node (node (node (node (node p2021 p2021) p2024) (node (node p2021 p2021) p2024)) (node (node p2021 p2021) p2024)) (node (node (node (node p2021 p2021) p2024) (node (node p2021 p2021) p2024)) (node (node p2021 p2021) p2024))) (node (node (node (node p2021 p2021) p2024) (node (node p2021 p2021) p2024)) (node (node p2021 p2021) p2024))))) p2021)) (node p2021 (node (node (node (node p2021 p2021) p2024) (node (node p2021 p2021) p2024)) (node (node p2021 p2021) p2024)))) (node p2021 (node (node (node (node p2021 p2021) p2024) (node (node p2021 p2021) p2024)) (node (node p2021 p2021) p2024))))
                have hy264 : c1 (node (node (node p2021 (node (node (node (node p2021 p2021) p2024) (node (node p2021 p2021) p2024)) (node (node p2021 p2021) p2024))) (node (node (node (node (node p2021 p2021) p2024) (node (node (node (node (node (node p2021 p2021) p2024) (node (node p2021 p2021) p2024)) (node (node p2021 p2021) p2024)) (node (node (node (node p2021 p2021) p2024) (node (node p2021 p2021) p2024)) (node (node p2021 p2021) p2024))) (node (node (node (node p2021 p2021) p2024) (node (node p2021 p2021) p2024)) (node (node p2021 p2021) p2024)))) (node (node (node p2021 p2021) p2024) (node (node (node (node (node (node p2021 p2021) p2024) (node (node p2021 p2021) p2024)) (node (node p2021 p2021) p2024)) (node (node (node (node p2021 p2021) p2024) (node (node p2021 p2021) p2024)) (node (node p2021 p2021) p2024))) (node (node (node (node p2021 p2021) p2024) (node (node p2021 p2021) p2024)) (node (node p2021 p2021) p2024))))) p2021)) (node p2021 (node (node (node (node p2021 p2021) p2024) (node (node p2021 p2021) p2024)) (node (node p2021 p2021) p2024)))) (node p2021 (node (node (node (node p2021 p2021) p2024) (node (node p2021 p2021) p2024)) (node (node p2021 p2021) p2024))) := c1_intro (node p2021 (node (node (node (node p2021 p2021) p2024) (node (node p2021 p2021) p2024)) (node (node p2021 p2021) p2024))) (node (node (node p2021 p2021) p2024) (node (node (node (node (node (node p2021 p2021) p2024) (node (node p2021 p2021) p2024)) (node (node p2021 p2021) p2024)) (node (node (node (node p2021 p2021) p2024) (node (node p2021 p2021) p2024)) (node (node p2021 p2021) p2024))) (node (node (node (node p2021 p2021) p2024) (node (node p2021 p2021) p2024)) (node (node p2021 p2021) p2024)))) p2021
                rw [op_c1 hy264]
                show (node (node (node p2021 p2021) p2024) (node (node (node (node (node (node p2021 p2021) p2024) (node (node p2021 p2021) p2024)) (node (node p2021 p2021) p2024)) (node (node (node (node p2021 p2021) p2024) (node (node p2021 p2021) p2024)) (node (node p2021 p2021) p2024))) (node (node (node (node p2021 p2021) p2024) (node (node p2021 p2021) p2024)) (node (node p2021 p2021) p2024)))) = (node (node (node p2021 p2021) p2024) (node (node (node (node (node (node p2021 p2021) p2024) (node (node p2021 p2021) p2024)) (node (node p2021 p2021) p2024)) (node (node (node (node p2021 p2021) p2024) (node (node p2021 p2021) p2024)) (node (node p2021 p2021) p2024))) (node (node (node (node p2021 p2021) p2024) (node (node p2021 p2021) p2024)) (node (node p2021 p2021) p2024))))
                rfl
              · by_cases hm265 : c4 v1 (node (node p1883 p1883) p1884)
                · obtain ⟨p2089, p2090, ea265, eb265⟩ := c4_elim hm265
                  have e265_0 : (node (node p1883 p1883) (node (node p1883 p1883) (node (node (node (node (node p1883 p1883) (node p1883 p1883)) p2090) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)))) = v1 := by grind
                  subst e265_0
                  have e265_1 : (node (node (node (node (node p1883 p1883) (node p1883 p1883)) p2090) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)) = p1884 := by grind
                  subst e265_1
                  have e265_2 : (node p1883 p1883) = p2089 := by grind
                  subst e265_2
                  rw [op_c4 hm223 hm237 hm251 hm265]
                  show (node p1883 (node (node (node (node p1883 p1883) (node (node (node (node (node p1883 p1883) (node p1883 p1883)) p2090) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)) (node (node (node p1883 p1883) (node p1883 p1883)) p2090))) (node (node p1883 p1883) (node (node (node (node (node p1883 p1883) (node p1883 p1883)) p2090) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)))) (node (node p1883 p1883) (node (node (node (node (node p1883 p1883) (node p1883 p1883)) p2090) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)) (node (node (node p1883 p1883) (node p1883 p1883)) p2090))))) = (op (op (op (node (node p1883 p1883) (node (node p1883 p1883) (node (node (node (node (node p1883 p1883) (node p1883 p1883)) p2090) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)))) (op (node (node p1883 (node (node (node (node p1883 p1883) (node (node (node (node (node p1883 p1883) (node p1883 p1883)) p2090) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)) (node (node (node p1883 p1883) (node p1883 p1883)) p2090))) (node (node p1883 p1883) (node (node (node (node (node p1883 p1883) (node p1883 p1883)) p2090) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)))) (node (node p1883 p1883) (node (node (node (node (node p1883 p1883) (node p1883 p1883)) p2090) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)) (node (node (node p1883 p1883) (node p1883 p1883)) p2090))))) (node p1883 (node (node (node (node p1883 p1883) (node (node (node (node (node p1883 p1883) (node p1883 p1883)) p2090) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)) (node (node (node p1883 p1883) (node p1883 p1883)) p2090))) (node (node p1883 p1883) (node (node (node (node (node p1883 p1883) (node p1883 p1883)) p2090) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)))) (node (node p1883 p1883) (node (node (node (node (node p1883 p1883) (node p1883 p1883)) p2090) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)))))) (node (node (node p1883 p1883) (node p1883 p1883)) p2090))) (node (node p1883 p1883) (node (node p1883 p1883) (node (node (node (node (node p1883 p1883) (node p1883 p1883)) p2090) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)) (node (node (node p1883 p1883) (node p1883 p1883)) p2090))))) (node (node p1883 p1883) (node (node p1883 p1883) (node (node (node (node (node p1883 p1883) (node p1883 p1883)) p2090) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)))))
                  have hn266 : ¬ c1 (node (node p1883 (node (node (node (node p1883 p1883) (node (node (node (node (node p1883 p1883) (node p1883 p1883)) p2090) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)) (node (node (node p1883 p1883) (node p1883 p1883)) p2090))) (node (node p1883 p1883) (node (node (node (node (node p1883 p1883) (node p1883 p1883)) p2090) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)))) (node (node p1883 p1883) (node (node (node (node (node p1883 p1883) (node p1883 p1883)) p2090) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)) (node (node (node p1883 p1883) (node p1883 p1883)) p2090))))) (node p1883 (node (node (node (node p1883 p1883) (node (node (node (node (node p1883 p1883) (node p1883 p1883)) p2090) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)) (node (node (node p1883 p1883) (node p1883 p1883)) p2090))) (node (node p1883 p1883) (node (node (node (node (node p1883 p1883) (node p1883 p1883)) p2090) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)))) (node (node p1883 p1883) (node (node (node (node (node p1883 p1883) (node p1883 p1883)) p2090) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)))))) (node (node (node p1883 p1883) (node p1883 p1883)) p2090) := by
                    intro h
                    obtain ⟨p2115, p2116, p2117, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn267 : ¬ c2 (node (node p1883 (node (node (node (node p1883 p1883) (node (node (node (node (node p1883 p1883) (node p1883 p1883)) p2090) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)) (node (node (node p1883 p1883) (node p1883 p1883)) p2090))) (node (node p1883 p1883) (node (node (node (node (node p1883 p1883) (node p1883 p1883)) p2090) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)))) (node (node p1883 p1883) (node (node (node (node (node p1883 p1883) (node p1883 p1883)) p2090) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)) (node (node (node p1883 p1883) (node p1883 p1883)) p2090))))) (node p1883 (node (node (node (node p1883 p1883) (node (node (node (node (node p1883 p1883) (node p1883 p1883)) p2090) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)) (node (node (node p1883 p1883) (node p1883 p1883)) p2090))) (node (node p1883 p1883) (node (node (node (node (node p1883 p1883) (node p1883 p1883)) p2090) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)))) (node (node p1883 p1883) (node (node (node (node (node p1883 p1883) (node p1883 p1883)) p2090) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)))))) (node (node (node p1883 p1883) (node p1883 p1883)) p2090) := by
                    intro h
                    obtain ⟨p2118, p2119, p2120, p2121, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn268 : ¬ c3 (node (node p1883 (node (node (node (node p1883 p1883) (node (node (node (node (node p1883 p1883) (node p1883 p1883)) p2090) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)) (node (node (node p1883 p1883) (node p1883 p1883)) p2090))) (node (node p1883 p1883) (node (node (node (node (node p1883 p1883) (node p1883 p1883)) p2090) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)))) (node (node p1883 p1883) (node (node (node (node (node p1883 p1883) (node p1883 p1883)) p2090) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)) (node (node (node p1883 p1883) (node p1883 p1883)) p2090))))) (node p1883 (node (node (node (node p1883 p1883) (node (node (node (node (node p1883 p1883) (node p1883 p1883)) p2090) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)) (node (node (node p1883 p1883) (node p1883 p1883)) p2090))) (node (node p1883 p1883) (node (node (node (node (node p1883 p1883) (node p1883 p1883)) p2090) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)))) (node (node p1883 p1883) (node (node (node (node (node p1883 p1883) (node p1883 p1883)) p2090) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)))))) (node (node (node p1883 p1883) (node p1883 p1883)) p2090) := by
                    intro h
                    obtain ⟨p2122, p2123, p2124, p2125, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn269 : ¬ c4 (node (node p1883 (node (node (node (node p1883 p1883) (node (node (node (node (node p1883 p1883) (node p1883 p1883)) p2090) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)) (node (node (node p1883 p1883) (node p1883 p1883)) p2090))) (node (node p1883 p1883) (node (node (node (node (node p1883 p1883) (node p1883 p1883)) p2090) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)))) (node (node p1883 p1883) (node (node (node (node (node p1883 p1883) (node p1883 p1883)) p2090) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)) (node (node (node p1883 p1883) (node p1883 p1883)) p2090))))) (node p1883 (node (node (node (node p1883 p1883) (node (node (node (node (node p1883 p1883) (node p1883 p1883)) p2090) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)) (node (node (node p1883 p1883) (node p1883 p1883)) p2090))) (node (node p1883 p1883) (node (node (node (node (node p1883 p1883) (node p1883 p1883)) p2090) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)))) (node (node p1883 p1883) (node (node (node (node (node p1883 p1883) (node p1883 p1883)) p2090) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)))))) (node (node (node p1883 p1883) (node p1883 p1883)) p2090) := by
                    intro h
                    obtain ⟨p2126, p2127, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  rw [op_free hn266 hn267 hn268 hn269]
                  show (node p1883 (node (node (node (node p1883 p1883) (node (node (node (node (node p1883 p1883) (node p1883 p1883)) p2090) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)) (node (node (node p1883 p1883) (node p1883 p1883)) p2090))) (node (node p1883 p1883) (node (node (node (node (node p1883 p1883) (node p1883 p1883)) p2090) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)))) (node (node p1883 p1883) (node (node (node (node (node p1883 p1883) (node p1883 p1883)) p2090) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)) (node (node (node p1883 p1883) (node p1883 p1883)) p2090))))) = (op (op (op (node (node p1883 p1883) (node (node p1883 p1883) (node (node (node (node (node p1883 p1883) (node p1883 p1883)) p2090) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)))) (node (node (node p1883 (node (node (node (node p1883 p1883) (node (node (node (node (node p1883 p1883) (node p1883 p1883)) p2090) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)) (node (node (node p1883 p1883) (node p1883 p1883)) p2090))) (node (node p1883 p1883) (node (node (node (node (node p1883 p1883) (node p1883 p1883)) p2090) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)))) (node (node p1883 p1883) (node (node (node (node (node p1883 p1883) (node p1883 p1883)) p2090) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)) (node (node (node p1883 p1883) (node p1883 p1883)) p2090))))) (node p1883 (node (node (node (node p1883 p1883) (node (node (node (node (node p1883 p1883) (node p1883 p1883)) p2090) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)) (node (node (node p1883 p1883) (node p1883 p1883)) p2090))) (node (node p1883 p1883) (node (node (node (node (node p1883 p1883) (node p1883 p1883)) p2090) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)))) (node (node p1883 p1883) (node (node (node (node (node p1883 p1883) (node p1883 p1883)) p2090) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)))))) (node (node (node p1883 p1883) (node p1883 p1883)) p2090))) (node (node p1883 p1883) (node (node p1883 p1883) (node (node (node (node (node p1883 p1883) (node p1883 p1883)) p2090) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)) (node (node (node p1883 p1883) (node p1883 p1883)) p2090))))) (node (node p1883 p1883) (node (node p1883 p1883) (node (node (node (node (node p1883 p1883) (node p1883 p1883)) p2090) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)))))
                  have hn270 : ¬ c1 (node (node p1883 p1883) (node (node p1883 p1883) (node (node (node (node (node p1883 p1883) (node p1883 p1883)) p2090) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)))) (node (node (node p1883 (node (node (node (node p1883 p1883) (node (node (node (node (node p1883 p1883) (node p1883 p1883)) p2090) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)) (node (node (node p1883 p1883) (node p1883 p1883)) p2090))) (node (node p1883 p1883) (node (node (node (node (node p1883 p1883) (node p1883 p1883)) p2090) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)))) (node (node p1883 p1883) (node (node (node (node (node p1883 p1883) (node p1883 p1883)) p2090) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)) (node (node (node p1883 p1883) (node p1883 p1883)) p2090))))) (node p1883 (node (node (node (node p1883 p1883) (node (node (node (node (node p1883 p1883) (node p1883 p1883)) p2090) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)) (node (node (node p1883 p1883) (node p1883 p1883)) p2090))) (node (node p1883 p1883) (node (node (node (node (node p1883 p1883) (node p1883 p1883)) p2090) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)))) (node (node p1883 p1883) (node (node (node (node (node p1883 p1883) (node p1883 p1883)) p2090) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)))))) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)) := by
                    intro h
                    obtain ⟨p2128, p2129, p2130, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn271 : ¬ c2 (node (node p1883 p1883) (node (node p1883 p1883) (node (node (node (node (node p1883 p1883) (node p1883 p1883)) p2090) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)))) (node (node (node p1883 (node (node (node (node p1883 p1883) (node (node (node (node (node p1883 p1883) (node p1883 p1883)) p2090) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)) (node (node (node p1883 p1883) (node p1883 p1883)) p2090))) (node (node p1883 p1883) (node (node (node (node (node p1883 p1883) (node p1883 p1883)) p2090) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)))) (node (node p1883 p1883) (node (node (node (node (node p1883 p1883) (node p1883 p1883)) p2090) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)) (node (node (node p1883 p1883) (node p1883 p1883)) p2090))))) (node p1883 (node (node (node (node p1883 p1883) (node (node (node (node (node p1883 p1883) (node p1883 p1883)) p2090) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)) (node (node (node p1883 p1883) (node p1883 p1883)) p2090))) (node (node p1883 p1883) (node (node (node (node (node p1883 p1883) (node p1883 p1883)) p2090) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)))) (node (node p1883 p1883) (node (node (node (node (node p1883 p1883) (node p1883 p1883)) p2090) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)))))) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)) := by
                    intro h
                    obtain ⟨p2131, p2132, p2133, p2134, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn272 : ¬ c3 (node (node p1883 p1883) (node (node p1883 p1883) (node (node (node (node (node p1883 p1883) (node p1883 p1883)) p2090) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)))) (node (node (node p1883 (node (node (node (node p1883 p1883) (node (node (node (node (node p1883 p1883) (node p1883 p1883)) p2090) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)) (node (node (node p1883 p1883) (node p1883 p1883)) p2090))) (node (node p1883 p1883) (node (node (node (node (node p1883 p1883) (node p1883 p1883)) p2090) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)))) (node (node p1883 p1883) (node (node (node (node (node p1883 p1883) (node p1883 p1883)) p2090) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)) (node (node (node p1883 p1883) (node p1883 p1883)) p2090))))) (node p1883 (node (node (node (node p1883 p1883) (node (node (node (node (node p1883 p1883) (node p1883 p1883)) p2090) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)) (node (node (node p1883 p1883) (node p1883 p1883)) p2090))) (node (node p1883 p1883) (node (node (node (node (node p1883 p1883) (node p1883 p1883)) p2090) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)))) (node (node p1883 p1883) (node (node (node (node (node p1883 p1883) (node p1883 p1883)) p2090) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)))))) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)) := by
                    intro h
                    obtain ⟨p2135, p2136, p2137, p2138, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn273 : ¬ c4 (node (node p1883 p1883) (node (node p1883 p1883) (node (node (node (node (node p1883 p1883) (node p1883 p1883)) p2090) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)))) (node (node (node p1883 (node (node (node (node p1883 p1883) (node (node (node (node (node p1883 p1883) (node p1883 p1883)) p2090) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)) (node (node (node p1883 p1883) (node p1883 p1883)) p2090))) (node (node p1883 p1883) (node (node (node (node (node p1883 p1883) (node p1883 p1883)) p2090) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)))) (node (node p1883 p1883) (node (node (node (node (node p1883 p1883) (node p1883 p1883)) p2090) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)) (node (node (node p1883 p1883) (node p1883 p1883)) p2090))))) (node p1883 (node (node (node (node p1883 p1883) (node (node (node (node (node p1883 p1883) (node p1883 p1883)) p2090) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)) (node (node (node p1883 p1883) (node p1883 p1883)) p2090))) (node (node p1883 p1883) (node (node (node (node (node p1883 p1883) (node p1883 p1883)) p2090) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)))) (node (node p1883 p1883) (node (node (node (node (node p1883 p1883) (node p1883 p1883)) p2090) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)))))) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)) := by
                    intro h
                    obtain ⟨p2139, p2140, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  rw [op_free hn270 hn271 hn272 hn273]
                  show (node p1883 (node (node (node (node p1883 p1883) (node (node (node (node (node p1883 p1883) (node p1883 p1883)) p2090) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)) (node (node (node p1883 p1883) (node p1883 p1883)) p2090))) (node (node p1883 p1883) (node (node (node (node (node p1883 p1883) (node p1883 p1883)) p2090) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)))) (node (node p1883 p1883) (node (node (node (node (node p1883 p1883) (node p1883 p1883)) p2090) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)) (node (node (node p1883 p1883) (node p1883 p1883)) p2090))))) = (op (op (node (node (node p1883 p1883) (node (node p1883 p1883) (node (node (node (node (node p1883 p1883) (node p1883 p1883)) p2090) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)))) (node (node (node p1883 (node (node (node (node p1883 p1883) (node (node (node (node (node p1883 p1883) (node p1883 p1883)) p2090) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)) (node (node (node p1883 p1883) (node p1883 p1883)) p2090))) (node (node p1883 p1883) (node (node (node (node (node p1883 p1883) (node p1883 p1883)) p2090) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)))) (node (node p1883 p1883) (node (node (node (node (node p1883 p1883) (node p1883 p1883)) p2090) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)) (node (node (node p1883 p1883) (node p1883 p1883)) p2090))))) (node p1883 (node (node (node (node p1883 p1883) (node (node (node (node (node p1883 p1883) (node p1883 p1883)) p2090) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)) (node (node (node p1883 p1883) (node p1883 p1883)) p2090))) (node (node p1883 p1883) (node (node (node (node (node p1883 p1883) (node p1883 p1883)) p2090) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)))) (node (node p1883 p1883) (node (node (node (node (node p1883 p1883) (node p1883 p1883)) p2090) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)))))) (node (node (node p1883 p1883) (node p1883 p1883)) p2090))) (node (node p1883 p1883) (node (node p1883 p1883) (node (node (node (node (node p1883 p1883) (node p1883 p1883)) p2090) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)) (node (node (node p1883 p1883) (node p1883 p1883)) p2090))))) (node (node p1883 p1883) (node (node p1883 p1883) (node (node (node (node (node p1883 p1883) (node p1883 p1883)) p2090) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)))))
                  have hn274 : ¬ c1 (node (node (node p1883 p1883) (node (node p1883 p1883) (node (node (node (node (node p1883 p1883) (node p1883 p1883)) p2090) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)))) (node (node (node p1883 (node (node (node (node p1883 p1883) (node (node (node (node (node p1883 p1883) (node p1883 p1883)) p2090) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)) (node (node (node p1883 p1883) (node p1883 p1883)) p2090))) (node (node p1883 p1883) (node (node (node (node (node p1883 p1883) (node p1883 p1883)) p2090) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)))) (node (node p1883 p1883) (node (node (node (node (node p1883 p1883) (node p1883 p1883)) p2090) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)) (node (node (node p1883 p1883) (node p1883 p1883)) p2090))))) (node p1883 (node (node (node (node p1883 p1883) (node (node (node (node (node p1883 p1883) (node p1883 p1883)) p2090) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)) (node (node (node p1883 p1883) (node p1883 p1883)) p2090))) (node (node p1883 p1883) (node (node (node (node (node p1883 p1883) (node p1883 p1883)) p2090) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)))) (node (node p1883 p1883) (node (node (node (node (node p1883 p1883) (node p1883 p1883)) p2090) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)))))) (node (node (node p1883 p1883) (node p1883 p1883)) p2090))) (node (node p1883 p1883) (node (node p1883 p1883) (node (node (node (node (node p1883 p1883) (node p1883 p1883)) p2090) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)))) := by
                    intro h
                    obtain ⟨p2141, p2142, p2143, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn275 : ¬ c2 (node (node (node p1883 p1883) (node (node p1883 p1883) (node (node (node (node (node p1883 p1883) (node p1883 p1883)) p2090) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)))) (node (node (node p1883 (node (node (node (node p1883 p1883) (node (node (node (node (node p1883 p1883) (node p1883 p1883)) p2090) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)) (node (node (node p1883 p1883) (node p1883 p1883)) p2090))) (node (node p1883 p1883) (node (node (node (node (node p1883 p1883) (node p1883 p1883)) p2090) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)))) (node (node p1883 p1883) (node (node (node (node (node p1883 p1883) (node p1883 p1883)) p2090) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)) (node (node (node p1883 p1883) (node p1883 p1883)) p2090))))) (node p1883 (node (node (node (node p1883 p1883) (node (node (node (node (node p1883 p1883) (node p1883 p1883)) p2090) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)) (node (node (node p1883 p1883) (node p1883 p1883)) p2090))) (node (node p1883 p1883) (node (node (node (node (node p1883 p1883) (node p1883 p1883)) p2090) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)))) (node (node p1883 p1883) (node (node (node (node (node p1883 p1883) (node p1883 p1883)) p2090) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)))))) (node (node (node p1883 p1883) (node p1883 p1883)) p2090))) (node (node p1883 p1883) (node (node p1883 p1883) (node (node (node (node (node p1883 p1883) (node p1883 p1883)) p2090) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)))) := by
                    intro h
                    obtain ⟨p2144, p2145, p2146, p2147, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn276 : ¬ c3 (node (node (node p1883 p1883) (node (node p1883 p1883) (node (node (node (node (node p1883 p1883) (node p1883 p1883)) p2090) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)))) (node (node (node p1883 (node (node (node (node p1883 p1883) (node (node (node (node (node p1883 p1883) (node p1883 p1883)) p2090) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)) (node (node (node p1883 p1883) (node p1883 p1883)) p2090))) (node (node p1883 p1883) (node (node (node (node (node p1883 p1883) (node p1883 p1883)) p2090) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)))) (node (node p1883 p1883) (node (node (node (node (node p1883 p1883) (node p1883 p1883)) p2090) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)) (node (node (node p1883 p1883) (node p1883 p1883)) p2090))))) (node p1883 (node (node (node (node p1883 p1883) (node (node (node (node (node p1883 p1883) (node p1883 p1883)) p2090) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)) (node (node (node p1883 p1883) (node p1883 p1883)) p2090))) (node (node p1883 p1883) (node (node (node (node (node p1883 p1883) (node p1883 p1883)) p2090) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)))) (node (node p1883 p1883) (node (node (node (node (node p1883 p1883) (node p1883 p1883)) p2090) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)))))) (node (node (node p1883 p1883) (node p1883 p1883)) p2090))) (node (node p1883 p1883) (node (node p1883 p1883) (node (node (node (node (node p1883 p1883) (node p1883 p1883)) p2090) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)))) := by
                    intro h
                    obtain ⟨p2148, p2149, p2150, p2151, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn277 : ¬ c4 (node (node (node p1883 p1883) (node (node p1883 p1883) (node (node (node (node (node p1883 p1883) (node p1883 p1883)) p2090) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)))) (node (node (node p1883 (node (node (node (node p1883 p1883) (node (node (node (node (node p1883 p1883) (node p1883 p1883)) p2090) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)) (node (node (node p1883 p1883) (node p1883 p1883)) p2090))) (node (node p1883 p1883) (node (node (node (node (node p1883 p1883) (node p1883 p1883)) p2090) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)))) (node (node p1883 p1883) (node (node (node (node (node p1883 p1883) (node p1883 p1883)) p2090) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)) (node (node (node p1883 p1883) (node p1883 p1883)) p2090))))) (node p1883 (node (node (node (node p1883 p1883) (node (node (node (node (node p1883 p1883) (node p1883 p1883)) p2090) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)) (node (node (node p1883 p1883) (node p1883 p1883)) p2090))) (node (node p1883 p1883) (node (node (node (node (node p1883 p1883) (node p1883 p1883)) p2090) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)))) (node (node p1883 p1883) (node (node (node (node (node p1883 p1883) (node p1883 p1883)) p2090) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)))))) (node (node (node p1883 p1883) (node p1883 p1883)) p2090))) (node (node p1883 p1883) (node (node p1883 p1883) (node (node (node (node (node p1883 p1883) (node p1883 p1883)) p2090) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)))) := by
                    intro h
                    obtain ⟨p2152, p2153, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  rw [op_free hn274 hn275 hn276 hn277]
                  show (node p1883 (node (node (node (node p1883 p1883) (node (node (node (node (node p1883 p1883) (node p1883 p1883)) p2090) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)) (node (node (node p1883 p1883) (node p1883 p1883)) p2090))) (node (node p1883 p1883) (node (node (node (node (node p1883 p1883) (node p1883 p1883)) p2090) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)))) (node (node p1883 p1883) (node (node (node (node (node p1883 p1883) (node p1883 p1883)) p2090) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)) (node (node (node p1883 p1883) (node p1883 p1883)) p2090))))) = (op (node (node (node (node p1883 p1883) (node (node p1883 p1883) (node (node (node (node (node p1883 p1883) (node p1883 p1883)) p2090) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)))) (node (node (node p1883 (node (node (node (node p1883 p1883) (node (node (node (node (node p1883 p1883) (node p1883 p1883)) p2090) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)) (node (node (node p1883 p1883) (node p1883 p1883)) p2090))) (node (node p1883 p1883) (node (node (node (node (node p1883 p1883) (node p1883 p1883)) p2090) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)))) (node (node p1883 p1883) (node (node (node (node (node p1883 p1883) (node p1883 p1883)) p2090) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)) (node (node (node p1883 p1883) (node p1883 p1883)) p2090))))) (node p1883 (node (node (node (node p1883 p1883) (node (node (node (node (node p1883 p1883) (node p1883 p1883)) p2090) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)) (node (node (node p1883 p1883) (node p1883 p1883)) p2090))) (node (node p1883 p1883) (node (node (node (node (node p1883 p1883) (node p1883 p1883)) p2090) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)))) (node (node p1883 p1883) (node (node (node (node (node p1883 p1883) (node p1883 p1883)) p2090) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)))))) (node (node (node p1883 p1883) (node p1883 p1883)) p2090))) (node (node p1883 p1883) (node (node p1883 p1883) (node (node (node (node (node p1883 p1883) (node p1883 p1883)) p2090) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)) (node (node (node p1883 p1883) (node p1883 p1883)) p2090))))) (node (node p1883 p1883) (node (node p1883 p1883) (node (node (node (node (node p1883 p1883) (node p1883 p1883)) p2090) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)))))
                  have hy278 : c1 (node (node (node (node p1883 p1883) (node (node p1883 p1883) (node (node (node (node (node p1883 p1883) (node p1883 p1883)) p2090) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)))) (node (node (node p1883 (node (node (node (node p1883 p1883) (node (node (node (node (node p1883 p1883) (node p1883 p1883)) p2090) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)) (node (node (node p1883 p1883) (node p1883 p1883)) p2090))) (node (node p1883 p1883) (node (node (node (node (node p1883 p1883) (node p1883 p1883)) p2090) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)))) (node (node p1883 p1883) (node (node (node (node (node p1883 p1883) (node p1883 p1883)) p2090) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)) (node (node (node p1883 p1883) (node p1883 p1883)) p2090))))) (node p1883 (node (node (node (node p1883 p1883) (node (node (node (node (node p1883 p1883) (node p1883 p1883)) p2090) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)) (node (node (node p1883 p1883) (node p1883 p1883)) p2090))) (node (node p1883 p1883) (node (node (node (node (node p1883 p1883) (node p1883 p1883)) p2090) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)))) (node (node p1883 p1883) (node (node (node (node (node p1883 p1883) (node p1883 p1883)) p2090) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)))))) (node (node (node p1883 p1883) (node p1883 p1883)) p2090))) (node (node p1883 p1883) (node (node p1883 p1883) (node (node (node (node (node p1883 p1883) (node p1883 p1883)) p2090) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)) (node (node (node p1883 p1883) (node p1883 p1883)) p2090))))) (node (node p1883 p1883) (node (node p1883 p1883) (node (node (node (node (node p1883 p1883) (node p1883 p1883)) p2090) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)))) := c1_intro (node (node p1883 p1883) (node (node p1883 p1883) (node (node (node (node (node p1883 p1883) (node p1883 p1883)) p2090) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)))) (node p1883 (node (node (node (node p1883 p1883) (node (node (node (node (node p1883 p1883) (node p1883 p1883)) p2090) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)) (node (node (node p1883 p1883) (node p1883 p1883)) p2090))) (node (node p1883 p1883) (node (node (node (node (node p1883 p1883) (node p1883 p1883)) p2090) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)))) (node (node p1883 p1883) (node (node (node (node (node p1883 p1883) (node p1883 p1883)) p2090) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)) (node (node (node p1883 p1883) (node p1883 p1883)) p2090))))) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)
                  rw [op_c1 hy278]
                  show (node p1883 (node (node (node (node p1883 p1883) (node (node (node (node (node p1883 p1883) (node p1883 p1883)) p2090) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)) (node (node (node p1883 p1883) (node p1883 p1883)) p2090))) (node (node p1883 p1883) (node (node (node (node (node p1883 p1883) (node p1883 p1883)) p2090) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)))) (node (node p1883 p1883) (node (node (node (node (node p1883 p1883) (node p1883 p1883)) p2090) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)) (node (node (node p1883 p1883) (node p1883 p1883)) p2090))))) = (node p1883 (node (node (node (node p1883 p1883) (node (node (node (node (node p1883 p1883) (node p1883 p1883)) p2090) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)) (node (node (node p1883 p1883) (node p1883 p1883)) p2090))) (node (node p1883 p1883) (node (node (node (node (node p1883 p1883) (node p1883 p1883)) p2090) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)))) (node (node p1883 p1883) (node (node (node (node (node p1883 p1883) (node p1883 p1883)) p2090) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)) (node (node (node p1883 p1883) (node p1883 p1883)) p2090)))))
                  rfl
                · rw [op_free hm223 hm237 hm251 hm265]
                  show (node p1883 (node (node (node (node p1883 p1883) p1884) (node (node p1883 p1883) p1884)) (node (node p1883 p1883) p1884))) = (op (op (op v1 (op (node (node p1883 (node (node (node (node p1883 p1883) p1884) (node (node p1883 p1883) p1884)) (node (node p1883 p1883) p1884))) (node p1883 (node (node (node (node p1883 p1883) p1884) (node (node p1883 p1883) p1884)) (node (node p1883 p1883) p1884)))) (node v1 (node (node p1883 p1883) p1884)))) v1) v1)
                  have hn279 : ¬ c1 (node (node p1883 (node (node (node (node p1883 p1883) p1884) (node (node p1883 p1883) p1884)) (node (node p1883 p1883) p1884))) (node p1883 (node (node (node (node p1883 p1883) p1884) (node (node p1883 p1883) p1884)) (node (node p1883 p1883) p1884)))) (node v1 (node (node p1883 p1883) p1884)) := by
                    intro h
                    obtain ⟨p2157, p2158, p2159, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn280 : ¬ c2 (node (node p1883 (node (node (node (node p1883 p1883) p1884) (node (node p1883 p1883) p1884)) (node (node p1883 p1883) p1884))) (node p1883 (node (node (node (node p1883 p1883) p1884) (node (node p1883 p1883) p1884)) (node (node p1883 p1883) p1884)))) (node v1 (node (node p1883 p1883) p1884)) := by
                    intro h
                    obtain ⟨p2160, p2161, p2162, p2163, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn281 : ¬ c3 (node (node p1883 (node (node (node (node p1883 p1883) p1884) (node (node p1883 p1883) p1884)) (node (node p1883 p1883) p1884))) (node p1883 (node (node (node (node p1883 p1883) p1884) (node (node p1883 p1883) p1884)) (node (node p1883 p1883) p1884)))) (node v1 (node (node p1883 p1883) p1884)) := by
                    intro h
                    obtain ⟨p2164, p2165, p2166, p2167, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn282 : ¬ c4 (node (node p1883 (node (node (node (node p1883 p1883) p1884) (node (node p1883 p1883) p1884)) (node (node p1883 p1883) p1884))) (node p1883 (node (node (node (node p1883 p1883) p1884) (node (node p1883 p1883) p1884)) (node (node p1883 p1883) p1884)))) (node v1 (node (node p1883 p1883) p1884)) := by
                    intro h
                    obtain ⟨p2168, p2169, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  rw [op_free hn279 hn280 hn281 hn282]
                  show (node p1883 (node (node (node (node p1883 p1883) p1884) (node (node p1883 p1883) p1884)) (node (node p1883 p1883) p1884))) = (op (op (op v1 (node (node (node p1883 (node (node (node (node p1883 p1883) p1884) (node (node p1883 p1883) p1884)) (node (node p1883 p1883) p1884))) (node p1883 (node (node (node (node p1883 p1883) p1884) (node (node p1883 p1883) p1884)) (node (node p1883 p1883) p1884)))) (node v1 (node (node p1883 p1883) p1884)))) v1) v1)
                  have hn283 : ¬ c1 v1 (node (node (node p1883 (node (node (node (node p1883 p1883) p1884) (node (node p1883 p1883) p1884)) (node (node p1883 p1883) p1884))) (node p1883 (node (node (node (node p1883 p1883) p1884) (node (node p1883 p1883) p1884)) (node (node p1883 p1883) p1884)))) (node v1 (node (node p1883 p1883) p1884))) := by
                    intro h
                    obtain ⟨p2170, p2171, p2172, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn284 : ¬ c2 v1 (node (node (node p1883 (node (node (node (node p1883 p1883) p1884) (node (node p1883 p1883) p1884)) (node (node p1883 p1883) p1884))) (node p1883 (node (node (node (node p1883 p1883) p1884) (node (node p1883 p1883) p1884)) (node (node p1883 p1883) p1884)))) (node v1 (node (node p1883 p1883) p1884))) := by
                    intro h
                    obtain ⟨p2173, p2174, p2175, p2176, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn285 : ¬ c3 v1 (node (node (node p1883 (node (node (node (node p1883 p1883) p1884) (node (node p1883 p1883) p1884)) (node (node p1883 p1883) p1884))) (node p1883 (node (node (node (node p1883 p1883) p1884) (node (node p1883 p1883) p1884)) (node (node p1883 p1883) p1884)))) (node v1 (node (node p1883 p1883) p1884))) := by
                    intro h
                    obtain ⟨p2177, p2178, p2179, p2180, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn286 : ¬ c4 v1 (node (node (node p1883 (node (node (node (node p1883 p1883) p1884) (node (node p1883 p1883) p1884)) (node (node p1883 p1883) p1884))) (node p1883 (node (node (node (node p1883 p1883) p1884) (node (node p1883 p1883) p1884)) (node (node p1883 p1883) p1884)))) (node v1 (node (node p1883 p1883) p1884))) := by
                    intro h
                    obtain ⟨p2181, p2182, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  rw [op_free hn283 hn284 hn285 hn286]
                  show (node p1883 (node (node (node (node p1883 p1883) p1884) (node (node p1883 p1883) p1884)) (node (node p1883 p1883) p1884))) = (op (op (node v1 (node (node (node p1883 (node (node (node (node p1883 p1883) p1884) (node (node p1883 p1883) p1884)) (node (node p1883 p1883) p1884))) (node p1883 (node (node (node (node p1883 p1883) p1884) (node (node p1883 p1883) p1884)) (node (node p1883 p1883) p1884)))) (node v1 (node (node p1883 p1883) p1884)))) v1) v1)
                  have hn287 : ¬ c1 (node v1 (node (node (node p1883 (node (node (node (node p1883 p1883) p1884) (node (node p1883 p1883) p1884)) (node (node p1883 p1883) p1884))) (node p1883 (node (node (node (node p1883 p1883) p1884) (node (node p1883 p1883) p1884)) (node (node p1883 p1883) p1884)))) (node v1 (node (node p1883 p1883) p1884)))) v1 := by
                    intro h
                    obtain ⟨p2183, p2184, p2185, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn288 : ¬ c2 (node v1 (node (node (node p1883 (node (node (node (node p1883 p1883) p1884) (node (node p1883 p1883) p1884)) (node (node p1883 p1883) p1884))) (node p1883 (node (node (node (node p1883 p1883) p1884) (node (node p1883 p1883) p1884)) (node (node p1883 p1883) p1884)))) (node v1 (node (node p1883 p1883) p1884)))) v1 := by
                    intro h
                    obtain ⟨p2186, p2187, p2188, p2189, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn289 : ¬ c3 (node v1 (node (node (node p1883 (node (node (node (node p1883 p1883) p1884) (node (node p1883 p1883) p1884)) (node (node p1883 p1883) p1884))) (node p1883 (node (node (node (node p1883 p1883) p1884) (node (node p1883 p1883) p1884)) (node (node p1883 p1883) p1884)))) (node v1 (node (node p1883 p1883) p1884)))) v1 := by
                    intro h
                    obtain ⟨p2190, p2191, p2192, p2193, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn290 : ¬ c4 (node v1 (node (node (node p1883 (node (node (node (node p1883 p1883) p1884) (node (node p1883 p1883) p1884)) (node (node p1883 p1883) p1884))) (node p1883 (node (node (node (node p1883 p1883) p1884) (node (node p1883 p1883) p1884)) (node (node p1883 p1883) p1884)))) (node v1 (node (node p1883 p1883) p1884)))) v1 := by
                    intro h
                    obtain ⟨p2194, p2195, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  rw [op_free hn287 hn288 hn289 hn290]
                  show (node p1883 (node (node (node (node p1883 p1883) p1884) (node (node p1883 p1883) p1884)) (node (node p1883 p1883) p1884))) = (op (node (node v1 (node (node (node p1883 (node (node (node (node p1883 p1883) p1884) (node (node p1883 p1883) p1884)) (node (node p1883 p1883) p1884))) (node p1883 (node (node (node (node p1883 p1883) p1884) (node (node p1883 p1883) p1884)) (node (node p1883 p1883) p1884)))) (node v1 (node (node p1883 p1883) p1884)))) v1) v1)
                  have hy291 : c1 (node (node v1 (node (node (node p1883 (node (node (node (node p1883 p1883) p1884) (node (node p1883 p1883) p1884)) (node (node p1883 p1883) p1884))) (node p1883 (node (node (node (node p1883 p1883) p1884) (node (node p1883 p1883) p1884)) (node (node p1883 p1883) p1884)))) (node v1 (node (node p1883 p1883) p1884)))) v1) v1 := c1_intro v1 (node p1883 (node (node (node (node p1883 p1883) p1884) (node (node p1883 p1883) p1884)) (node (node p1883 p1883) p1884))) (node v1 (node (node p1883 p1883) p1884))
                  rw [op_c1 hy291]
                  show (node p1883 (node (node (node (node p1883 p1883) p1884) (node (node p1883 p1883) p1884)) (node (node p1883 p1883) p1884))) = (node p1883 (node (node (node (node p1883 p1883) p1884) (node (node p1883 p1883) p1884)) (node (node p1883 p1883) p1884)))
                  rfl
        · rw [op_free hm5 hm82 hm152 hm222]
          show v0 = (op (op (op v1 (op (node v0 v0) (op v1 (node v2 v0)))) v1) v1)
          by_cases hm292 : c1 v1 (node v2 v0)
          · obtain ⟨p2199, p2200, p2201, ea292, eb292⟩ := c1_elim hm292
            have e292_0 : (node (node (node v2 v0) (node (node p2200 p2200) p2201)) (node v2 v0)) = v1 := by grind
            subst e292_0
            have e292_1 : (node v2 v0) = p2199 := by grind
            subst e292_1
            rw [op_c1 hm292]
            show v0 = (op (op (op (node (node (node v2 v0) (node (node p2200 p2200) p2201)) (node v2 v0)) (op (node v0 v0) p2200)) (node (node (node v2 v0) (node (node p2200 p2200) p2201)) (node v2 v0))) (node (node (node v2 v0) (node (node p2200 p2200) p2201)) (node v2 v0)))
            have hn293 : ¬ c1 (node v0 v0) p2200 := by
              intro h
              obtain ⟨p2218, p2219, p2220, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn294 : ¬ c2 (node v0 v0) p2200 := by
              intro h
              obtain ⟨p2221, p2222, p2223, p2224, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn295 : ¬ c3 (node v0 v0) p2200 := by
              intro h
              obtain ⟨p2225, p2226, p2227, p2228, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn296 : ¬ c4 (node v0 v0) p2200 := by
              intro h
              obtain ⟨p2229, p2230, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn293 hn294 hn295 hn296]
            show v0 = (op (op (op (node (node (node v2 v0) (node (node p2200 p2200) p2201)) (node v2 v0)) (node (node v0 v0) p2200)) (node (node (node v2 v0) (node (node p2200 p2200) p2201)) (node v2 v0))) (node (node (node v2 v0) (node (node p2200 p2200) p2201)) (node v2 v0)))
            by_cases hm297 : c1 (node (node (node v2 v0) (node (node p2200 p2200) p2201)) (node v2 v0)) (node (node v0 v0) p2200)
            · obtain ⟨p2231, p2232, p2233, ea297, eb297⟩ := c1_elim hm297
              have e297_0 : (node v0 v0) = v2 := by grind
              subst e297_0
              have e297_1 : v0 = p2200 := by grind
              subst e297_1
              have e297_2 : (node (node v0 v0) v0) = p2231 := by grind
              subst e297_2
              have e297_3 : v0 = p2232 := by grind
              subst e297_3
              have e297_4 : p2201 = p2233 := by grind
              subst e297_4
              rw [op_c1 hm297]
              show v0 = (op (op v0 (node (node (node (node v0 v0) v0) (node (node v0 v0) p2201)) (node (node v0 v0) v0))) (node (node (node (node v0 v0) v0) (node (node v0 v0) p2201)) (node (node v0 v0) v0)))
              have hn298 : ¬ c1 v0 (node (node (node (node v0 v0) v0) (node (node v0 v0) p2201)) (node (node v0 v0) v0)) := by
                intro h
                obtain ⟨p2250, p2251, p2252, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn299 : ¬ c2 v0 (node (node (node (node v0 v0) v0) (node (node v0 v0) p2201)) (node (node v0 v0) v0)) := by
                intro h
                obtain ⟨p2253, p2254, p2255, p2256, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn300 : ¬ c3 v0 (node (node (node (node v0 v0) v0) (node (node v0 v0) p2201)) (node (node v0 v0) v0)) := by
                intro h
                obtain ⟨p2257, p2258, p2259, p2260, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn301 : ¬ c4 v0 (node (node (node (node v0 v0) v0) (node (node v0 v0) p2201)) (node (node v0 v0) v0)) := by
                intro h
                obtain ⟨p2261, p2262, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn298 hn299 hn300 hn301]
              show v0 = (op (node v0 (node (node (node (node v0 v0) v0) (node (node v0 v0) p2201)) (node (node v0 v0) v0))) (node (node (node (node v0 v0) v0) (node (node v0 v0) p2201)) (node (node v0 v0) v0)))
              have hn302 : ¬ c1 (node v0 (node (node (node (node v0 v0) v0) (node (node v0 v0) p2201)) (node (node v0 v0) v0))) (node (node (node (node v0 v0) v0) (node (node v0 v0) p2201)) (node (node v0 v0) v0)) := by
                intro h
                obtain ⟨p2263, p2264, p2265, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn303 : ¬ c2 (node v0 (node (node (node (node v0 v0) v0) (node (node v0 v0) p2201)) (node (node v0 v0) v0))) (node (node (node (node v0 v0) v0) (node (node v0 v0) p2201)) (node (node v0 v0) v0)) := by
                intro h
                obtain ⟨p2266, p2267, p2268, p2269, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hy304 : c3 (node v0 (node (node (node (node v0 v0) v0) (node (node v0 v0) p2201)) (node (node v0 v0) v0))) (node (node (node (node v0 v0) v0) (node (node v0 v0) p2201)) (node (node v0 v0) v0)) := c3_intro v0 v0 v0 p2201
              rw [op_c3 hn302 hn303 hy304]
              show v0 = v0
              rfl
            · have hn305 : ¬ c2 (node (node (node v2 v0) (node (node p2200 p2200) p2201)) (node v2 v0)) (node (node v0 v0) p2200) := by
                intro h
                obtain ⟨p2274, p2275, p2276, p2277, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn306 : ¬ c3 (node (node (node v2 v0) (node (node p2200 p2200) p2201)) (node v2 v0)) (node (node v0 v0) p2200) := by
                intro h
                obtain ⟨p2278, p2279, p2280, p2281, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn307 : ¬ c4 (node (node (node v2 v0) (node (node p2200 p2200) p2201)) (node v2 v0)) (node (node v0 v0) p2200) := by
                intro h
                obtain ⟨p2282, p2283, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hm297 hn305 hn306 hn307]
              show v0 = (op (op (node (node (node (node v2 v0) (node (node p2200 p2200) p2201)) (node v2 v0)) (node (node v0 v0) p2200)) (node (node (node v2 v0) (node (node p2200 p2200) p2201)) (node v2 v0))) (node (node (node v2 v0) (node (node p2200 p2200) p2201)) (node v2 v0)))
              have hn308 : ¬ c1 (node (node (node (node v2 v0) (node (node p2200 p2200) p2201)) (node v2 v0)) (node (node v0 v0) p2200)) (node (node (node v2 v0) (node (node p2200 p2200) p2201)) (node v2 v0)) := by
                intro h
                obtain ⟨p2284, p2285, p2286, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn309 : ¬ c2 (node (node (node (node v2 v0) (node (node p2200 p2200) p2201)) (node v2 v0)) (node (node v0 v0) p2200)) (node (node (node v2 v0) (node (node p2200 p2200) p2201)) (node v2 v0)) := by
                intro h
                obtain ⟨p2287, p2288, p2289, p2290, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn310 : ¬ c3 (node (node (node (node v2 v0) (node (node p2200 p2200) p2201)) (node v2 v0)) (node (node v0 v0) p2200)) (node (node (node v2 v0) (node (node p2200 p2200) p2201)) (node v2 v0)) := by
                intro h
                obtain ⟨p2291, p2292, p2293, p2294, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn311 : ¬ c4 (node (node (node (node v2 v0) (node (node p2200 p2200) p2201)) (node v2 v0)) (node (node v0 v0) p2200)) (node (node (node v2 v0) (node (node p2200 p2200) p2201)) (node v2 v0)) := by
                intro h
                obtain ⟨p2295, p2296, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn308 hn309 hn310 hn311]
              show v0 = (op (node (node (node (node (node v2 v0) (node (node p2200 p2200) p2201)) (node v2 v0)) (node (node v0 v0) p2200)) (node (node (node v2 v0) (node (node p2200 p2200) p2201)) (node v2 v0))) (node (node (node v2 v0) (node (node p2200 p2200) p2201)) (node v2 v0)))
              have hy312 : c1 (node (node (node (node (node v2 v0) (node (node p2200 p2200) p2201)) (node v2 v0)) (node (node v0 v0) p2200)) (node (node (node v2 v0) (node (node p2200 p2200) p2201)) (node v2 v0))) (node (node (node v2 v0) (node (node p2200 p2200) p2201)) (node v2 v0)) := c1_intro (node (node (node v2 v0) (node (node p2200 p2200) p2201)) (node v2 v0)) v0 p2200
              rw [op_c1 hy312]
              show v0 = v0
              rfl
          · by_cases hm313 : c2 v1 (node v2 v0)
            · obtain ⟨p2300, p2301, p2302, p2303, ea313, eb313⟩ := c2_elim hm313
              have e313_0 : (node (node p2302 p2302) (node (node p2300 p2300) (node (node v2 v2) p2303))) = v0 := by grind
              subst e313_0
              have e313_1 : (node p2300 (node v2 (node (node p2302 p2302) (node (node p2300 p2300) (node (node v2 v2) p2303))))) = v1 := by grind
              subst e313_1
              have e313_2 : v2 = p2301 := by grind
              subst e313_2
              rw [op_c2 hm292 hm313]
              show (node (node p2302 p2302) (node (node p2300 p2300) (node (node v2 v2) p2303))) = (op (op (op (node p2300 (node v2 (node (node p2302 p2302) (node (node p2300 p2300) (node (node v2 v2) p2303))))) (op (node (node (node p2302 p2302) (node (node p2300 p2300) (node (node v2 v2) p2303))) (node (node p2302 p2302) (node (node p2300 p2300) (node (node v2 v2) p2303)))) p2302)) (node p2300 (node v2 (node (node p2302 p2302) (node (node p2300 p2300) (node (node v2 v2) p2303)))))) (node p2300 (node v2 (node (node p2302 p2302) (node (node p2300 p2300) (node (node v2 v2) p2303))))))
              have hn314 : ¬ c1 (node (node (node p2302 p2302) (node (node p2300 p2300) (node (node v2 v2) p2303))) (node (node p2302 p2302) (node (node p2300 p2300) (node (node v2 v2) p2303)))) p2302 := by
                intro h
                obtain ⟨p2324, p2325, p2326, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn315 : ¬ c2 (node (node (node p2302 p2302) (node (node p2300 p2300) (node (node v2 v2) p2303))) (node (node p2302 p2302) (node (node p2300 p2300) (node (node v2 v2) p2303)))) p2302 := by
                intro h
                obtain ⟨p2327, p2328, p2329, p2330, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn316 : ¬ c3 (node (node (node p2302 p2302) (node (node p2300 p2300) (node (node v2 v2) p2303))) (node (node p2302 p2302) (node (node p2300 p2300) (node (node v2 v2) p2303)))) p2302 := by
                intro h
                obtain ⟨p2331, p2332, p2333, p2334, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn317 : ¬ c4 (node (node (node p2302 p2302) (node (node p2300 p2300) (node (node v2 v2) p2303))) (node (node p2302 p2302) (node (node p2300 p2300) (node (node v2 v2) p2303)))) p2302 := by
                intro h
                obtain ⟨p2335, p2336, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn314 hn315 hn316 hn317]
              show (node (node p2302 p2302) (node (node p2300 p2300) (node (node v2 v2) p2303))) = (op (op (op (node p2300 (node v2 (node (node p2302 p2302) (node (node p2300 p2300) (node (node v2 v2) p2303))))) (node (node (node (node p2302 p2302) (node (node p2300 p2300) (node (node v2 v2) p2303))) (node (node p2302 p2302) (node (node p2300 p2300) (node (node v2 v2) p2303)))) p2302)) (node p2300 (node v2 (node (node p2302 p2302) (node (node p2300 p2300) (node (node v2 v2) p2303)))))) (node p2300 (node v2 (node (node p2302 p2302) (node (node p2300 p2300) (node (node v2 v2) p2303))))))
              have hn318 : ¬ c1 (node p2300 (node v2 (node (node p2302 p2302) (node (node p2300 p2300) (node (node v2 v2) p2303))))) (node (node (node (node p2302 p2302) (node (node p2300 p2300) (node (node v2 v2) p2303))) (node (node p2302 p2302) (node (node p2300 p2300) (node (node v2 v2) p2303)))) p2302) := by
                intro h
                obtain ⟨p2337, p2338, p2339, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn319 : ¬ c2 (node p2300 (node v2 (node (node p2302 p2302) (node (node p2300 p2300) (node (node v2 v2) p2303))))) (node (node (node (node p2302 p2302) (node (node p2300 p2300) (node (node v2 v2) p2303))) (node (node p2302 p2302) (node (node p2300 p2300) (node (node v2 v2) p2303)))) p2302) := by
                intro h
                obtain ⟨p2340, p2341, p2342, p2343, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn320 : ¬ c3 (node p2300 (node v2 (node (node p2302 p2302) (node (node p2300 p2300) (node (node v2 v2) p2303))))) (node (node (node (node p2302 p2302) (node (node p2300 p2300) (node (node v2 v2) p2303))) (node (node p2302 p2302) (node (node p2300 p2300) (node (node v2 v2) p2303)))) p2302) := by
                intro h
                obtain ⟨p2344, p2345, p2346, p2347, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn321 : ¬ c4 (node p2300 (node v2 (node (node p2302 p2302) (node (node p2300 p2300) (node (node v2 v2) p2303))))) (node (node (node (node p2302 p2302) (node (node p2300 p2300) (node (node v2 v2) p2303))) (node (node p2302 p2302) (node (node p2300 p2300) (node (node v2 v2) p2303)))) p2302) := by
                intro h
                obtain ⟨p2348, p2349, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn318 hn319 hn320 hn321]
              show (node (node p2302 p2302) (node (node p2300 p2300) (node (node v2 v2) p2303))) = (op (op (node (node p2300 (node v2 (node (node p2302 p2302) (node (node p2300 p2300) (node (node v2 v2) p2303))))) (node (node (node (node p2302 p2302) (node (node p2300 p2300) (node (node v2 v2) p2303))) (node (node p2302 p2302) (node (node p2300 p2300) (node (node v2 v2) p2303)))) p2302)) (node p2300 (node v2 (node (node p2302 p2302) (node (node p2300 p2300) (node (node v2 v2) p2303)))))) (node p2300 (node v2 (node (node p2302 p2302) (node (node p2300 p2300) (node (node v2 v2) p2303))))))
              have hn322 : ¬ c1 (node (node p2300 (node v2 (node (node p2302 p2302) (node (node p2300 p2300) (node (node v2 v2) p2303))))) (node (node (node (node p2302 p2302) (node (node p2300 p2300) (node (node v2 v2) p2303))) (node (node p2302 p2302) (node (node p2300 p2300) (node (node v2 v2) p2303)))) p2302)) (node p2300 (node v2 (node (node p2302 p2302) (node (node p2300 p2300) (node (node v2 v2) p2303))))) := by
                intro h
                obtain ⟨p2350, p2351, p2352, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn323 : ¬ c2 (node (node p2300 (node v2 (node (node p2302 p2302) (node (node p2300 p2300) (node (node v2 v2) p2303))))) (node (node (node (node p2302 p2302) (node (node p2300 p2300) (node (node v2 v2) p2303))) (node (node p2302 p2302) (node (node p2300 p2300) (node (node v2 v2) p2303)))) p2302)) (node p2300 (node v2 (node (node p2302 p2302) (node (node p2300 p2300) (node (node v2 v2) p2303))))) := by
                intro h
                obtain ⟨p2353, p2354, p2355, p2356, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn324 : ¬ c3 (node (node p2300 (node v2 (node (node p2302 p2302) (node (node p2300 p2300) (node (node v2 v2) p2303))))) (node (node (node (node p2302 p2302) (node (node p2300 p2300) (node (node v2 v2) p2303))) (node (node p2302 p2302) (node (node p2300 p2300) (node (node v2 v2) p2303)))) p2302)) (node p2300 (node v2 (node (node p2302 p2302) (node (node p2300 p2300) (node (node v2 v2) p2303))))) := by
                intro h
                obtain ⟨p2357, p2358, p2359, p2360, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn325 : ¬ c4 (node (node p2300 (node v2 (node (node p2302 p2302) (node (node p2300 p2300) (node (node v2 v2) p2303))))) (node (node (node (node p2302 p2302) (node (node p2300 p2300) (node (node v2 v2) p2303))) (node (node p2302 p2302) (node (node p2300 p2300) (node (node v2 v2) p2303)))) p2302)) (node p2300 (node v2 (node (node p2302 p2302) (node (node p2300 p2300) (node (node v2 v2) p2303))))) := by
                intro h
                obtain ⟨p2361, p2362, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn322 hn323 hn324 hn325]
              show (node (node p2302 p2302) (node (node p2300 p2300) (node (node v2 v2) p2303))) = (op (node (node (node p2300 (node v2 (node (node p2302 p2302) (node (node p2300 p2300) (node (node v2 v2) p2303))))) (node (node (node (node p2302 p2302) (node (node p2300 p2300) (node (node v2 v2) p2303))) (node (node p2302 p2302) (node (node p2300 p2300) (node (node v2 v2) p2303)))) p2302)) (node p2300 (node v2 (node (node p2302 p2302) (node (node p2300 p2300) (node (node v2 v2) p2303)))))) (node p2300 (node v2 (node (node p2302 p2302) (node (node p2300 p2300) (node (node v2 v2) p2303))))))
              have hy326 : c1 (node (node (node p2300 (node v2 (node (node p2302 p2302) (node (node p2300 p2300) (node (node v2 v2) p2303))))) (node (node (node (node p2302 p2302) (node (node p2300 p2300) (node (node v2 v2) p2303))) (node (node p2302 p2302) (node (node p2300 p2300) (node (node v2 v2) p2303)))) p2302)) (node p2300 (node v2 (node (node p2302 p2302) (node (node p2300 p2300) (node (node v2 v2) p2303)))))) (node p2300 (node v2 (node (node p2302 p2302) (node (node p2300 p2300) (node (node v2 v2) p2303))))) := c1_intro (node p2300 (node v2 (node (node p2302 p2302) (node (node p2300 p2300) (node (node v2 v2) p2303))))) (node (node p2302 p2302) (node (node p2300 p2300) (node (node v2 v2) p2303))) p2302
              rw [op_c1 hy326]
              show (node (node p2302 p2302) (node (node p2300 p2300) (node (node v2 v2) p2303))) = (node (node p2302 p2302) (node (node p2300 p2300) (node (node v2 v2) p2303)))
              rfl
            · by_cases hm327 : c3 v1 (node v2 v0)
              · obtain ⟨p2366, p2367, p2368, p2369, ea327, eb327⟩ := c3_elim hm327
                have e327_0 : (node (node p2367 p2367) p2368) = v0 := by grind
                subst e327_0
                have e327_1 : (node p2366 (node (node (node (node p2367 p2367) p2368) (node (node p2366 p2366) p2369)) (node (node p2367 p2367) p2368))) = v1 := by grind
                subst e327_1
                have e327_2 : (node (node (node p2367 p2367) p2368) (node (node p2366 p2366) p2369)) = v2 := by grind
                subst e327_2
                rw [op_c3 hm292 hm313 hm327]
                show (node (node p2367 p2367) p2368) = (op (op (op (node p2366 (node (node (node (node p2367 p2367) p2368) (node (node p2366 p2366) p2369)) (node (node p2367 p2367) p2368))) (op (node (node (node p2367 p2367) p2368) (node (node p2367 p2367) p2368)) p2367)) (node p2366 (node (node (node (node p2367 p2367) p2368) (node (node p2366 p2366) p2369)) (node (node p2367 p2367) p2368)))) (node p2366 (node (node (node (node p2367 p2367) p2368) (node (node p2366 p2366) p2369)) (node (node p2367 p2367) p2368))))
                have hn328 : ¬ c1 (node (node (node p2367 p2367) p2368) (node (node p2367 p2367) p2368)) p2367 := by
                  intro h
                  obtain ⟨p2394, p2395, p2396, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn329 : ¬ c2 (node (node (node p2367 p2367) p2368) (node (node p2367 p2367) p2368)) p2367 := by
                  intro h
                  obtain ⟨p2397, p2398, p2399, p2400, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn330 : ¬ c3 (node (node (node p2367 p2367) p2368) (node (node p2367 p2367) p2368)) p2367 := by
                  intro h
                  obtain ⟨p2401, p2402, p2403, p2404, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn331 : ¬ c4 (node (node (node p2367 p2367) p2368) (node (node p2367 p2367) p2368)) p2367 := by
                  intro h
                  obtain ⟨p2405, p2406, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                rw [op_free hn328 hn329 hn330 hn331]
                show (node (node p2367 p2367) p2368) = (op (op (op (node p2366 (node (node (node (node p2367 p2367) p2368) (node (node p2366 p2366) p2369)) (node (node p2367 p2367) p2368))) (node (node (node (node p2367 p2367) p2368) (node (node p2367 p2367) p2368)) p2367)) (node p2366 (node (node (node (node p2367 p2367) p2368) (node (node p2366 p2366) p2369)) (node (node p2367 p2367) p2368)))) (node p2366 (node (node (node (node p2367 p2367) p2368) (node (node p2366 p2366) p2369)) (node (node p2367 p2367) p2368))))
                have hn332 : ¬ c1 (node p2366 (node (node (node (node p2367 p2367) p2368) (node (node p2366 p2366) p2369)) (node (node p2367 p2367) p2368))) (node (node (node (node p2367 p2367) p2368) (node (node p2367 p2367) p2368)) p2367) := by
                  intro h
                  obtain ⟨p2407, p2408, p2409, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn333 : ¬ c2 (node p2366 (node (node (node (node p2367 p2367) p2368) (node (node p2366 p2366) p2369)) (node (node p2367 p2367) p2368))) (node (node (node (node p2367 p2367) p2368) (node (node p2367 p2367) p2368)) p2367) := by
                  intro h
                  obtain ⟨p2410, p2411, p2412, p2413, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn334 : ¬ c3 (node p2366 (node (node (node (node p2367 p2367) p2368) (node (node p2366 p2366) p2369)) (node (node p2367 p2367) p2368))) (node (node (node (node p2367 p2367) p2368) (node (node p2367 p2367) p2368)) p2367) := by
                  intro h
                  obtain ⟨p2414, p2415, p2416, p2417, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn335 : ¬ c4 (node p2366 (node (node (node (node p2367 p2367) p2368) (node (node p2366 p2366) p2369)) (node (node p2367 p2367) p2368))) (node (node (node (node p2367 p2367) p2368) (node (node p2367 p2367) p2368)) p2367) := by
                  intro h
                  obtain ⟨p2418, p2419, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                rw [op_free hn332 hn333 hn334 hn335]
                show (node (node p2367 p2367) p2368) = (op (op (node (node p2366 (node (node (node (node p2367 p2367) p2368) (node (node p2366 p2366) p2369)) (node (node p2367 p2367) p2368))) (node (node (node (node p2367 p2367) p2368) (node (node p2367 p2367) p2368)) p2367)) (node p2366 (node (node (node (node p2367 p2367) p2368) (node (node p2366 p2366) p2369)) (node (node p2367 p2367) p2368)))) (node p2366 (node (node (node (node p2367 p2367) p2368) (node (node p2366 p2366) p2369)) (node (node p2367 p2367) p2368))))
                have hn336 : ¬ c1 (node (node p2366 (node (node (node (node p2367 p2367) p2368) (node (node p2366 p2366) p2369)) (node (node p2367 p2367) p2368))) (node (node (node (node p2367 p2367) p2368) (node (node p2367 p2367) p2368)) p2367)) (node p2366 (node (node (node (node p2367 p2367) p2368) (node (node p2366 p2366) p2369)) (node (node p2367 p2367) p2368))) := by
                  intro h
                  obtain ⟨p2420, p2421, p2422, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn337 : ¬ c2 (node (node p2366 (node (node (node (node p2367 p2367) p2368) (node (node p2366 p2366) p2369)) (node (node p2367 p2367) p2368))) (node (node (node (node p2367 p2367) p2368) (node (node p2367 p2367) p2368)) p2367)) (node p2366 (node (node (node (node p2367 p2367) p2368) (node (node p2366 p2366) p2369)) (node (node p2367 p2367) p2368))) := by
                  intro h
                  obtain ⟨p2423, p2424, p2425, p2426, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn338 : ¬ c3 (node (node p2366 (node (node (node (node p2367 p2367) p2368) (node (node p2366 p2366) p2369)) (node (node p2367 p2367) p2368))) (node (node (node (node p2367 p2367) p2368) (node (node p2367 p2367) p2368)) p2367)) (node p2366 (node (node (node (node p2367 p2367) p2368) (node (node p2366 p2366) p2369)) (node (node p2367 p2367) p2368))) := by
                  intro h
                  obtain ⟨p2427, p2428, p2429, p2430, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn339 : ¬ c4 (node (node p2366 (node (node (node (node p2367 p2367) p2368) (node (node p2366 p2366) p2369)) (node (node p2367 p2367) p2368))) (node (node (node (node p2367 p2367) p2368) (node (node p2367 p2367) p2368)) p2367)) (node p2366 (node (node (node (node p2367 p2367) p2368) (node (node p2366 p2366) p2369)) (node (node p2367 p2367) p2368))) := by
                  intro h
                  obtain ⟨p2431, p2432, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                rw [op_free hn336 hn337 hn338 hn339]
                show (node (node p2367 p2367) p2368) = (op (node (node (node p2366 (node (node (node (node p2367 p2367) p2368) (node (node p2366 p2366) p2369)) (node (node p2367 p2367) p2368))) (node (node (node (node p2367 p2367) p2368) (node (node p2367 p2367) p2368)) p2367)) (node p2366 (node (node (node (node p2367 p2367) p2368) (node (node p2366 p2366) p2369)) (node (node p2367 p2367) p2368)))) (node p2366 (node (node (node (node p2367 p2367) p2368) (node (node p2366 p2366) p2369)) (node (node p2367 p2367) p2368))))
                have hy340 : c1 (node (node (node p2366 (node (node (node (node p2367 p2367) p2368) (node (node p2366 p2366) p2369)) (node (node p2367 p2367) p2368))) (node (node (node (node p2367 p2367) p2368) (node (node p2367 p2367) p2368)) p2367)) (node p2366 (node (node (node (node p2367 p2367) p2368) (node (node p2366 p2366) p2369)) (node (node p2367 p2367) p2368)))) (node p2366 (node (node (node (node p2367 p2367) p2368) (node (node p2366 p2366) p2369)) (node (node p2367 p2367) p2368))) := c1_intro (node p2366 (node (node (node (node p2367 p2367) p2368) (node (node p2366 p2366) p2369)) (node (node p2367 p2367) p2368))) (node (node p2367 p2367) p2368) p2367
                rw [op_c1 hy340]
                show (node (node p2367 p2367) p2368) = (node (node p2367 p2367) p2368)
                rfl
              · by_cases hm341 : c4 v1 (node v2 v0)
                · obtain ⟨p2436, p2437, ea341, eb341⟩ := c4_elim hm341
                  have e341_0 : (node (node (node (node v2 v2) p2437) (node (node v2 v2) p2437)) (node (node v2 v2) p2437)) = v0 := by grind
                  subst e341_0
                  have e341_1 : (node v2 (node v2 (node (node (node (node v2 v2) p2437) (node (node v2 v2) p2437)) (node (node v2 v2) p2437)))) = v1 := by grind
                  subst e341_1
                  have e341_2 : v2 = p2436 := by grind
                  subst e341_2
                  rw [op_c4 hm292 hm313 hm327 hm341]
                  show (node (node (node (node v2 v2) p2437) (node (node v2 v2) p2437)) (node (node v2 v2) p2437)) = (op (op (op (node v2 (node v2 (node (node (node (node v2 v2) p2437) (node (node v2 v2) p2437)) (node (node v2 v2) p2437)))) (op (node (node (node (node (node v2 v2) p2437) (node (node v2 v2) p2437)) (node (node v2 v2) p2437)) (node (node (node (node v2 v2) p2437) (node (node v2 v2) p2437)) (node (node v2 v2) p2437))) (node (node v2 v2) p2437))) (node v2 (node v2 (node (node (node (node v2 v2) p2437) (node (node v2 v2) p2437)) (node (node v2 v2) p2437))))) (node v2 (node v2 (node (node (node (node v2 v2) p2437) (node (node v2 v2) p2437)) (node (node v2 v2) p2437)))))
                  have hn342 : ¬ c1 (node (node (node (node (node v2 v2) p2437) (node (node v2 v2) p2437)) (node (node v2 v2) p2437)) (node (node (node (node v2 v2) p2437) (node (node v2 v2) p2437)) (node (node v2 v2) p2437))) (node (node v2 v2) p2437) := by
                    intro h
                    obtain ⟨p2464, p2465, p2466, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn343 : ¬ c2 (node (node (node (node (node v2 v2) p2437) (node (node v2 v2) p2437)) (node (node v2 v2) p2437)) (node (node (node (node v2 v2) p2437) (node (node v2 v2) p2437)) (node (node v2 v2) p2437))) (node (node v2 v2) p2437) := by
                    intro h
                    obtain ⟨p2467, p2468, p2469, p2470, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn344 : ¬ c3 (node (node (node (node (node v2 v2) p2437) (node (node v2 v2) p2437)) (node (node v2 v2) p2437)) (node (node (node (node v2 v2) p2437) (node (node v2 v2) p2437)) (node (node v2 v2) p2437))) (node (node v2 v2) p2437) := by
                    intro h
                    obtain ⟨p2471, p2472, p2473, p2474, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn345 : ¬ c4 (node (node (node (node (node v2 v2) p2437) (node (node v2 v2) p2437)) (node (node v2 v2) p2437)) (node (node (node (node v2 v2) p2437) (node (node v2 v2) p2437)) (node (node v2 v2) p2437))) (node (node v2 v2) p2437) := by
                    intro h
                    obtain ⟨p2475, p2476, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  rw [op_free hn342 hn343 hn344 hn345]
                  show (node (node (node (node v2 v2) p2437) (node (node v2 v2) p2437)) (node (node v2 v2) p2437)) = (op (op (op (node v2 (node v2 (node (node (node (node v2 v2) p2437) (node (node v2 v2) p2437)) (node (node v2 v2) p2437)))) (node (node (node (node (node (node v2 v2) p2437) (node (node v2 v2) p2437)) (node (node v2 v2) p2437)) (node (node (node (node v2 v2) p2437) (node (node v2 v2) p2437)) (node (node v2 v2) p2437))) (node (node v2 v2) p2437))) (node v2 (node v2 (node (node (node (node v2 v2) p2437) (node (node v2 v2) p2437)) (node (node v2 v2) p2437))))) (node v2 (node v2 (node (node (node (node v2 v2) p2437) (node (node v2 v2) p2437)) (node (node v2 v2) p2437)))))
                  have hn346 : ¬ c1 (node v2 (node v2 (node (node (node (node v2 v2) p2437) (node (node v2 v2) p2437)) (node (node v2 v2) p2437)))) (node (node (node (node (node (node v2 v2) p2437) (node (node v2 v2) p2437)) (node (node v2 v2) p2437)) (node (node (node (node v2 v2) p2437) (node (node v2 v2) p2437)) (node (node v2 v2) p2437))) (node (node v2 v2) p2437)) := by
                    intro h
                    obtain ⟨p2477, p2478, p2479, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn347 : ¬ c2 (node v2 (node v2 (node (node (node (node v2 v2) p2437) (node (node v2 v2) p2437)) (node (node v2 v2) p2437)))) (node (node (node (node (node (node v2 v2) p2437) (node (node v2 v2) p2437)) (node (node v2 v2) p2437)) (node (node (node (node v2 v2) p2437) (node (node v2 v2) p2437)) (node (node v2 v2) p2437))) (node (node v2 v2) p2437)) := by
                    intro h
                    obtain ⟨p2480, p2481, p2482, p2483, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn348 : ¬ c3 (node v2 (node v2 (node (node (node (node v2 v2) p2437) (node (node v2 v2) p2437)) (node (node v2 v2) p2437)))) (node (node (node (node (node (node v2 v2) p2437) (node (node v2 v2) p2437)) (node (node v2 v2) p2437)) (node (node (node (node v2 v2) p2437) (node (node v2 v2) p2437)) (node (node v2 v2) p2437))) (node (node v2 v2) p2437)) := by
                    intro h
                    obtain ⟨p2484, p2485, p2486, p2487, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn349 : ¬ c4 (node v2 (node v2 (node (node (node (node v2 v2) p2437) (node (node v2 v2) p2437)) (node (node v2 v2) p2437)))) (node (node (node (node (node (node v2 v2) p2437) (node (node v2 v2) p2437)) (node (node v2 v2) p2437)) (node (node (node (node v2 v2) p2437) (node (node v2 v2) p2437)) (node (node v2 v2) p2437))) (node (node v2 v2) p2437)) := by
                    intro h
                    obtain ⟨p2488, p2489, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  rw [op_free hn346 hn347 hn348 hn349]
                  show (node (node (node (node v2 v2) p2437) (node (node v2 v2) p2437)) (node (node v2 v2) p2437)) = (op (op (node (node v2 (node v2 (node (node (node (node v2 v2) p2437) (node (node v2 v2) p2437)) (node (node v2 v2) p2437)))) (node (node (node (node (node (node v2 v2) p2437) (node (node v2 v2) p2437)) (node (node v2 v2) p2437)) (node (node (node (node v2 v2) p2437) (node (node v2 v2) p2437)) (node (node v2 v2) p2437))) (node (node v2 v2) p2437))) (node v2 (node v2 (node (node (node (node v2 v2) p2437) (node (node v2 v2) p2437)) (node (node v2 v2) p2437))))) (node v2 (node v2 (node (node (node (node v2 v2) p2437) (node (node v2 v2) p2437)) (node (node v2 v2) p2437)))))
                  have hn350 : ¬ c1 (node (node v2 (node v2 (node (node (node (node v2 v2) p2437) (node (node v2 v2) p2437)) (node (node v2 v2) p2437)))) (node (node (node (node (node (node v2 v2) p2437) (node (node v2 v2) p2437)) (node (node v2 v2) p2437)) (node (node (node (node v2 v2) p2437) (node (node v2 v2) p2437)) (node (node v2 v2) p2437))) (node (node v2 v2) p2437))) (node v2 (node v2 (node (node (node (node v2 v2) p2437) (node (node v2 v2) p2437)) (node (node v2 v2) p2437)))) := by
                    intro h
                    obtain ⟨p2490, p2491, p2492, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn351 : ¬ c2 (node (node v2 (node v2 (node (node (node (node v2 v2) p2437) (node (node v2 v2) p2437)) (node (node v2 v2) p2437)))) (node (node (node (node (node (node v2 v2) p2437) (node (node v2 v2) p2437)) (node (node v2 v2) p2437)) (node (node (node (node v2 v2) p2437) (node (node v2 v2) p2437)) (node (node v2 v2) p2437))) (node (node v2 v2) p2437))) (node v2 (node v2 (node (node (node (node v2 v2) p2437) (node (node v2 v2) p2437)) (node (node v2 v2) p2437)))) := by
                    intro h
                    obtain ⟨p2493, p2494, p2495, p2496, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn352 : ¬ c3 (node (node v2 (node v2 (node (node (node (node v2 v2) p2437) (node (node v2 v2) p2437)) (node (node v2 v2) p2437)))) (node (node (node (node (node (node v2 v2) p2437) (node (node v2 v2) p2437)) (node (node v2 v2) p2437)) (node (node (node (node v2 v2) p2437) (node (node v2 v2) p2437)) (node (node v2 v2) p2437))) (node (node v2 v2) p2437))) (node v2 (node v2 (node (node (node (node v2 v2) p2437) (node (node v2 v2) p2437)) (node (node v2 v2) p2437)))) := by
                    intro h
                    obtain ⟨p2497, p2498, p2499, p2500, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn353 : ¬ c4 (node (node v2 (node v2 (node (node (node (node v2 v2) p2437) (node (node v2 v2) p2437)) (node (node v2 v2) p2437)))) (node (node (node (node (node (node v2 v2) p2437) (node (node v2 v2) p2437)) (node (node v2 v2) p2437)) (node (node (node (node v2 v2) p2437) (node (node v2 v2) p2437)) (node (node v2 v2) p2437))) (node (node v2 v2) p2437))) (node v2 (node v2 (node (node (node (node v2 v2) p2437) (node (node v2 v2) p2437)) (node (node v2 v2) p2437)))) := by
                    intro h
                    obtain ⟨p2501, p2502, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  rw [op_free hn350 hn351 hn352 hn353]
                  show (node (node (node (node v2 v2) p2437) (node (node v2 v2) p2437)) (node (node v2 v2) p2437)) = (op (node (node (node v2 (node v2 (node (node (node (node v2 v2) p2437) (node (node v2 v2) p2437)) (node (node v2 v2) p2437)))) (node (node (node (node (node (node v2 v2) p2437) (node (node v2 v2) p2437)) (node (node v2 v2) p2437)) (node (node (node (node v2 v2) p2437) (node (node v2 v2) p2437)) (node (node v2 v2) p2437))) (node (node v2 v2) p2437))) (node v2 (node v2 (node (node (node (node v2 v2) p2437) (node (node v2 v2) p2437)) (node (node v2 v2) p2437))))) (node v2 (node v2 (node (node (node (node v2 v2) p2437) (node (node v2 v2) p2437)) (node (node v2 v2) p2437)))))
                  have hy354 : c1 (node (node (node v2 (node v2 (node (node (node (node v2 v2) p2437) (node (node v2 v2) p2437)) (node (node v2 v2) p2437)))) (node (node (node (node (node (node v2 v2) p2437) (node (node v2 v2) p2437)) (node (node v2 v2) p2437)) (node (node (node (node v2 v2) p2437) (node (node v2 v2) p2437)) (node (node v2 v2) p2437))) (node (node v2 v2) p2437))) (node v2 (node v2 (node (node (node (node v2 v2) p2437) (node (node v2 v2) p2437)) (node (node v2 v2) p2437))))) (node v2 (node v2 (node (node (node (node v2 v2) p2437) (node (node v2 v2) p2437)) (node (node v2 v2) p2437)))) := c1_intro (node v2 (node v2 (node (node (node (node v2 v2) p2437) (node (node v2 v2) p2437)) (node (node v2 v2) p2437)))) (node (node (node (node v2 v2) p2437) (node (node v2 v2) p2437)) (node (node v2 v2) p2437)) (node (node v2 v2) p2437)
                  rw [op_c1 hy354]
                  show (node (node (node (node v2 v2) p2437) (node (node v2 v2) p2437)) (node (node v2 v2) p2437)) = (node (node (node (node v2 v2) p2437) (node (node v2 v2) p2437)) (node (node v2 v2) p2437))
                  rfl
                · rw [op_free hm292 hm313 hm327 hm341]
                  show v0 = (op (op (op v1 (op (node v0 v0) (node v1 (node v2 v0)))) v1) v1)
                  have hn355 : ¬ c1 (node v0 v0) (node v1 (node v2 v0)) := by
                    intro h
                    obtain ⟨p2506, p2507, p2508, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn356 : ¬ c2 (node v0 v0) (node v1 (node v2 v0)) := by
                    intro h
                    obtain ⟨p2509, p2510, p2511, p2512, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn357 : ¬ c3 (node v0 v0) (node v1 (node v2 v0)) := by
                    intro h
                    obtain ⟨p2513, p2514, p2515, p2516, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn358 : ¬ c4 (node v0 v0) (node v1 (node v2 v0)) := by
                    intro h
                    obtain ⟨p2517, p2518, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  rw [op_free hn355 hn356 hn357 hn358]
                  show v0 = (op (op (op v1 (node (node v0 v0) (node v1 (node v2 v0)))) v1) v1)
                  have hn359 : ¬ c1 v1 (node (node v0 v0) (node v1 (node v2 v0))) := by
                    intro h
                    obtain ⟨p2519, p2520, p2521, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn360 : ¬ c2 v1 (node (node v0 v0) (node v1 (node v2 v0))) := by
                    intro h
                    obtain ⟨p2522, p2523, p2524, p2525, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn361 : ¬ c3 v1 (node (node v0 v0) (node v1 (node v2 v0))) := by
                    intro h
                    obtain ⟨p2526, p2527, p2528, p2529, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn362 : ¬ c4 v1 (node (node v0 v0) (node v1 (node v2 v0))) := by
                    intro h
                    obtain ⟨p2530, p2531, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  rw [op_free hn359 hn360 hn361 hn362]
                  show v0 = (op (op (node v1 (node (node v0 v0) (node v1 (node v2 v0)))) v1) v1)
                  have hn363 : ¬ c1 (node v1 (node (node v0 v0) (node v1 (node v2 v0)))) v1 := by
                    intro h
                    obtain ⟨p2532, p2533, p2534, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn364 : ¬ c2 (node v1 (node (node v0 v0) (node v1 (node v2 v0)))) v1 := by
                    intro h
                    obtain ⟨p2535, p2536, p2537, p2538, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn365 : ¬ c3 (node v1 (node (node v0 v0) (node v1 (node v2 v0)))) v1 := by
                    intro h
                    obtain ⟨p2539, p2540, p2541, p2542, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn366 : ¬ c4 (node v1 (node (node v0 v0) (node v1 (node v2 v0)))) v1 := by
                    intro h
                    obtain ⟨p2543, p2544, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  rw [op_free hn363 hn364 hn365 hn366]
                  show v0 = (op (node (node v1 (node (node v0 v0) (node v1 (node v2 v0)))) v1) v1)
                  have hy367 : c1 (node (node v1 (node (node v0 v0) (node v1 (node v2 v0)))) v1) v1 := c1_intro v1 v0 (node v1 (node v2 v0))
                  rw [op_c1 hy367]
                  show v0 = v0
                  rfl

end MDLab.TermModel.A5b9acb1d61

#print axioms MDLab.TermModel.A5b9acb1d61.law
