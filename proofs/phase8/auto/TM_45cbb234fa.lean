/-!
# A term model for  x = ((y*((x*x)*(y*(z*y))))*y)*y  (4 rules)

Written by p8/leanmodel9.py from the exact completion (p8/kb9.py) of the law.  Carrier: all binary trees;
product: the first rule whose left side the pair matches, else the node.  Core Lean 4, no imports.
-/

namespace MDLab.TermModel.A45cbb234fa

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

theorem law (v0 v1 v2 : Tr) : v0 = (op (op (op v1 (op (op v0 v0) (op v1 (op v2 v1)))) v1) v1) := by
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
  show v0 = (op (op (op v1 (op (node v0 v0) (op v1 (op v2 v1)))) v1) v1)
  by_cases hm5 : c1 v2 v1
  · obtain ⟨p1013, p1014, p1015, ea5, eb5⟩ := c1_elim hm5
    have e5_0 : (node (node v1 (node (node p1014 p1014) p1015)) v1) = v2 := by grind
    subst e5_0
    have e5_1 : v1 = p1013 := by grind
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
  · by_cases hm82 : c2 v2 v1
    · obtain ⟨p1303, p1304, p1305, p1306, ea82, eb82⟩ := c2_elim hm82
      have e82_0 : (node p1304 (node (node p1305 p1305) (node (node p1303 p1303) (node (node p1304 p1304) p1306)))) = v1 := by grind
      subst e82_0
      have e82_1 : (node p1303 (node p1304 (node (node p1305 p1305) (node (node p1303 p1303) (node (node p1304 p1304) p1306))))) = v2 := by grind
      subst e82_1
      rw [op_c2 hm5 hm82]
      show v0 = (op (op (op (node p1304 (node (node p1305 p1305) (node (node p1303 p1303) (node (node p1304 p1304) p1306)))) (op (node v0 v0) (op (node p1304 (node (node p1305 p1305) (node (node p1303 p1303) (node (node p1304 p1304) p1306)))) p1305))) (node p1304 (node (node p1305 p1305) (node (node p1303 p1303) (node (node p1304 p1304) p1306))))) (node p1304 (node (node p1305 p1305) (node (node p1303 p1303) (node (node p1304 p1304) p1306)))))
      have hn83 : ¬ c1 (node p1304 (node (node p1305 p1305) (node (node p1303 p1303) (node (node p1304 p1304) p1306)))) p1305 := by
        intro h
        obtain ⟨p1314, p1315, p1316, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn84 : ¬ c2 (node p1304 (node (node p1305 p1305) (node (node p1303 p1303) (node (node p1304 p1304) p1306)))) p1305 := by
        intro h
        obtain ⟨p1317, p1318, p1319, p1320, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn85 : ¬ c3 (node p1304 (node (node p1305 p1305) (node (node p1303 p1303) (node (node p1304 p1304) p1306)))) p1305 := by
        intro h
        obtain ⟨p1321, p1322, p1323, p1324, ea, eb⟩ := c3_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn86 : ¬ c4 (node p1304 (node (node p1305 p1305) (node (node p1303 p1303) (node (node p1304 p1304) p1306)))) p1305 := by
        intro h
        obtain ⟨p1325, p1326, ea, eb⟩ := c4_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      rw [op_free hn83 hn84 hn85 hn86]
      show v0 = (op (op (op (node p1304 (node (node p1305 p1305) (node (node p1303 p1303) (node (node p1304 p1304) p1306)))) (op (node v0 v0) (node (node p1304 (node (node p1305 p1305) (node (node p1303 p1303) (node (node p1304 p1304) p1306)))) p1305))) (node p1304 (node (node p1305 p1305) (node (node p1303 p1303) (node (node p1304 p1304) p1306))))) (node p1304 (node (node p1305 p1305) (node (node p1303 p1303) (node (node p1304 p1304) p1306)))))
      have hn87 : ¬ c1 (node v0 v0) (node (node p1304 (node (node p1305 p1305) (node (node p1303 p1303) (node (node p1304 p1304) p1306)))) p1305) := by
        intro h
        obtain ⟨p1327, p1328, p1329, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn88 : ¬ c2 (node v0 v0) (node (node p1304 (node (node p1305 p1305) (node (node p1303 p1303) (node (node p1304 p1304) p1306)))) p1305) := by
        intro h
        obtain ⟨p1330, p1331, p1332, p1333, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn89 : ¬ c3 (node v0 v0) (node (node p1304 (node (node p1305 p1305) (node (node p1303 p1303) (node (node p1304 p1304) p1306)))) p1305) := by
        intro h
        obtain ⟨p1334, p1335, p1336, p1337, ea, eb⟩ := c3_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn90 : ¬ c4 (node v0 v0) (node (node p1304 (node (node p1305 p1305) (node (node p1303 p1303) (node (node p1304 p1304) p1306)))) p1305) := by
        intro h
        obtain ⟨p1338, p1339, ea, eb⟩ := c4_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      rw [op_free hn87 hn88 hn89 hn90]
      show v0 = (op (op (op (node p1304 (node (node p1305 p1305) (node (node p1303 p1303) (node (node p1304 p1304) p1306)))) (node (node v0 v0) (node (node p1304 (node (node p1305 p1305) (node (node p1303 p1303) (node (node p1304 p1304) p1306)))) p1305))) (node p1304 (node (node p1305 p1305) (node (node p1303 p1303) (node (node p1304 p1304) p1306))))) (node p1304 (node (node p1305 p1305) (node (node p1303 p1303) (node (node p1304 p1304) p1306)))))
      have hn91 : ¬ c1 (node p1304 (node (node p1305 p1305) (node (node p1303 p1303) (node (node p1304 p1304) p1306)))) (node (node v0 v0) (node (node p1304 (node (node p1305 p1305) (node (node p1303 p1303) (node (node p1304 p1304) p1306)))) p1305)) := by
        intro h
        obtain ⟨p1340, p1341, p1342, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn92 : ¬ c2 (node p1304 (node (node p1305 p1305) (node (node p1303 p1303) (node (node p1304 p1304) p1306)))) (node (node v0 v0) (node (node p1304 (node (node p1305 p1305) (node (node p1303 p1303) (node (node p1304 p1304) p1306)))) p1305)) := by
        intro h
        obtain ⟨p1343, p1344, p1345, p1346, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn93 : ¬ c3 (node p1304 (node (node p1305 p1305) (node (node p1303 p1303) (node (node p1304 p1304) p1306)))) (node (node v0 v0) (node (node p1304 (node (node p1305 p1305) (node (node p1303 p1303) (node (node p1304 p1304) p1306)))) p1305)) := by
        intro h
        obtain ⟨p1347, p1348, p1349, p1350, ea, eb⟩ := c3_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn94 : ¬ c4 (node p1304 (node (node p1305 p1305) (node (node p1303 p1303) (node (node p1304 p1304) p1306)))) (node (node v0 v0) (node (node p1304 (node (node p1305 p1305) (node (node p1303 p1303) (node (node p1304 p1304) p1306)))) p1305)) := by
        intro h
        obtain ⟨p1351, p1352, ea, eb⟩ := c4_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      rw [op_free hn91 hn92 hn93 hn94]
      show v0 = (op (op (node (node p1304 (node (node p1305 p1305) (node (node p1303 p1303) (node (node p1304 p1304) p1306)))) (node (node v0 v0) (node (node p1304 (node (node p1305 p1305) (node (node p1303 p1303) (node (node p1304 p1304) p1306)))) p1305))) (node p1304 (node (node p1305 p1305) (node (node p1303 p1303) (node (node p1304 p1304) p1306))))) (node p1304 (node (node p1305 p1305) (node (node p1303 p1303) (node (node p1304 p1304) p1306)))))
      have hn95 : ¬ c1 (node (node p1304 (node (node p1305 p1305) (node (node p1303 p1303) (node (node p1304 p1304) p1306)))) (node (node v0 v0) (node (node p1304 (node (node p1305 p1305) (node (node p1303 p1303) (node (node p1304 p1304) p1306)))) p1305))) (node p1304 (node (node p1305 p1305) (node (node p1303 p1303) (node (node p1304 p1304) p1306)))) := by
        intro h
        obtain ⟨p1353, p1354, p1355, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn96 : ¬ c2 (node (node p1304 (node (node p1305 p1305) (node (node p1303 p1303) (node (node p1304 p1304) p1306)))) (node (node v0 v0) (node (node p1304 (node (node p1305 p1305) (node (node p1303 p1303) (node (node p1304 p1304) p1306)))) p1305))) (node p1304 (node (node p1305 p1305) (node (node p1303 p1303) (node (node p1304 p1304) p1306)))) := by
        intro h
        obtain ⟨p1356, p1357, p1358, p1359, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn97 : ¬ c3 (node (node p1304 (node (node p1305 p1305) (node (node p1303 p1303) (node (node p1304 p1304) p1306)))) (node (node v0 v0) (node (node p1304 (node (node p1305 p1305) (node (node p1303 p1303) (node (node p1304 p1304) p1306)))) p1305))) (node p1304 (node (node p1305 p1305) (node (node p1303 p1303) (node (node p1304 p1304) p1306)))) := by
        intro h
        obtain ⟨p1360, p1361, p1362, p1363, ea, eb⟩ := c3_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn98 : ¬ c4 (node (node p1304 (node (node p1305 p1305) (node (node p1303 p1303) (node (node p1304 p1304) p1306)))) (node (node v0 v0) (node (node p1304 (node (node p1305 p1305) (node (node p1303 p1303) (node (node p1304 p1304) p1306)))) p1305))) (node p1304 (node (node p1305 p1305) (node (node p1303 p1303) (node (node p1304 p1304) p1306)))) := by
        intro h
        obtain ⟨p1364, p1365, ea, eb⟩ := c4_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      rw [op_free hn95 hn96 hn97 hn98]
      show v0 = (op (node (node (node p1304 (node (node p1305 p1305) (node (node p1303 p1303) (node (node p1304 p1304) p1306)))) (node (node v0 v0) (node (node p1304 (node (node p1305 p1305) (node (node p1303 p1303) (node (node p1304 p1304) p1306)))) p1305))) (node p1304 (node (node p1305 p1305) (node (node p1303 p1303) (node (node p1304 p1304) p1306))))) (node p1304 (node (node p1305 p1305) (node (node p1303 p1303) (node (node p1304 p1304) p1306)))))
      have hy99 : c1 (node (node (node p1304 (node (node p1305 p1305) (node (node p1303 p1303) (node (node p1304 p1304) p1306)))) (node (node v0 v0) (node (node p1304 (node (node p1305 p1305) (node (node p1303 p1303) (node (node p1304 p1304) p1306)))) p1305))) (node p1304 (node (node p1305 p1305) (node (node p1303 p1303) (node (node p1304 p1304) p1306))))) (node p1304 (node (node p1305 p1305) (node (node p1303 p1303) (node (node p1304 p1304) p1306)))) := c1_intro (node p1304 (node (node p1305 p1305) (node (node p1303 p1303) (node (node p1304 p1304) p1306)))) v0 (node (node p1304 (node (node p1305 p1305) (node (node p1303 p1303) (node (node p1304 p1304) p1306)))) p1305)
      rw [op_c1 hy99]
      show v0 = v0
      rfl
    · by_cases hm100 : c3 v2 v1
      · obtain ⟨p1369, p1370, p1371, p1372, ea100, eb100⟩ := c3_elim hm100
        have e100_0 : (node (node (node (node p1370 p1370) p1371) (node (node p1369 p1369) p1372)) (node (node p1370 p1370) p1371)) = v1 := by grind
        subst e100_0
        have e100_1 : (node p1369 (node (node (node (node p1370 p1370) p1371) (node (node p1369 p1369) p1372)) (node (node p1370 p1370) p1371))) = v2 := by grind
        subst e100_1
        rw [op_c3 hm5 hm82 hm100]
        show v0 = (op (op (op (node (node (node (node p1370 p1370) p1371) (node (node p1369 p1369) p1372)) (node (node p1370 p1370) p1371)) (op (node v0 v0) (op (node (node (node (node p1370 p1370) p1371) (node (node p1369 p1369) p1372)) (node (node p1370 p1370) p1371)) p1370))) (node (node (node (node p1370 p1370) p1371) (node (node p1369 p1369) p1372)) (node (node p1370 p1370) p1371))) (node (node (node (node p1370 p1370) p1371) (node (node p1369 p1369) p1372)) (node (node p1370 p1370) p1371)))
        have hn101 : ¬ c1 (node (node (node (node p1370 p1370) p1371) (node (node p1369 p1369) p1372)) (node (node p1370 p1370) p1371)) p1370 := by
          intro h
          obtain ⟨p1384, p1385, p1386, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn102 : ¬ c2 (node (node (node (node p1370 p1370) p1371) (node (node p1369 p1369) p1372)) (node (node p1370 p1370) p1371)) p1370 := by
          intro h
          obtain ⟨p1387, p1388, p1389, p1390, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn103 : ¬ c3 (node (node (node (node p1370 p1370) p1371) (node (node p1369 p1369) p1372)) (node (node p1370 p1370) p1371)) p1370 := by
          intro h
          obtain ⟨p1391, p1392, p1393, p1394, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn104 : ¬ c4 (node (node (node (node p1370 p1370) p1371) (node (node p1369 p1369) p1372)) (node (node p1370 p1370) p1371)) p1370 := by
          intro h
          obtain ⟨p1395, p1396, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn101 hn102 hn103 hn104]
        show v0 = (op (op (op (node (node (node (node p1370 p1370) p1371) (node (node p1369 p1369) p1372)) (node (node p1370 p1370) p1371)) (op (node v0 v0) (node (node (node (node (node p1370 p1370) p1371) (node (node p1369 p1369) p1372)) (node (node p1370 p1370) p1371)) p1370))) (node (node (node (node p1370 p1370) p1371) (node (node p1369 p1369) p1372)) (node (node p1370 p1370) p1371))) (node (node (node (node p1370 p1370) p1371) (node (node p1369 p1369) p1372)) (node (node p1370 p1370) p1371)))
        have hn105 : ¬ c1 (node v0 v0) (node (node (node (node (node p1370 p1370) p1371) (node (node p1369 p1369) p1372)) (node (node p1370 p1370) p1371)) p1370) := by
          intro h
          obtain ⟨p1397, p1398, p1399, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn106 : ¬ c2 (node v0 v0) (node (node (node (node (node p1370 p1370) p1371) (node (node p1369 p1369) p1372)) (node (node p1370 p1370) p1371)) p1370) := by
          intro h
          obtain ⟨p1400, p1401, p1402, p1403, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn107 : ¬ c3 (node v0 v0) (node (node (node (node (node p1370 p1370) p1371) (node (node p1369 p1369) p1372)) (node (node p1370 p1370) p1371)) p1370) := by
          intro h
          obtain ⟨p1404, p1405, p1406, p1407, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn108 : ¬ c4 (node v0 v0) (node (node (node (node (node p1370 p1370) p1371) (node (node p1369 p1369) p1372)) (node (node p1370 p1370) p1371)) p1370) := by
          intro h
          obtain ⟨p1408, p1409, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn105 hn106 hn107 hn108]
        show v0 = (op (op (op (node (node (node (node p1370 p1370) p1371) (node (node p1369 p1369) p1372)) (node (node p1370 p1370) p1371)) (node (node v0 v0) (node (node (node (node (node p1370 p1370) p1371) (node (node p1369 p1369) p1372)) (node (node p1370 p1370) p1371)) p1370))) (node (node (node (node p1370 p1370) p1371) (node (node p1369 p1369) p1372)) (node (node p1370 p1370) p1371))) (node (node (node (node p1370 p1370) p1371) (node (node p1369 p1369) p1372)) (node (node p1370 p1370) p1371)))
        have hn109 : ¬ c1 (node (node (node (node p1370 p1370) p1371) (node (node p1369 p1369) p1372)) (node (node p1370 p1370) p1371)) (node (node v0 v0) (node (node (node (node (node p1370 p1370) p1371) (node (node p1369 p1369) p1372)) (node (node p1370 p1370) p1371)) p1370)) := by
          intro h
          obtain ⟨p1410, p1411, p1412, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn110 : ¬ c2 (node (node (node (node p1370 p1370) p1371) (node (node p1369 p1369) p1372)) (node (node p1370 p1370) p1371)) (node (node v0 v0) (node (node (node (node (node p1370 p1370) p1371) (node (node p1369 p1369) p1372)) (node (node p1370 p1370) p1371)) p1370)) := by
          intro h
          obtain ⟨p1413, p1414, p1415, p1416, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn111 : ¬ c3 (node (node (node (node p1370 p1370) p1371) (node (node p1369 p1369) p1372)) (node (node p1370 p1370) p1371)) (node (node v0 v0) (node (node (node (node (node p1370 p1370) p1371) (node (node p1369 p1369) p1372)) (node (node p1370 p1370) p1371)) p1370)) := by
          intro h
          obtain ⟨p1417, p1418, p1419, p1420, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn112 : ¬ c4 (node (node (node (node p1370 p1370) p1371) (node (node p1369 p1369) p1372)) (node (node p1370 p1370) p1371)) (node (node v0 v0) (node (node (node (node (node p1370 p1370) p1371) (node (node p1369 p1369) p1372)) (node (node p1370 p1370) p1371)) p1370)) := by
          intro h
          obtain ⟨p1421, p1422, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn109 hn110 hn111 hn112]
        show v0 = (op (op (node (node (node (node (node p1370 p1370) p1371) (node (node p1369 p1369) p1372)) (node (node p1370 p1370) p1371)) (node (node v0 v0) (node (node (node (node (node p1370 p1370) p1371) (node (node p1369 p1369) p1372)) (node (node p1370 p1370) p1371)) p1370))) (node (node (node (node p1370 p1370) p1371) (node (node p1369 p1369) p1372)) (node (node p1370 p1370) p1371))) (node (node (node (node p1370 p1370) p1371) (node (node p1369 p1369) p1372)) (node (node p1370 p1370) p1371)))
        have hn113 : ¬ c1 (node (node (node (node (node p1370 p1370) p1371) (node (node p1369 p1369) p1372)) (node (node p1370 p1370) p1371)) (node (node v0 v0) (node (node (node (node (node p1370 p1370) p1371) (node (node p1369 p1369) p1372)) (node (node p1370 p1370) p1371)) p1370))) (node (node (node (node p1370 p1370) p1371) (node (node p1369 p1369) p1372)) (node (node p1370 p1370) p1371)) := by
          intro h
          obtain ⟨p1423, p1424, p1425, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn114 : ¬ c2 (node (node (node (node (node p1370 p1370) p1371) (node (node p1369 p1369) p1372)) (node (node p1370 p1370) p1371)) (node (node v0 v0) (node (node (node (node (node p1370 p1370) p1371) (node (node p1369 p1369) p1372)) (node (node p1370 p1370) p1371)) p1370))) (node (node (node (node p1370 p1370) p1371) (node (node p1369 p1369) p1372)) (node (node p1370 p1370) p1371)) := by
          intro h
          obtain ⟨p1426, p1427, p1428, p1429, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn115 : ¬ c3 (node (node (node (node (node p1370 p1370) p1371) (node (node p1369 p1369) p1372)) (node (node p1370 p1370) p1371)) (node (node v0 v0) (node (node (node (node (node p1370 p1370) p1371) (node (node p1369 p1369) p1372)) (node (node p1370 p1370) p1371)) p1370))) (node (node (node (node p1370 p1370) p1371) (node (node p1369 p1369) p1372)) (node (node p1370 p1370) p1371)) := by
          intro h
          obtain ⟨p1430, p1431, p1432, p1433, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn116 : ¬ c4 (node (node (node (node (node p1370 p1370) p1371) (node (node p1369 p1369) p1372)) (node (node p1370 p1370) p1371)) (node (node v0 v0) (node (node (node (node (node p1370 p1370) p1371) (node (node p1369 p1369) p1372)) (node (node p1370 p1370) p1371)) p1370))) (node (node (node (node p1370 p1370) p1371) (node (node p1369 p1369) p1372)) (node (node p1370 p1370) p1371)) := by
          intro h
          obtain ⟨p1434, p1435, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn113 hn114 hn115 hn116]
        show v0 = (op (node (node (node (node (node (node p1370 p1370) p1371) (node (node p1369 p1369) p1372)) (node (node p1370 p1370) p1371)) (node (node v0 v0) (node (node (node (node (node p1370 p1370) p1371) (node (node p1369 p1369) p1372)) (node (node p1370 p1370) p1371)) p1370))) (node (node (node (node p1370 p1370) p1371) (node (node p1369 p1369) p1372)) (node (node p1370 p1370) p1371))) (node (node (node (node p1370 p1370) p1371) (node (node p1369 p1369) p1372)) (node (node p1370 p1370) p1371)))
        have hy117 : c1 (node (node (node (node (node (node p1370 p1370) p1371) (node (node p1369 p1369) p1372)) (node (node p1370 p1370) p1371)) (node (node v0 v0) (node (node (node (node (node p1370 p1370) p1371) (node (node p1369 p1369) p1372)) (node (node p1370 p1370) p1371)) p1370))) (node (node (node (node p1370 p1370) p1371) (node (node p1369 p1369) p1372)) (node (node p1370 p1370) p1371))) (node (node (node (node p1370 p1370) p1371) (node (node p1369 p1369) p1372)) (node (node p1370 p1370) p1371)) := c1_intro (node (node (node (node p1370 p1370) p1371) (node (node p1369 p1369) p1372)) (node (node p1370 p1370) p1371)) v0 (node (node (node (node (node p1370 p1370) p1371) (node (node p1369 p1369) p1372)) (node (node p1370 p1370) p1371)) p1370)
        rw [op_c1 hy117]
        show v0 = v0
        rfl
      · by_cases hm118 : c4 v2 v1
        · obtain ⟨p1439, p1440, ea118, eb118⟩ := c4_elim hm118
          have e118_0 : (node p1439 (node (node (node (node p1439 p1439) p1440) (node (node p1439 p1439) p1440)) (node (node p1439 p1439) p1440))) = v1 := by grind
          subst e118_0
          have e118_1 : (node p1439 (node p1439 (node (node (node (node p1439 p1439) p1440) (node (node p1439 p1439) p1440)) (node (node p1439 p1439) p1440)))) = v2 := by grind
          subst e118_1
          rw [op_c4 hm5 hm82 hm100 hm118]
          show v0 = (op (op (op (node p1439 (node (node (node (node p1439 p1439) p1440) (node (node p1439 p1439) p1440)) (node (node p1439 p1439) p1440))) (op (node v0 v0) (op (node p1439 (node (node (node (node p1439 p1439) p1440) (node (node p1439 p1439) p1440)) (node (node p1439 p1439) p1440))) (node (node p1439 p1439) p1440)))) (node p1439 (node (node (node (node p1439 p1439) p1440) (node (node p1439 p1439) p1440)) (node (node p1439 p1439) p1440)))) (node p1439 (node (node (node (node p1439 p1439) p1440) (node (node p1439 p1439) p1440)) (node (node p1439 p1439) p1440))))
          have hn119 : ¬ c1 (node p1439 (node (node (node (node p1439 p1439) p1440) (node (node p1439 p1439) p1440)) (node (node p1439 p1439) p1440))) (node (node p1439 p1439) p1440) := by
            intro h
            obtain ⟨p1454, p1455, p1456, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn120 : ¬ c2 (node p1439 (node (node (node (node p1439 p1439) p1440) (node (node p1439 p1439) p1440)) (node (node p1439 p1439) p1440))) (node (node p1439 p1439) p1440) := by
            intro h
            obtain ⟨p1457, p1458, p1459, p1460, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn121 : ¬ c3 (node p1439 (node (node (node (node p1439 p1439) p1440) (node (node p1439 p1439) p1440)) (node (node p1439 p1439) p1440))) (node (node p1439 p1439) p1440) := by
            intro h
            obtain ⟨p1461, p1462, p1463, p1464, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn122 : ¬ c4 (node p1439 (node (node (node (node p1439 p1439) p1440) (node (node p1439 p1439) p1440)) (node (node p1439 p1439) p1440))) (node (node p1439 p1439) p1440) := by
            intro h
            obtain ⟨p1465, p1466, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn119 hn120 hn121 hn122]
          show v0 = (op (op (op (node p1439 (node (node (node (node p1439 p1439) p1440) (node (node p1439 p1439) p1440)) (node (node p1439 p1439) p1440))) (op (node v0 v0) (node (node p1439 (node (node (node (node p1439 p1439) p1440) (node (node p1439 p1439) p1440)) (node (node p1439 p1439) p1440))) (node (node p1439 p1439) p1440)))) (node p1439 (node (node (node (node p1439 p1439) p1440) (node (node p1439 p1439) p1440)) (node (node p1439 p1439) p1440)))) (node p1439 (node (node (node (node p1439 p1439) p1440) (node (node p1439 p1439) p1440)) (node (node p1439 p1439) p1440))))
          have hn123 : ¬ c1 (node v0 v0) (node (node p1439 (node (node (node (node p1439 p1439) p1440) (node (node p1439 p1439) p1440)) (node (node p1439 p1439) p1440))) (node (node p1439 p1439) p1440)) := by
            intro h
            obtain ⟨p1467, p1468, p1469, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn124 : ¬ c2 (node v0 v0) (node (node p1439 (node (node (node (node p1439 p1439) p1440) (node (node p1439 p1439) p1440)) (node (node p1439 p1439) p1440))) (node (node p1439 p1439) p1440)) := by
            intro h
            obtain ⟨p1470, p1471, p1472, p1473, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn125 : ¬ c3 (node v0 v0) (node (node p1439 (node (node (node (node p1439 p1439) p1440) (node (node p1439 p1439) p1440)) (node (node p1439 p1439) p1440))) (node (node p1439 p1439) p1440)) := by
            intro h
            obtain ⟨p1474, p1475, p1476, p1477, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn126 : ¬ c4 (node v0 v0) (node (node p1439 (node (node (node (node p1439 p1439) p1440) (node (node p1439 p1439) p1440)) (node (node p1439 p1439) p1440))) (node (node p1439 p1439) p1440)) := by
            intro h
            obtain ⟨p1478, p1479, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn123 hn124 hn125 hn126]
          show v0 = (op (op (op (node p1439 (node (node (node (node p1439 p1439) p1440) (node (node p1439 p1439) p1440)) (node (node p1439 p1439) p1440))) (node (node v0 v0) (node (node p1439 (node (node (node (node p1439 p1439) p1440) (node (node p1439 p1439) p1440)) (node (node p1439 p1439) p1440))) (node (node p1439 p1439) p1440)))) (node p1439 (node (node (node (node p1439 p1439) p1440) (node (node p1439 p1439) p1440)) (node (node p1439 p1439) p1440)))) (node p1439 (node (node (node (node p1439 p1439) p1440) (node (node p1439 p1439) p1440)) (node (node p1439 p1439) p1440))))
          have hn127 : ¬ c1 (node p1439 (node (node (node (node p1439 p1439) p1440) (node (node p1439 p1439) p1440)) (node (node p1439 p1439) p1440))) (node (node v0 v0) (node (node p1439 (node (node (node (node p1439 p1439) p1440) (node (node p1439 p1439) p1440)) (node (node p1439 p1439) p1440))) (node (node p1439 p1439) p1440))) := by
            intro h
            obtain ⟨p1480, p1481, p1482, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn128 : ¬ c2 (node p1439 (node (node (node (node p1439 p1439) p1440) (node (node p1439 p1439) p1440)) (node (node p1439 p1439) p1440))) (node (node v0 v0) (node (node p1439 (node (node (node (node p1439 p1439) p1440) (node (node p1439 p1439) p1440)) (node (node p1439 p1439) p1440))) (node (node p1439 p1439) p1440))) := by
            intro h
            obtain ⟨p1483, p1484, p1485, p1486, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn129 : ¬ c3 (node p1439 (node (node (node (node p1439 p1439) p1440) (node (node p1439 p1439) p1440)) (node (node p1439 p1439) p1440))) (node (node v0 v0) (node (node p1439 (node (node (node (node p1439 p1439) p1440) (node (node p1439 p1439) p1440)) (node (node p1439 p1439) p1440))) (node (node p1439 p1439) p1440))) := by
            intro h
            obtain ⟨p1487, p1488, p1489, p1490, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn130 : ¬ c4 (node p1439 (node (node (node (node p1439 p1439) p1440) (node (node p1439 p1439) p1440)) (node (node p1439 p1439) p1440))) (node (node v0 v0) (node (node p1439 (node (node (node (node p1439 p1439) p1440) (node (node p1439 p1439) p1440)) (node (node p1439 p1439) p1440))) (node (node p1439 p1439) p1440))) := by
            intro h
            obtain ⟨p1491, p1492, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn127 hn128 hn129 hn130]
          show v0 = (op (op (node (node p1439 (node (node (node (node p1439 p1439) p1440) (node (node p1439 p1439) p1440)) (node (node p1439 p1439) p1440))) (node (node v0 v0) (node (node p1439 (node (node (node (node p1439 p1439) p1440) (node (node p1439 p1439) p1440)) (node (node p1439 p1439) p1440))) (node (node p1439 p1439) p1440)))) (node p1439 (node (node (node (node p1439 p1439) p1440) (node (node p1439 p1439) p1440)) (node (node p1439 p1439) p1440)))) (node p1439 (node (node (node (node p1439 p1439) p1440) (node (node p1439 p1439) p1440)) (node (node p1439 p1439) p1440))))
          have hn131 : ¬ c1 (node (node p1439 (node (node (node (node p1439 p1439) p1440) (node (node p1439 p1439) p1440)) (node (node p1439 p1439) p1440))) (node (node v0 v0) (node (node p1439 (node (node (node (node p1439 p1439) p1440) (node (node p1439 p1439) p1440)) (node (node p1439 p1439) p1440))) (node (node p1439 p1439) p1440)))) (node p1439 (node (node (node (node p1439 p1439) p1440) (node (node p1439 p1439) p1440)) (node (node p1439 p1439) p1440))) := by
            intro h
            obtain ⟨p1493, p1494, p1495, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn132 : ¬ c2 (node (node p1439 (node (node (node (node p1439 p1439) p1440) (node (node p1439 p1439) p1440)) (node (node p1439 p1439) p1440))) (node (node v0 v0) (node (node p1439 (node (node (node (node p1439 p1439) p1440) (node (node p1439 p1439) p1440)) (node (node p1439 p1439) p1440))) (node (node p1439 p1439) p1440)))) (node p1439 (node (node (node (node p1439 p1439) p1440) (node (node p1439 p1439) p1440)) (node (node p1439 p1439) p1440))) := by
            intro h
            obtain ⟨p1496, p1497, p1498, p1499, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn133 : ¬ c3 (node (node p1439 (node (node (node (node p1439 p1439) p1440) (node (node p1439 p1439) p1440)) (node (node p1439 p1439) p1440))) (node (node v0 v0) (node (node p1439 (node (node (node (node p1439 p1439) p1440) (node (node p1439 p1439) p1440)) (node (node p1439 p1439) p1440))) (node (node p1439 p1439) p1440)))) (node p1439 (node (node (node (node p1439 p1439) p1440) (node (node p1439 p1439) p1440)) (node (node p1439 p1439) p1440))) := by
            intro h
            obtain ⟨p1500, p1501, p1502, p1503, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn134 : ¬ c4 (node (node p1439 (node (node (node (node p1439 p1439) p1440) (node (node p1439 p1439) p1440)) (node (node p1439 p1439) p1440))) (node (node v0 v0) (node (node p1439 (node (node (node (node p1439 p1439) p1440) (node (node p1439 p1439) p1440)) (node (node p1439 p1439) p1440))) (node (node p1439 p1439) p1440)))) (node p1439 (node (node (node (node p1439 p1439) p1440) (node (node p1439 p1439) p1440)) (node (node p1439 p1439) p1440))) := by
            intro h
            obtain ⟨p1504, p1505, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn131 hn132 hn133 hn134]
          show v0 = (op (node (node (node p1439 (node (node (node (node p1439 p1439) p1440) (node (node p1439 p1439) p1440)) (node (node p1439 p1439) p1440))) (node (node v0 v0) (node (node p1439 (node (node (node (node p1439 p1439) p1440) (node (node p1439 p1439) p1440)) (node (node p1439 p1439) p1440))) (node (node p1439 p1439) p1440)))) (node p1439 (node (node (node (node p1439 p1439) p1440) (node (node p1439 p1439) p1440)) (node (node p1439 p1439) p1440)))) (node p1439 (node (node (node (node p1439 p1439) p1440) (node (node p1439 p1439) p1440)) (node (node p1439 p1439) p1440))))
          have hy135 : c1 (node (node (node p1439 (node (node (node (node p1439 p1439) p1440) (node (node p1439 p1439) p1440)) (node (node p1439 p1439) p1440))) (node (node v0 v0) (node (node p1439 (node (node (node (node p1439 p1439) p1440) (node (node p1439 p1439) p1440)) (node (node p1439 p1439) p1440))) (node (node p1439 p1439) p1440)))) (node p1439 (node (node (node (node p1439 p1439) p1440) (node (node p1439 p1439) p1440)) (node (node p1439 p1439) p1440)))) (node p1439 (node (node (node (node p1439 p1439) p1440) (node (node p1439 p1439) p1440)) (node (node p1439 p1439) p1440))) := c1_intro (node p1439 (node (node (node (node p1439 p1439) p1440) (node (node p1439 p1439) p1440)) (node (node p1439 p1439) p1440))) v0 (node (node p1439 (node (node (node (node p1439 p1439) p1440) (node (node p1439 p1439) p1440)) (node (node p1439 p1439) p1440))) (node (node p1439 p1439) p1440))
          rw [op_c1 hy135]
          show v0 = v0
          rfl
        · rw [op_free hm5 hm82 hm100 hm118]
          show v0 = (op (op (op v1 (op (node v0 v0) (op v1 (node v2 v1)))) v1) v1)
          have hn136 : ¬ c1 v1 (node v2 v1) := by
            intro h
            obtain ⟨p1509, p1510, p1511, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn137 : ¬ c2 v1 (node v2 v1) := by
            intro h
            obtain ⟨p1512, p1513, p1514, p1515, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn138 : ¬ c3 v1 (node v2 v1) := by
            intro h
            obtain ⟨p1516, p1517, p1518, p1519, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn139 : ¬ c4 v1 (node v2 v1) := by
            intro h
            obtain ⟨p1520, p1521, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn136 hn137 hn138 hn139]
          show v0 = (op (op (op v1 (op (node v0 v0) (node v1 (node v2 v1)))) v1) v1)
          have hn140 : ¬ c1 (node v0 v0) (node v1 (node v2 v1)) := by
            intro h
            obtain ⟨p1522, p1523, p1524, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn141 : ¬ c2 (node v0 v0) (node v1 (node v2 v1)) := by
            intro h
            obtain ⟨p1525, p1526, p1527, p1528, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn142 : ¬ c3 (node v0 v0) (node v1 (node v2 v1)) := by
            intro h
            obtain ⟨p1529, p1530, p1531, p1532, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn143 : ¬ c4 (node v0 v0) (node v1 (node v2 v1)) := by
            intro h
            obtain ⟨p1533, p1534, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn140 hn141 hn142 hn143]
          show v0 = (op (op (op v1 (node (node v0 v0) (node v1 (node v2 v1)))) v1) v1)
          have hn144 : ¬ c1 v1 (node (node v0 v0) (node v1 (node v2 v1))) := by
            intro h
            obtain ⟨p1535, p1536, p1537, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn145 : ¬ c2 v1 (node (node v0 v0) (node v1 (node v2 v1))) := by
            intro h
            obtain ⟨p1538, p1539, p1540, p1541, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn146 : ¬ c3 v1 (node (node v0 v0) (node v1 (node v2 v1))) := by
            intro h
            obtain ⟨p1542, p1543, p1544, p1545, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn147 : ¬ c4 v1 (node (node v0 v0) (node v1 (node v2 v1))) := by
            intro h
            obtain ⟨p1546, p1547, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn144 hn145 hn146 hn147]
          show v0 = (op (op (node v1 (node (node v0 v0) (node v1 (node v2 v1)))) v1) v1)
          have hn148 : ¬ c1 (node v1 (node (node v0 v0) (node v1 (node v2 v1)))) v1 := by
            intro h
            obtain ⟨p1548, p1549, p1550, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn149 : ¬ c2 (node v1 (node (node v0 v0) (node v1 (node v2 v1)))) v1 := by
            intro h
            obtain ⟨p1551, p1552, p1553, p1554, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn150 : ¬ c3 (node v1 (node (node v0 v0) (node v1 (node v2 v1)))) v1 := by
            intro h
            obtain ⟨p1555, p1556, p1557, p1558, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn151 : ¬ c4 (node v1 (node (node v0 v0) (node v1 (node v2 v1)))) v1 := by
            intro h
            obtain ⟨p1559, p1560, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn148 hn149 hn150 hn151]
          show v0 = (op (node (node v1 (node (node v0 v0) (node v1 (node v2 v1)))) v1) v1)
          have hy152 : c1 (node (node v1 (node (node v0 v0) (node v1 (node v2 v1)))) v1) v1 := c1_intro v1 v0 (node v1 (node v2 v1))
          rw [op_c1 hy152]
          show v0 = v0
          rfl

end MDLab.TermModel.A45cbb234fa

#print axioms MDLab.TermModel.A45cbb234fa.law
