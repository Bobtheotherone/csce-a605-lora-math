/-!
# A term model for  x = ((y*((x*x)*(y*(w*z))))*y)*y  (4 rules)

Written by p8/leanmodel9.py from the exact completion (p8/kb9.py) of the law.  Carrier: all binary trees;
product: the first rule whose left side the pair matches, else the node.  Core Lean 4, no imports.
-/

namespace MDLab.TermModel.A281c221bcf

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

theorem law (v0 v1 v2 v3 : Tr) : v0 = (op (op (op v1 (op (op v0 v0) (op v1 (op v2 v3)))) v1) v1) := by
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
  show v0 = (op (op (op v1 (op (node v0 v0) (op v1 (op v2 v3)))) v1) v1)
  by_cases hm5 : c1 v2 v3
  · obtain ⟨p1013, p1014, p1015, ea5, eb5⟩ := c1_elim hm5
    have e5_0 : (node (node v3 (node (node p1014 p1014) p1015)) v3) = v2 := by grind
    subst e5_0
    have e5_1 : v3 = p1013 := by grind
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
  · by_cases hm82 : c2 v2 v3
    · obtain ⟨p1303, p1304, p1305, p1306, ea82, eb82⟩ := c2_elim hm82
      have e82_0 : (node p1303 (node p1304 (node (node p1305 p1305) (node (node p1303 p1303) (node (node p1304 p1304) p1306))))) = v2 := by grind
      subst e82_0
      have e82_1 : (node p1304 (node (node p1305 p1305) (node (node p1303 p1303) (node (node p1304 p1304) p1306)))) = v3 := by grind
      subst e82_1
      rw [op_c2 hm5 hm82]
      show v0 = (op (op (op v1 (op (node v0 v0) (op v1 p1305))) v1) v1)
      by_cases hm83 : c1 v1 p1305
      · obtain ⟨p1314, p1315, p1316, ea83, eb83⟩ := c1_elim hm83
        have e83_0 : (node (node p1305 (node (node p1315 p1315) p1316)) p1305) = v1 := by grind
        subst e83_0
        have e83_1 : p1305 = p1314 := by grind
        subst e83_1
        rw [op_c1 hm83]
        show v0 = (op (op (op (node (node p1305 (node (node p1315 p1315) p1316)) p1305) (op (node v0 v0) p1315)) (node (node p1305 (node (node p1315 p1315) p1316)) p1305)) (node (node p1305 (node (node p1315 p1315) p1316)) p1305))
        have hn84 : ¬ c1 (node v0 v0) p1315 := by
          intro h
          obtain ⟨p1323, p1324, p1325, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn85 : ¬ c2 (node v0 v0) p1315 := by
          intro h
          obtain ⟨p1326, p1327, p1328, p1329, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn86 : ¬ c3 (node v0 v0) p1315 := by
          intro h
          obtain ⟨p1330, p1331, p1332, p1333, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn87 : ¬ c4 (node v0 v0) p1315 := by
          intro h
          obtain ⟨p1334, p1335, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn84 hn85 hn86 hn87]
        show v0 = (op (op (op (node (node p1305 (node (node p1315 p1315) p1316)) p1305) (node (node v0 v0) p1315)) (node (node p1305 (node (node p1315 p1315) p1316)) p1305)) (node (node p1305 (node (node p1315 p1315) p1316)) p1305))
        by_cases hm88 : c1 (node (node p1305 (node (node p1315 p1315) p1316)) p1305) (node (node v0 v0) p1315)
        · obtain ⟨p1336, p1337, p1338, ea88, eb88⟩ := c1_elim hm88
          have e88_0 : (node (node v0 v0) p1315) = p1305 := by grind
          subst e88_0
          have e88_1 : (node (node v0 v0) p1315) = p1336 := by grind
          subst e88_1
          have e88_2 : p1315 = p1337 := by grind
          subst e88_2
          have e88_3 : p1316 = p1338 := by grind
          subst e88_3
          rw [op_c1 hm88]
          show v0 = (op (op p1315 (node (node (node (node v0 v0) p1315) (node (node p1315 p1315) p1316)) (node (node v0 v0) p1315))) (node (node (node (node v0 v0) p1315) (node (node p1315 p1315) p1316)) (node (node v0 v0) p1315)))
          have hn89 : ¬ c1 p1315 (node (node (node (node v0 v0) p1315) (node (node p1315 p1315) p1316)) (node (node v0 v0) p1315)) := by
            intro h
            obtain ⟨p1345, p1346, p1347, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn90 : ¬ c2 p1315 (node (node (node (node v0 v0) p1315) (node (node p1315 p1315) p1316)) (node (node v0 v0) p1315)) := by
            intro h
            obtain ⟨p1348, p1349, p1350, p1351, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn91 : ¬ c3 p1315 (node (node (node (node v0 v0) p1315) (node (node p1315 p1315) p1316)) (node (node v0 v0) p1315)) := by
            intro h
            obtain ⟨p1352, p1353, p1354, p1355, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn92 : ¬ c4 p1315 (node (node (node (node v0 v0) p1315) (node (node p1315 p1315) p1316)) (node (node v0 v0) p1315)) := by
            intro h
            obtain ⟨p1356, p1357, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn89 hn90 hn91 hn92]
          show v0 = (op (node p1315 (node (node (node (node v0 v0) p1315) (node (node p1315 p1315) p1316)) (node (node v0 v0) p1315))) (node (node (node (node v0 v0) p1315) (node (node p1315 p1315) p1316)) (node (node v0 v0) p1315)))
          have hn93 : ¬ c1 (node p1315 (node (node (node (node v0 v0) p1315) (node (node p1315 p1315) p1316)) (node (node v0 v0) p1315))) (node (node (node (node v0 v0) p1315) (node (node p1315 p1315) p1316)) (node (node v0 v0) p1315)) := by
            intro h
            obtain ⟨p1358, p1359, p1360, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn94 : ¬ c2 (node p1315 (node (node (node (node v0 v0) p1315) (node (node p1315 p1315) p1316)) (node (node v0 v0) p1315))) (node (node (node (node v0 v0) p1315) (node (node p1315 p1315) p1316)) (node (node v0 v0) p1315)) := by
            intro h
            obtain ⟨p1361, p1362, p1363, p1364, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hy95 : c3 (node p1315 (node (node (node (node v0 v0) p1315) (node (node p1315 p1315) p1316)) (node (node v0 v0) p1315))) (node (node (node (node v0 v0) p1315) (node (node p1315 p1315) p1316)) (node (node v0 v0) p1315)) := c3_intro p1315 v0 p1315 p1316
          rw [op_c3 hn93 hn94 hy95]
          show v0 = v0
          rfl
        · have hn96 : ¬ c2 (node (node p1305 (node (node p1315 p1315) p1316)) p1305) (node (node v0 v0) p1315) := by
            intro h
            obtain ⟨p1369, p1370, p1371, p1372, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn97 : ¬ c3 (node (node p1305 (node (node p1315 p1315) p1316)) p1305) (node (node v0 v0) p1315) := by
            intro h
            obtain ⟨p1373, p1374, p1375, p1376, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn98 : ¬ c4 (node (node p1305 (node (node p1315 p1315) p1316)) p1305) (node (node v0 v0) p1315) := by
            intro h
            obtain ⟨p1377, p1378, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hm88 hn96 hn97 hn98]
          show v0 = (op (op (node (node (node p1305 (node (node p1315 p1315) p1316)) p1305) (node (node v0 v0) p1315)) (node (node p1305 (node (node p1315 p1315) p1316)) p1305)) (node (node p1305 (node (node p1315 p1315) p1316)) p1305))
          have hn99 : ¬ c1 (node (node (node p1305 (node (node p1315 p1315) p1316)) p1305) (node (node v0 v0) p1315)) (node (node p1305 (node (node p1315 p1315) p1316)) p1305) := by
            intro h
            obtain ⟨p1379, p1380, p1381, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn100 : ¬ c2 (node (node (node p1305 (node (node p1315 p1315) p1316)) p1305) (node (node v0 v0) p1315)) (node (node p1305 (node (node p1315 p1315) p1316)) p1305) := by
            intro h
            obtain ⟨p1382, p1383, p1384, p1385, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn101 : ¬ c3 (node (node (node p1305 (node (node p1315 p1315) p1316)) p1305) (node (node v0 v0) p1315)) (node (node p1305 (node (node p1315 p1315) p1316)) p1305) := by
            intro h
            obtain ⟨p1386, p1387, p1388, p1389, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn102 : ¬ c4 (node (node (node p1305 (node (node p1315 p1315) p1316)) p1305) (node (node v0 v0) p1315)) (node (node p1305 (node (node p1315 p1315) p1316)) p1305) := by
            intro h
            obtain ⟨p1390, p1391, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn99 hn100 hn101 hn102]
          show v0 = (op (node (node (node (node p1305 (node (node p1315 p1315) p1316)) p1305) (node (node v0 v0) p1315)) (node (node p1305 (node (node p1315 p1315) p1316)) p1305)) (node (node p1305 (node (node p1315 p1315) p1316)) p1305))
          have hy103 : c1 (node (node (node (node p1305 (node (node p1315 p1315) p1316)) p1305) (node (node v0 v0) p1315)) (node (node p1305 (node (node p1315 p1315) p1316)) p1305)) (node (node p1305 (node (node p1315 p1315) p1316)) p1305) := c1_intro (node (node p1305 (node (node p1315 p1315) p1316)) p1305) v0 p1315
          rw [op_c1 hy103]
          show v0 = v0
          rfl
      · by_cases hm104 : c2 v1 p1305
        · obtain ⟨p1395, p1396, p1397, p1398, ea104, eb104⟩ := c2_elim hm104
          have e104_0 : (node p1395 (node p1396 (node (node p1397 p1397) (node (node p1395 p1395) (node (node p1396 p1396) p1398))))) = v1 := by grind
          subst e104_0
          have e104_1 : (node p1396 (node (node p1397 p1397) (node (node p1395 p1395) (node (node p1396 p1396) p1398)))) = p1305 := by grind
          subst e104_1
          rw [op_c2 hm83 hm104]
          show v0 = (op (op (op (node p1395 (node p1396 (node (node p1397 p1397) (node (node p1395 p1395) (node (node p1396 p1396) p1398))))) (op (node v0 v0) p1397)) (node p1395 (node p1396 (node (node p1397 p1397) (node (node p1395 p1395) (node (node p1396 p1396) p1398)))))) (node p1395 (node p1396 (node (node p1397 p1397) (node (node p1395 p1395) (node (node p1396 p1396) p1398))))))
          have hn105 : ¬ c1 (node v0 v0) p1397 := by
            intro h
            obtain ⟨p1409, p1410, p1411, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn106 : ¬ c2 (node v0 v0) p1397 := by
            intro h
            obtain ⟨p1412, p1413, p1414, p1415, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn107 : ¬ c3 (node v0 v0) p1397 := by
            intro h
            obtain ⟨p1416, p1417, p1418, p1419, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn108 : ¬ c4 (node v0 v0) p1397 := by
            intro h
            obtain ⟨p1420, p1421, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn105 hn106 hn107 hn108]
          show v0 = (op (op (op (node p1395 (node p1396 (node (node p1397 p1397) (node (node p1395 p1395) (node (node p1396 p1396) p1398))))) (node (node v0 v0) p1397)) (node p1395 (node p1396 (node (node p1397 p1397) (node (node p1395 p1395) (node (node p1396 p1396) p1398)))))) (node p1395 (node p1396 (node (node p1397 p1397) (node (node p1395 p1395) (node (node p1396 p1396) p1398))))))
          have hn109 : ¬ c1 (node p1395 (node p1396 (node (node p1397 p1397) (node (node p1395 p1395) (node (node p1396 p1396) p1398))))) (node (node v0 v0) p1397) := by
            intro h
            obtain ⟨p1422, p1423, p1424, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn110 : ¬ c2 (node p1395 (node p1396 (node (node p1397 p1397) (node (node p1395 p1395) (node (node p1396 p1396) p1398))))) (node (node v0 v0) p1397) := by
            intro h
            obtain ⟨p1425, p1426, p1427, p1428, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn111 : ¬ c3 (node p1395 (node p1396 (node (node p1397 p1397) (node (node p1395 p1395) (node (node p1396 p1396) p1398))))) (node (node v0 v0) p1397) := by
            intro h
            obtain ⟨p1429, p1430, p1431, p1432, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn112 : ¬ c4 (node p1395 (node p1396 (node (node p1397 p1397) (node (node p1395 p1395) (node (node p1396 p1396) p1398))))) (node (node v0 v0) p1397) := by
            intro h
            obtain ⟨p1433, p1434, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn109 hn110 hn111 hn112]
          show v0 = (op (op (node (node p1395 (node p1396 (node (node p1397 p1397) (node (node p1395 p1395) (node (node p1396 p1396) p1398))))) (node (node v0 v0) p1397)) (node p1395 (node p1396 (node (node p1397 p1397) (node (node p1395 p1395) (node (node p1396 p1396) p1398)))))) (node p1395 (node p1396 (node (node p1397 p1397) (node (node p1395 p1395) (node (node p1396 p1396) p1398))))))
          have hn113 : ¬ c1 (node (node p1395 (node p1396 (node (node p1397 p1397) (node (node p1395 p1395) (node (node p1396 p1396) p1398))))) (node (node v0 v0) p1397)) (node p1395 (node p1396 (node (node p1397 p1397) (node (node p1395 p1395) (node (node p1396 p1396) p1398))))) := by
            intro h
            obtain ⟨p1435, p1436, p1437, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn114 : ¬ c2 (node (node p1395 (node p1396 (node (node p1397 p1397) (node (node p1395 p1395) (node (node p1396 p1396) p1398))))) (node (node v0 v0) p1397)) (node p1395 (node p1396 (node (node p1397 p1397) (node (node p1395 p1395) (node (node p1396 p1396) p1398))))) := by
            intro h
            obtain ⟨p1438, p1439, p1440, p1441, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn115 : ¬ c3 (node (node p1395 (node p1396 (node (node p1397 p1397) (node (node p1395 p1395) (node (node p1396 p1396) p1398))))) (node (node v0 v0) p1397)) (node p1395 (node p1396 (node (node p1397 p1397) (node (node p1395 p1395) (node (node p1396 p1396) p1398))))) := by
            intro h
            obtain ⟨p1442, p1443, p1444, p1445, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn116 : ¬ c4 (node (node p1395 (node p1396 (node (node p1397 p1397) (node (node p1395 p1395) (node (node p1396 p1396) p1398))))) (node (node v0 v0) p1397)) (node p1395 (node p1396 (node (node p1397 p1397) (node (node p1395 p1395) (node (node p1396 p1396) p1398))))) := by
            intro h
            obtain ⟨p1446, p1447, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn113 hn114 hn115 hn116]
          show v0 = (op (node (node (node p1395 (node p1396 (node (node p1397 p1397) (node (node p1395 p1395) (node (node p1396 p1396) p1398))))) (node (node v0 v0) p1397)) (node p1395 (node p1396 (node (node p1397 p1397) (node (node p1395 p1395) (node (node p1396 p1396) p1398)))))) (node p1395 (node p1396 (node (node p1397 p1397) (node (node p1395 p1395) (node (node p1396 p1396) p1398))))))
          have hy117 : c1 (node (node (node p1395 (node p1396 (node (node p1397 p1397) (node (node p1395 p1395) (node (node p1396 p1396) p1398))))) (node (node v0 v0) p1397)) (node p1395 (node p1396 (node (node p1397 p1397) (node (node p1395 p1395) (node (node p1396 p1396) p1398)))))) (node p1395 (node p1396 (node (node p1397 p1397) (node (node p1395 p1395) (node (node p1396 p1396) p1398))))) := c1_intro (node p1395 (node p1396 (node (node p1397 p1397) (node (node p1395 p1395) (node (node p1396 p1396) p1398))))) v0 p1397
          rw [op_c1 hy117]
          show v0 = v0
          rfl
        · by_cases hm118 : c3 v1 p1305
          · obtain ⟨p1451, p1452, p1453, p1454, ea118, eb118⟩ := c3_elim hm118
            have e118_0 : (node p1451 (node (node (node (node p1452 p1452) p1453) (node (node p1451 p1451) p1454)) (node (node p1452 p1452) p1453))) = v1 := by grind
            subst e118_0
            have e118_1 : (node (node (node (node p1452 p1452) p1453) (node (node p1451 p1451) p1454)) (node (node p1452 p1452) p1453)) = p1305 := by grind
            subst e118_1
            rw [op_c3 hm83 hm104 hm118]
            show v0 = (op (op (op (node p1451 (node (node (node (node p1452 p1452) p1453) (node (node p1451 p1451) p1454)) (node (node p1452 p1452) p1453))) (op (node v0 v0) p1452)) (node p1451 (node (node (node (node p1452 p1452) p1453) (node (node p1451 p1451) p1454)) (node (node p1452 p1452) p1453)))) (node p1451 (node (node (node (node p1452 p1452) p1453) (node (node p1451 p1451) p1454)) (node (node p1452 p1452) p1453))))
            have hn119 : ¬ c1 (node v0 v0) p1452 := by
              intro h
              obtain ⟨p1469, p1470, p1471, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn120 : ¬ c2 (node v0 v0) p1452 := by
              intro h
              obtain ⟨p1472, p1473, p1474, p1475, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn121 : ¬ c3 (node v0 v0) p1452 := by
              intro h
              obtain ⟨p1476, p1477, p1478, p1479, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn122 : ¬ c4 (node v0 v0) p1452 := by
              intro h
              obtain ⟨p1480, p1481, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn119 hn120 hn121 hn122]
            show v0 = (op (op (op (node p1451 (node (node (node (node p1452 p1452) p1453) (node (node p1451 p1451) p1454)) (node (node p1452 p1452) p1453))) (node (node v0 v0) p1452)) (node p1451 (node (node (node (node p1452 p1452) p1453) (node (node p1451 p1451) p1454)) (node (node p1452 p1452) p1453)))) (node p1451 (node (node (node (node p1452 p1452) p1453) (node (node p1451 p1451) p1454)) (node (node p1452 p1452) p1453))))
            have hn123 : ¬ c1 (node p1451 (node (node (node (node p1452 p1452) p1453) (node (node p1451 p1451) p1454)) (node (node p1452 p1452) p1453))) (node (node v0 v0) p1452) := by
              intro h
              obtain ⟨p1482, p1483, p1484, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn124 : ¬ c2 (node p1451 (node (node (node (node p1452 p1452) p1453) (node (node p1451 p1451) p1454)) (node (node p1452 p1452) p1453))) (node (node v0 v0) p1452) := by
              intro h
              obtain ⟨p1485, p1486, p1487, p1488, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn125 : ¬ c3 (node p1451 (node (node (node (node p1452 p1452) p1453) (node (node p1451 p1451) p1454)) (node (node p1452 p1452) p1453))) (node (node v0 v0) p1452) := by
              intro h
              obtain ⟨p1489, p1490, p1491, p1492, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn126 : ¬ c4 (node p1451 (node (node (node (node p1452 p1452) p1453) (node (node p1451 p1451) p1454)) (node (node p1452 p1452) p1453))) (node (node v0 v0) p1452) := by
              intro h
              obtain ⟨p1493, p1494, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn123 hn124 hn125 hn126]
            show v0 = (op (op (node (node p1451 (node (node (node (node p1452 p1452) p1453) (node (node p1451 p1451) p1454)) (node (node p1452 p1452) p1453))) (node (node v0 v0) p1452)) (node p1451 (node (node (node (node p1452 p1452) p1453) (node (node p1451 p1451) p1454)) (node (node p1452 p1452) p1453)))) (node p1451 (node (node (node (node p1452 p1452) p1453) (node (node p1451 p1451) p1454)) (node (node p1452 p1452) p1453))))
            have hn127 : ¬ c1 (node (node p1451 (node (node (node (node p1452 p1452) p1453) (node (node p1451 p1451) p1454)) (node (node p1452 p1452) p1453))) (node (node v0 v0) p1452)) (node p1451 (node (node (node (node p1452 p1452) p1453) (node (node p1451 p1451) p1454)) (node (node p1452 p1452) p1453))) := by
              intro h
              obtain ⟨p1495, p1496, p1497, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn128 : ¬ c2 (node (node p1451 (node (node (node (node p1452 p1452) p1453) (node (node p1451 p1451) p1454)) (node (node p1452 p1452) p1453))) (node (node v0 v0) p1452)) (node p1451 (node (node (node (node p1452 p1452) p1453) (node (node p1451 p1451) p1454)) (node (node p1452 p1452) p1453))) := by
              intro h
              obtain ⟨p1498, p1499, p1500, p1501, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn129 : ¬ c3 (node (node p1451 (node (node (node (node p1452 p1452) p1453) (node (node p1451 p1451) p1454)) (node (node p1452 p1452) p1453))) (node (node v0 v0) p1452)) (node p1451 (node (node (node (node p1452 p1452) p1453) (node (node p1451 p1451) p1454)) (node (node p1452 p1452) p1453))) := by
              intro h
              obtain ⟨p1502, p1503, p1504, p1505, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn130 : ¬ c4 (node (node p1451 (node (node (node (node p1452 p1452) p1453) (node (node p1451 p1451) p1454)) (node (node p1452 p1452) p1453))) (node (node v0 v0) p1452)) (node p1451 (node (node (node (node p1452 p1452) p1453) (node (node p1451 p1451) p1454)) (node (node p1452 p1452) p1453))) := by
              intro h
              obtain ⟨p1506, p1507, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn127 hn128 hn129 hn130]
            show v0 = (op (node (node (node p1451 (node (node (node (node p1452 p1452) p1453) (node (node p1451 p1451) p1454)) (node (node p1452 p1452) p1453))) (node (node v0 v0) p1452)) (node p1451 (node (node (node (node p1452 p1452) p1453) (node (node p1451 p1451) p1454)) (node (node p1452 p1452) p1453)))) (node p1451 (node (node (node (node p1452 p1452) p1453) (node (node p1451 p1451) p1454)) (node (node p1452 p1452) p1453))))
            have hy131 : c1 (node (node (node p1451 (node (node (node (node p1452 p1452) p1453) (node (node p1451 p1451) p1454)) (node (node p1452 p1452) p1453))) (node (node v0 v0) p1452)) (node p1451 (node (node (node (node p1452 p1452) p1453) (node (node p1451 p1451) p1454)) (node (node p1452 p1452) p1453)))) (node p1451 (node (node (node (node p1452 p1452) p1453) (node (node p1451 p1451) p1454)) (node (node p1452 p1452) p1453))) := c1_intro (node p1451 (node (node (node (node p1452 p1452) p1453) (node (node p1451 p1451) p1454)) (node (node p1452 p1452) p1453))) v0 p1452
            rw [op_c1 hy131]
            show v0 = v0
            rfl
          · by_cases hm132 : c4 v1 p1305
            · obtain ⟨p1511, p1512, ea132, eb132⟩ := c4_elim hm132
              have e132_0 : (node p1511 (node p1511 (node (node (node (node p1511 p1511) p1512) (node (node p1511 p1511) p1512)) (node (node p1511 p1511) p1512)))) = v1 := by grind
              subst e132_0
              have e132_1 : (node p1511 (node (node (node (node p1511 p1511) p1512) (node (node p1511 p1511) p1512)) (node (node p1511 p1511) p1512))) = p1305 := by grind
              subst e132_1
              rw [op_c4 hm83 hm104 hm118 hm132]
              show v0 = (op (op (op (node p1511 (node p1511 (node (node (node (node p1511 p1511) p1512) (node (node p1511 p1511) p1512)) (node (node p1511 p1511) p1512)))) (op (node v0 v0) (node (node p1511 p1511) p1512))) (node p1511 (node p1511 (node (node (node (node p1511 p1511) p1512) (node (node p1511 p1511) p1512)) (node (node p1511 p1511) p1512))))) (node p1511 (node p1511 (node (node (node (node p1511 p1511) p1512) (node (node p1511 p1511) p1512)) (node (node p1511 p1511) p1512)))))
              have hn133 : ¬ c1 (node v0 v0) (node (node p1511 p1511) p1512) := by
                intro h
                obtain ⟨p1529, p1530, p1531, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn134 : ¬ c2 (node v0 v0) (node (node p1511 p1511) p1512) := by
                intro h
                obtain ⟨p1532, p1533, p1534, p1535, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn135 : ¬ c3 (node v0 v0) (node (node p1511 p1511) p1512) := by
                intro h
                obtain ⟨p1536, p1537, p1538, p1539, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn136 : ¬ c4 (node v0 v0) (node (node p1511 p1511) p1512) := by
                intro h
                obtain ⟨p1540, p1541, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn133 hn134 hn135 hn136]
              show v0 = (op (op (op (node p1511 (node p1511 (node (node (node (node p1511 p1511) p1512) (node (node p1511 p1511) p1512)) (node (node p1511 p1511) p1512)))) (node (node v0 v0) (node (node p1511 p1511) p1512))) (node p1511 (node p1511 (node (node (node (node p1511 p1511) p1512) (node (node p1511 p1511) p1512)) (node (node p1511 p1511) p1512))))) (node p1511 (node p1511 (node (node (node (node p1511 p1511) p1512) (node (node p1511 p1511) p1512)) (node (node p1511 p1511) p1512)))))
              have hn137 : ¬ c1 (node p1511 (node p1511 (node (node (node (node p1511 p1511) p1512) (node (node p1511 p1511) p1512)) (node (node p1511 p1511) p1512)))) (node (node v0 v0) (node (node p1511 p1511) p1512)) := by
                intro h
                obtain ⟨p1542, p1543, p1544, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn138 : ¬ c2 (node p1511 (node p1511 (node (node (node (node p1511 p1511) p1512) (node (node p1511 p1511) p1512)) (node (node p1511 p1511) p1512)))) (node (node v0 v0) (node (node p1511 p1511) p1512)) := by
                intro h
                obtain ⟨p1545, p1546, p1547, p1548, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn139 : ¬ c3 (node p1511 (node p1511 (node (node (node (node p1511 p1511) p1512) (node (node p1511 p1511) p1512)) (node (node p1511 p1511) p1512)))) (node (node v0 v0) (node (node p1511 p1511) p1512)) := by
                intro h
                obtain ⟨p1549, p1550, p1551, p1552, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn140 : ¬ c4 (node p1511 (node p1511 (node (node (node (node p1511 p1511) p1512) (node (node p1511 p1511) p1512)) (node (node p1511 p1511) p1512)))) (node (node v0 v0) (node (node p1511 p1511) p1512)) := by
                intro h
                obtain ⟨p1553, p1554, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn137 hn138 hn139 hn140]
              show v0 = (op (op (node (node p1511 (node p1511 (node (node (node (node p1511 p1511) p1512) (node (node p1511 p1511) p1512)) (node (node p1511 p1511) p1512)))) (node (node v0 v0) (node (node p1511 p1511) p1512))) (node p1511 (node p1511 (node (node (node (node p1511 p1511) p1512) (node (node p1511 p1511) p1512)) (node (node p1511 p1511) p1512))))) (node p1511 (node p1511 (node (node (node (node p1511 p1511) p1512) (node (node p1511 p1511) p1512)) (node (node p1511 p1511) p1512)))))
              have hn141 : ¬ c1 (node (node p1511 (node p1511 (node (node (node (node p1511 p1511) p1512) (node (node p1511 p1511) p1512)) (node (node p1511 p1511) p1512)))) (node (node v0 v0) (node (node p1511 p1511) p1512))) (node p1511 (node p1511 (node (node (node (node p1511 p1511) p1512) (node (node p1511 p1511) p1512)) (node (node p1511 p1511) p1512)))) := by
                intro h
                obtain ⟨p1555, p1556, p1557, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn142 : ¬ c2 (node (node p1511 (node p1511 (node (node (node (node p1511 p1511) p1512) (node (node p1511 p1511) p1512)) (node (node p1511 p1511) p1512)))) (node (node v0 v0) (node (node p1511 p1511) p1512))) (node p1511 (node p1511 (node (node (node (node p1511 p1511) p1512) (node (node p1511 p1511) p1512)) (node (node p1511 p1511) p1512)))) := by
                intro h
                obtain ⟨p1558, p1559, p1560, p1561, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn143 : ¬ c3 (node (node p1511 (node p1511 (node (node (node (node p1511 p1511) p1512) (node (node p1511 p1511) p1512)) (node (node p1511 p1511) p1512)))) (node (node v0 v0) (node (node p1511 p1511) p1512))) (node p1511 (node p1511 (node (node (node (node p1511 p1511) p1512) (node (node p1511 p1511) p1512)) (node (node p1511 p1511) p1512)))) := by
                intro h
                obtain ⟨p1562, p1563, p1564, p1565, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn144 : ¬ c4 (node (node p1511 (node p1511 (node (node (node (node p1511 p1511) p1512) (node (node p1511 p1511) p1512)) (node (node p1511 p1511) p1512)))) (node (node v0 v0) (node (node p1511 p1511) p1512))) (node p1511 (node p1511 (node (node (node (node p1511 p1511) p1512) (node (node p1511 p1511) p1512)) (node (node p1511 p1511) p1512)))) := by
                intro h
                obtain ⟨p1566, p1567, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn141 hn142 hn143 hn144]
              show v0 = (op (node (node (node p1511 (node p1511 (node (node (node (node p1511 p1511) p1512) (node (node p1511 p1511) p1512)) (node (node p1511 p1511) p1512)))) (node (node v0 v0) (node (node p1511 p1511) p1512))) (node p1511 (node p1511 (node (node (node (node p1511 p1511) p1512) (node (node p1511 p1511) p1512)) (node (node p1511 p1511) p1512))))) (node p1511 (node p1511 (node (node (node (node p1511 p1511) p1512) (node (node p1511 p1511) p1512)) (node (node p1511 p1511) p1512)))))
              have hy145 : c1 (node (node (node p1511 (node p1511 (node (node (node (node p1511 p1511) p1512) (node (node p1511 p1511) p1512)) (node (node p1511 p1511) p1512)))) (node (node v0 v0) (node (node p1511 p1511) p1512))) (node p1511 (node p1511 (node (node (node (node p1511 p1511) p1512) (node (node p1511 p1511) p1512)) (node (node p1511 p1511) p1512))))) (node p1511 (node p1511 (node (node (node (node p1511 p1511) p1512) (node (node p1511 p1511) p1512)) (node (node p1511 p1511) p1512)))) := c1_intro (node p1511 (node p1511 (node (node (node (node p1511 p1511) p1512) (node (node p1511 p1511) p1512)) (node (node p1511 p1511) p1512)))) v0 (node (node p1511 p1511) p1512)
              rw [op_c1 hy145]
              show v0 = v0
              rfl
            · rw [op_free hm83 hm104 hm118 hm132]
              show v0 = (op (op (op v1 (op (node v0 v0) (node v1 p1305))) v1) v1)
              have hn146 : ¬ c1 (node v0 v0) (node v1 p1305) := by
                intro h
                obtain ⟨p1571, p1572, p1573, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn147 : ¬ c2 (node v0 v0) (node v1 p1305) := by
                intro h
                obtain ⟨p1574, p1575, p1576, p1577, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn148 : ¬ c3 (node v0 v0) (node v1 p1305) := by
                intro h
                obtain ⟨p1578, p1579, p1580, p1581, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn149 : ¬ c4 (node v0 v0) (node v1 p1305) := by
                intro h
                obtain ⟨p1582, p1583, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn146 hn147 hn148 hn149]
              show v0 = (op (op (op v1 (node (node v0 v0) (node v1 p1305))) v1) v1)
              have hn150 : ¬ c1 v1 (node (node v0 v0) (node v1 p1305)) := by
                intro h
                obtain ⟨p1584, p1585, p1586, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn151 : ¬ c2 v1 (node (node v0 v0) (node v1 p1305)) := by
                intro h
                obtain ⟨p1587, p1588, p1589, p1590, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn152 : ¬ c3 v1 (node (node v0 v0) (node v1 p1305)) := by
                intro h
                obtain ⟨p1591, p1592, p1593, p1594, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn153 : ¬ c4 v1 (node (node v0 v0) (node v1 p1305)) := by
                intro h
                obtain ⟨p1595, p1596, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn150 hn151 hn152 hn153]
              show v0 = (op (op (node v1 (node (node v0 v0) (node v1 p1305))) v1) v1)
              have hn154 : ¬ c1 (node v1 (node (node v0 v0) (node v1 p1305))) v1 := by
                intro h
                obtain ⟨p1597, p1598, p1599, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn155 : ¬ c2 (node v1 (node (node v0 v0) (node v1 p1305))) v1 := by
                intro h
                obtain ⟨p1600, p1601, p1602, p1603, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn156 : ¬ c3 (node v1 (node (node v0 v0) (node v1 p1305))) v1 := by
                intro h
                obtain ⟨p1604, p1605, p1606, p1607, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn157 : ¬ c4 (node v1 (node (node v0 v0) (node v1 p1305))) v1 := by
                intro h
                obtain ⟨p1608, p1609, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn154 hn155 hn156 hn157]
              show v0 = (op (node (node v1 (node (node v0 v0) (node v1 p1305))) v1) v1)
              have hy158 : c1 (node (node v1 (node (node v0 v0) (node v1 p1305))) v1) v1 := c1_intro v1 v0 (node v1 p1305)
              rw [op_c1 hy158]
              show v0 = v0
              rfl
    · by_cases hm159 : c3 v2 v3
      · obtain ⟨p1613, p1614, p1615, p1616, ea159, eb159⟩ := c3_elim hm159
        have e159_0 : (node p1613 (node (node (node (node p1614 p1614) p1615) (node (node p1613 p1613) p1616)) (node (node p1614 p1614) p1615))) = v2 := by grind
        subst e159_0
        have e159_1 : (node (node (node (node p1614 p1614) p1615) (node (node p1613 p1613) p1616)) (node (node p1614 p1614) p1615)) = v3 := by grind
        subst e159_1
        rw [op_c3 hm5 hm82 hm159]
        show v0 = (op (op (op v1 (op (node v0 v0) (op v1 p1614))) v1) v1)
        by_cases hm160 : c1 v1 p1614
        · obtain ⟨p1628, p1629, p1630, ea160, eb160⟩ := c1_elim hm160
          have e160_0 : (node (node p1614 (node (node p1629 p1629) p1630)) p1614) = v1 := by grind
          subst e160_0
          have e160_1 : p1614 = p1628 := by grind
          subst e160_1
          rw [op_c1 hm160]
          show v0 = (op (op (op (node (node p1614 (node (node p1629 p1629) p1630)) p1614) (op (node v0 v0) p1629)) (node (node p1614 (node (node p1629 p1629) p1630)) p1614)) (node (node p1614 (node (node p1629 p1629) p1630)) p1614))
          have hn161 : ¬ c1 (node v0 v0) p1629 := by
            intro h
            obtain ⟨p1641, p1642, p1643, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn162 : ¬ c2 (node v0 v0) p1629 := by
            intro h
            obtain ⟨p1644, p1645, p1646, p1647, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn163 : ¬ c3 (node v0 v0) p1629 := by
            intro h
            obtain ⟨p1648, p1649, p1650, p1651, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn164 : ¬ c4 (node v0 v0) p1629 := by
            intro h
            obtain ⟨p1652, p1653, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn161 hn162 hn163 hn164]
          show v0 = (op (op (op (node (node p1614 (node (node p1629 p1629) p1630)) p1614) (node (node v0 v0) p1629)) (node (node p1614 (node (node p1629 p1629) p1630)) p1614)) (node (node p1614 (node (node p1629 p1629) p1630)) p1614))
          by_cases hm165 : c1 (node (node p1614 (node (node p1629 p1629) p1630)) p1614) (node (node v0 v0) p1629)
          · obtain ⟨p1654, p1655, p1656, ea165, eb165⟩ := c1_elim hm165
            have e165_0 : (node (node v0 v0) p1629) = p1614 := by grind
            subst e165_0
            have e165_1 : (node (node v0 v0) p1629) = p1654 := by grind
            subst e165_1
            have e165_2 : p1629 = p1655 := by grind
            subst e165_2
            have e165_3 : p1630 = p1656 := by grind
            subst e165_3
            rw [op_c1 hm165]
            show v0 = (op (op p1629 (node (node (node (node v0 v0) p1629) (node (node p1629 p1629) p1630)) (node (node v0 v0) p1629))) (node (node (node (node v0 v0) p1629) (node (node p1629 p1629) p1630)) (node (node v0 v0) p1629)))
            have hn166 : ¬ c1 p1629 (node (node (node (node v0 v0) p1629) (node (node p1629 p1629) p1630)) (node (node v0 v0) p1629)) := by
              intro h
              obtain ⟨p1667, p1668, p1669, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn167 : ¬ c2 p1629 (node (node (node (node v0 v0) p1629) (node (node p1629 p1629) p1630)) (node (node v0 v0) p1629)) := by
              intro h
              obtain ⟨p1670, p1671, p1672, p1673, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn168 : ¬ c3 p1629 (node (node (node (node v0 v0) p1629) (node (node p1629 p1629) p1630)) (node (node v0 v0) p1629)) := by
              intro h
              obtain ⟨p1674, p1675, p1676, p1677, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn169 : ¬ c4 p1629 (node (node (node (node v0 v0) p1629) (node (node p1629 p1629) p1630)) (node (node v0 v0) p1629)) := by
              intro h
              obtain ⟨p1678, p1679, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn166 hn167 hn168 hn169]
            show v0 = (op (node p1629 (node (node (node (node v0 v0) p1629) (node (node p1629 p1629) p1630)) (node (node v0 v0) p1629))) (node (node (node (node v0 v0) p1629) (node (node p1629 p1629) p1630)) (node (node v0 v0) p1629)))
            have hn170 : ¬ c1 (node p1629 (node (node (node (node v0 v0) p1629) (node (node p1629 p1629) p1630)) (node (node v0 v0) p1629))) (node (node (node (node v0 v0) p1629) (node (node p1629 p1629) p1630)) (node (node v0 v0) p1629)) := by
              intro h
              obtain ⟨p1680, p1681, p1682, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn171 : ¬ c2 (node p1629 (node (node (node (node v0 v0) p1629) (node (node p1629 p1629) p1630)) (node (node v0 v0) p1629))) (node (node (node (node v0 v0) p1629) (node (node p1629 p1629) p1630)) (node (node v0 v0) p1629)) := by
              intro h
              obtain ⟨p1683, p1684, p1685, p1686, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hy172 : c3 (node p1629 (node (node (node (node v0 v0) p1629) (node (node p1629 p1629) p1630)) (node (node v0 v0) p1629))) (node (node (node (node v0 v0) p1629) (node (node p1629 p1629) p1630)) (node (node v0 v0) p1629)) := c3_intro p1629 v0 p1629 p1630
            rw [op_c3 hn170 hn171 hy172]
            show v0 = v0
            rfl
          · have hn173 : ¬ c2 (node (node p1614 (node (node p1629 p1629) p1630)) p1614) (node (node v0 v0) p1629) := by
              intro h
              obtain ⟨p1691, p1692, p1693, p1694, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn174 : ¬ c3 (node (node p1614 (node (node p1629 p1629) p1630)) p1614) (node (node v0 v0) p1629) := by
              intro h
              obtain ⟨p1695, p1696, p1697, p1698, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn175 : ¬ c4 (node (node p1614 (node (node p1629 p1629) p1630)) p1614) (node (node v0 v0) p1629) := by
              intro h
              obtain ⟨p1699, p1700, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hm165 hn173 hn174 hn175]
            show v0 = (op (op (node (node (node p1614 (node (node p1629 p1629) p1630)) p1614) (node (node v0 v0) p1629)) (node (node p1614 (node (node p1629 p1629) p1630)) p1614)) (node (node p1614 (node (node p1629 p1629) p1630)) p1614))
            have hn176 : ¬ c1 (node (node (node p1614 (node (node p1629 p1629) p1630)) p1614) (node (node v0 v0) p1629)) (node (node p1614 (node (node p1629 p1629) p1630)) p1614) := by
              intro h
              obtain ⟨p1701, p1702, p1703, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn177 : ¬ c2 (node (node (node p1614 (node (node p1629 p1629) p1630)) p1614) (node (node v0 v0) p1629)) (node (node p1614 (node (node p1629 p1629) p1630)) p1614) := by
              intro h
              obtain ⟨p1704, p1705, p1706, p1707, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn178 : ¬ c3 (node (node (node p1614 (node (node p1629 p1629) p1630)) p1614) (node (node v0 v0) p1629)) (node (node p1614 (node (node p1629 p1629) p1630)) p1614) := by
              intro h
              obtain ⟨p1708, p1709, p1710, p1711, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn179 : ¬ c4 (node (node (node p1614 (node (node p1629 p1629) p1630)) p1614) (node (node v0 v0) p1629)) (node (node p1614 (node (node p1629 p1629) p1630)) p1614) := by
              intro h
              obtain ⟨p1712, p1713, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn176 hn177 hn178 hn179]
            show v0 = (op (node (node (node (node p1614 (node (node p1629 p1629) p1630)) p1614) (node (node v0 v0) p1629)) (node (node p1614 (node (node p1629 p1629) p1630)) p1614)) (node (node p1614 (node (node p1629 p1629) p1630)) p1614))
            have hy180 : c1 (node (node (node (node p1614 (node (node p1629 p1629) p1630)) p1614) (node (node v0 v0) p1629)) (node (node p1614 (node (node p1629 p1629) p1630)) p1614)) (node (node p1614 (node (node p1629 p1629) p1630)) p1614) := c1_intro (node (node p1614 (node (node p1629 p1629) p1630)) p1614) v0 p1629
            rw [op_c1 hy180]
            show v0 = v0
            rfl
        · by_cases hm181 : c2 v1 p1614
          · obtain ⟨p1717, p1718, p1719, p1720, ea181, eb181⟩ := c2_elim hm181
            have e181_0 : (node p1717 (node p1718 (node (node p1719 p1719) (node (node p1717 p1717) (node (node p1718 p1718) p1720))))) = v1 := by grind
            subst e181_0
            have e181_1 : (node p1718 (node (node p1719 p1719) (node (node p1717 p1717) (node (node p1718 p1718) p1720)))) = p1614 := by grind
            subst e181_1
            rw [op_c2 hm160 hm181]
            show v0 = (op (op (op (node p1717 (node p1718 (node (node p1719 p1719) (node (node p1717 p1717) (node (node p1718 p1718) p1720))))) (op (node v0 v0) p1719)) (node p1717 (node p1718 (node (node p1719 p1719) (node (node p1717 p1717) (node (node p1718 p1718) p1720)))))) (node p1717 (node p1718 (node (node p1719 p1719) (node (node p1717 p1717) (node (node p1718 p1718) p1720))))))
            have hn182 : ¬ c1 (node v0 v0) p1719 := by
              intro h
              obtain ⟨p1735, p1736, p1737, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn183 : ¬ c2 (node v0 v0) p1719 := by
              intro h
              obtain ⟨p1738, p1739, p1740, p1741, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn184 : ¬ c3 (node v0 v0) p1719 := by
              intro h
              obtain ⟨p1742, p1743, p1744, p1745, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn185 : ¬ c4 (node v0 v0) p1719 := by
              intro h
              obtain ⟨p1746, p1747, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn182 hn183 hn184 hn185]
            show v0 = (op (op (op (node p1717 (node p1718 (node (node p1719 p1719) (node (node p1717 p1717) (node (node p1718 p1718) p1720))))) (node (node v0 v0) p1719)) (node p1717 (node p1718 (node (node p1719 p1719) (node (node p1717 p1717) (node (node p1718 p1718) p1720)))))) (node p1717 (node p1718 (node (node p1719 p1719) (node (node p1717 p1717) (node (node p1718 p1718) p1720))))))
            have hn186 : ¬ c1 (node p1717 (node p1718 (node (node p1719 p1719) (node (node p1717 p1717) (node (node p1718 p1718) p1720))))) (node (node v0 v0) p1719) := by
              intro h
              obtain ⟨p1748, p1749, p1750, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn187 : ¬ c2 (node p1717 (node p1718 (node (node p1719 p1719) (node (node p1717 p1717) (node (node p1718 p1718) p1720))))) (node (node v0 v0) p1719) := by
              intro h
              obtain ⟨p1751, p1752, p1753, p1754, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn188 : ¬ c3 (node p1717 (node p1718 (node (node p1719 p1719) (node (node p1717 p1717) (node (node p1718 p1718) p1720))))) (node (node v0 v0) p1719) := by
              intro h
              obtain ⟨p1755, p1756, p1757, p1758, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn189 : ¬ c4 (node p1717 (node p1718 (node (node p1719 p1719) (node (node p1717 p1717) (node (node p1718 p1718) p1720))))) (node (node v0 v0) p1719) := by
              intro h
              obtain ⟨p1759, p1760, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn186 hn187 hn188 hn189]
            show v0 = (op (op (node (node p1717 (node p1718 (node (node p1719 p1719) (node (node p1717 p1717) (node (node p1718 p1718) p1720))))) (node (node v0 v0) p1719)) (node p1717 (node p1718 (node (node p1719 p1719) (node (node p1717 p1717) (node (node p1718 p1718) p1720)))))) (node p1717 (node p1718 (node (node p1719 p1719) (node (node p1717 p1717) (node (node p1718 p1718) p1720))))))
            have hn190 : ¬ c1 (node (node p1717 (node p1718 (node (node p1719 p1719) (node (node p1717 p1717) (node (node p1718 p1718) p1720))))) (node (node v0 v0) p1719)) (node p1717 (node p1718 (node (node p1719 p1719) (node (node p1717 p1717) (node (node p1718 p1718) p1720))))) := by
              intro h
              obtain ⟨p1761, p1762, p1763, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn191 : ¬ c2 (node (node p1717 (node p1718 (node (node p1719 p1719) (node (node p1717 p1717) (node (node p1718 p1718) p1720))))) (node (node v0 v0) p1719)) (node p1717 (node p1718 (node (node p1719 p1719) (node (node p1717 p1717) (node (node p1718 p1718) p1720))))) := by
              intro h
              obtain ⟨p1764, p1765, p1766, p1767, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn192 : ¬ c3 (node (node p1717 (node p1718 (node (node p1719 p1719) (node (node p1717 p1717) (node (node p1718 p1718) p1720))))) (node (node v0 v0) p1719)) (node p1717 (node p1718 (node (node p1719 p1719) (node (node p1717 p1717) (node (node p1718 p1718) p1720))))) := by
              intro h
              obtain ⟨p1768, p1769, p1770, p1771, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn193 : ¬ c4 (node (node p1717 (node p1718 (node (node p1719 p1719) (node (node p1717 p1717) (node (node p1718 p1718) p1720))))) (node (node v0 v0) p1719)) (node p1717 (node p1718 (node (node p1719 p1719) (node (node p1717 p1717) (node (node p1718 p1718) p1720))))) := by
              intro h
              obtain ⟨p1772, p1773, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn190 hn191 hn192 hn193]
            show v0 = (op (node (node (node p1717 (node p1718 (node (node p1719 p1719) (node (node p1717 p1717) (node (node p1718 p1718) p1720))))) (node (node v0 v0) p1719)) (node p1717 (node p1718 (node (node p1719 p1719) (node (node p1717 p1717) (node (node p1718 p1718) p1720)))))) (node p1717 (node p1718 (node (node p1719 p1719) (node (node p1717 p1717) (node (node p1718 p1718) p1720))))))
            have hy194 : c1 (node (node (node p1717 (node p1718 (node (node p1719 p1719) (node (node p1717 p1717) (node (node p1718 p1718) p1720))))) (node (node v0 v0) p1719)) (node p1717 (node p1718 (node (node p1719 p1719) (node (node p1717 p1717) (node (node p1718 p1718) p1720)))))) (node p1717 (node p1718 (node (node p1719 p1719) (node (node p1717 p1717) (node (node p1718 p1718) p1720))))) := c1_intro (node p1717 (node p1718 (node (node p1719 p1719) (node (node p1717 p1717) (node (node p1718 p1718) p1720))))) v0 p1719
            rw [op_c1 hy194]
            show v0 = v0
            rfl
          · by_cases hm195 : c3 v1 p1614
            · obtain ⟨p1777, p1778, p1779, p1780, ea195, eb195⟩ := c3_elim hm195
              have e195_0 : (node p1777 (node (node (node (node p1778 p1778) p1779) (node (node p1777 p1777) p1780)) (node (node p1778 p1778) p1779))) = v1 := by grind
              subst e195_0
              have e195_1 : (node (node (node (node p1778 p1778) p1779) (node (node p1777 p1777) p1780)) (node (node p1778 p1778) p1779)) = p1614 := by grind
              subst e195_1
              rw [op_c3 hm160 hm181 hm195]
              show v0 = (op (op (op (node p1777 (node (node (node (node p1778 p1778) p1779) (node (node p1777 p1777) p1780)) (node (node p1778 p1778) p1779))) (op (node v0 v0) p1778)) (node p1777 (node (node (node (node p1778 p1778) p1779) (node (node p1777 p1777) p1780)) (node (node p1778 p1778) p1779)))) (node p1777 (node (node (node (node p1778 p1778) p1779) (node (node p1777 p1777) p1780)) (node (node p1778 p1778) p1779))))
              have hn196 : ¬ c1 (node v0 v0) p1778 := by
                intro h
                obtain ⟨p1799, p1800, p1801, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn197 : ¬ c2 (node v0 v0) p1778 := by
                intro h
                obtain ⟨p1802, p1803, p1804, p1805, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn198 : ¬ c3 (node v0 v0) p1778 := by
                intro h
                obtain ⟨p1806, p1807, p1808, p1809, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn199 : ¬ c4 (node v0 v0) p1778 := by
                intro h
                obtain ⟨p1810, p1811, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn196 hn197 hn198 hn199]
              show v0 = (op (op (op (node p1777 (node (node (node (node p1778 p1778) p1779) (node (node p1777 p1777) p1780)) (node (node p1778 p1778) p1779))) (node (node v0 v0) p1778)) (node p1777 (node (node (node (node p1778 p1778) p1779) (node (node p1777 p1777) p1780)) (node (node p1778 p1778) p1779)))) (node p1777 (node (node (node (node p1778 p1778) p1779) (node (node p1777 p1777) p1780)) (node (node p1778 p1778) p1779))))
              have hn200 : ¬ c1 (node p1777 (node (node (node (node p1778 p1778) p1779) (node (node p1777 p1777) p1780)) (node (node p1778 p1778) p1779))) (node (node v0 v0) p1778) := by
                intro h
                obtain ⟨p1812, p1813, p1814, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn201 : ¬ c2 (node p1777 (node (node (node (node p1778 p1778) p1779) (node (node p1777 p1777) p1780)) (node (node p1778 p1778) p1779))) (node (node v0 v0) p1778) := by
                intro h
                obtain ⟨p1815, p1816, p1817, p1818, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn202 : ¬ c3 (node p1777 (node (node (node (node p1778 p1778) p1779) (node (node p1777 p1777) p1780)) (node (node p1778 p1778) p1779))) (node (node v0 v0) p1778) := by
                intro h
                obtain ⟨p1819, p1820, p1821, p1822, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn203 : ¬ c4 (node p1777 (node (node (node (node p1778 p1778) p1779) (node (node p1777 p1777) p1780)) (node (node p1778 p1778) p1779))) (node (node v0 v0) p1778) := by
                intro h
                obtain ⟨p1823, p1824, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn200 hn201 hn202 hn203]
              show v0 = (op (op (node (node p1777 (node (node (node (node p1778 p1778) p1779) (node (node p1777 p1777) p1780)) (node (node p1778 p1778) p1779))) (node (node v0 v0) p1778)) (node p1777 (node (node (node (node p1778 p1778) p1779) (node (node p1777 p1777) p1780)) (node (node p1778 p1778) p1779)))) (node p1777 (node (node (node (node p1778 p1778) p1779) (node (node p1777 p1777) p1780)) (node (node p1778 p1778) p1779))))
              have hn204 : ¬ c1 (node (node p1777 (node (node (node (node p1778 p1778) p1779) (node (node p1777 p1777) p1780)) (node (node p1778 p1778) p1779))) (node (node v0 v0) p1778)) (node p1777 (node (node (node (node p1778 p1778) p1779) (node (node p1777 p1777) p1780)) (node (node p1778 p1778) p1779))) := by
                intro h
                obtain ⟨p1825, p1826, p1827, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn205 : ¬ c2 (node (node p1777 (node (node (node (node p1778 p1778) p1779) (node (node p1777 p1777) p1780)) (node (node p1778 p1778) p1779))) (node (node v0 v0) p1778)) (node p1777 (node (node (node (node p1778 p1778) p1779) (node (node p1777 p1777) p1780)) (node (node p1778 p1778) p1779))) := by
                intro h
                obtain ⟨p1828, p1829, p1830, p1831, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn206 : ¬ c3 (node (node p1777 (node (node (node (node p1778 p1778) p1779) (node (node p1777 p1777) p1780)) (node (node p1778 p1778) p1779))) (node (node v0 v0) p1778)) (node p1777 (node (node (node (node p1778 p1778) p1779) (node (node p1777 p1777) p1780)) (node (node p1778 p1778) p1779))) := by
                intro h
                obtain ⟨p1832, p1833, p1834, p1835, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn207 : ¬ c4 (node (node p1777 (node (node (node (node p1778 p1778) p1779) (node (node p1777 p1777) p1780)) (node (node p1778 p1778) p1779))) (node (node v0 v0) p1778)) (node p1777 (node (node (node (node p1778 p1778) p1779) (node (node p1777 p1777) p1780)) (node (node p1778 p1778) p1779))) := by
                intro h
                obtain ⟨p1836, p1837, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn204 hn205 hn206 hn207]
              show v0 = (op (node (node (node p1777 (node (node (node (node p1778 p1778) p1779) (node (node p1777 p1777) p1780)) (node (node p1778 p1778) p1779))) (node (node v0 v0) p1778)) (node p1777 (node (node (node (node p1778 p1778) p1779) (node (node p1777 p1777) p1780)) (node (node p1778 p1778) p1779)))) (node p1777 (node (node (node (node p1778 p1778) p1779) (node (node p1777 p1777) p1780)) (node (node p1778 p1778) p1779))))
              have hy208 : c1 (node (node (node p1777 (node (node (node (node p1778 p1778) p1779) (node (node p1777 p1777) p1780)) (node (node p1778 p1778) p1779))) (node (node v0 v0) p1778)) (node p1777 (node (node (node (node p1778 p1778) p1779) (node (node p1777 p1777) p1780)) (node (node p1778 p1778) p1779)))) (node p1777 (node (node (node (node p1778 p1778) p1779) (node (node p1777 p1777) p1780)) (node (node p1778 p1778) p1779))) := c1_intro (node p1777 (node (node (node (node p1778 p1778) p1779) (node (node p1777 p1777) p1780)) (node (node p1778 p1778) p1779))) v0 p1778
              rw [op_c1 hy208]
              show v0 = v0
              rfl
            · by_cases hm209 : c4 v1 p1614
              · obtain ⟨p1841, p1842, ea209, eb209⟩ := c4_elim hm209
                have e209_0 : (node p1841 (node p1841 (node (node (node (node p1841 p1841) p1842) (node (node p1841 p1841) p1842)) (node (node p1841 p1841) p1842)))) = v1 := by grind
                subst e209_0
                have e209_1 : (node p1841 (node (node (node (node p1841 p1841) p1842) (node (node p1841 p1841) p1842)) (node (node p1841 p1841) p1842))) = p1614 := by grind
                subst e209_1
                rw [op_c4 hm160 hm181 hm195 hm209]
                show v0 = (op (op (op (node p1841 (node p1841 (node (node (node (node p1841 p1841) p1842) (node (node p1841 p1841) p1842)) (node (node p1841 p1841) p1842)))) (op (node v0 v0) (node (node p1841 p1841) p1842))) (node p1841 (node p1841 (node (node (node (node p1841 p1841) p1842) (node (node p1841 p1841) p1842)) (node (node p1841 p1841) p1842))))) (node p1841 (node p1841 (node (node (node (node p1841 p1841) p1842) (node (node p1841 p1841) p1842)) (node (node p1841 p1841) p1842)))))
                have hn210 : ¬ c1 (node v0 v0) (node (node p1841 p1841) p1842) := by
                  intro h
                  obtain ⟨p1863, p1864, p1865, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn211 : ¬ c2 (node v0 v0) (node (node p1841 p1841) p1842) := by
                  intro h
                  obtain ⟨p1866, p1867, p1868, p1869, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn212 : ¬ c3 (node v0 v0) (node (node p1841 p1841) p1842) := by
                  intro h
                  obtain ⟨p1870, p1871, p1872, p1873, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn213 : ¬ c4 (node v0 v0) (node (node p1841 p1841) p1842) := by
                  intro h
                  obtain ⟨p1874, p1875, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                rw [op_free hn210 hn211 hn212 hn213]
                show v0 = (op (op (op (node p1841 (node p1841 (node (node (node (node p1841 p1841) p1842) (node (node p1841 p1841) p1842)) (node (node p1841 p1841) p1842)))) (node (node v0 v0) (node (node p1841 p1841) p1842))) (node p1841 (node p1841 (node (node (node (node p1841 p1841) p1842) (node (node p1841 p1841) p1842)) (node (node p1841 p1841) p1842))))) (node p1841 (node p1841 (node (node (node (node p1841 p1841) p1842) (node (node p1841 p1841) p1842)) (node (node p1841 p1841) p1842)))))
                have hn214 : ¬ c1 (node p1841 (node p1841 (node (node (node (node p1841 p1841) p1842) (node (node p1841 p1841) p1842)) (node (node p1841 p1841) p1842)))) (node (node v0 v0) (node (node p1841 p1841) p1842)) := by
                  intro h
                  obtain ⟨p1876, p1877, p1878, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn215 : ¬ c2 (node p1841 (node p1841 (node (node (node (node p1841 p1841) p1842) (node (node p1841 p1841) p1842)) (node (node p1841 p1841) p1842)))) (node (node v0 v0) (node (node p1841 p1841) p1842)) := by
                  intro h
                  obtain ⟨p1879, p1880, p1881, p1882, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn216 : ¬ c3 (node p1841 (node p1841 (node (node (node (node p1841 p1841) p1842) (node (node p1841 p1841) p1842)) (node (node p1841 p1841) p1842)))) (node (node v0 v0) (node (node p1841 p1841) p1842)) := by
                  intro h
                  obtain ⟨p1883, p1884, p1885, p1886, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn217 : ¬ c4 (node p1841 (node p1841 (node (node (node (node p1841 p1841) p1842) (node (node p1841 p1841) p1842)) (node (node p1841 p1841) p1842)))) (node (node v0 v0) (node (node p1841 p1841) p1842)) := by
                  intro h
                  obtain ⟨p1887, p1888, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                rw [op_free hn214 hn215 hn216 hn217]
                show v0 = (op (op (node (node p1841 (node p1841 (node (node (node (node p1841 p1841) p1842) (node (node p1841 p1841) p1842)) (node (node p1841 p1841) p1842)))) (node (node v0 v0) (node (node p1841 p1841) p1842))) (node p1841 (node p1841 (node (node (node (node p1841 p1841) p1842) (node (node p1841 p1841) p1842)) (node (node p1841 p1841) p1842))))) (node p1841 (node p1841 (node (node (node (node p1841 p1841) p1842) (node (node p1841 p1841) p1842)) (node (node p1841 p1841) p1842)))))
                have hn218 : ¬ c1 (node (node p1841 (node p1841 (node (node (node (node p1841 p1841) p1842) (node (node p1841 p1841) p1842)) (node (node p1841 p1841) p1842)))) (node (node v0 v0) (node (node p1841 p1841) p1842))) (node p1841 (node p1841 (node (node (node (node p1841 p1841) p1842) (node (node p1841 p1841) p1842)) (node (node p1841 p1841) p1842)))) := by
                  intro h
                  obtain ⟨p1889, p1890, p1891, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn219 : ¬ c2 (node (node p1841 (node p1841 (node (node (node (node p1841 p1841) p1842) (node (node p1841 p1841) p1842)) (node (node p1841 p1841) p1842)))) (node (node v0 v0) (node (node p1841 p1841) p1842))) (node p1841 (node p1841 (node (node (node (node p1841 p1841) p1842) (node (node p1841 p1841) p1842)) (node (node p1841 p1841) p1842)))) := by
                  intro h
                  obtain ⟨p1892, p1893, p1894, p1895, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn220 : ¬ c3 (node (node p1841 (node p1841 (node (node (node (node p1841 p1841) p1842) (node (node p1841 p1841) p1842)) (node (node p1841 p1841) p1842)))) (node (node v0 v0) (node (node p1841 p1841) p1842))) (node p1841 (node p1841 (node (node (node (node p1841 p1841) p1842) (node (node p1841 p1841) p1842)) (node (node p1841 p1841) p1842)))) := by
                  intro h
                  obtain ⟨p1896, p1897, p1898, p1899, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn221 : ¬ c4 (node (node p1841 (node p1841 (node (node (node (node p1841 p1841) p1842) (node (node p1841 p1841) p1842)) (node (node p1841 p1841) p1842)))) (node (node v0 v0) (node (node p1841 p1841) p1842))) (node p1841 (node p1841 (node (node (node (node p1841 p1841) p1842) (node (node p1841 p1841) p1842)) (node (node p1841 p1841) p1842)))) := by
                  intro h
                  obtain ⟨p1900, p1901, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                rw [op_free hn218 hn219 hn220 hn221]
                show v0 = (op (node (node (node p1841 (node p1841 (node (node (node (node p1841 p1841) p1842) (node (node p1841 p1841) p1842)) (node (node p1841 p1841) p1842)))) (node (node v0 v0) (node (node p1841 p1841) p1842))) (node p1841 (node p1841 (node (node (node (node p1841 p1841) p1842) (node (node p1841 p1841) p1842)) (node (node p1841 p1841) p1842))))) (node p1841 (node p1841 (node (node (node (node p1841 p1841) p1842) (node (node p1841 p1841) p1842)) (node (node p1841 p1841) p1842)))))
                have hy222 : c1 (node (node (node p1841 (node p1841 (node (node (node (node p1841 p1841) p1842) (node (node p1841 p1841) p1842)) (node (node p1841 p1841) p1842)))) (node (node v0 v0) (node (node p1841 p1841) p1842))) (node p1841 (node p1841 (node (node (node (node p1841 p1841) p1842) (node (node p1841 p1841) p1842)) (node (node p1841 p1841) p1842))))) (node p1841 (node p1841 (node (node (node (node p1841 p1841) p1842) (node (node p1841 p1841) p1842)) (node (node p1841 p1841) p1842)))) := c1_intro (node p1841 (node p1841 (node (node (node (node p1841 p1841) p1842) (node (node p1841 p1841) p1842)) (node (node p1841 p1841) p1842)))) v0 (node (node p1841 p1841) p1842)
                rw [op_c1 hy222]
                show v0 = v0
                rfl
              · rw [op_free hm160 hm181 hm195 hm209]
                show v0 = (op (op (op v1 (op (node v0 v0) (node v1 p1614))) v1) v1)
                have hn223 : ¬ c1 (node v0 v0) (node v1 p1614) := by
                  intro h
                  obtain ⟨p1905, p1906, p1907, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn224 : ¬ c2 (node v0 v0) (node v1 p1614) := by
                  intro h
                  obtain ⟨p1908, p1909, p1910, p1911, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn225 : ¬ c3 (node v0 v0) (node v1 p1614) := by
                  intro h
                  obtain ⟨p1912, p1913, p1914, p1915, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn226 : ¬ c4 (node v0 v0) (node v1 p1614) := by
                  intro h
                  obtain ⟨p1916, p1917, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                rw [op_free hn223 hn224 hn225 hn226]
                show v0 = (op (op (op v1 (node (node v0 v0) (node v1 p1614))) v1) v1)
                have hn227 : ¬ c1 v1 (node (node v0 v0) (node v1 p1614)) := by
                  intro h
                  obtain ⟨p1918, p1919, p1920, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn228 : ¬ c2 v1 (node (node v0 v0) (node v1 p1614)) := by
                  intro h
                  obtain ⟨p1921, p1922, p1923, p1924, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn229 : ¬ c3 v1 (node (node v0 v0) (node v1 p1614)) := by
                  intro h
                  obtain ⟨p1925, p1926, p1927, p1928, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn230 : ¬ c4 v1 (node (node v0 v0) (node v1 p1614)) := by
                  intro h
                  obtain ⟨p1929, p1930, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                rw [op_free hn227 hn228 hn229 hn230]
                show v0 = (op (op (node v1 (node (node v0 v0) (node v1 p1614))) v1) v1)
                have hn231 : ¬ c1 (node v1 (node (node v0 v0) (node v1 p1614))) v1 := by
                  intro h
                  obtain ⟨p1931, p1932, p1933, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn232 : ¬ c2 (node v1 (node (node v0 v0) (node v1 p1614))) v1 := by
                  intro h
                  obtain ⟨p1934, p1935, p1936, p1937, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn233 : ¬ c3 (node v1 (node (node v0 v0) (node v1 p1614))) v1 := by
                  intro h
                  obtain ⟨p1938, p1939, p1940, p1941, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn234 : ¬ c4 (node v1 (node (node v0 v0) (node v1 p1614))) v1 := by
                  intro h
                  obtain ⟨p1942, p1943, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                rw [op_free hn231 hn232 hn233 hn234]
                show v0 = (op (node (node v1 (node (node v0 v0) (node v1 p1614))) v1) v1)
                have hy235 : c1 (node (node v1 (node (node v0 v0) (node v1 p1614))) v1) v1 := c1_intro v1 v0 (node v1 p1614)
                rw [op_c1 hy235]
                show v0 = v0
                rfl
      · by_cases hm236 : c4 v2 v3
        · obtain ⟨p1947, p1948, ea236, eb236⟩ := c4_elim hm236
          have e236_0 : (node p1947 (node p1947 (node (node (node (node p1947 p1947) p1948) (node (node p1947 p1947) p1948)) (node (node p1947 p1947) p1948)))) = v2 := by grind
          subst e236_0
          have e236_1 : (node p1947 (node (node (node (node p1947 p1947) p1948) (node (node p1947 p1947) p1948)) (node (node p1947 p1947) p1948))) = v3 := by grind
          subst e236_1
          rw [op_c4 hm5 hm82 hm159 hm236]
          show v0 = (op (op (op v1 (op (node v0 v0) (op v1 (node (node p1947 p1947) p1948)))) v1) v1)
          by_cases hm237 : c1 v1 (node (node p1947 p1947) p1948)
          · obtain ⟨p1962, p1963, p1964, ea237, eb237⟩ := c1_elim hm237
            have e237_0 : (node (node (node (node p1947 p1947) p1948) (node (node p1963 p1963) p1964)) (node (node p1947 p1947) p1948)) = v1 := by grind
            subst e237_0
            have e237_1 : (node (node p1947 p1947) p1948) = p1962 := by grind
            subst e237_1
            rw [op_c1 hm237]
            show v0 = (op (op (op (node (node (node (node p1947 p1947) p1948) (node (node p1963 p1963) p1964)) (node (node p1947 p1947) p1948)) (op (node v0 v0) p1963)) (node (node (node (node p1947 p1947) p1948) (node (node p1963 p1963) p1964)) (node (node p1947 p1947) p1948))) (node (node (node (node p1947 p1947) p1948) (node (node p1963 p1963) p1964)) (node (node p1947 p1947) p1948)))
            have hn238 : ¬ c1 (node v0 v0) p1963 := by
              intro h
              obtain ⟨p1979, p1980, p1981, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn239 : ¬ c2 (node v0 v0) p1963 := by
              intro h
              obtain ⟨p1982, p1983, p1984, p1985, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn240 : ¬ c3 (node v0 v0) p1963 := by
              intro h
              obtain ⟨p1986, p1987, p1988, p1989, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn241 : ¬ c4 (node v0 v0) p1963 := by
              intro h
              obtain ⟨p1990, p1991, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn238 hn239 hn240 hn241]
            show v0 = (op (op (op (node (node (node (node p1947 p1947) p1948) (node (node p1963 p1963) p1964)) (node (node p1947 p1947) p1948)) (node (node v0 v0) p1963)) (node (node (node (node p1947 p1947) p1948) (node (node p1963 p1963) p1964)) (node (node p1947 p1947) p1948))) (node (node (node (node p1947 p1947) p1948) (node (node p1963 p1963) p1964)) (node (node p1947 p1947) p1948)))
            by_cases hm242 : c1 (node (node (node (node p1947 p1947) p1948) (node (node p1963 p1963) p1964)) (node (node p1947 p1947) p1948)) (node (node v0 v0) p1963)
            · obtain ⟨p1992, p1993, p1994, ea242, eb242⟩ := c1_elim hm242
              have e242_0 : p1947 = v0 := by grind
              subst e242_0
              have e242_1 : p1948 = p1963 := by grind
              subst e242_1
              have e242_2 : (node (node p1947 p1947) p1948) = p1992 := by grind
              subst e242_2
              have e242_3 : p1948 = p1993 := by grind
              subst e242_3
              have e242_4 : p1964 = p1994 := by grind
              subst e242_4
              rw [op_c1 hm242]
              show p1947 = (op (op p1948 (node (node (node (node p1947 p1947) p1948) (node (node p1948 p1948) p1964)) (node (node p1947 p1947) p1948))) (node (node (node (node p1947 p1947) p1948) (node (node p1948 p1948) p1964)) (node (node p1947 p1947) p1948)))
              have hn243 : ¬ c1 p1948 (node (node (node (node p1947 p1947) p1948) (node (node p1948 p1948) p1964)) (node (node p1947 p1947) p1948)) := by
                intro h
                obtain ⟨p2009, p2010, p2011, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn244 : ¬ c2 p1948 (node (node (node (node p1947 p1947) p1948) (node (node p1948 p1948) p1964)) (node (node p1947 p1947) p1948)) := by
                intro h
                obtain ⟨p2012, p2013, p2014, p2015, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn245 : ¬ c3 p1948 (node (node (node (node p1947 p1947) p1948) (node (node p1948 p1948) p1964)) (node (node p1947 p1947) p1948)) := by
                intro h
                obtain ⟨p2016, p2017, p2018, p2019, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn246 : ¬ c4 p1948 (node (node (node (node p1947 p1947) p1948) (node (node p1948 p1948) p1964)) (node (node p1947 p1947) p1948)) := by
                intro h
                obtain ⟨p2020, p2021, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn243 hn244 hn245 hn246]
              show p1947 = (op (node p1948 (node (node (node (node p1947 p1947) p1948) (node (node p1948 p1948) p1964)) (node (node p1947 p1947) p1948))) (node (node (node (node p1947 p1947) p1948) (node (node p1948 p1948) p1964)) (node (node p1947 p1947) p1948)))
              have hn247 : ¬ c1 (node p1948 (node (node (node (node p1947 p1947) p1948) (node (node p1948 p1948) p1964)) (node (node p1947 p1947) p1948))) (node (node (node (node p1947 p1947) p1948) (node (node p1948 p1948) p1964)) (node (node p1947 p1947) p1948)) := by
                intro h
                obtain ⟨p2022, p2023, p2024, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn248 : ¬ c2 (node p1948 (node (node (node (node p1947 p1947) p1948) (node (node p1948 p1948) p1964)) (node (node p1947 p1947) p1948))) (node (node (node (node p1947 p1947) p1948) (node (node p1948 p1948) p1964)) (node (node p1947 p1947) p1948)) := by
                intro h
                obtain ⟨p2025, p2026, p2027, p2028, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hy249 : c3 (node p1948 (node (node (node (node p1947 p1947) p1948) (node (node p1948 p1948) p1964)) (node (node p1947 p1947) p1948))) (node (node (node (node p1947 p1947) p1948) (node (node p1948 p1948) p1964)) (node (node p1947 p1947) p1948)) := c3_intro p1948 p1947 p1948 p1964
              rw [op_c3 hn247 hn248 hy249]
              show p1947 = p1947
              rfl
            · have hn250 : ¬ c2 (node (node (node (node p1947 p1947) p1948) (node (node p1963 p1963) p1964)) (node (node p1947 p1947) p1948)) (node (node v0 v0) p1963) := by
                intro h
                obtain ⟨p2033, p2034, p2035, p2036, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn251 : ¬ c3 (node (node (node (node p1947 p1947) p1948) (node (node p1963 p1963) p1964)) (node (node p1947 p1947) p1948)) (node (node v0 v0) p1963) := by
                intro h
                obtain ⟨p2037, p2038, p2039, p2040, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn252 : ¬ c4 (node (node (node (node p1947 p1947) p1948) (node (node p1963 p1963) p1964)) (node (node p1947 p1947) p1948)) (node (node v0 v0) p1963) := by
                intro h
                obtain ⟨p2041, p2042, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hm242 hn250 hn251 hn252]
              show v0 = (op (op (node (node (node (node (node p1947 p1947) p1948) (node (node p1963 p1963) p1964)) (node (node p1947 p1947) p1948)) (node (node v0 v0) p1963)) (node (node (node (node p1947 p1947) p1948) (node (node p1963 p1963) p1964)) (node (node p1947 p1947) p1948))) (node (node (node (node p1947 p1947) p1948) (node (node p1963 p1963) p1964)) (node (node p1947 p1947) p1948)))
              have hn253 : ¬ c1 (node (node (node (node (node p1947 p1947) p1948) (node (node p1963 p1963) p1964)) (node (node p1947 p1947) p1948)) (node (node v0 v0) p1963)) (node (node (node (node p1947 p1947) p1948) (node (node p1963 p1963) p1964)) (node (node p1947 p1947) p1948)) := by
                intro h
                obtain ⟨p2043, p2044, p2045, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn254 : ¬ c2 (node (node (node (node (node p1947 p1947) p1948) (node (node p1963 p1963) p1964)) (node (node p1947 p1947) p1948)) (node (node v0 v0) p1963)) (node (node (node (node p1947 p1947) p1948) (node (node p1963 p1963) p1964)) (node (node p1947 p1947) p1948)) := by
                intro h
                obtain ⟨p2046, p2047, p2048, p2049, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn255 : ¬ c3 (node (node (node (node (node p1947 p1947) p1948) (node (node p1963 p1963) p1964)) (node (node p1947 p1947) p1948)) (node (node v0 v0) p1963)) (node (node (node (node p1947 p1947) p1948) (node (node p1963 p1963) p1964)) (node (node p1947 p1947) p1948)) := by
                intro h
                obtain ⟨p2050, p2051, p2052, p2053, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn256 : ¬ c4 (node (node (node (node (node p1947 p1947) p1948) (node (node p1963 p1963) p1964)) (node (node p1947 p1947) p1948)) (node (node v0 v0) p1963)) (node (node (node (node p1947 p1947) p1948) (node (node p1963 p1963) p1964)) (node (node p1947 p1947) p1948)) := by
                intro h
                obtain ⟨p2054, p2055, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn253 hn254 hn255 hn256]
              show v0 = (op (node (node (node (node (node (node p1947 p1947) p1948) (node (node p1963 p1963) p1964)) (node (node p1947 p1947) p1948)) (node (node v0 v0) p1963)) (node (node (node (node p1947 p1947) p1948) (node (node p1963 p1963) p1964)) (node (node p1947 p1947) p1948))) (node (node (node (node p1947 p1947) p1948) (node (node p1963 p1963) p1964)) (node (node p1947 p1947) p1948)))
              have hy257 : c1 (node (node (node (node (node (node p1947 p1947) p1948) (node (node p1963 p1963) p1964)) (node (node p1947 p1947) p1948)) (node (node v0 v0) p1963)) (node (node (node (node p1947 p1947) p1948) (node (node p1963 p1963) p1964)) (node (node p1947 p1947) p1948))) (node (node (node (node p1947 p1947) p1948) (node (node p1963 p1963) p1964)) (node (node p1947 p1947) p1948)) := c1_intro (node (node (node (node p1947 p1947) p1948) (node (node p1963 p1963) p1964)) (node (node p1947 p1947) p1948)) v0 p1963
              rw [op_c1 hy257]
              show v0 = v0
              rfl
          · by_cases hm258 : c2 v1 (node (node p1947 p1947) p1948)
            · obtain ⟨p2059, p2060, p2061, p2062, ea258, eb258⟩ := c2_elim hm258
              have e258_0 : (node p2059 (node (node p1947 p1947) (node (node p2061 p2061) (node (node p2059 p2059) (node (node (node p1947 p1947) (node p1947 p1947)) p2062))))) = v1 := by grind
              subst e258_0
              have e258_1 : (node (node p2061 p2061) (node (node p2059 p2059) (node (node (node p1947 p1947) (node p1947 p1947)) p2062))) = p1948 := by grind
              subst e258_1
              have e258_2 : (node p1947 p1947) = p2060 := by grind
              subst e258_2
              rw [op_c2 hm237 hm258]
              show v0 = (op (op (op (node p2059 (node (node p1947 p1947) (node (node p2061 p2061) (node (node p2059 p2059) (node (node (node p1947 p1947) (node p1947 p1947)) p2062))))) (op (node v0 v0) p2061)) (node p2059 (node (node p1947 p1947) (node (node p2061 p2061) (node (node p2059 p2059) (node (node (node p1947 p1947) (node p1947 p1947)) p2062)))))) (node p2059 (node (node p1947 p1947) (node (node p2061 p2061) (node (node p2059 p2059) (node (node (node p1947 p1947) (node p1947 p1947)) p2062))))))
              have hn259 : ¬ c1 (node v0 v0) p2061 := by
                intro h
                obtain ⟨p2081, p2082, p2083, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn260 : ¬ c2 (node v0 v0) p2061 := by
                intro h
                obtain ⟨p2084, p2085, p2086, p2087, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn261 : ¬ c3 (node v0 v0) p2061 := by
                intro h
                obtain ⟨p2088, p2089, p2090, p2091, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn262 : ¬ c4 (node v0 v0) p2061 := by
                intro h
                obtain ⟨p2092, p2093, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn259 hn260 hn261 hn262]
              show v0 = (op (op (op (node p2059 (node (node p1947 p1947) (node (node p2061 p2061) (node (node p2059 p2059) (node (node (node p1947 p1947) (node p1947 p1947)) p2062))))) (node (node v0 v0) p2061)) (node p2059 (node (node p1947 p1947) (node (node p2061 p2061) (node (node p2059 p2059) (node (node (node p1947 p1947) (node p1947 p1947)) p2062)))))) (node p2059 (node (node p1947 p1947) (node (node p2061 p2061) (node (node p2059 p2059) (node (node (node p1947 p1947) (node p1947 p1947)) p2062))))))
              have hn263 : ¬ c1 (node p2059 (node (node p1947 p1947) (node (node p2061 p2061) (node (node p2059 p2059) (node (node (node p1947 p1947) (node p1947 p1947)) p2062))))) (node (node v0 v0) p2061) := by
                intro h
                obtain ⟨p2094, p2095, p2096, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn264 : ¬ c2 (node p2059 (node (node p1947 p1947) (node (node p2061 p2061) (node (node p2059 p2059) (node (node (node p1947 p1947) (node p1947 p1947)) p2062))))) (node (node v0 v0) p2061) := by
                intro h
                obtain ⟨p2097, p2098, p2099, p2100, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn265 : ¬ c3 (node p2059 (node (node p1947 p1947) (node (node p2061 p2061) (node (node p2059 p2059) (node (node (node p1947 p1947) (node p1947 p1947)) p2062))))) (node (node v0 v0) p2061) := by
                intro h
                obtain ⟨p2101, p2102, p2103, p2104, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn266 : ¬ c4 (node p2059 (node (node p1947 p1947) (node (node p2061 p2061) (node (node p2059 p2059) (node (node (node p1947 p1947) (node p1947 p1947)) p2062))))) (node (node v0 v0) p2061) := by
                intro h
                obtain ⟨p2105, p2106, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn263 hn264 hn265 hn266]
              show v0 = (op (op (node (node p2059 (node (node p1947 p1947) (node (node p2061 p2061) (node (node p2059 p2059) (node (node (node p1947 p1947) (node p1947 p1947)) p2062))))) (node (node v0 v0) p2061)) (node p2059 (node (node p1947 p1947) (node (node p2061 p2061) (node (node p2059 p2059) (node (node (node p1947 p1947) (node p1947 p1947)) p2062)))))) (node p2059 (node (node p1947 p1947) (node (node p2061 p2061) (node (node p2059 p2059) (node (node (node p1947 p1947) (node p1947 p1947)) p2062))))))
              have hn267 : ¬ c1 (node (node p2059 (node (node p1947 p1947) (node (node p2061 p2061) (node (node p2059 p2059) (node (node (node p1947 p1947) (node p1947 p1947)) p2062))))) (node (node v0 v0) p2061)) (node p2059 (node (node p1947 p1947) (node (node p2061 p2061) (node (node p2059 p2059) (node (node (node p1947 p1947) (node p1947 p1947)) p2062))))) := by
                intro h
                obtain ⟨p2107, p2108, p2109, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn268 : ¬ c2 (node (node p2059 (node (node p1947 p1947) (node (node p2061 p2061) (node (node p2059 p2059) (node (node (node p1947 p1947) (node p1947 p1947)) p2062))))) (node (node v0 v0) p2061)) (node p2059 (node (node p1947 p1947) (node (node p2061 p2061) (node (node p2059 p2059) (node (node (node p1947 p1947) (node p1947 p1947)) p2062))))) := by
                intro h
                obtain ⟨p2110, p2111, p2112, p2113, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn269 : ¬ c3 (node (node p2059 (node (node p1947 p1947) (node (node p2061 p2061) (node (node p2059 p2059) (node (node (node p1947 p1947) (node p1947 p1947)) p2062))))) (node (node v0 v0) p2061)) (node p2059 (node (node p1947 p1947) (node (node p2061 p2061) (node (node p2059 p2059) (node (node (node p1947 p1947) (node p1947 p1947)) p2062))))) := by
                intro h
                obtain ⟨p2114, p2115, p2116, p2117, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn270 : ¬ c4 (node (node p2059 (node (node p1947 p1947) (node (node p2061 p2061) (node (node p2059 p2059) (node (node (node p1947 p1947) (node p1947 p1947)) p2062))))) (node (node v0 v0) p2061)) (node p2059 (node (node p1947 p1947) (node (node p2061 p2061) (node (node p2059 p2059) (node (node (node p1947 p1947) (node p1947 p1947)) p2062))))) := by
                intro h
                obtain ⟨p2118, p2119, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn267 hn268 hn269 hn270]
              show v0 = (op (node (node (node p2059 (node (node p1947 p1947) (node (node p2061 p2061) (node (node p2059 p2059) (node (node (node p1947 p1947) (node p1947 p1947)) p2062))))) (node (node v0 v0) p2061)) (node p2059 (node (node p1947 p1947) (node (node p2061 p2061) (node (node p2059 p2059) (node (node (node p1947 p1947) (node p1947 p1947)) p2062)))))) (node p2059 (node (node p1947 p1947) (node (node p2061 p2061) (node (node p2059 p2059) (node (node (node p1947 p1947) (node p1947 p1947)) p2062))))))
              have hy271 : c1 (node (node (node p2059 (node (node p1947 p1947) (node (node p2061 p2061) (node (node p2059 p2059) (node (node (node p1947 p1947) (node p1947 p1947)) p2062))))) (node (node v0 v0) p2061)) (node p2059 (node (node p1947 p1947) (node (node p2061 p2061) (node (node p2059 p2059) (node (node (node p1947 p1947) (node p1947 p1947)) p2062)))))) (node p2059 (node (node p1947 p1947) (node (node p2061 p2061) (node (node p2059 p2059) (node (node (node p1947 p1947) (node p1947 p1947)) p2062))))) := c1_intro (node p2059 (node (node p1947 p1947) (node (node p2061 p2061) (node (node p2059 p2059) (node (node (node p1947 p1947) (node p1947 p1947)) p2062))))) v0 p2061
              rw [op_c1 hy271]
              show v0 = v0
              rfl
            · by_cases hm272 : c3 v1 (node (node p1947 p1947) p1948)
              · obtain ⟨p2123, p2124, p2125, p2126, ea272, eb272⟩ := c3_elim hm272
                have e272_0 : (node p2123 (node (node (node (node p2123 p2123) p2126) (node (node p2123 p2123) p2126)) (node (node p2123 p2123) p2126))) = v1 := by grind
                subst e272_0
                have e272_1 : (node (node p2123 p2123) p2126) = p1947 := by grind
                subst e272_1
                have e272_2 : (node (node p2123 p2123) p2126) = p1948 := by grind
                subst e272_2
                have e272_3 : p2123 = p2124 := by grind
                subst e272_3
                have e272_4 : p2126 = p2125 := by grind
                subst e272_4
                rw [op_c3 hm237 hm258 hm272]
                show v0 = (op (op (op (node p2123 (node (node (node (node p2123 p2123) p2126) (node (node p2123 p2123) p2126)) (node (node p2123 p2123) p2126))) (op (node v0 v0) p2123)) (node p2123 (node (node (node (node p2123 p2123) p2126) (node (node p2123 p2123) p2126)) (node (node p2123 p2123) p2126)))) (node p2123 (node (node (node (node p2123 p2123) p2126) (node (node p2123 p2123) p2126)) (node (node p2123 p2123) p2126))))
                have hn273 : ¬ c1 (node v0 v0) p2123 := by
                  intro h
                  obtain ⟨p2149, p2150, p2151, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn274 : ¬ c2 (node v0 v0) p2123 := by
                  intro h
                  obtain ⟨p2152, p2153, p2154, p2155, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn275 : ¬ c3 (node v0 v0) p2123 := by
                  intro h
                  obtain ⟨p2156, p2157, p2158, p2159, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn276 : ¬ c4 (node v0 v0) p2123 := by
                  intro h
                  obtain ⟨p2160, p2161, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                rw [op_free hn273 hn274 hn275 hn276]
                show v0 = (op (op (op (node p2123 (node (node (node (node p2123 p2123) p2126) (node (node p2123 p2123) p2126)) (node (node p2123 p2123) p2126))) (node (node v0 v0) p2123)) (node p2123 (node (node (node (node p2123 p2123) p2126) (node (node p2123 p2123) p2126)) (node (node p2123 p2123) p2126)))) (node p2123 (node (node (node (node p2123 p2123) p2126) (node (node p2123 p2123) p2126)) (node (node p2123 p2123) p2126))))
                have hn277 : ¬ c1 (node p2123 (node (node (node (node p2123 p2123) p2126) (node (node p2123 p2123) p2126)) (node (node p2123 p2123) p2126))) (node (node v0 v0) p2123) := by
                  intro h
                  obtain ⟨p2162, p2163, p2164, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn278 : ¬ c2 (node p2123 (node (node (node (node p2123 p2123) p2126) (node (node p2123 p2123) p2126)) (node (node p2123 p2123) p2126))) (node (node v0 v0) p2123) := by
                  intro h
                  obtain ⟨p2165, p2166, p2167, p2168, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn279 : ¬ c3 (node p2123 (node (node (node (node p2123 p2123) p2126) (node (node p2123 p2123) p2126)) (node (node p2123 p2123) p2126))) (node (node v0 v0) p2123) := by
                  intro h
                  obtain ⟨p2169, p2170, p2171, p2172, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn280 : ¬ c4 (node p2123 (node (node (node (node p2123 p2123) p2126) (node (node p2123 p2123) p2126)) (node (node p2123 p2123) p2126))) (node (node v0 v0) p2123) := by
                  intro h
                  obtain ⟨p2173, p2174, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                rw [op_free hn277 hn278 hn279 hn280]
                show v0 = (op (op (node (node p2123 (node (node (node (node p2123 p2123) p2126) (node (node p2123 p2123) p2126)) (node (node p2123 p2123) p2126))) (node (node v0 v0) p2123)) (node p2123 (node (node (node (node p2123 p2123) p2126) (node (node p2123 p2123) p2126)) (node (node p2123 p2123) p2126)))) (node p2123 (node (node (node (node p2123 p2123) p2126) (node (node p2123 p2123) p2126)) (node (node p2123 p2123) p2126))))
                have hn281 : ¬ c1 (node (node p2123 (node (node (node (node p2123 p2123) p2126) (node (node p2123 p2123) p2126)) (node (node p2123 p2123) p2126))) (node (node v0 v0) p2123)) (node p2123 (node (node (node (node p2123 p2123) p2126) (node (node p2123 p2123) p2126)) (node (node p2123 p2123) p2126))) := by
                  intro h
                  obtain ⟨p2175, p2176, p2177, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn282 : ¬ c2 (node (node p2123 (node (node (node (node p2123 p2123) p2126) (node (node p2123 p2123) p2126)) (node (node p2123 p2123) p2126))) (node (node v0 v0) p2123)) (node p2123 (node (node (node (node p2123 p2123) p2126) (node (node p2123 p2123) p2126)) (node (node p2123 p2123) p2126))) := by
                  intro h
                  obtain ⟨p2178, p2179, p2180, p2181, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn283 : ¬ c3 (node (node p2123 (node (node (node (node p2123 p2123) p2126) (node (node p2123 p2123) p2126)) (node (node p2123 p2123) p2126))) (node (node v0 v0) p2123)) (node p2123 (node (node (node (node p2123 p2123) p2126) (node (node p2123 p2123) p2126)) (node (node p2123 p2123) p2126))) := by
                  intro h
                  obtain ⟨p2182, p2183, p2184, p2185, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn284 : ¬ c4 (node (node p2123 (node (node (node (node p2123 p2123) p2126) (node (node p2123 p2123) p2126)) (node (node p2123 p2123) p2126))) (node (node v0 v0) p2123)) (node p2123 (node (node (node (node p2123 p2123) p2126) (node (node p2123 p2123) p2126)) (node (node p2123 p2123) p2126))) := by
                  intro h
                  obtain ⟨p2186, p2187, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                rw [op_free hn281 hn282 hn283 hn284]
                show v0 = (op (node (node (node p2123 (node (node (node (node p2123 p2123) p2126) (node (node p2123 p2123) p2126)) (node (node p2123 p2123) p2126))) (node (node v0 v0) p2123)) (node p2123 (node (node (node (node p2123 p2123) p2126) (node (node p2123 p2123) p2126)) (node (node p2123 p2123) p2126)))) (node p2123 (node (node (node (node p2123 p2123) p2126) (node (node p2123 p2123) p2126)) (node (node p2123 p2123) p2126))))
                have hy285 : c1 (node (node (node p2123 (node (node (node (node p2123 p2123) p2126) (node (node p2123 p2123) p2126)) (node (node p2123 p2123) p2126))) (node (node v0 v0) p2123)) (node p2123 (node (node (node (node p2123 p2123) p2126) (node (node p2123 p2123) p2126)) (node (node p2123 p2123) p2126)))) (node p2123 (node (node (node (node p2123 p2123) p2126) (node (node p2123 p2123) p2126)) (node (node p2123 p2123) p2126))) := c1_intro (node p2123 (node (node (node (node p2123 p2123) p2126) (node (node p2123 p2123) p2126)) (node (node p2123 p2123) p2126))) v0 p2123
                rw [op_c1 hy285]
                show v0 = v0
                rfl
              · by_cases hm286 : c4 v1 (node (node p1947 p1947) p1948)
                · obtain ⟨p2191, p2192, ea286, eb286⟩ := c4_elim hm286
                  have e286_0 : (node (node p1947 p1947) (node (node p1947 p1947) (node (node (node (node (node p1947 p1947) (node p1947 p1947)) p2192) (node (node (node p1947 p1947) (node p1947 p1947)) p2192)) (node (node (node p1947 p1947) (node p1947 p1947)) p2192)))) = v1 := by grind
                  subst e286_0
                  have e286_1 : (node (node (node (node (node p1947 p1947) (node p1947 p1947)) p2192) (node (node (node p1947 p1947) (node p1947 p1947)) p2192)) (node (node (node p1947 p1947) (node p1947 p1947)) p2192)) = p1948 := by grind
                  subst e286_1
                  have e286_2 : (node p1947 p1947) = p2191 := by grind
                  subst e286_2
                  rw [op_c4 hm237 hm258 hm272 hm286]
                  show v0 = (op (op (op (node (node p1947 p1947) (node (node p1947 p1947) (node (node (node (node (node p1947 p1947) (node p1947 p1947)) p2192) (node (node (node p1947 p1947) (node p1947 p1947)) p2192)) (node (node (node p1947 p1947) (node p1947 p1947)) p2192)))) (op (node v0 v0) (node (node (node p1947 p1947) (node p1947 p1947)) p2192))) (node (node p1947 p1947) (node (node p1947 p1947) (node (node (node (node (node p1947 p1947) (node p1947 p1947)) p2192) (node (node (node p1947 p1947) (node p1947 p1947)) p2192)) (node (node (node p1947 p1947) (node p1947 p1947)) p2192))))) (node (node p1947 p1947) (node (node p1947 p1947) (node (node (node (node (node p1947 p1947) (node p1947 p1947)) p2192) (node (node (node p1947 p1947) (node p1947 p1947)) p2192)) (node (node (node p1947 p1947) (node p1947 p1947)) p2192)))))
                  have hn287 : ¬ c1 (node v0 v0) (node (node (node p1947 p1947) (node p1947 p1947)) p2192) := by
                    intro h
                    obtain ⟨p2217, p2218, p2219, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn288 : ¬ c2 (node v0 v0) (node (node (node p1947 p1947) (node p1947 p1947)) p2192) := by
                    intro h
                    obtain ⟨p2220, p2221, p2222, p2223, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn289 : ¬ c3 (node v0 v0) (node (node (node p1947 p1947) (node p1947 p1947)) p2192) := by
                    intro h
                    obtain ⟨p2224, p2225, p2226, p2227, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn290 : ¬ c4 (node v0 v0) (node (node (node p1947 p1947) (node p1947 p1947)) p2192) := by
                    intro h
                    obtain ⟨p2228, p2229, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  rw [op_free hn287 hn288 hn289 hn290]
                  show v0 = (op (op (op (node (node p1947 p1947) (node (node p1947 p1947) (node (node (node (node (node p1947 p1947) (node p1947 p1947)) p2192) (node (node (node p1947 p1947) (node p1947 p1947)) p2192)) (node (node (node p1947 p1947) (node p1947 p1947)) p2192)))) (node (node v0 v0) (node (node (node p1947 p1947) (node p1947 p1947)) p2192))) (node (node p1947 p1947) (node (node p1947 p1947) (node (node (node (node (node p1947 p1947) (node p1947 p1947)) p2192) (node (node (node p1947 p1947) (node p1947 p1947)) p2192)) (node (node (node p1947 p1947) (node p1947 p1947)) p2192))))) (node (node p1947 p1947) (node (node p1947 p1947) (node (node (node (node (node p1947 p1947) (node p1947 p1947)) p2192) (node (node (node p1947 p1947) (node p1947 p1947)) p2192)) (node (node (node p1947 p1947) (node p1947 p1947)) p2192)))))
                  have hn291 : ¬ c1 (node (node p1947 p1947) (node (node p1947 p1947) (node (node (node (node (node p1947 p1947) (node p1947 p1947)) p2192) (node (node (node p1947 p1947) (node p1947 p1947)) p2192)) (node (node (node p1947 p1947) (node p1947 p1947)) p2192)))) (node (node v0 v0) (node (node (node p1947 p1947) (node p1947 p1947)) p2192)) := by
                    intro h
                    obtain ⟨p2230, p2231, p2232, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn292 : ¬ c2 (node (node p1947 p1947) (node (node p1947 p1947) (node (node (node (node (node p1947 p1947) (node p1947 p1947)) p2192) (node (node (node p1947 p1947) (node p1947 p1947)) p2192)) (node (node (node p1947 p1947) (node p1947 p1947)) p2192)))) (node (node v0 v0) (node (node (node p1947 p1947) (node p1947 p1947)) p2192)) := by
                    intro h
                    obtain ⟨p2233, p2234, p2235, p2236, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn293 : ¬ c3 (node (node p1947 p1947) (node (node p1947 p1947) (node (node (node (node (node p1947 p1947) (node p1947 p1947)) p2192) (node (node (node p1947 p1947) (node p1947 p1947)) p2192)) (node (node (node p1947 p1947) (node p1947 p1947)) p2192)))) (node (node v0 v0) (node (node (node p1947 p1947) (node p1947 p1947)) p2192)) := by
                    intro h
                    obtain ⟨p2237, p2238, p2239, p2240, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn294 : ¬ c4 (node (node p1947 p1947) (node (node p1947 p1947) (node (node (node (node (node p1947 p1947) (node p1947 p1947)) p2192) (node (node (node p1947 p1947) (node p1947 p1947)) p2192)) (node (node (node p1947 p1947) (node p1947 p1947)) p2192)))) (node (node v0 v0) (node (node (node p1947 p1947) (node p1947 p1947)) p2192)) := by
                    intro h
                    obtain ⟨p2241, p2242, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  rw [op_free hn291 hn292 hn293 hn294]
                  show v0 = (op (op (node (node (node p1947 p1947) (node (node p1947 p1947) (node (node (node (node (node p1947 p1947) (node p1947 p1947)) p2192) (node (node (node p1947 p1947) (node p1947 p1947)) p2192)) (node (node (node p1947 p1947) (node p1947 p1947)) p2192)))) (node (node v0 v0) (node (node (node p1947 p1947) (node p1947 p1947)) p2192))) (node (node p1947 p1947) (node (node p1947 p1947) (node (node (node (node (node p1947 p1947) (node p1947 p1947)) p2192) (node (node (node p1947 p1947) (node p1947 p1947)) p2192)) (node (node (node p1947 p1947) (node p1947 p1947)) p2192))))) (node (node p1947 p1947) (node (node p1947 p1947) (node (node (node (node (node p1947 p1947) (node p1947 p1947)) p2192) (node (node (node p1947 p1947) (node p1947 p1947)) p2192)) (node (node (node p1947 p1947) (node p1947 p1947)) p2192)))))
                  have hn295 : ¬ c1 (node (node (node p1947 p1947) (node (node p1947 p1947) (node (node (node (node (node p1947 p1947) (node p1947 p1947)) p2192) (node (node (node p1947 p1947) (node p1947 p1947)) p2192)) (node (node (node p1947 p1947) (node p1947 p1947)) p2192)))) (node (node v0 v0) (node (node (node p1947 p1947) (node p1947 p1947)) p2192))) (node (node p1947 p1947) (node (node p1947 p1947) (node (node (node (node (node p1947 p1947) (node p1947 p1947)) p2192) (node (node (node p1947 p1947) (node p1947 p1947)) p2192)) (node (node (node p1947 p1947) (node p1947 p1947)) p2192)))) := by
                    intro h
                    obtain ⟨p2243, p2244, p2245, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn296 : ¬ c2 (node (node (node p1947 p1947) (node (node p1947 p1947) (node (node (node (node (node p1947 p1947) (node p1947 p1947)) p2192) (node (node (node p1947 p1947) (node p1947 p1947)) p2192)) (node (node (node p1947 p1947) (node p1947 p1947)) p2192)))) (node (node v0 v0) (node (node (node p1947 p1947) (node p1947 p1947)) p2192))) (node (node p1947 p1947) (node (node p1947 p1947) (node (node (node (node (node p1947 p1947) (node p1947 p1947)) p2192) (node (node (node p1947 p1947) (node p1947 p1947)) p2192)) (node (node (node p1947 p1947) (node p1947 p1947)) p2192)))) := by
                    intro h
                    obtain ⟨p2246, p2247, p2248, p2249, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn297 : ¬ c3 (node (node (node p1947 p1947) (node (node p1947 p1947) (node (node (node (node (node p1947 p1947) (node p1947 p1947)) p2192) (node (node (node p1947 p1947) (node p1947 p1947)) p2192)) (node (node (node p1947 p1947) (node p1947 p1947)) p2192)))) (node (node v0 v0) (node (node (node p1947 p1947) (node p1947 p1947)) p2192))) (node (node p1947 p1947) (node (node p1947 p1947) (node (node (node (node (node p1947 p1947) (node p1947 p1947)) p2192) (node (node (node p1947 p1947) (node p1947 p1947)) p2192)) (node (node (node p1947 p1947) (node p1947 p1947)) p2192)))) := by
                    intro h
                    obtain ⟨p2250, p2251, p2252, p2253, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn298 : ¬ c4 (node (node (node p1947 p1947) (node (node p1947 p1947) (node (node (node (node (node p1947 p1947) (node p1947 p1947)) p2192) (node (node (node p1947 p1947) (node p1947 p1947)) p2192)) (node (node (node p1947 p1947) (node p1947 p1947)) p2192)))) (node (node v0 v0) (node (node (node p1947 p1947) (node p1947 p1947)) p2192))) (node (node p1947 p1947) (node (node p1947 p1947) (node (node (node (node (node p1947 p1947) (node p1947 p1947)) p2192) (node (node (node p1947 p1947) (node p1947 p1947)) p2192)) (node (node (node p1947 p1947) (node p1947 p1947)) p2192)))) := by
                    intro h
                    obtain ⟨p2254, p2255, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  rw [op_free hn295 hn296 hn297 hn298]
                  show v0 = (op (node (node (node (node p1947 p1947) (node (node p1947 p1947) (node (node (node (node (node p1947 p1947) (node p1947 p1947)) p2192) (node (node (node p1947 p1947) (node p1947 p1947)) p2192)) (node (node (node p1947 p1947) (node p1947 p1947)) p2192)))) (node (node v0 v0) (node (node (node p1947 p1947) (node p1947 p1947)) p2192))) (node (node p1947 p1947) (node (node p1947 p1947) (node (node (node (node (node p1947 p1947) (node p1947 p1947)) p2192) (node (node (node p1947 p1947) (node p1947 p1947)) p2192)) (node (node (node p1947 p1947) (node p1947 p1947)) p2192))))) (node (node p1947 p1947) (node (node p1947 p1947) (node (node (node (node (node p1947 p1947) (node p1947 p1947)) p2192) (node (node (node p1947 p1947) (node p1947 p1947)) p2192)) (node (node (node p1947 p1947) (node p1947 p1947)) p2192)))))
                  have hy299 : c1 (node (node (node (node p1947 p1947) (node (node p1947 p1947) (node (node (node (node (node p1947 p1947) (node p1947 p1947)) p2192) (node (node (node p1947 p1947) (node p1947 p1947)) p2192)) (node (node (node p1947 p1947) (node p1947 p1947)) p2192)))) (node (node v0 v0) (node (node (node p1947 p1947) (node p1947 p1947)) p2192))) (node (node p1947 p1947) (node (node p1947 p1947) (node (node (node (node (node p1947 p1947) (node p1947 p1947)) p2192) (node (node (node p1947 p1947) (node p1947 p1947)) p2192)) (node (node (node p1947 p1947) (node p1947 p1947)) p2192))))) (node (node p1947 p1947) (node (node p1947 p1947) (node (node (node (node (node p1947 p1947) (node p1947 p1947)) p2192) (node (node (node p1947 p1947) (node p1947 p1947)) p2192)) (node (node (node p1947 p1947) (node p1947 p1947)) p2192)))) := c1_intro (node (node p1947 p1947) (node (node p1947 p1947) (node (node (node (node (node p1947 p1947) (node p1947 p1947)) p2192) (node (node (node p1947 p1947) (node p1947 p1947)) p2192)) (node (node (node p1947 p1947) (node p1947 p1947)) p2192)))) v0 (node (node (node p1947 p1947) (node p1947 p1947)) p2192)
                  rw [op_c1 hy299]
                  show v0 = v0
                  rfl
                · rw [op_free hm237 hm258 hm272 hm286]
                  show v0 = (op (op (op v1 (op (node v0 v0) (node v1 (node (node p1947 p1947) p1948)))) v1) v1)
                  have hn300 : ¬ c1 (node v0 v0) (node v1 (node (node p1947 p1947) p1948)) := by
                    intro h
                    obtain ⟨p2259, p2260, p2261, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn301 : ¬ c2 (node v0 v0) (node v1 (node (node p1947 p1947) p1948)) := by
                    intro h
                    obtain ⟨p2262, p2263, p2264, p2265, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn302 : ¬ c3 (node v0 v0) (node v1 (node (node p1947 p1947) p1948)) := by
                    intro h
                    obtain ⟨p2266, p2267, p2268, p2269, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn303 : ¬ c4 (node v0 v0) (node v1 (node (node p1947 p1947) p1948)) := by
                    intro h
                    obtain ⟨p2270, p2271, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  rw [op_free hn300 hn301 hn302 hn303]
                  show v0 = (op (op (op v1 (node (node v0 v0) (node v1 (node (node p1947 p1947) p1948)))) v1) v1)
                  have hn304 : ¬ c1 v1 (node (node v0 v0) (node v1 (node (node p1947 p1947) p1948))) := by
                    intro h
                    obtain ⟨p2272, p2273, p2274, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn305 : ¬ c2 v1 (node (node v0 v0) (node v1 (node (node p1947 p1947) p1948))) := by
                    intro h
                    obtain ⟨p2275, p2276, p2277, p2278, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn306 : ¬ c3 v1 (node (node v0 v0) (node v1 (node (node p1947 p1947) p1948))) := by
                    intro h
                    obtain ⟨p2279, p2280, p2281, p2282, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn307 : ¬ c4 v1 (node (node v0 v0) (node v1 (node (node p1947 p1947) p1948))) := by
                    intro h
                    obtain ⟨p2283, p2284, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  rw [op_free hn304 hn305 hn306 hn307]
                  show v0 = (op (op (node v1 (node (node v0 v0) (node v1 (node (node p1947 p1947) p1948)))) v1) v1)
                  have hn308 : ¬ c1 (node v1 (node (node v0 v0) (node v1 (node (node p1947 p1947) p1948)))) v1 := by
                    intro h
                    obtain ⟨p2285, p2286, p2287, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn309 : ¬ c2 (node v1 (node (node v0 v0) (node v1 (node (node p1947 p1947) p1948)))) v1 := by
                    intro h
                    obtain ⟨p2288, p2289, p2290, p2291, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn310 : ¬ c3 (node v1 (node (node v0 v0) (node v1 (node (node p1947 p1947) p1948)))) v1 := by
                    intro h
                    obtain ⟨p2292, p2293, p2294, p2295, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn311 : ¬ c4 (node v1 (node (node v0 v0) (node v1 (node (node p1947 p1947) p1948)))) v1 := by
                    intro h
                    obtain ⟨p2296, p2297, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  rw [op_free hn308 hn309 hn310 hn311]
                  show v0 = (op (node (node v1 (node (node v0 v0) (node v1 (node (node p1947 p1947) p1948)))) v1) v1)
                  have hy312 : c1 (node (node v1 (node (node v0 v0) (node v1 (node (node p1947 p1947) p1948)))) v1) v1 := c1_intro v1 v0 (node v1 (node (node p1947 p1947) p1948))
                  rw [op_c1 hy312]
                  show v0 = v0
                  rfl
        · rw [op_free hm5 hm82 hm159 hm236]
          show v0 = (op (op (op v1 (op (node v0 v0) (op v1 (node v2 v3)))) v1) v1)
          by_cases hm313 : c1 v1 (node v2 v3)
          · obtain ⟨p2301, p2302, p2303, ea313, eb313⟩ := c1_elim hm313
            have e313_0 : (node (node (node v2 v3) (node (node p2302 p2302) p2303)) (node v2 v3)) = v1 := by grind
            subst e313_0
            have e313_1 : (node v2 v3) = p2301 := by grind
            subst e313_1
            rw [op_c1 hm313]
            show v0 = (op (op (op (node (node (node v2 v3) (node (node p2302 p2302) p2303)) (node v2 v3)) (op (node v0 v0) p2302)) (node (node (node v2 v3) (node (node p2302 p2302) p2303)) (node v2 v3))) (node (node (node v2 v3) (node (node p2302 p2302) p2303)) (node v2 v3)))
            have hn314 : ¬ c1 (node v0 v0) p2302 := by
              intro h
              obtain ⟨p2320, p2321, p2322, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn315 : ¬ c2 (node v0 v0) p2302 := by
              intro h
              obtain ⟨p2323, p2324, p2325, p2326, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn316 : ¬ c3 (node v0 v0) p2302 := by
              intro h
              obtain ⟨p2327, p2328, p2329, p2330, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn317 : ¬ c4 (node v0 v0) p2302 := by
              intro h
              obtain ⟨p2331, p2332, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn314 hn315 hn316 hn317]
            show v0 = (op (op (op (node (node (node v2 v3) (node (node p2302 p2302) p2303)) (node v2 v3)) (node (node v0 v0) p2302)) (node (node (node v2 v3) (node (node p2302 p2302) p2303)) (node v2 v3))) (node (node (node v2 v3) (node (node p2302 p2302) p2303)) (node v2 v3)))
            by_cases hm318 : c1 (node (node (node v2 v3) (node (node p2302 p2302) p2303)) (node v2 v3)) (node (node v0 v0) p2302)
            · obtain ⟨p2333, p2334, p2335, ea318, eb318⟩ := c1_elim hm318
              have e318_0 : (node v0 v0) = v2 := by grind
              subst e318_0
              have e318_1 : v3 = p2302 := by grind
              subst e318_1
              have e318_2 : (node (node v0 v0) v3) = p2333 := by grind
              subst e318_2
              have e318_3 : v3 = p2334 := by grind
              subst e318_3
              have e318_4 : p2303 = p2335 := by grind
              subst e318_4
              rw [op_c1 hm318]
              show v0 = (op (op v3 (node (node (node (node v0 v0) v3) (node (node v3 v3) p2303)) (node (node v0 v0) v3))) (node (node (node (node v0 v0) v3) (node (node v3 v3) p2303)) (node (node v0 v0) v3)))
              have hn319 : ¬ c1 v3 (node (node (node (node v0 v0) v3) (node (node v3 v3) p2303)) (node (node v0 v0) v3)) := by
                intro h
                obtain ⟨p2352, p2353, p2354, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn320 : ¬ c2 v3 (node (node (node (node v0 v0) v3) (node (node v3 v3) p2303)) (node (node v0 v0) v3)) := by
                intro h
                obtain ⟨p2355, p2356, p2357, p2358, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn321 : ¬ c3 v3 (node (node (node (node v0 v0) v3) (node (node v3 v3) p2303)) (node (node v0 v0) v3)) := by
                intro h
                obtain ⟨p2359, p2360, p2361, p2362, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn322 : ¬ c4 v3 (node (node (node (node v0 v0) v3) (node (node v3 v3) p2303)) (node (node v0 v0) v3)) := by
                intro h
                obtain ⟨p2363, p2364, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn319 hn320 hn321 hn322]
              show v0 = (op (node v3 (node (node (node (node v0 v0) v3) (node (node v3 v3) p2303)) (node (node v0 v0) v3))) (node (node (node (node v0 v0) v3) (node (node v3 v3) p2303)) (node (node v0 v0) v3)))
              have hn323 : ¬ c1 (node v3 (node (node (node (node v0 v0) v3) (node (node v3 v3) p2303)) (node (node v0 v0) v3))) (node (node (node (node v0 v0) v3) (node (node v3 v3) p2303)) (node (node v0 v0) v3)) := by
                intro h
                obtain ⟨p2365, p2366, p2367, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn324 : ¬ c2 (node v3 (node (node (node (node v0 v0) v3) (node (node v3 v3) p2303)) (node (node v0 v0) v3))) (node (node (node (node v0 v0) v3) (node (node v3 v3) p2303)) (node (node v0 v0) v3)) := by
                intro h
                obtain ⟨p2368, p2369, p2370, p2371, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hy325 : c3 (node v3 (node (node (node (node v0 v0) v3) (node (node v3 v3) p2303)) (node (node v0 v0) v3))) (node (node (node (node v0 v0) v3) (node (node v3 v3) p2303)) (node (node v0 v0) v3)) := c3_intro v3 v0 v3 p2303
              rw [op_c3 hn323 hn324 hy325]
              show v0 = v0
              rfl
            · have hn326 : ¬ c2 (node (node (node v2 v3) (node (node p2302 p2302) p2303)) (node v2 v3)) (node (node v0 v0) p2302) := by
                intro h
                obtain ⟨p2376, p2377, p2378, p2379, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn327 : ¬ c3 (node (node (node v2 v3) (node (node p2302 p2302) p2303)) (node v2 v3)) (node (node v0 v0) p2302) := by
                intro h
                obtain ⟨p2380, p2381, p2382, p2383, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn328 : ¬ c4 (node (node (node v2 v3) (node (node p2302 p2302) p2303)) (node v2 v3)) (node (node v0 v0) p2302) := by
                intro h
                obtain ⟨p2384, p2385, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hm318 hn326 hn327 hn328]
              show v0 = (op (op (node (node (node (node v2 v3) (node (node p2302 p2302) p2303)) (node v2 v3)) (node (node v0 v0) p2302)) (node (node (node v2 v3) (node (node p2302 p2302) p2303)) (node v2 v3))) (node (node (node v2 v3) (node (node p2302 p2302) p2303)) (node v2 v3)))
              have hn329 : ¬ c1 (node (node (node (node v2 v3) (node (node p2302 p2302) p2303)) (node v2 v3)) (node (node v0 v0) p2302)) (node (node (node v2 v3) (node (node p2302 p2302) p2303)) (node v2 v3)) := by
                intro h
                obtain ⟨p2386, p2387, p2388, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn330 : ¬ c2 (node (node (node (node v2 v3) (node (node p2302 p2302) p2303)) (node v2 v3)) (node (node v0 v0) p2302)) (node (node (node v2 v3) (node (node p2302 p2302) p2303)) (node v2 v3)) := by
                intro h
                obtain ⟨p2389, p2390, p2391, p2392, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn331 : ¬ c3 (node (node (node (node v2 v3) (node (node p2302 p2302) p2303)) (node v2 v3)) (node (node v0 v0) p2302)) (node (node (node v2 v3) (node (node p2302 p2302) p2303)) (node v2 v3)) := by
                intro h
                obtain ⟨p2393, p2394, p2395, p2396, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn332 : ¬ c4 (node (node (node (node v2 v3) (node (node p2302 p2302) p2303)) (node v2 v3)) (node (node v0 v0) p2302)) (node (node (node v2 v3) (node (node p2302 p2302) p2303)) (node v2 v3)) := by
                intro h
                obtain ⟨p2397, p2398, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn329 hn330 hn331 hn332]
              show v0 = (op (node (node (node (node (node v2 v3) (node (node p2302 p2302) p2303)) (node v2 v3)) (node (node v0 v0) p2302)) (node (node (node v2 v3) (node (node p2302 p2302) p2303)) (node v2 v3))) (node (node (node v2 v3) (node (node p2302 p2302) p2303)) (node v2 v3)))
              have hy333 : c1 (node (node (node (node (node v2 v3) (node (node p2302 p2302) p2303)) (node v2 v3)) (node (node v0 v0) p2302)) (node (node (node v2 v3) (node (node p2302 p2302) p2303)) (node v2 v3))) (node (node (node v2 v3) (node (node p2302 p2302) p2303)) (node v2 v3)) := c1_intro (node (node (node v2 v3) (node (node p2302 p2302) p2303)) (node v2 v3)) v0 p2302
              rw [op_c1 hy333]
              show v0 = v0
              rfl
          · by_cases hm334 : c2 v1 (node v2 v3)
            · obtain ⟨p2402, p2403, p2404, p2405, ea334, eb334⟩ := c2_elim hm334
              have e334_0 : (node p2402 (node v2 (node (node p2404 p2404) (node (node p2402 p2402) (node (node v2 v2) p2405))))) = v1 := by grind
              subst e334_0
              have e334_1 : (node (node p2404 p2404) (node (node p2402 p2402) (node (node v2 v2) p2405))) = v3 := by grind
              subst e334_1
              have e334_2 : v2 = p2403 := by grind
              subst e334_2
              rw [op_c2 hm313 hm334]
              show v0 = (op (op (op (node p2402 (node v2 (node (node p2404 p2404) (node (node p2402 p2402) (node (node v2 v2) p2405))))) (op (node v0 v0) p2404)) (node p2402 (node v2 (node (node p2404 p2404) (node (node p2402 p2402) (node (node v2 v2) p2405)))))) (node p2402 (node v2 (node (node p2404 p2404) (node (node p2402 p2402) (node (node v2 v2) p2405))))))
              have hn335 : ¬ c1 (node v0 v0) p2404 := by
                intro h
                obtain ⟨p2426, p2427, p2428, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn336 : ¬ c2 (node v0 v0) p2404 := by
                intro h
                obtain ⟨p2429, p2430, p2431, p2432, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn337 : ¬ c3 (node v0 v0) p2404 := by
                intro h
                obtain ⟨p2433, p2434, p2435, p2436, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn338 : ¬ c4 (node v0 v0) p2404 := by
                intro h
                obtain ⟨p2437, p2438, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn335 hn336 hn337 hn338]
              show v0 = (op (op (op (node p2402 (node v2 (node (node p2404 p2404) (node (node p2402 p2402) (node (node v2 v2) p2405))))) (node (node v0 v0) p2404)) (node p2402 (node v2 (node (node p2404 p2404) (node (node p2402 p2402) (node (node v2 v2) p2405)))))) (node p2402 (node v2 (node (node p2404 p2404) (node (node p2402 p2402) (node (node v2 v2) p2405))))))
              have hn339 : ¬ c1 (node p2402 (node v2 (node (node p2404 p2404) (node (node p2402 p2402) (node (node v2 v2) p2405))))) (node (node v0 v0) p2404) := by
                intro h
                obtain ⟨p2439, p2440, p2441, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn340 : ¬ c2 (node p2402 (node v2 (node (node p2404 p2404) (node (node p2402 p2402) (node (node v2 v2) p2405))))) (node (node v0 v0) p2404) := by
                intro h
                obtain ⟨p2442, p2443, p2444, p2445, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn341 : ¬ c3 (node p2402 (node v2 (node (node p2404 p2404) (node (node p2402 p2402) (node (node v2 v2) p2405))))) (node (node v0 v0) p2404) := by
                intro h
                obtain ⟨p2446, p2447, p2448, p2449, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn342 : ¬ c4 (node p2402 (node v2 (node (node p2404 p2404) (node (node p2402 p2402) (node (node v2 v2) p2405))))) (node (node v0 v0) p2404) := by
                intro h
                obtain ⟨p2450, p2451, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn339 hn340 hn341 hn342]
              show v0 = (op (op (node (node p2402 (node v2 (node (node p2404 p2404) (node (node p2402 p2402) (node (node v2 v2) p2405))))) (node (node v0 v0) p2404)) (node p2402 (node v2 (node (node p2404 p2404) (node (node p2402 p2402) (node (node v2 v2) p2405)))))) (node p2402 (node v2 (node (node p2404 p2404) (node (node p2402 p2402) (node (node v2 v2) p2405))))))
              have hn343 : ¬ c1 (node (node p2402 (node v2 (node (node p2404 p2404) (node (node p2402 p2402) (node (node v2 v2) p2405))))) (node (node v0 v0) p2404)) (node p2402 (node v2 (node (node p2404 p2404) (node (node p2402 p2402) (node (node v2 v2) p2405))))) := by
                intro h
                obtain ⟨p2452, p2453, p2454, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn344 : ¬ c2 (node (node p2402 (node v2 (node (node p2404 p2404) (node (node p2402 p2402) (node (node v2 v2) p2405))))) (node (node v0 v0) p2404)) (node p2402 (node v2 (node (node p2404 p2404) (node (node p2402 p2402) (node (node v2 v2) p2405))))) := by
                intro h
                obtain ⟨p2455, p2456, p2457, p2458, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn345 : ¬ c3 (node (node p2402 (node v2 (node (node p2404 p2404) (node (node p2402 p2402) (node (node v2 v2) p2405))))) (node (node v0 v0) p2404)) (node p2402 (node v2 (node (node p2404 p2404) (node (node p2402 p2402) (node (node v2 v2) p2405))))) := by
                intro h
                obtain ⟨p2459, p2460, p2461, p2462, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn346 : ¬ c4 (node (node p2402 (node v2 (node (node p2404 p2404) (node (node p2402 p2402) (node (node v2 v2) p2405))))) (node (node v0 v0) p2404)) (node p2402 (node v2 (node (node p2404 p2404) (node (node p2402 p2402) (node (node v2 v2) p2405))))) := by
                intro h
                obtain ⟨p2463, p2464, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn343 hn344 hn345 hn346]
              show v0 = (op (node (node (node p2402 (node v2 (node (node p2404 p2404) (node (node p2402 p2402) (node (node v2 v2) p2405))))) (node (node v0 v0) p2404)) (node p2402 (node v2 (node (node p2404 p2404) (node (node p2402 p2402) (node (node v2 v2) p2405)))))) (node p2402 (node v2 (node (node p2404 p2404) (node (node p2402 p2402) (node (node v2 v2) p2405))))))
              have hy347 : c1 (node (node (node p2402 (node v2 (node (node p2404 p2404) (node (node p2402 p2402) (node (node v2 v2) p2405))))) (node (node v0 v0) p2404)) (node p2402 (node v2 (node (node p2404 p2404) (node (node p2402 p2402) (node (node v2 v2) p2405)))))) (node p2402 (node v2 (node (node p2404 p2404) (node (node p2402 p2402) (node (node v2 v2) p2405))))) := c1_intro (node p2402 (node v2 (node (node p2404 p2404) (node (node p2402 p2402) (node (node v2 v2) p2405))))) v0 p2404
              rw [op_c1 hy347]
              show v0 = v0
              rfl
            · by_cases hm348 : c3 v1 (node v2 v3)
              · obtain ⟨p2468, p2469, p2470, p2471, ea348, eb348⟩ := c3_elim hm348
                have e348_0 : (node p2468 (node (node (node (node p2469 p2469) p2470) (node (node p2468 p2468) p2471)) (node (node p2469 p2469) p2470))) = v1 := by grind
                subst e348_0
                have e348_1 : (node (node (node p2469 p2469) p2470) (node (node p2468 p2468) p2471)) = v2 := by grind
                subst e348_1
                have e348_2 : (node (node p2469 p2469) p2470) = v3 := by grind
                subst e348_2
                rw [op_c3 hm313 hm334 hm348]
                show v0 = (op (op (op (node p2468 (node (node (node (node p2469 p2469) p2470) (node (node p2468 p2468) p2471)) (node (node p2469 p2469) p2470))) (op (node v0 v0) p2469)) (node p2468 (node (node (node (node p2469 p2469) p2470) (node (node p2468 p2468) p2471)) (node (node p2469 p2469) p2470)))) (node p2468 (node (node (node (node p2469 p2469) p2470) (node (node p2468 p2468) p2471)) (node (node p2469 p2469) p2470))))
                have hn349 : ¬ c1 (node v0 v0) p2469 := by
                  intro h
                  obtain ⟨p2496, p2497, p2498, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn350 : ¬ c2 (node v0 v0) p2469 := by
                  intro h
                  obtain ⟨p2499, p2500, p2501, p2502, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn351 : ¬ c3 (node v0 v0) p2469 := by
                  intro h
                  obtain ⟨p2503, p2504, p2505, p2506, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn352 : ¬ c4 (node v0 v0) p2469 := by
                  intro h
                  obtain ⟨p2507, p2508, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                rw [op_free hn349 hn350 hn351 hn352]
                show v0 = (op (op (op (node p2468 (node (node (node (node p2469 p2469) p2470) (node (node p2468 p2468) p2471)) (node (node p2469 p2469) p2470))) (node (node v0 v0) p2469)) (node p2468 (node (node (node (node p2469 p2469) p2470) (node (node p2468 p2468) p2471)) (node (node p2469 p2469) p2470)))) (node p2468 (node (node (node (node p2469 p2469) p2470) (node (node p2468 p2468) p2471)) (node (node p2469 p2469) p2470))))
                have hn353 : ¬ c1 (node p2468 (node (node (node (node p2469 p2469) p2470) (node (node p2468 p2468) p2471)) (node (node p2469 p2469) p2470))) (node (node v0 v0) p2469) := by
                  intro h
                  obtain ⟨p2509, p2510, p2511, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn354 : ¬ c2 (node p2468 (node (node (node (node p2469 p2469) p2470) (node (node p2468 p2468) p2471)) (node (node p2469 p2469) p2470))) (node (node v0 v0) p2469) := by
                  intro h
                  obtain ⟨p2512, p2513, p2514, p2515, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn355 : ¬ c3 (node p2468 (node (node (node (node p2469 p2469) p2470) (node (node p2468 p2468) p2471)) (node (node p2469 p2469) p2470))) (node (node v0 v0) p2469) := by
                  intro h
                  obtain ⟨p2516, p2517, p2518, p2519, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn356 : ¬ c4 (node p2468 (node (node (node (node p2469 p2469) p2470) (node (node p2468 p2468) p2471)) (node (node p2469 p2469) p2470))) (node (node v0 v0) p2469) := by
                  intro h
                  obtain ⟨p2520, p2521, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                rw [op_free hn353 hn354 hn355 hn356]
                show v0 = (op (op (node (node p2468 (node (node (node (node p2469 p2469) p2470) (node (node p2468 p2468) p2471)) (node (node p2469 p2469) p2470))) (node (node v0 v0) p2469)) (node p2468 (node (node (node (node p2469 p2469) p2470) (node (node p2468 p2468) p2471)) (node (node p2469 p2469) p2470)))) (node p2468 (node (node (node (node p2469 p2469) p2470) (node (node p2468 p2468) p2471)) (node (node p2469 p2469) p2470))))
                have hn357 : ¬ c1 (node (node p2468 (node (node (node (node p2469 p2469) p2470) (node (node p2468 p2468) p2471)) (node (node p2469 p2469) p2470))) (node (node v0 v0) p2469)) (node p2468 (node (node (node (node p2469 p2469) p2470) (node (node p2468 p2468) p2471)) (node (node p2469 p2469) p2470))) := by
                  intro h
                  obtain ⟨p2522, p2523, p2524, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn358 : ¬ c2 (node (node p2468 (node (node (node (node p2469 p2469) p2470) (node (node p2468 p2468) p2471)) (node (node p2469 p2469) p2470))) (node (node v0 v0) p2469)) (node p2468 (node (node (node (node p2469 p2469) p2470) (node (node p2468 p2468) p2471)) (node (node p2469 p2469) p2470))) := by
                  intro h
                  obtain ⟨p2525, p2526, p2527, p2528, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn359 : ¬ c3 (node (node p2468 (node (node (node (node p2469 p2469) p2470) (node (node p2468 p2468) p2471)) (node (node p2469 p2469) p2470))) (node (node v0 v0) p2469)) (node p2468 (node (node (node (node p2469 p2469) p2470) (node (node p2468 p2468) p2471)) (node (node p2469 p2469) p2470))) := by
                  intro h
                  obtain ⟨p2529, p2530, p2531, p2532, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn360 : ¬ c4 (node (node p2468 (node (node (node (node p2469 p2469) p2470) (node (node p2468 p2468) p2471)) (node (node p2469 p2469) p2470))) (node (node v0 v0) p2469)) (node p2468 (node (node (node (node p2469 p2469) p2470) (node (node p2468 p2468) p2471)) (node (node p2469 p2469) p2470))) := by
                  intro h
                  obtain ⟨p2533, p2534, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                rw [op_free hn357 hn358 hn359 hn360]
                show v0 = (op (node (node (node p2468 (node (node (node (node p2469 p2469) p2470) (node (node p2468 p2468) p2471)) (node (node p2469 p2469) p2470))) (node (node v0 v0) p2469)) (node p2468 (node (node (node (node p2469 p2469) p2470) (node (node p2468 p2468) p2471)) (node (node p2469 p2469) p2470)))) (node p2468 (node (node (node (node p2469 p2469) p2470) (node (node p2468 p2468) p2471)) (node (node p2469 p2469) p2470))))
                have hy361 : c1 (node (node (node p2468 (node (node (node (node p2469 p2469) p2470) (node (node p2468 p2468) p2471)) (node (node p2469 p2469) p2470))) (node (node v0 v0) p2469)) (node p2468 (node (node (node (node p2469 p2469) p2470) (node (node p2468 p2468) p2471)) (node (node p2469 p2469) p2470)))) (node p2468 (node (node (node (node p2469 p2469) p2470) (node (node p2468 p2468) p2471)) (node (node p2469 p2469) p2470))) := c1_intro (node p2468 (node (node (node (node p2469 p2469) p2470) (node (node p2468 p2468) p2471)) (node (node p2469 p2469) p2470))) v0 p2469
                rw [op_c1 hy361]
                show v0 = v0
                rfl
              · by_cases hm362 : c4 v1 (node v2 v3)
                · obtain ⟨p2538, p2539, ea362, eb362⟩ := c4_elim hm362
                  have e362_0 : (node v2 (node v2 (node (node (node (node v2 v2) p2539) (node (node v2 v2) p2539)) (node (node v2 v2) p2539)))) = v1 := by grind
                  subst e362_0
                  have e362_1 : (node (node (node (node v2 v2) p2539) (node (node v2 v2) p2539)) (node (node v2 v2) p2539)) = v3 := by grind
                  subst e362_1
                  have e362_2 : v2 = p2538 := by grind
                  subst e362_2
                  rw [op_c4 hm313 hm334 hm348 hm362]
                  show v0 = (op (op (op (node v2 (node v2 (node (node (node (node v2 v2) p2539) (node (node v2 v2) p2539)) (node (node v2 v2) p2539)))) (op (node v0 v0) (node (node v2 v2) p2539))) (node v2 (node v2 (node (node (node (node v2 v2) p2539) (node (node v2 v2) p2539)) (node (node v2 v2) p2539))))) (node v2 (node v2 (node (node (node (node v2 v2) p2539) (node (node v2 v2) p2539)) (node (node v2 v2) p2539)))))
                  have hn363 : ¬ c1 (node v0 v0) (node (node v2 v2) p2539) := by
                    intro h
                    obtain ⟨p2566, p2567, p2568, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn364 : ¬ c2 (node v0 v0) (node (node v2 v2) p2539) := by
                    intro h
                    obtain ⟨p2569, p2570, p2571, p2572, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn365 : ¬ c3 (node v0 v0) (node (node v2 v2) p2539) := by
                    intro h
                    obtain ⟨p2573, p2574, p2575, p2576, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn366 : ¬ c4 (node v0 v0) (node (node v2 v2) p2539) := by
                    intro h
                    obtain ⟨p2577, p2578, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  rw [op_free hn363 hn364 hn365 hn366]
                  show v0 = (op (op (op (node v2 (node v2 (node (node (node (node v2 v2) p2539) (node (node v2 v2) p2539)) (node (node v2 v2) p2539)))) (node (node v0 v0) (node (node v2 v2) p2539))) (node v2 (node v2 (node (node (node (node v2 v2) p2539) (node (node v2 v2) p2539)) (node (node v2 v2) p2539))))) (node v2 (node v2 (node (node (node (node v2 v2) p2539) (node (node v2 v2) p2539)) (node (node v2 v2) p2539)))))
                  have hn367 : ¬ c1 (node v2 (node v2 (node (node (node (node v2 v2) p2539) (node (node v2 v2) p2539)) (node (node v2 v2) p2539)))) (node (node v0 v0) (node (node v2 v2) p2539)) := by
                    intro h
                    obtain ⟨p2579, p2580, p2581, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn368 : ¬ c2 (node v2 (node v2 (node (node (node (node v2 v2) p2539) (node (node v2 v2) p2539)) (node (node v2 v2) p2539)))) (node (node v0 v0) (node (node v2 v2) p2539)) := by
                    intro h
                    obtain ⟨p2582, p2583, p2584, p2585, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn369 : ¬ c3 (node v2 (node v2 (node (node (node (node v2 v2) p2539) (node (node v2 v2) p2539)) (node (node v2 v2) p2539)))) (node (node v0 v0) (node (node v2 v2) p2539)) := by
                    intro h
                    obtain ⟨p2586, p2587, p2588, p2589, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn370 : ¬ c4 (node v2 (node v2 (node (node (node (node v2 v2) p2539) (node (node v2 v2) p2539)) (node (node v2 v2) p2539)))) (node (node v0 v0) (node (node v2 v2) p2539)) := by
                    intro h
                    obtain ⟨p2590, p2591, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  rw [op_free hn367 hn368 hn369 hn370]
                  show v0 = (op (op (node (node v2 (node v2 (node (node (node (node v2 v2) p2539) (node (node v2 v2) p2539)) (node (node v2 v2) p2539)))) (node (node v0 v0) (node (node v2 v2) p2539))) (node v2 (node v2 (node (node (node (node v2 v2) p2539) (node (node v2 v2) p2539)) (node (node v2 v2) p2539))))) (node v2 (node v2 (node (node (node (node v2 v2) p2539) (node (node v2 v2) p2539)) (node (node v2 v2) p2539)))))
                  have hn371 : ¬ c1 (node (node v2 (node v2 (node (node (node (node v2 v2) p2539) (node (node v2 v2) p2539)) (node (node v2 v2) p2539)))) (node (node v0 v0) (node (node v2 v2) p2539))) (node v2 (node v2 (node (node (node (node v2 v2) p2539) (node (node v2 v2) p2539)) (node (node v2 v2) p2539)))) := by
                    intro h
                    obtain ⟨p2592, p2593, p2594, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn372 : ¬ c2 (node (node v2 (node v2 (node (node (node (node v2 v2) p2539) (node (node v2 v2) p2539)) (node (node v2 v2) p2539)))) (node (node v0 v0) (node (node v2 v2) p2539))) (node v2 (node v2 (node (node (node (node v2 v2) p2539) (node (node v2 v2) p2539)) (node (node v2 v2) p2539)))) := by
                    intro h
                    obtain ⟨p2595, p2596, p2597, p2598, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn373 : ¬ c3 (node (node v2 (node v2 (node (node (node (node v2 v2) p2539) (node (node v2 v2) p2539)) (node (node v2 v2) p2539)))) (node (node v0 v0) (node (node v2 v2) p2539))) (node v2 (node v2 (node (node (node (node v2 v2) p2539) (node (node v2 v2) p2539)) (node (node v2 v2) p2539)))) := by
                    intro h
                    obtain ⟨p2599, p2600, p2601, p2602, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn374 : ¬ c4 (node (node v2 (node v2 (node (node (node (node v2 v2) p2539) (node (node v2 v2) p2539)) (node (node v2 v2) p2539)))) (node (node v0 v0) (node (node v2 v2) p2539))) (node v2 (node v2 (node (node (node (node v2 v2) p2539) (node (node v2 v2) p2539)) (node (node v2 v2) p2539)))) := by
                    intro h
                    obtain ⟨p2603, p2604, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  rw [op_free hn371 hn372 hn373 hn374]
                  show v0 = (op (node (node (node v2 (node v2 (node (node (node (node v2 v2) p2539) (node (node v2 v2) p2539)) (node (node v2 v2) p2539)))) (node (node v0 v0) (node (node v2 v2) p2539))) (node v2 (node v2 (node (node (node (node v2 v2) p2539) (node (node v2 v2) p2539)) (node (node v2 v2) p2539))))) (node v2 (node v2 (node (node (node (node v2 v2) p2539) (node (node v2 v2) p2539)) (node (node v2 v2) p2539)))))
                  have hy375 : c1 (node (node (node v2 (node v2 (node (node (node (node v2 v2) p2539) (node (node v2 v2) p2539)) (node (node v2 v2) p2539)))) (node (node v0 v0) (node (node v2 v2) p2539))) (node v2 (node v2 (node (node (node (node v2 v2) p2539) (node (node v2 v2) p2539)) (node (node v2 v2) p2539))))) (node v2 (node v2 (node (node (node (node v2 v2) p2539) (node (node v2 v2) p2539)) (node (node v2 v2) p2539)))) := c1_intro (node v2 (node v2 (node (node (node (node v2 v2) p2539) (node (node v2 v2) p2539)) (node (node v2 v2) p2539)))) v0 (node (node v2 v2) p2539)
                  rw [op_c1 hy375]
                  show v0 = v0
                  rfl
                · rw [op_free hm313 hm334 hm348 hm362]
                  show v0 = (op (op (op v1 (op (node v0 v0) (node v1 (node v2 v3)))) v1) v1)
                  have hn376 : ¬ c1 (node v0 v0) (node v1 (node v2 v3)) := by
                    intro h
                    obtain ⟨p2608, p2609, p2610, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn377 : ¬ c2 (node v0 v0) (node v1 (node v2 v3)) := by
                    intro h
                    obtain ⟨p2611, p2612, p2613, p2614, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn378 : ¬ c3 (node v0 v0) (node v1 (node v2 v3)) := by
                    intro h
                    obtain ⟨p2615, p2616, p2617, p2618, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn379 : ¬ c4 (node v0 v0) (node v1 (node v2 v3)) := by
                    intro h
                    obtain ⟨p2619, p2620, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  rw [op_free hn376 hn377 hn378 hn379]
                  show v0 = (op (op (op v1 (node (node v0 v0) (node v1 (node v2 v3)))) v1) v1)
                  have hn380 : ¬ c1 v1 (node (node v0 v0) (node v1 (node v2 v3))) := by
                    intro h
                    obtain ⟨p2621, p2622, p2623, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn381 : ¬ c2 v1 (node (node v0 v0) (node v1 (node v2 v3))) := by
                    intro h
                    obtain ⟨p2624, p2625, p2626, p2627, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn382 : ¬ c3 v1 (node (node v0 v0) (node v1 (node v2 v3))) := by
                    intro h
                    obtain ⟨p2628, p2629, p2630, p2631, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn383 : ¬ c4 v1 (node (node v0 v0) (node v1 (node v2 v3))) := by
                    intro h
                    obtain ⟨p2632, p2633, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  rw [op_free hn380 hn381 hn382 hn383]
                  show v0 = (op (op (node v1 (node (node v0 v0) (node v1 (node v2 v3)))) v1) v1)
                  have hn384 : ¬ c1 (node v1 (node (node v0 v0) (node v1 (node v2 v3)))) v1 := by
                    intro h
                    obtain ⟨p2634, p2635, p2636, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn385 : ¬ c2 (node v1 (node (node v0 v0) (node v1 (node v2 v3)))) v1 := by
                    intro h
                    obtain ⟨p2637, p2638, p2639, p2640, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn386 : ¬ c3 (node v1 (node (node v0 v0) (node v1 (node v2 v3)))) v1 := by
                    intro h
                    obtain ⟨p2641, p2642, p2643, p2644, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn387 : ¬ c4 (node v1 (node (node v0 v0) (node v1 (node v2 v3)))) v1 := by
                    intro h
                    obtain ⟨p2645, p2646, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  rw [op_free hn384 hn385 hn386 hn387]
                  show v0 = (op (node (node v1 (node (node v0 v0) (node v1 (node v2 v3)))) v1) v1)
                  have hy388 : c1 (node (node v1 (node (node v0 v0) (node v1 (node v2 v3)))) v1) v1 := c1_intro v1 v0 (node v1 (node v2 v3))
                  rw [op_c1 hy388]
                  show v0 = v0
                  rfl

end MDLab.TermModel.A281c221bcf

#print axioms MDLab.TermModel.A281c221bcf.law
