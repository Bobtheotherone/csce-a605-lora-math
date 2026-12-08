/-!
# A term model for  x = ((y*((x*x)*((z*(z*w))*z)))*y)*y  (4 rules)

Written by p8/leanmodel9.py from the exact completion (p8/kb9.py) of the law.  Carrier: all binary trees;
product: the first rule whose left side the pair matches, else the node.  Core Lean 4, no imports.
-/

namespace MDLab.TermModel.A2acbf13247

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

theorem law (v0 v1 v2 v3 : Tr) : v0 = (op (op (op v1 (op (op v0 v0) (op (op v2 (op v2 v3)) v2))) v1) v1) := by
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
  show v0 = (op (op (op v1 (op (node v0 v0) (op (op v2 (op v2 v3)) v2))) v1) v1)
  by_cases hm5 : c1 v2 v3
  · obtain ⟨p1013, p1014, p1015, ea5, eb5⟩ := c1_elim hm5
    have e5_0 : (node (node v3 (node (node p1014 p1014) p1015)) v3) = v2 := by grind
    subst e5_0
    have e5_1 : v3 = p1013 := by grind
    subst e5_1
    rw [op_c1 hm5]
    show v0 = (op (op (op v1 (op (node v0 v0) (op (op (node (node v3 (node (node p1014 p1014) p1015)) v3) p1014) (node (node v3 (node (node p1014 p1014) p1015)) v3)))) v1) v1)
    by_cases hm6 : c1 (node (node v3 (node (node p1014 p1014) p1015)) v3) p1014
    · obtain ⟨p1019, p1020, p1021, ea6, eb6⟩ := c1_elim hm6
      have e6_0 : v3 = p1014 := by grind
      subst e6_0
      have e6_1 : v3 = p1019 := by grind
      subst e6_1
      have e6_2 : v3 = p1020 := by grind
      subst e6_2
      have e6_3 : p1015 = p1021 := by grind
      subst e6_3
      rw [op_c1 hm6]
      show v0 = (op (op (op v1 (op (node v0 v0) (op v3 (node (node v3 (node (node v3 v3) p1015)) v3)))) v1) v1)
      have hn7 : ¬ c1 v3 (node (node v3 (node (node v3 v3) p1015)) v3) := by
        intro h
        obtain ⟨p1025, p1026, p1027, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn8 : ¬ c2 v3 (node (node v3 (node (node v3 v3) p1015)) v3) := by
        intro h
        obtain ⟨p1028, p1029, p1030, p1031, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn9 : ¬ c3 v3 (node (node v3 (node (node v3 v3) p1015)) v3) := by
        intro h
        obtain ⟨p1032, p1033, p1034, p1035, ea, eb⟩ := c3_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn10 : ¬ c4 v3 (node (node v3 (node (node v3 v3) p1015)) v3) := by
        intro h
        obtain ⟨p1036, p1037, ea, eb⟩ := c4_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      rw [op_free hn7 hn8 hn9 hn10]
      show v0 = (op (op (op v1 (op (node v0 v0) (node v3 (node (node v3 (node (node v3 v3) p1015)) v3)))) v1) v1)
      have hn11 : ¬ c1 (node v0 v0) (node v3 (node (node v3 (node (node v3 v3) p1015)) v3)) := by
        intro h
        obtain ⟨p1038, p1039, p1040, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn12 : ¬ c2 (node v0 v0) (node v3 (node (node v3 (node (node v3 v3) p1015)) v3)) := by
        intro h
        obtain ⟨p1041, p1042, p1043, p1044, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn13 : ¬ c3 (node v0 v0) (node v3 (node (node v3 (node (node v3 v3) p1015)) v3)) := by
        intro h
        obtain ⟨p1045, p1046, p1047, p1048, ea, eb⟩ := c3_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn14 : ¬ c4 (node v0 v0) (node v3 (node (node v3 (node (node v3 v3) p1015)) v3)) := by
        intro h
        obtain ⟨p1049, p1050, ea, eb⟩ := c4_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      rw [op_free hn11 hn12 hn13 hn14]
      show v0 = (op (op (op v1 (node (node v0 v0) (node v3 (node (node v3 (node (node v3 v3) p1015)) v3)))) v1) v1)
      by_cases hm15 : c1 v1 (node (node v0 v0) (node v3 (node (node v3 (node (node v3 v3) p1015)) v3)))
      · obtain ⟨p1051, p1052, p1053, ea15, eb15⟩ := c1_elim hm15
        have e15_0 : (node (node (node (node v0 v0) (node v3 (node (node v3 (node (node v3 v3) p1015)) v3))) (node (node p1052 p1052) p1053)) (node (node v0 v0) (node v3 (node (node v3 (node (node v3 v3) p1015)) v3)))) = v1 := by grind
        subst e15_0
        have e15_1 : (node (node v0 v0) (node v3 (node (node v3 (node (node v3 v3) p1015)) v3))) = p1051 := by grind
        subst e15_1
        rw [op_c1 hm15]
        show v0 = (op (op p1052 (node (node (node (node v0 v0) (node v3 (node (node v3 (node (node v3 v3) p1015)) v3))) (node (node p1052 p1052) p1053)) (node (node v0 v0) (node v3 (node (node v3 (node (node v3 v3) p1015)) v3))))) (node (node (node (node v0 v0) (node v3 (node (node v3 (node (node v3 v3) p1015)) v3))) (node (node p1052 p1052) p1053)) (node (node v0 v0) (node v3 (node (node v3 (node (node v3 v3) p1015)) v3)))))
        have hn16 : ¬ c1 p1052 (node (node (node (node v0 v0) (node v3 (node (node v3 (node (node v3 v3) p1015)) v3))) (node (node p1052 p1052) p1053)) (node (node v0 v0) (node v3 (node (node v3 (node (node v3 v3) p1015)) v3)))) := by
          intro h
          obtain ⟨p1057, p1058, p1059, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn17 : ¬ c2 p1052 (node (node (node (node v0 v0) (node v3 (node (node v3 (node (node v3 v3) p1015)) v3))) (node (node p1052 p1052) p1053)) (node (node v0 v0) (node v3 (node (node v3 (node (node v3 v3) p1015)) v3)))) := by
          intro h
          obtain ⟨p1060, p1061, p1062, p1063, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn18 : ¬ c3 p1052 (node (node (node (node v0 v0) (node v3 (node (node v3 (node (node v3 v3) p1015)) v3))) (node (node p1052 p1052) p1053)) (node (node v0 v0) (node v3 (node (node v3 (node (node v3 v3) p1015)) v3)))) := by
          intro h
          obtain ⟨p1064, p1065, p1066, p1067, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn19 : ¬ c4 p1052 (node (node (node (node v0 v0) (node v3 (node (node v3 (node (node v3 v3) p1015)) v3))) (node (node p1052 p1052) p1053)) (node (node v0 v0) (node v3 (node (node v3 (node (node v3 v3) p1015)) v3)))) := by
          intro h
          obtain ⟨p1068, p1069, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn16 hn17 hn18 hn19]
        show v0 = (op (node p1052 (node (node (node (node v0 v0) (node v3 (node (node v3 (node (node v3 v3) p1015)) v3))) (node (node p1052 p1052) p1053)) (node (node v0 v0) (node v3 (node (node v3 (node (node v3 v3) p1015)) v3))))) (node (node (node (node v0 v0) (node v3 (node (node v3 (node (node v3 v3) p1015)) v3))) (node (node p1052 p1052) p1053)) (node (node v0 v0) (node v3 (node (node v3 (node (node v3 v3) p1015)) v3)))))
        have hn20 : ¬ c1 (node p1052 (node (node (node (node v0 v0) (node v3 (node (node v3 (node (node v3 v3) p1015)) v3))) (node (node p1052 p1052) p1053)) (node (node v0 v0) (node v3 (node (node v3 (node (node v3 v3) p1015)) v3))))) (node (node (node (node v0 v0) (node v3 (node (node v3 (node (node v3 v3) p1015)) v3))) (node (node p1052 p1052) p1053)) (node (node v0 v0) (node v3 (node (node v3 (node (node v3 v3) p1015)) v3)))) := by
          intro h
          obtain ⟨p1070, p1071, p1072, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn21 : ¬ c2 (node p1052 (node (node (node (node v0 v0) (node v3 (node (node v3 (node (node v3 v3) p1015)) v3))) (node (node p1052 p1052) p1053)) (node (node v0 v0) (node v3 (node (node v3 (node (node v3 v3) p1015)) v3))))) (node (node (node (node v0 v0) (node v3 (node (node v3 (node (node v3 v3) p1015)) v3))) (node (node p1052 p1052) p1053)) (node (node v0 v0) (node v3 (node (node v3 (node (node v3 v3) p1015)) v3)))) := by
          intro h
          obtain ⟨p1073, p1074, p1075, p1076, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hy22 : c3 (node p1052 (node (node (node (node v0 v0) (node v3 (node (node v3 (node (node v3 v3) p1015)) v3))) (node (node p1052 p1052) p1053)) (node (node v0 v0) (node v3 (node (node v3 (node (node v3 v3) p1015)) v3))))) (node (node (node (node v0 v0) (node v3 (node (node v3 (node (node v3 v3) p1015)) v3))) (node (node p1052 p1052) p1053)) (node (node v0 v0) (node v3 (node (node v3 (node (node v3 v3) p1015)) v3)))) := c3_intro p1052 v0 (node v3 (node (node v3 (node (node v3 v3) p1015)) v3)) p1053
        rw [op_c3 hn20 hn21 hy22]
        show v0 = v0
        rfl
      · have hn23 : ¬ c2 v1 (node (node v0 v0) (node v3 (node (node v3 (node (node v3 v3) p1015)) v3))) := by
          intro h
          obtain ⟨p1081, p1082, p1083, p1084, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        by_cases hm24 : c3 v1 (node (node v0 v0) (node v3 (node (node v3 (node (node v3 v3) p1015)) v3)))
        · obtain ⟨p1085, p1086, p1087, p1088, ea24, eb24⟩ := c3_elim hm24
          have e24_0 : (node (node p1085 p1085) (node (node (node p1085 p1085) (node (node (node p1085 p1085) (node p1085 p1085)) p1015)) (node p1085 p1085))) = v0 := by grind
          subst e24_0
          have e24_1 : (node p1085 (node (node (node (node p1085 p1085) (node (node (node p1085 p1085) (node (node (node p1085 p1085) (node p1085 p1085)) p1015)) (node p1085 p1085))) (node (node p1085 p1085) (node (node (node p1085 p1085) (node (node (node p1085 p1085) (node p1085 p1085)) p1015)) (node p1085 p1085)))) (node (node p1085 p1085) (node (node (node p1085 p1085) (node (node (node p1085 p1085) (node p1085 p1085)) p1015)) (node p1085 p1085))))) = v1 := by grind
          subst e24_1
          have e24_2 : (node p1085 p1085) = v3 := by grind
          subst e24_2
          have e24_3 : p1085 = p1086 := by grind
          subst e24_3
          have e24_4 : (node (node (node p1085 p1085) (node (node (node p1085 p1085) (node p1085 p1085)) p1015)) (node p1085 p1085)) = p1087 := by grind
          subst e24_4
          have e24_5 : (node (node (node p1085 p1085) (node (node (node p1085 p1085) (node p1085 p1085)) p1015)) (node p1085 p1085)) = p1088 := by grind
          subst e24_5
          rw [op_c3 hm15 hn23 hm24]
          show (node (node p1085 p1085) (node (node (node p1085 p1085) (node (node (node p1085 p1085) (node p1085 p1085)) p1015)) (node p1085 p1085))) = (op (op p1085 (node p1085 (node (node (node (node p1085 p1085) (node (node (node p1085 p1085) (node (node (node p1085 p1085) (node p1085 p1085)) p1015)) (node p1085 p1085))) (node (node p1085 p1085) (node (node (node p1085 p1085) (node (node (node p1085 p1085) (node p1085 p1085)) p1015)) (node p1085 p1085)))) (node (node p1085 p1085) (node (node (node p1085 p1085) (node (node (node p1085 p1085) (node p1085 p1085)) p1015)) (node p1085 p1085)))))) (node p1085 (node (node (node (node p1085 p1085) (node (node (node p1085 p1085) (node (node (node p1085 p1085) (node p1085 p1085)) p1015)) (node p1085 p1085))) (node (node p1085 p1085) (node (node (node p1085 p1085) (node (node (node p1085 p1085) (node p1085 p1085)) p1015)) (node p1085 p1085)))) (node (node p1085 p1085) (node (node (node p1085 p1085) (node (node (node p1085 p1085) (node p1085 p1085)) p1015)) (node p1085 p1085))))))
          have hn25 : ¬ c1 p1085 (node p1085 (node (node (node (node p1085 p1085) (node (node (node p1085 p1085) (node (node (node p1085 p1085) (node p1085 p1085)) p1015)) (node p1085 p1085))) (node (node p1085 p1085) (node (node (node p1085 p1085) (node (node (node p1085 p1085) (node p1085 p1085)) p1015)) (node p1085 p1085)))) (node (node p1085 p1085) (node (node (node p1085 p1085) (node (node (node p1085 p1085) (node p1085 p1085)) p1015)) (node p1085 p1085))))) := by
            intro h
            obtain ⟨p1096, p1097, p1098, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn26 : ¬ c2 p1085 (node p1085 (node (node (node (node p1085 p1085) (node (node (node p1085 p1085) (node (node (node p1085 p1085) (node p1085 p1085)) p1015)) (node p1085 p1085))) (node (node p1085 p1085) (node (node (node p1085 p1085) (node (node (node p1085 p1085) (node p1085 p1085)) p1015)) (node p1085 p1085)))) (node (node p1085 p1085) (node (node (node p1085 p1085) (node (node (node p1085 p1085) (node p1085 p1085)) p1015)) (node p1085 p1085))))) := by
            intro h
            obtain ⟨p1099, p1100, p1101, p1102, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn27 : ¬ c3 p1085 (node p1085 (node (node (node (node p1085 p1085) (node (node (node p1085 p1085) (node (node (node p1085 p1085) (node p1085 p1085)) p1015)) (node p1085 p1085))) (node (node p1085 p1085) (node (node (node p1085 p1085) (node (node (node p1085 p1085) (node p1085 p1085)) p1015)) (node p1085 p1085)))) (node (node p1085 p1085) (node (node (node p1085 p1085) (node (node (node p1085 p1085) (node p1085 p1085)) p1015)) (node p1085 p1085))))) := by
            intro h
            obtain ⟨p1103, p1104, p1105, p1106, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn28 : ¬ c4 p1085 (node p1085 (node (node (node (node p1085 p1085) (node (node (node p1085 p1085) (node (node (node p1085 p1085) (node p1085 p1085)) p1015)) (node p1085 p1085))) (node (node p1085 p1085) (node (node (node p1085 p1085) (node (node (node p1085 p1085) (node p1085 p1085)) p1015)) (node p1085 p1085)))) (node (node p1085 p1085) (node (node (node p1085 p1085) (node (node (node p1085 p1085) (node p1085 p1085)) p1015)) (node p1085 p1085))))) := by
            intro h
            obtain ⟨p1107, p1108, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn25 hn26 hn27 hn28]
          show (node (node p1085 p1085) (node (node (node p1085 p1085) (node (node (node p1085 p1085) (node p1085 p1085)) p1015)) (node p1085 p1085))) = (op (node p1085 (node p1085 (node (node (node (node p1085 p1085) (node (node (node p1085 p1085) (node (node (node p1085 p1085) (node p1085 p1085)) p1015)) (node p1085 p1085))) (node (node p1085 p1085) (node (node (node p1085 p1085) (node (node (node p1085 p1085) (node p1085 p1085)) p1015)) (node p1085 p1085)))) (node (node p1085 p1085) (node (node (node p1085 p1085) (node (node (node p1085 p1085) (node p1085 p1085)) p1015)) (node p1085 p1085)))))) (node p1085 (node (node (node (node p1085 p1085) (node (node (node p1085 p1085) (node (node (node p1085 p1085) (node p1085 p1085)) p1015)) (node p1085 p1085))) (node (node p1085 p1085) (node (node (node p1085 p1085) (node (node (node p1085 p1085) (node p1085 p1085)) p1015)) (node p1085 p1085)))) (node (node p1085 p1085) (node (node (node p1085 p1085) (node (node (node p1085 p1085) (node p1085 p1085)) p1015)) (node p1085 p1085))))))
          have hn29 : ¬ c1 (node p1085 (node p1085 (node (node (node (node p1085 p1085) (node (node (node p1085 p1085) (node (node (node p1085 p1085) (node p1085 p1085)) p1015)) (node p1085 p1085))) (node (node p1085 p1085) (node (node (node p1085 p1085) (node (node (node p1085 p1085) (node p1085 p1085)) p1015)) (node p1085 p1085)))) (node (node p1085 p1085) (node (node (node p1085 p1085) (node (node (node p1085 p1085) (node p1085 p1085)) p1015)) (node p1085 p1085)))))) (node p1085 (node (node (node (node p1085 p1085) (node (node (node p1085 p1085) (node (node (node p1085 p1085) (node p1085 p1085)) p1015)) (node p1085 p1085))) (node (node p1085 p1085) (node (node (node p1085 p1085) (node (node (node p1085 p1085) (node p1085 p1085)) p1015)) (node p1085 p1085)))) (node (node p1085 p1085) (node (node (node p1085 p1085) (node (node (node p1085 p1085) (node p1085 p1085)) p1015)) (node p1085 p1085))))) := by
            intro h
            obtain ⟨p1109, p1110, p1111, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn30 : ¬ c2 (node p1085 (node p1085 (node (node (node (node p1085 p1085) (node (node (node p1085 p1085) (node (node (node p1085 p1085) (node p1085 p1085)) p1015)) (node p1085 p1085))) (node (node p1085 p1085) (node (node (node p1085 p1085) (node (node (node p1085 p1085) (node p1085 p1085)) p1015)) (node p1085 p1085)))) (node (node p1085 p1085) (node (node (node p1085 p1085) (node (node (node p1085 p1085) (node p1085 p1085)) p1015)) (node p1085 p1085)))))) (node p1085 (node (node (node (node p1085 p1085) (node (node (node p1085 p1085) (node (node (node p1085 p1085) (node p1085 p1085)) p1015)) (node p1085 p1085))) (node (node p1085 p1085) (node (node (node p1085 p1085) (node (node (node p1085 p1085) (node p1085 p1085)) p1015)) (node p1085 p1085)))) (node (node p1085 p1085) (node (node (node p1085 p1085) (node (node (node p1085 p1085) (node p1085 p1085)) p1015)) (node p1085 p1085))))) := by
            intro h
            obtain ⟨p1112, p1113, p1114, p1115, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn31 : ¬ c3 (node p1085 (node p1085 (node (node (node (node p1085 p1085) (node (node (node p1085 p1085) (node (node (node p1085 p1085) (node p1085 p1085)) p1015)) (node p1085 p1085))) (node (node p1085 p1085) (node (node (node p1085 p1085) (node (node (node p1085 p1085) (node p1085 p1085)) p1015)) (node p1085 p1085)))) (node (node p1085 p1085) (node (node (node p1085 p1085) (node (node (node p1085 p1085) (node p1085 p1085)) p1015)) (node p1085 p1085)))))) (node p1085 (node (node (node (node p1085 p1085) (node (node (node p1085 p1085) (node (node (node p1085 p1085) (node p1085 p1085)) p1015)) (node p1085 p1085))) (node (node p1085 p1085) (node (node (node p1085 p1085) (node (node (node p1085 p1085) (node p1085 p1085)) p1015)) (node p1085 p1085)))) (node (node p1085 p1085) (node (node (node p1085 p1085) (node (node (node p1085 p1085) (node p1085 p1085)) p1015)) (node p1085 p1085))))) := by
            intro h
            obtain ⟨p1116, p1117, p1118, p1119, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hy32 : c4 (node p1085 (node p1085 (node (node (node (node p1085 p1085) (node (node (node p1085 p1085) (node (node (node p1085 p1085) (node p1085 p1085)) p1015)) (node p1085 p1085))) (node (node p1085 p1085) (node (node (node p1085 p1085) (node (node (node p1085 p1085) (node p1085 p1085)) p1015)) (node p1085 p1085)))) (node (node p1085 p1085) (node (node (node p1085 p1085) (node (node (node p1085 p1085) (node p1085 p1085)) p1015)) (node p1085 p1085)))))) (node p1085 (node (node (node (node p1085 p1085) (node (node (node p1085 p1085) (node (node (node p1085 p1085) (node p1085 p1085)) p1015)) (node p1085 p1085))) (node (node p1085 p1085) (node (node (node p1085 p1085) (node (node (node p1085 p1085) (node p1085 p1085)) p1015)) (node p1085 p1085)))) (node (node p1085 p1085) (node (node (node p1085 p1085) (node (node (node p1085 p1085) (node p1085 p1085)) p1015)) (node p1085 p1085))))) := c4_intro p1085 (node (node (node p1085 p1085) (node (node (node p1085 p1085) (node p1085 p1085)) p1015)) (node p1085 p1085))
          rw [op_c4 hn29 hn30 hn31 hy32]
          show (node (node p1085 p1085) (node (node (node p1085 p1085) (node (node (node p1085 p1085) (node p1085 p1085)) p1015)) (node p1085 p1085))) = (node (node p1085 p1085) (node (node (node p1085 p1085) (node (node (node p1085 p1085) (node p1085 p1085)) p1015)) (node p1085 p1085)))
          rfl
        · have hn33 : ¬ c4 v1 (node (node v0 v0) (node v3 (node (node v3 (node (node v3 v3) p1015)) v3))) := by
            intro h
            obtain ⟨p1122, p1123, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hm15 hn23 hm24 hn33]
          show v0 = (op (op (node v1 (node (node v0 v0) (node v3 (node (node v3 (node (node v3 v3) p1015)) v3)))) v1) v1)
          have hn34 : ¬ c1 (node v1 (node (node v0 v0) (node v3 (node (node v3 (node (node v3 v3) p1015)) v3)))) v1 := by
            intro h
            obtain ⟨p1124, p1125, p1126, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn35 : ¬ c2 (node v1 (node (node v0 v0) (node v3 (node (node v3 (node (node v3 v3) p1015)) v3)))) v1 := by
            intro h
            obtain ⟨p1127, p1128, p1129, p1130, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn36 : ¬ c3 (node v1 (node (node v0 v0) (node v3 (node (node v3 (node (node v3 v3) p1015)) v3)))) v1 := by
            intro h
            obtain ⟨p1131, p1132, p1133, p1134, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn37 : ¬ c4 (node v1 (node (node v0 v0) (node v3 (node (node v3 (node (node v3 v3) p1015)) v3)))) v1 := by
            intro h
            obtain ⟨p1135, p1136, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn34 hn35 hn36 hn37]
          show v0 = (op (node (node v1 (node (node v0 v0) (node v3 (node (node v3 (node (node v3 v3) p1015)) v3)))) v1) v1)
          have hy38 : c1 (node (node v1 (node (node v0 v0) (node v3 (node (node v3 (node (node v3 v3) p1015)) v3)))) v1) v1 := c1_intro v1 v0 (node v3 (node (node v3 (node (node v3 v3) p1015)) v3))
          rw [op_c1 hy38]
          show v0 = v0
          rfl
    · have hn39 : ¬ c2 (node (node v3 (node (node p1014 p1014) p1015)) v3) p1014 := by
        intro h
        obtain ⟨p1140, p1141, p1142, p1143, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn40 : ¬ c3 (node (node v3 (node (node p1014 p1014) p1015)) v3) p1014 := by
        intro h
        obtain ⟨p1144, p1145, p1146, p1147, ea, eb⟩ := c3_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn41 : ¬ c4 (node (node v3 (node (node p1014 p1014) p1015)) v3) p1014 := by
        intro h
        obtain ⟨p1148, p1149, ea, eb⟩ := c4_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      rw [op_free hm6 hn39 hn40 hn41]
      show v0 = (op (op (op v1 (op (node v0 v0) (op (node (node (node v3 (node (node p1014 p1014) p1015)) v3) p1014) (node (node v3 (node (node p1014 p1014) p1015)) v3)))) v1) v1)
      have hn42 : ¬ c1 (node (node (node v3 (node (node p1014 p1014) p1015)) v3) p1014) (node (node v3 (node (node p1014 p1014) p1015)) v3) := by
        intro h
        obtain ⟨p1150, p1151, p1152, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn43 : ¬ c2 (node (node (node v3 (node (node p1014 p1014) p1015)) v3) p1014) (node (node v3 (node (node p1014 p1014) p1015)) v3) := by
        intro h
        obtain ⟨p1153, p1154, p1155, p1156, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn44 : ¬ c3 (node (node (node v3 (node (node p1014 p1014) p1015)) v3) p1014) (node (node v3 (node (node p1014 p1014) p1015)) v3) := by
        intro h
        obtain ⟨p1157, p1158, p1159, p1160, ea, eb⟩ := c3_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn45 : ¬ c4 (node (node (node v3 (node (node p1014 p1014) p1015)) v3) p1014) (node (node v3 (node (node p1014 p1014) p1015)) v3) := by
        intro h
        obtain ⟨p1161, p1162, ea, eb⟩ := c4_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      rw [op_free hn42 hn43 hn44 hn45]
      show v0 = (op (op (op v1 (op (node v0 v0) (node (node (node (node v3 (node (node p1014 p1014) p1015)) v3) p1014) (node (node v3 (node (node p1014 p1014) p1015)) v3)))) v1) v1)
      have hn46 : ¬ c1 (node v0 v0) (node (node (node (node v3 (node (node p1014 p1014) p1015)) v3) p1014) (node (node v3 (node (node p1014 p1014) p1015)) v3)) := by
        intro h
        obtain ⟨p1163, p1164, p1165, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn47 : ¬ c2 (node v0 v0) (node (node (node (node v3 (node (node p1014 p1014) p1015)) v3) p1014) (node (node v3 (node (node p1014 p1014) p1015)) v3)) := by
        intro h
        obtain ⟨p1166, p1167, p1168, p1169, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn48 : ¬ c3 (node v0 v0) (node (node (node (node v3 (node (node p1014 p1014) p1015)) v3) p1014) (node (node v3 (node (node p1014 p1014) p1015)) v3)) := by
        intro h
        obtain ⟨p1170, p1171, p1172, p1173, ea, eb⟩ := c3_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn49 : ¬ c4 (node v0 v0) (node (node (node (node v3 (node (node p1014 p1014) p1015)) v3) p1014) (node (node v3 (node (node p1014 p1014) p1015)) v3)) := by
        intro h
        obtain ⟨p1174, p1175, ea, eb⟩ := c4_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      rw [op_free hn46 hn47 hn48 hn49]
      show v0 = (op (op (op v1 (node (node v0 v0) (node (node (node (node v3 (node (node p1014 p1014) p1015)) v3) p1014) (node (node v3 (node (node p1014 p1014) p1015)) v3)))) v1) v1)
      by_cases hm50 : c1 v1 (node (node v0 v0) (node (node (node (node v3 (node (node p1014 p1014) p1015)) v3) p1014) (node (node v3 (node (node p1014 p1014) p1015)) v3)))
      · obtain ⟨p1176, p1177, p1178, ea50, eb50⟩ := c1_elim hm50
        have e50_0 : (node (node (node (node v0 v0) (node (node (node (node v3 (node (node p1014 p1014) p1015)) v3) p1014) (node (node v3 (node (node p1014 p1014) p1015)) v3))) (node (node p1177 p1177) p1178)) (node (node v0 v0) (node (node (node (node v3 (node (node p1014 p1014) p1015)) v3) p1014) (node (node v3 (node (node p1014 p1014) p1015)) v3)))) = v1 := by grind
        subst e50_0
        have e50_1 : (node (node v0 v0) (node (node (node (node v3 (node (node p1014 p1014) p1015)) v3) p1014) (node (node v3 (node (node p1014 p1014) p1015)) v3))) = p1176 := by grind
        subst e50_1
        rw [op_c1 hm50]
        show v0 = (op (op p1177 (node (node (node (node v0 v0) (node (node (node (node v3 (node (node p1014 p1014) p1015)) v3) p1014) (node (node v3 (node (node p1014 p1014) p1015)) v3))) (node (node p1177 p1177) p1178)) (node (node v0 v0) (node (node (node (node v3 (node (node p1014 p1014) p1015)) v3) p1014) (node (node v3 (node (node p1014 p1014) p1015)) v3))))) (node (node (node (node v0 v0) (node (node (node (node v3 (node (node p1014 p1014) p1015)) v3) p1014) (node (node v3 (node (node p1014 p1014) p1015)) v3))) (node (node p1177 p1177) p1178)) (node (node v0 v0) (node (node (node (node v3 (node (node p1014 p1014) p1015)) v3) p1014) (node (node v3 (node (node p1014 p1014) p1015)) v3)))))
        have hn51 : ¬ c1 p1177 (node (node (node (node v0 v0) (node (node (node (node v3 (node (node p1014 p1014) p1015)) v3) p1014) (node (node v3 (node (node p1014 p1014) p1015)) v3))) (node (node p1177 p1177) p1178)) (node (node v0 v0) (node (node (node (node v3 (node (node p1014 p1014) p1015)) v3) p1014) (node (node v3 (node (node p1014 p1014) p1015)) v3)))) := by
          intro h
          obtain ⟨p1185, p1186, p1187, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn52 : ¬ c2 p1177 (node (node (node (node v0 v0) (node (node (node (node v3 (node (node p1014 p1014) p1015)) v3) p1014) (node (node v3 (node (node p1014 p1014) p1015)) v3))) (node (node p1177 p1177) p1178)) (node (node v0 v0) (node (node (node (node v3 (node (node p1014 p1014) p1015)) v3) p1014) (node (node v3 (node (node p1014 p1014) p1015)) v3)))) := by
          intro h
          obtain ⟨p1188, p1189, p1190, p1191, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn53 : ¬ c3 p1177 (node (node (node (node v0 v0) (node (node (node (node v3 (node (node p1014 p1014) p1015)) v3) p1014) (node (node v3 (node (node p1014 p1014) p1015)) v3))) (node (node p1177 p1177) p1178)) (node (node v0 v0) (node (node (node (node v3 (node (node p1014 p1014) p1015)) v3) p1014) (node (node v3 (node (node p1014 p1014) p1015)) v3)))) := by
          intro h
          obtain ⟨p1192, p1193, p1194, p1195, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn54 : ¬ c4 p1177 (node (node (node (node v0 v0) (node (node (node (node v3 (node (node p1014 p1014) p1015)) v3) p1014) (node (node v3 (node (node p1014 p1014) p1015)) v3))) (node (node p1177 p1177) p1178)) (node (node v0 v0) (node (node (node (node v3 (node (node p1014 p1014) p1015)) v3) p1014) (node (node v3 (node (node p1014 p1014) p1015)) v3)))) := by
          intro h
          obtain ⟨p1196, p1197, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn51 hn52 hn53 hn54]
        show v0 = (op (node p1177 (node (node (node (node v0 v0) (node (node (node (node v3 (node (node p1014 p1014) p1015)) v3) p1014) (node (node v3 (node (node p1014 p1014) p1015)) v3))) (node (node p1177 p1177) p1178)) (node (node v0 v0) (node (node (node (node v3 (node (node p1014 p1014) p1015)) v3) p1014) (node (node v3 (node (node p1014 p1014) p1015)) v3))))) (node (node (node (node v0 v0) (node (node (node (node v3 (node (node p1014 p1014) p1015)) v3) p1014) (node (node v3 (node (node p1014 p1014) p1015)) v3))) (node (node p1177 p1177) p1178)) (node (node v0 v0) (node (node (node (node v3 (node (node p1014 p1014) p1015)) v3) p1014) (node (node v3 (node (node p1014 p1014) p1015)) v3)))))
        have hn55 : ¬ c1 (node p1177 (node (node (node (node v0 v0) (node (node (node (node v3 (node (node p1014 p1014) p1015)) v3) p1014) (node (node v3 (node (node p1014 p1014) p1015)) v3))) (node (node p1177 p1177) p1178)) (node (node v0 v0) (node (node (node (node v3 (node (node p1014 p1014) p1015)) v3) p1014) (node (node v3 (node (node p1014 p1014) p1015)) v3))))) (node (node (node (node v0 v0) (node (node (node (node v3 (node (node p1014 p1014) p1015)) v3) p1014) (node (node v3 (node (node p1014 p1014) p1015)) v3))) (node (node p1177 p1177) p1178)) (node (node v0 v0) (node (node (node (node v3 (node (node p1014 p1014) p1015)) v3) p1014) (node (node v3 (node (node p1014 p1014) p1015)) v3)))) := by
          intro h
          obtain ⟨p1198, p1199, p1200, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn56 : ¬ c2 (node p1177 (node (node (node (node v0 v0) (node (node (node (node v3 (node (node p1014 p1014) p1015)) v3) p1014) (node (node v3 (node (node p1014 p1014) p1015)) v3))) (node (node p1177 p1177) p1178)) (node (node v0 v0) (node (node (node (node v3 (node (node p1014 p1014) p1015)) v3) p1014) (node (node v3 (node (node p1014 p1014) p1015)) v3))))) (node (node (node (node v0 v0) (node (node (node (node v3 (node (node p1014 p1014) p1015)) v3) p1014) (node (node v3 (node (node p1014 p1014) p1015)) v3))) (node (node p1177 p1177) p1178)) (node (node v0 v0) (node (node (node (node v3 (node (node p1014 p1014) p1015)) v3) p1014) (node (node v3 (node (node p1014 p1014) p1015)) v3)))) := by
          intro h
          obtain ⟨p1201, p1202, p1203, p1204, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hy57 : c3 (node p1177 (node (node (node (node v0 v0) (node (node (node (node v3 (node (node p1014 p1014) p1015)) v3) p1014) (node (node v3 (node (node p1014 p1014) p1015)) v3))) (node (node p1177 p1177) p1178)) (node (node v0 v0) (node (node (node (node v3 (node (node p1014 p1014) p1015)) v3) p1014) (node (node v3 (node (node p1014 p1014) p1015)) v3))))) (node (node (node (node v0 v0) (node (node (node (node v3 (node (node p1014 p1014) p1015)) v3) p1014) (node (node v3 (node (node p1014 p1014) p1015)) v3))) (node (node p1177 p1177) p1178)) (node (node v0 v0) (node (node (node (node v3 (node (node p1014 p1014) p1015)) v3) p1014) (node (node v3 (node (node p1014 p1014) p1015)) v3)))) := c3_intro p1177 v0 (node (node (node (node v3 (node (node p1014 p1014) p1015)) v3) p1014) (node (node v3 (node (node p1014 p1014) p1015)) v3)) p1178
        rw [op_c3 hn55 hn56 hy57]
        show v0 = v0
        rfl
      · have hn58 : ¬ c2 v1 (node (node v0 v0) (node (node (node (node v3 (node (node p1014 p1014) p1015)) v3) p1014) (node (node v3 (node (node p1014 p1014) p1015)) v3))) := by
          intro h
          obtain ⟨p1209, p1210, p1211, p1212, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn59 : ¬ c3 v1 (node (node v0 v0) (node (node (node (node v3 (node (node p1014 p1014) p1015)) v3) p1014) (node (node v3 (node (node p1014 p1014) p1015)) v3))) := by
          intro h
          obtain ⟨p1213, p1214, p1215, p1216, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn60 : ¬ c4 v1 (node (node v0 v0) (node (node (node (node v3 (node (node p1014 p1014) p1015)) v3) p1014) (node (node v3 (node (node p1014 p1014) p1015)) v3))) := by
          intro h
          obtain ⟨p1217, p1218, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hm50 hn58 hn59 hn60]
        show v0 = (op (op (node v1 (node (node v0 v0) (node (node (node (node v3 (node (node p1014 p1014) p1015)) v3) p1014) (node (node v3 (node (node p1014 p1014) p1015)) v3)))) v1) v1)
        have hn61 : ¬ c1 (node v1 (node (node v0 v0) (node (node (node (node v3 (node (node p1014 p1014) p1015)) v3) p1014) (node (node v3 (node (node p1014 p1014) p1015)) v3)))) v1 := by
          intro h
          obtain ⟨p1219, p1220, p1221, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn62 : ¬ c2 (node v1 (node (node v0 v0) (node (node (node (node v3 (node (node p1014 p1014) p1015)) v3) p1014) (node (node v3 (node (node p1014 p1014) p1015)) v3)))) v1 := by
          intro h
          obtain ⟨p1222, p1223, p1224, p1225, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn63 : ¬ c3 (node v1 (node (node v0 v0) (node (node (node (node v3 (node (node p1014 p1014) p1015)) v3) p1014) (node (node v3 (node (node p1014 p1014) p1015)) v3)))) v1 := by
          intro h
          obtain ⟨p1226, p1227, p1228, p1229, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn64 : ¬ c4 (node v1 (node (node v0 v0) (node (node (node (node v3 (node (node p1014 p1014) p1015)) v3) p1014) (node (node v3 (node (node p1014 p1014) p1015)) v3)))) v1 := by
          intro h
          obtain ⟨p1230, p1231, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn61 hn62 hn63 hn64]
        show v0 = (op (node (node v1 (node (node v0 v0) (node (node (node (node v3 (node (node p1014 p1014) p1015)) v3) p1014) (node (node v3 (node (node p1014 p1014) p1015)) v3)))) v1) v1)
        have hy65 : c1 (node (node v1 (node (node v0 v0) (node (node (node (node v3 (node (node p1014 p1014) p1015)) v3) p1014) (node (node v3 (node (node p1014 p1014) p1015)) v3)))) v1) v1 := c1_intro v1 v0 (node (node (node (node v3 (node (node p1014 p1014) p1015)) v3) p1014) (node (node v3 (node (node p1014 p1014) p1015)) v3))
        rw [op_c1 hy65]
        show v0 = v0
        rfl
  · by_cases hm66 : c2 v2 v3
    · obtain ⟨p1235, p1236, p1237, p1238, ea66, eb66⟩ := c2_elim hm66
      have e66_0 : (node p1235 (node p1236 (node (node p1237 p1237) (node (node p1235 p1235) (node (node p1236 p1236) p1238))))) = v2 := by grind
      subst e66_0
      have e66_1 : (node p1236 (node (node p1237 p1237) (node (node p1235 p1235) (node (node p1236 p1236) p1238)))) = v3 := by grind
      subst e66_1
      rw [op_c2 hm5 hm66]
      show v0 = (op (op (op v1 (op (node v0 v0) (op (op (node p1235 (node p1236 (node (node p1237 p1237) (node (node p1235 p1235) (node (node p1236 p1236) p1238))))) p1237) (node p1235 (node p1236 (node (node p1237 p1237) (node (node p1235 p1235) (node (node p1236 p1236) p1238)))))))) v1) v1)
      have hn67 : ¬ c1 (node p1235 (node p1236 (node (node p1237 p1237) (node (node p1235 p1235) (node (node p1236 p1236) p1238))))) p1237 := by
        intro h
        obtain ⟨p1246, p1247, p1248, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn68 : ¬ c2 (node p1235 (node p1236 (node (node p1237 p1237) (node (node p1235 p1235) (node (node p1236 p1236) p1238))))) p1237 := by
        intro h
        obtain ⟨p1249, p1250, p1251, p1252, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn69 : ¬ c3 (node p1235 (node p1236 (node (node p1237 p1237) (node (node p1235 p1235) (node (node p1236 p1236) p1238))))) p1237 := by
        intro h
        obtain ⟨p1253, p1254, p1255, p1256, ea, eb⟩ := c3_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn70 : ¬ c4 (node p1235 (node p1236 (node (node p1237 p1237) (node (node p1235 p1235) (node (node p1236 p1236) p1238))))) p1237 := by
        intro h
        obtain ⟨p1257, p1258, ea, eb⟩ := c4_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      rw [op_free hn67 hn68 hn69 hn70]
      show v0 = (op (op (op v1 (op (node v0 v0) (op (node (node p1235 (node p1236 (node (node p1237 p1237) (node (node p1235 p1235) (node (node p1236 p1236) p1238))))) p1237) (node p1235 (node p1236 (node (node p1237 p1237) (node (node p1235 p1235) (node (node p1236 p1236) p1238)))))))) v1) v1)
      have hn71 : ¬ c1 (node (node p1235 (node p1236 (node (node p1237 p1237) (node (node p1235 p1235) (node (node p1236 p1236) p1238))))) p1237) (node p1235 (node p1236 (node (node p1237 p1237) (node (node p1235 p1235) (node (node p1236 p1236) p1238))))) := by
        intro h
        obtain ⟨p1259, p1260, p1261, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn72 : ¬ c2 (node (node p1235 (node p1236 (node (node p1237 p1237) (node (node p1235 p1235) (node (node p1236 p1236) p1238))))) p1237) (node p1235 (node p1236 (node (node p1237 p1237) (node (node p1235 p1235) (node (node p1236 p1236) p1238))))) := by
        intro h
        obtain ⟨p1262, p1263, p1264, p1265, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn73 : ¬ c3 (node (node p1235 (node p1236 (node (node p1237 p1237) (node (node p1235 p1235) (node (node p1236 p1236) p1238))))) p1237) (node p1235 (node p1236 (node (node p1237 p1237) (node (node p1235 p1235) (node (node p1236 p1236) p1238))))) := by
        intro h
        obtain ⟨p1266, p1267, p1268, p1269, ea, eb⟩ := c3_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn74 : ¬ c4 (node (node p1235 (node p1236 (node (node p1237 p1237) (node (node p1235 p1235) (node (node p1236 p1236) p1238))))) p1237) (node p1235 (node p1236 (node (node p1237 p1237) (node (node p1235 p1235) (node (node p1236 p1236) p1238))))) := by
        intro h
        obtain ⟨p1270, p1271, ea, eb⟩ := c4_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      rw [op_free hn71 hn72 hn73 hn74]
      show v0 = (op (op (op v1 (op (node v0 v0) (node (node (node p1235 (node p1236 (node (node p1237 p1237) (node (node p1235 p1235) (node (node p1236 p1236) p1238))))) p1237) (node p1235 (node p1236 (node (node p1237 p1237) (node (node p1235 p1235) (node (node p1236 p1236) p1238)))))))) v1) v1)
      have hn75 : ¬ c1 (node v0 v0) (node (node (node p1235 (node p1236 (node (node p1237 p1237) (node (node p1235 p1235) (node (node p1236 p1236) p1238))))) p1237) (node p1235 (node p1236 (node (node p1237 p1237) (node (node p1235 p1235) (node (node p1236 p1236) p1238)))))) := by
        intro h
        obtain ⟨p1272, p1273, p1274, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn76 : ¬ c2 (node v0 v0) (node (node (node p1235 (node p1236 (node (node p1237 p1237) (node (node p1235 p1235) (node (node p1236 p1236) p1238))))) p1237) (node p1235 (node p1236 (node (node p1237 p1237) (node (node p1235 p1235) (node (node p1236 p1236) p1238)))))) := by
        intro h
        obtain ⟨p1275, p1276, p1277, p1278, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn77 : ¬ c3 (node v0 v0) (node (node (node p1235 (node p1236 (node (node p1237 p1237) (node (node p1235 p1235) (node (node p1236 p1236) p1238))))) p1237) (node p1235 (node p1236 (node (node p1237 p1237) (node (node p1235 p1235) (node (node p1236 p1236) p1238)))))) := by
        intro h
        obtain ⟨p1279, p1280, p1281, p1282, ea, eb⟩ := c3_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn78 : ¬ c4 (node v0 v0) (node (node (node p1235 (node p1236 (node (node p1237 p1237) (node (node p1235 p1235) (node (node p1236 p1236) p1238))))) p1237) (node p1235 (node p1236 (node (node p1237 p1237) (node (node p1235 p1235) (node (node p1236 p1236) p1238)))))) := by
        intro h
        obtain ⟨p1283, p1284, ea, eb⟩ := c4_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      rw [op_free hn75 hn76 hn77 hn78]
      show v0 = (op (op (op v1 (node (node v0 v0) (node (node (node p1235 (node p1236 (node (node p1237 p1237) (node (node p1235 p1235) (node (node p1236 p1236) p1238))))) p1237) (node p1235 (node p1236 (node (node p1237 p1237) (node (node p1235 p1235) (node (node p1236 p1236) p1238)))))))) v1) v1)
      by_cases hm79 : c1 v1 (node (node v0 v0) (node (node (node p1235 (node p1236 (node (node p1237 p1237) (node (node p1235 p1235) (node (node p1236 p1236) p1238))))) p1237) (node p1235 (node p1236 (node (node p1237 p1237) (node (node p1235 p1235) (node (node p1236 p1236) p1238)))))))
      · obtain ⟨p1285, p1286, p1287, ea79, eb79⟩ := c1_elim hm79
        have e79_0 : (node (node (node (node v0 v0) (node (node (node p1235 (node p1236 (node (node p1237 p1237) (node (node p1235 p1235) (node (node p1236 p1236) p1238))))) p1237) (node p1235 (node p1236 (node (node p1237 p1237) (node (node p1235 p1235) (node (node p1236 p1236) p1238))))))) (node (node p1286 p1286) p1287)) (node (node v0 v0) (node (node (node p1235 (node p1236 (node (node p1237 p1237) (node (node p1235 p1235) (node (node p1236 p1236) p1238))))) p1237) (node p1235 (node p1236 (node (node p1237 p1237) (node (node p1235 p1235) (node (node p1236 p1236) p1238)))))))) = v1 := by grind
        subst e79_0
        have e79_1 : (node (node v0 v0) (node (node (node p1235 (node p1236 (node (node p1237 p1237) (node (node p1235 p1235) (node (node p1236 p1236) p1238))))) p1237) (node p1235 (node p1236 (node (node p1237 p1237) (node (node p1235 p1235) (node (node p1236 p1236) p1238))))))) = p1285 := by grind
        subst e79_1
        rw [op_c1 hm79]
        show v0 = (op (op p1286 (node (node (node (node v0 v0) (node (node (node p1235 (node p1236 (node (node p1237 p1237) (node (node p1235 p1235) (node (node p1236 p1236) p1238))))) p1237) (node p1235 (node p1236 (node (node p1237 p1237) (node (node p1235 p1235) (node (node p1236 p1236) p1238))))))) (node (node p1286 p1286) p1287)) (node (node v0 v0) (node (node (node p1235 (node p1236 (node (node p1237 p1237) (node (node p1235 p1235) (node (node p1236 p1236) p1238))))) p1237) (node p1235 (node p1236 (node (node p1237 p1237) (node (node p1235 p1235) (node (node p1236 p1236) p1238))))))))) (node (node (node (node v0 v0) (node (node (node p1235 (node p1236 (node (node p1237 p1237) (node (node p1235 p1235) (node (node p1236 p1236) p1238))))) p1237) (node p1235 (node p1236 (node (node p1237 p1237) (node (node p1235 p1235) (node (node p1236 p1236) p1238))))))) (node (node p1286 p1286) p1287)) (node (node v0 v0) (node (node (node p1235 (node p1236 (node (node p1237 p1237) (node (node p1235 p1235) (node (node p1236 p1236) p1238))))) p1237) (node p1235 (node p1236 (node (node p1237 p1237) (node (node p1235 p1235) (node (node p1236 p1236) p1238)))))))))
        have hn80 : ¬ c1 p1286 (node (node (node (node v0 v0) (node (node (node p1235 (node p1236 (node (node p1237 p1237) (node (node p1235 p1235) (node (node p1236 p1236) p1238))))) p1237) (node p1235 (node p1236 (node (node p1237 p1237) (node (node p1235 p1235) (node (node p1236 p1236) p1238))))))) (node (node p1286 p1286) p1287)) (node (node v0 v0) (node (node (node p1235 (node p1236 (node (node p1237 p1237) (node (node p1235 p1235) (node (node p1236 p1236) p1238))))) p1237) (node p1235 (node p1236 (node (node p1237 p1237) (node (node p1235 p1235) (node (node p1236 p1236) p1238)))))))) := by
          intro h
          obtain ⟨p1294, p1295, p1296, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn81 : ¬ c2 p1286 (node (node (node (node v0 v0) (node (node (node p1235 (node p1236 (node (node p1237 p1237) (node (node p1235 p1235) (node (node p1236 p1236) p1238))))) p1237) (node p1235 (node p1236 (node (node p1237 p1237) (node (node p1235 p1235) (node (node p1236 p1236) p1238))))))) (node (node p1286 p1286) p1287)) (node (node v0 v0) (node (node (node p1235 (node p1236 (node (node p1237 p1237) (node (node p1235 p1235) (node (node p1236 p1236) p1238))))) p1237) (node p1235 (node p1236 (node (node p1237 p1237) (node (node p1235 p1235) (node (node p1236 p1236) p1238)))))))) := by
          intro h
          obtain ⟨p1297, p1298, p1299, p1300, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn82 : ¬ c3 p1286 (node (node (node (node v0 v0) (node (node (node p1235 (node p1236 (node (node p1237 p1237) (node (node p1235 p1235) (node (node p1236 p1236) p1238))))) p1237) (node p1235 (node p1236 (node (node p1237 p1237) (node (node p1235 p1235) (node (node p1236 p1236) p1238))))))) (node (node p1286 p1286) p1287)) (node (node v0 v0) (node (node (node p1235 (node p1236 (node (node p1237 p1237) (node (node p1235 p1235) (node (node p1236 p1236) p1238))))) p1237) (node p1235 (node p1236 (node (node p1237 p1237) (node (node p1235 p1235) (node (node p1236 p1236) p1238)))))))) := by
          intro h
          obtain ⟨p1301, p1302, p1303, p1304, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn83 : ¬ c4 p1286 (node (node (node (node v0 v0) (node (node (node p1235 (node p1236 (node (node p1237 p1237) (node (node p1235 p1235) (node (node p1236 p1236) p1238))))) p1237) (node p1235 (node p1236 (node (node p1237 p1237) (node (node p1235 p1235) (node (node p1236 p1236) p1238))))))) (node (node p1286 p1286) p1287)) (node (node v0 v0) (node (node (node p1235 (node p1236 (node (node p1237 p1237) (node (node p1235 p1235) (node (node p1236 p1236) p1238))))) p1237) (node p1235 (node p1236 (node (node p1237 p1237) (node (node p1235 p1235) (node (node p1236 p1236) p1238)))))))) := by
          intro h
          obtain ⟨p1305, p1306, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn80 hn81 hn82 hn83]
        show v0 = (op (node p1286 (node (node (node (node v0 v0) (node (node (node p1235 (node p1236 (node (node p1237 p1237) (node (node p1235 p1235) (node (node p1236 p1236) p1238))))) p1237) (node p1235 (node p1236 (node (node p1237 p1237) (node (node p1235 p1235) (node (node p1236 p1236) p1238))))))) (node (node p1286 p1286) p1287)) (node (node v0 v0) (node (node (node p1235 (node p1236 (node (node p1237 p1237) (node (node p1235 p1235) (node (node p1236 p1236) p1238))))) p1237) (node p1235 (node p1236 (node (node p1237 p1237) (node (node p1235 p1235) (node (node p1236 p1236) p1238))))))))) (node (node (node (node v0 v0) (node (node (node p1235 (node p1236 (node (node p1237 p1237) (node (node p1235 p1235) (node (node p1236 p1236) p1238))))) p1237) (node p1235 (node p1236 (node (node p1237 p1237) (node (node p1235 p1235) (node (node p1236 p1236) p1238))))))) (node (node p1286 p1286) p1287)) (node (node v0 v0) (node (node (node p1235 (node p1236 (node (node p1237 p1237) (node (node p1235 p1235) (node (node p1236 p1236) p1238))))) p1237) (node p1235 (node p1236 (node (node p1237 p1237) (node (node p1235 p1235) (node (node p1236 p1236) p1238)))))))))
        have hn84 : ¬ c1 (node p1286 (node (node (node (node v0 v0) (node (node (node p1235 (node p1236 (node (node p1237 p1237) (node (node p1235 p1235) (node (node p1236 p1236) p1238))))) p1237) (node p1235 (node p1236 (node (node p1237 p1237) (node (node p1235 p1235) (node (node p1236 p1236) p1238))))))) (node (node p1286 p1286) p1287)) (node (node v0 v0) (node (node (node p1235 (node p1236 (node (node p1237 p1237) (node (node p1235 p1235) (node (node p1236 p1236) p1238))))) p1237) (node p1235 (node p1236 (node (node p1237 p1237) (node (node p1235 p1235) (node (node p1236 p1236) p1238))))))))) (node (node (node (node v0 v0) (node (node (node p1235 (node p1236 (node (node p1237 p1237) (node (node p1235 p1235) (node (node p1236 p1236) p1238))))) p1237) (node p1235 (node p1236 (node (node p1237 p1237) (node (node p1235 p1235) (node (node p1236 p1236) p1238))))))) (node (node p1286 p1286) p1287)) (node (node v0 v0) (node (node (node p1235 (node p1236 (node (node p1237 p1237) (node (node p1235 p1235) (node (node p1236 p1236) p1238))))) p1237) (node p1235 (node p1236 (node (node p1237 p1237) (node (node p1235 p1235) (node (node p1236 p1236) p1238)))))))) := by
          intro h
          obtain ⟨p1307, p1308, p1309, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn85 : ¬ c2 (node p1286 (node (node (node (node v0 v0) (node (node (node p1235 (node p1236 (node (node p1237 p1237) (node (node p1235 p1235) (node (node p1236 p1236) p1238))))) p1237) (node p1235 (node p1236 (node (node p1237 p1237) (node (node p1235 p1235) (node (node p1236 p1236) p1238))))))) (node (node p1286 p1286) p1287)) (node (node v0 v0) (node (node (node p1235 (node p1236 (node (node p1237 p1237) (node (node p1235 p1235) (node (node p1236 p1236) p1238))))) p1237) (node p1235 (node p1236 (node (node p1237 p1237) (node (node p1235 p1235) (node (node p1236 p1236) p1238))))))))) (node (node (node (node v0 v0) (node (node (node p1235 (node p1236 (node (node p1237 p1237) (node (node p1235 p1235) (node (node p1236 p1236) p1238))))) p1237) (node p1235 (node p1236 (node (node p1237 p1237) (node (node p1235 p1235) (node (node p1236 p1236) p1238))))))) (node (node p1286 p1286) p1287)) (node (node v0 v0) (node (node (node p1235 (node p1236 (node (node p1237 p1237) (node (node p1235 p1235) (node (node p1236 p1236) p1238))))) p1237) (node p1235 (node p1236 (node (node p1237 p1237) (node (node p1235 p1235) (node (node p1236 p1236) p1238)))))))) := by
          intro h
          obtain ⟨p1310, p1311, p1312, p1313, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hy86 : c3 (node p1286 (node (node (node (node v0 v0) (node (node (node p1235 (node p1236 (node (node p1237 p1237) (node (node p1235 p1235) (node (node p1236 p1236) p1238))))) p1237) (node p1235 (node p1236 (node (node p1237 p1237) (node (node p1235 p1235) (node (node p1236 p1236) p1238))))))) (node (node p1286 p1286) p1287)) (node (node v0 v0) (node (node (node p1235 (node p1236 (node (node p1237 p1237) (node (node p1235 p1235) (node (node p1236 p1236) p1238))))) p1237) (node p1235 (node p1236 (node (node p1237 p1237) (node (node p1235 p1235) (node (node p1236 p1236) p1238))))))))) (node (node (node (node v0 v0) (node (node (node p1235 (node p1236 (node (node p1237 p1237) (node (node p1235 p1235) (node (node p1236 p1236) p1238))))) p1237) (node p1235 (node p1236 (node (node p1237 p1237) (node (node p1235 p1235) (node (node p1236 p1236) p1238))))))) (node (node p1286 p1286) p1287)) (node (node v0 v0) (node (node (node p1235 (node p1236 (node (node p1237 p1237) (node (node p1235 p1235) (node (node p1236 p1236) p1238))))) p1237) (node p1235 (node p1236 (node (node p1237 p1237) (node (node p1235 p1235) (node (node p1236 p1236) p1238)))))))) := c3_intro p1286 v0 (node (node (node p1235 (node p1236 (node (node p1237 p1237) (node (node p1235 p1235) (node (node p1236 p1236) p1238))))) p1237) (node p1235 (node p1236 (node (node p1237 p1237) (node (node p1235 p1235) (node (node p1236 p1236) p1238)))))) p1287
        rw [op_c3 hn84 hn85 hy86]
        show v0 = v0
        rfl
      · have hn87 : ¬ c2 v1 (node (node v0 v0) (node (node (node p1235 (node p1236 (node (node p1237 p1237) (node (node p1235 p1235) (node (node p1236 p1236) p1238))))) p1237) (node p1235 (node p1236 (node (node p1237 p1237) (node (node p1235 p1235) (node (node p1236 p1236) p1238))))))) := by
          intro h
          obtain ⟨p1318, p1319, p1320, p1321, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn88 : ¬ c3 v1 (node (node v0 v0) (node (node (node p1235 (node p1236 (node (node p1237 p1237) (node (node p1235 p1235) (node (node p1236 p1236) p1238))))) p1237) (node p1235 (node p1236 (node (node p1237 p1237) (node (node p1235 p1235) (node (node p1236 p1236) p1238))))))) := by
          intro h
          obtain ⟨p1322, p1323, p1324, p1325, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn89 : ¬ c4 v1 (node (node v0 v0) (node (node (node p1235 (node p1236 (node (node p1237 p1237) (node (node p1235 p1235) (node (node p1236 p1236) p1238))))) p1237) (node p1235 (node p1236 (node (node p1237 p1237) (node (node p1235 p1235) (node (node p1236 p1236) p1238))))))) := by
          intro h
          obtain ⟨p1326, p1327, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hm79 hn87 hn88 hn89]
        show v0 = (op (op (node v1 (node (node v0 v0) (node (node (node p1235 (node p1236 (node (node p1237 p1237) (node (node p1235 p1235) (node (node p1236 p1236) p1238))))) p1237) (node p1235 (node p1236 (node (node p1237 p1237) (node (node p1235 p1235) (node (node p1236 p1236) p1238)))))))) v1) v1)
        have hn90 : ¬ c1 (node v1 (node (node v0 v0) (node (node (node p1235 (node p1236 (node (node p1237 p1237) (node (node p1235 p1235) (node (node p1236 p1236) p1238))))) p1237) (node p1235 (node p1236 (node (node p1237 p1237) (node (node p1235 p1235) (node (node p1236 p1236) p1238)))))))) v1 := by
          intro h
          obtain ⟨p1328, p1329, p1330, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn91 : ¬ c2 (node v1 (node (node v0 v0) (node (node (node p1235 (node p1236 (node (node p1237 p1237) (node (node p1235 p1235) (node (node p1236 p1236) p1238))))) p1237) (node p1235 (node p1236 (node (node p1237 p1237) (node (node p1235 p1235) (node (node p1236 p1236) p1238)))))))) v1 := by
          intro h
          obtain ⟨p1331, p1332, p1333, p1334, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn92 : ¬ c3 (node v1 (node (node v0 v0) (node (node (node p1235 (node p1236 (node (node p1237 p1237) (node (node p1235 p1235) (node (node p1236 p1236) p1238))))) p1237) (node p1235 (node p1236 (node (node p1237 p1237) (node (node p1235 p1235) (node (node p1236 p1236) p1238)))))))) v1 := by
          intro h
          obtain ⟨p1335, p1336, p1337, p1338, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn93 : ¬ c4 (node v1 (node (node v0 v0) (node (node (node p1235 (node p1236 (node (node p1237 p1237) (node (node p1235 p1235) (node (node p1236 p1236) p1238))))) p1237) (node p1235 (node p1236 (node (node p1237 p1237) (node (node p1235 p1235) (node (node p1236 p1236) p1238)))))))) v1 := by
          intro h
          obtain ⟨p1339, p1340, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn90 hn91 hn92 hn93]
        show v0 = (op (node (node v1 (node (node v0 v0) (node (node (node p1235 (node p1236 (node (node p1237 p1237) (node (node p1235 p1235) (node (node p1236 p1236) p1238))))) p1237) (node p1235 (node p1236 (node (node p1237 p1237) (node (node p1235 p1235) (node (node p1236 p1236) p1238)))))))) v1) v1)
        have hy94 : c1 (node (node v1 (node (node v0 v0) (node (node (node p1235 (node p1236 (node (node p1237 p1237) (node (node p1235 p1235) (node (node p1236 p1236) p1238))))) p1237) (node p1235 (node p1236 (node (node p1237 p1237) (node (node p1235 p1235) (node (node p1236 p1236) p1238)))))))) v1) v1 := c1_intro v1 v0 (node (node (node p1235 (node p1236 (node (node p1237 p1237) (node (node p1235 p1235) (node (node p1236 p1236) p1238))))) p1237) (node p1235 (node p1236 (node (node p1237 p1237) (node (node p1235 p1235) (node (node p1236 p1236) p1238))))))
        rw [op_c1 hy94]
        show v0 = v0
        rfl
    · by_cases hm95 : c3 v2 v3
      · obtain ⟨p1344, p1345, p1346, p1347, ea95, eb95⟩ := c3_elim hm95
        have e95_0 : (node p1344 (node (node (node (node p1345 p1345) p1346) (node (node p1344 p1344) p1347)) (node (node p1345 p1345) p1346))) = v2 := by grind
        subst e95_0
        have e95_1 : (node (node (node (node p1345 p1345) p1346) (node (node p1344 p1344) p1347)) (node (node p1345 p1345) p1346)) = v3 := by grind
        subst e95_1
        rw [op_c3 hm5 hm66 hm95]
        show v0 = (op (op (op v1 (op (node v0 v0) (op (op (node p1344 (node (node (node (node p1345 p1345) p1346) (node (node p1344 p1344) p1347)) (node (node p1345 p1345) p1346))) p1345) (node p1344 (node (node (node (node p1345 p1345) p1346) (node (node p1344 p1344) p1347)) (node (node p1345 p1345) p1346)))))) v1) v1)
        have hn96 : ¬ c1 (node p1344 (node (node (node (node p1345 p1345) p1346) (node (node p1344 p1344) p1347)) (node (node p1345 p1345) p1346))) p1345 := by
          intro h
          obtain ⟨p1359, p1360, p1361, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn97 : ¬ c2 (node p1344 (node (node (node (node p1345 p1345) p1346) (node (node p1344 p1344) p1347)) (node (node p1345 p1345) p1346))) p1345 := by
          intro h
          obtain ⟨p1362, p1363, p1364, p1365, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn98 : ¬ c3 (node p1344 (node (node (node (node p1345 p1345) p1346) (node (node p1344 p1344) p1347)) (node (node p1345 p1345) p1346))) p1345 := by
          intro h
          obtain ⟨p1366, p1367, p1368, p1369, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn99 : ¬ c4 (node p1344 (node (node (node (node p1345 p1345) p1346) (node (node p1344 p1344) p1347)) (node (node p1345 p1345) p1346))) p1345 := by
          intro h
          obtain ⟨p1370, p1371, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn96 hn97 hn98 hn99]
        show v0 = (op (op (op v1 (op (node v0 v0) (op (node (node p1344 (node (node (node (node p1345 p1345) p1346) (node (node p1344 p1344) p1347)) (node (node p1345 p1345) p1346))) p1345) (node p1344 (node (node (node (node p1345 p1345) p1346) (node (node p1344 p1344) p1347)) (node (node p1345 p1345) p1346)))))) v1) v1)
        have hn100 : ¬ c1 (node (node p1344 (node (node (node (node p1345 p1345) p1346) (node (node p1344 p1344) p1347)) (node (node p1345 p1345) p1346))) p1345) (node p1344 (node (node (node (node p1345 p1345) p1346) (node (node p1344 p1344) p1347)) (node (node p1345 p1345) p1346))) := by
          intro h
          obtain ⟨p1372, p1373, p1374, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn101 : ¬ c2 (node (node p1344 (node (node (node (node p1345 p1345) p1346) (node (node p1344 p1344) p1347)) (node (node p1345 p1345) p1346))) p1345) (node p1344 (node (node (node (node p1345 p1345) p1346) (node (node p1344 p1344) p1347)) (node (node p1345 p1345) p1346))) := by
          intro h
          obtain ⟨p1375, p1376, p1377, p1378, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn102 : ¬ c3 (node (node p1344 (node (node (node (node p1345 p1345) p1346) (node (node p1344 p1344) p1347)) (node (node p1345 p1345) p1346))) p1345) (node p1344 (node (node (node (node p1345 p1345) p1346) (node (node p1344 p1344) p1347)) (node (node p1345 p1345) p1346))) := by
          intro h
          obtain ⟨p1379, p1380, p1381, p1382, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn103 : ¬ c4 (node (node p1344 (node (node (node (node p1345 p1345) p1346) (node (node p1344 p1344) p1347)) (node (node p1345 p1345) p1346))) p1345) (node p1344 (node (node (node (node p1345 p1345) p1346) (node (node p1344 p1344) p1347)) (node (node p1345 p1345) p1346))) := by
          intro h
          obtain ⟨p1383, p1384, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn100 hn101 hn102 hn103]
        show v0 = (op (op (op v1 (op (node v0 v0) (node (node (node p1344 (node (node (node (node p1345 p1345) p1346) (node (node p1344 p1344) p1347)) (node (node p1345 p1345) p1346))) p1345) (node p1344 (node (node (node (node p1345 p1345) p1346) (node (node p1344 p1344) p1347)) (node (node p1345 p1345) p1346)))))) v1) v1)
        have hn104 : ¬ c1 (node v0 v0) (node (node (node p1344 (node (node (node (node p1345 p1345) p1346) (node (node p1344 p1344) p1347)) (node (node p1345 p1345) p1346))) p1345) (node p1344 (node (node (node (node p1345 p1345) p1346) (node (node p1344 p1344) p1347)) (node (node p1345 p1345) p1346)))) := by
          intro h
          obtain ⟨p1385, p1386, p1387, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn105 : ¬ c2 (node v0 v0) (node (node (node p1344 (node (node (node (node p1345 p1345) p1346) (node (node p1344 p1344) p1347)) (node (node p1345 p1345) p1346))) p1345) (node p1344 (node (node (node (node p1345 p1345) p1346) (node (node p1344 p1344) p1347)) (node (node p1345 p1345) p1346)))) := by
          intro h
          obtain ⟨p1388, p1389, p1390, p1391, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn106 : ¬ c3 (node v0 v0) (node (node (node p1344 (node (node (node (node p1345 p1345) p1346) (node (node p1344 p1344) p1347)) (node (node p1345 p1345) p1346))) p1345) (node p1344 (node (node (node (node p1345 p1345) p1346) (node (node p1344 p1344) p1347)) (node (node p1345 p1345) p1346)))) := by
          intro h
          obtain ⟨p1392, p1393, p1394, p1395, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn107 : ¬ c4 (node v0 v0) (node (node (node p1344 (node (node (node (node p1345 p1345) p1346) (node (node p1344 p1344) p1347)) (node (node p1345 p1345) p1346))) p1345) (node p1344 (node (node (node (node p1345 p1345) p1346) (node (node p1344 p1344) p1347)) (node (node p1345 p1345) p1346)))) := by
          intro h
          obtain ⟨p1396, p1397, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn104 hn105 hn106 hn107]
        show v0 = (op (op (op v1 (node (node v0 v0) (node (node (node p1344 (node (node (node (node p1345 p1345) p1346) (node (node p1344 p1344) p1347)) (node (node p1345 p1345) p1346))) p1345) (node p1344 (node (node (node (node p1345 p1345) p1346) (node (node p1344 p1344) p1347)) (node (node p1345 p1345) p1346)))))) v1) v1)
        by_cases hm108 : c1 v1 (node (node v0 v0) (node (node (node p1344 (node (node (node (node p1345 p1345) p1346) (node (node p1344 p1344) p1347)) (node (node p1345 p1345) p1346))) p1345) (node p1344 (node (node (node (node p1345 p1345) p1346) (node (node p1344 p1344) p1347)) (node (node p1345 p1345) p1346)))))
        · obtain ⟨p1398, p1399, p1400, ea108, eb108⟩ := c1_elim hm108
          have e108_0 : (node (node (node (node v0 v0) (node (node (node p1344 (node (node (node (node p1345 p1345) p1346) (node (node p1344 p1344) p1347)) (node (node p1345 p1345) p1346))) p1345) (node p1344 (node (node (node (node p1345 p1345) p1346) (node (node p1344 p1344) p1347)) (node (node p1345 p1345) p1346))))) (node (node p1399 p1399) p1400)) (node (node v0 v0) (node (node (node p1344 (node (node (node (node p1345 p1345) p1346) (node (node p1344 p1344) p1347)) (node (node p1345 p1345) p1346))) p1345) (node p1344 (node (node (node (node p1345 p1345) p1346) (node (node p1344 p1344) p1347)) (node (node p1345 p1345) p1346)))))) = v1 := by grind
          subst e108_0
          have e108_1 : (node (node v0 v0) (node (node (node p1344 (node (node (node (node p1345 p1345) p1346) (node (node p1344 p1344) p1347)) (node (node p1345 p1345) p1346))) p1345) (node p1344 (node (node (node (node p1345 p1345) p1346) (node (node p1344 p1344) p1347)) (node (node p1345 p1345) p1346))))) = p1398 := by grind
          subst e108_1
          rw [op_c1 hm108]
          show v0 = (op (op p1399 (node (node (node (node v0 v0) (node (node (node p1344 (node (node (node (node p1345 p1345) p1346) (node (node p1344 p1344) p1347)) (node (node p1345 p1345) p1346))) p1345) (node p1344 (node (node (node (node p1345 p1345) p1346) (node (node p1344 p1344) p1347)) (node (node p1345 p1345) p1346))))) (node (node p1399 p1399) p1400)) (node (node v0 v0) (node (node (node p1344 (node (node (node (node p1345 p1345) p1346) (node (node p1344 p1344) p1347)) (node (node p1345 p1345) p1346))) p1345) (node p1344 (node (node (node (node p1345 p1345) p1346) (node (node p1344 p1344) p1347)) (node (node p1345 p1345) p1346))))))) (node (node (node (node v0 v0) (node (node (node p1344 (node (node (node (node p1345 p1345) p1346) (node (node p1344 p1344) p1347)) (node (node p1345 p1345) p1346))) p1345) (node p1344 (node (node (node (node p1345 p1345) p1346) (node (node p1344 p1344) p1347)) (node (node p1345 p1345) p1346))))) (node (node p1399 p1399) p1400)) (node (node v0 v0) (node (node (node p1344 (node (node (node (node p1345 p1345) p1346) (node (node p1344 p1344) p1347)) (node (node p1345 p1345) p1346))) p1345) (node p1344 (node (node (node (node p1345 p1345) p1346) (node (node p1344 p1344) p1347)) (node (node p1345 p1345) p1346)))))))
          have hn109 : ¬ c1 p1399 (node (node (node (node v0 v0) (node (node (node p1344 (node (node (node (node p1345 p1345) p1346) (node (node p1344 p1344) p1347)) (node (node p1345 p1345) p1346))) p1345) (node p1344 (node (node (node (node p1345 p1345) p1346) (node (node p1344 p1344) p1347)) (node (node p1345 p1345) p1346))))) (node (node p1399 p1399) p1400)) (node (node v0 v0) (node (node (node p1344 (node (node (node (node p1345 p1345) p1346) (node (node p1344 p1344) p1347)) (node (node p1345 p1345) p1346))) p1345) (node p1344 (node (node (node (node p1345 p1345) p1346) (node (node p1344 p1344) p1347)) (node (node p1345 p1345) p1346)))))) := by
            intro h
            obtain ⟨p1411, p1412, p1413, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn110 : ¬ c2 p1399 (node (node (node (node v0 v0) (node (node (node p1344 (node (node (node (node p1345 p1345) p1346) (node (node p1344 p1344) p1347)) (node (node p1345 p1345) p1346))) p1345) (node p1344 (node (node (node (node p1345 p1345) p1346) (node (node p1344 p1344) p1347)) (node (node p1345 p1345) p1346))))) (node (node p1399 p1399) p1400)) (node (node v0 v0) (node (node (node p1344 (node (node (node (node p1345 p1345) p1346) (node (node p1344 p1344) p1347)) (node (node p1345 p1345) p1346))) p1345) (node p1344 (node (node (node (node p1345 p1345) p1346) (node (node p1344 p1344) p1347)) (node (node p1345 p1345) p1346)))))) := by
            intro h
            obtain ⟨p1414, p1415, p1416, p1417, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn111 : ¬ c3 p1399 (node (node (node (node v0 v0) (node (node (node p1344 (node (node (node (node p1345 p1345) p1346) (node (node p1344 p1344) p1347)) (node (node p1345 p1345) p1346))) p1345) (node p1344 (node (node (node (node p1345 p1345) p1346) (node (node p1344 p1344) p1347)) (node (node p1345 p1345) p1346))))) (node (node p1399 p1399) p1400)) (node (node v0 v0) (node (node (node p1344 (node (node (node (node p1345 p1345) p1346) (node (node p1344 p1344) p1347)) (node (node p1345 p1345) p1346))) p1345) (node p1344 (node (node (node (node p1345 p1345) p1346) (node (node p1344 p1344) p1347)) (node (node p1345 p1345) p1346)))))) := by
            intro h
            obtain ⟨p1418, p1419, p1420, p1421, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn112 : ¬ c4 p1399 (node (node (node (node v0 v0) (node (node (node p1344 (node (node (node (node p1345 p1345) p1346) (node (node p1344 p1344) p1347)) (node (node p1345 p1345) p1346))) p1345) (node p1344 (node (node (node (node p1345 p1345) p1346) (node (node p1344 p1344) p1347)) (node (node p1345 p1345) p1346))))) (node (node p1399 p1399) p1400)) (node (node v0 v0) (node (node (node p1344 (node (node (node (node p1345 p1345) p1346) (node (node p1344 p1344) p1347)) (node (node p1345 p1345) p1346))) p1345) (node p1344 (node (node (node (node p1345 p1345) p1346) (node (node p1344 p1344) p1347)) (node (node p1345 p1345) p1346)))))) := by
            intro h
            obtain ⟨p1422, p1423, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn109 hn110 hn111 hn112]
          show v0 = (op (node p1399 (node (node (node (node v0 v0) (node (node (node p1344 (node (node (node (node p1345 p1345) p1346) (node (node p1344 p1344) p1347)) (node (node p1345 p1345) p1346))) p1345) (node p1344 (node (node (node (node p1345 p1345) p1346) (node (node p1344 p1344) p1347)) (node (node p1345 p1345) p1346))))) (node (node p1399 p1399) p1400)) (node (node v0 v0) (node (node (node p1344 (node (node (node (node p1345 p1345) p1346) (node (node p1344 p1344) p1347)) (node (node p1345 p1345) p1346))) p1345) (node p1344 (node (node (node (node p1345 p1345) p1346) (node (node p1344 p1344) p1347)) (node (node p1345 p1345) p1346))))))) (node (node (node (node v0 v0) (node (node (node p1344 (node (node (node (node p1345 p1345) p1346) (node (node p1344 p1344) p1347)) (node (node p1345 p1345) p1346))) p1345) (node p1344 (node (node (node (node p1345 p1345) p1346) (node (node p1344 p1344) p1347)) (node (node p1345 p1345) p1346))))) (node (node p1399 p1399) p1400)) (node (node v0 v0) (node (node (node p1344 (node (node (node (node p1345 p1345) p1346) (node (node p1344 p1344) p1347)) (node (node p1345 p1345) p1346))) p1345) (node p1344 (node (node (node (node p1345 p1345) p1346) (node (node p1344 p1344) p1347)) (node (node p1345 p1345) p1346)))))))
          have hn113 : ¬ c1 (node p1399 (node (node (node (node v0 v0) (node (node (node p1344 (node (node (node (node p1345 p1345) p1346) (node (node p1344 p1344) p1347)) (node (node p1345 p1345) p1346))) p1345) (node p1344 (node (node (node (node p1345 p1345) p1346) (node (node p1344 p1344) p1347)) (node (node p1345 p1345) p1346))))) (node (node p1399 p1399) p1400)) (node (node v0 v0) (node (node (node p1344 (node (node (node (node p1345 p1345) p1346) (node (node p1344 p1344) p1347)) (node (node p1345 p1345) p1346))) p1345) (node p1344 (node (node (node (node p1345 p1345) p1346) (node (node p1344 p1344) p1347)) (node (node p1345 p1345) p1346))))))) (node (node (node (node v0 v0) (node (node (node p1344 (node (node (node (node p1345 p1345) p1346) (node (node p1344 p1344) p1347)) (node (node p1345 p1345) p1346))) p1345) (node p1344 (node (node (node (node p1345 p1345) p1346) (node (node p1344 p1344) p1347)) (node (node p1345 p1345) p1346))))) (node (node p1399 p1399) p1400)) (node (node v0 v0) (node (node (node p1344 (node (node (node (node p1345 p1345) p1346) (node (node p1344 p1344) p1347)) (node (node p1345 p1345) p1346))) p1345) (node p1344 (node (node (node (node p1345 p1345) p1346) (node (node p1344 p1344) p1347)) (node (node p1345 p1345) p1346)))))) := by
            intro h
            obtain ⟨p1424, p1425, p1426, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn114 : ¬ c2 (node p1399 (node (node (node (node v0 v0) (node (node (node p1344 (node (node (node (node p1345 p1345) p1346) (node (node p1344 p1344) p1347)) (node (node p1345 p1345) p1346))) p1345) (node p1344 (node (node (node (node p1345 p1345) p1346) (node (node p1344 p1344) p1347)) (node (node p1345 p1345) p1346))))) (node (node p1399 p1399) p1400)) (node (node v0 v0) (node (node (node p1344 (node (node (node (node p1345 p1345) p1346) (node (node p1344 p1344) p1347)) (node (node p1345 p1345) p1346))) p1345) (node p1344 (node (node (node (node p1345 p1345) p1346) (node (node p1344 p1344) p1347)) (node (node p1345 p1345) p1346))))))) (node (node (node (node v0 v0) (node (node (node p1344 (node (node (node (node p1345 p1345) p1346) (node (node p1344 p1344) p1347)) (node (node p1345 p1345) p1346))) p1345) (node p1344 (node (node (node (node p1345 p1345) p1346) (node (node p1344 p1344) p1347)) (node (node p1345 p1345) p1346))))) (node (node p1399 p1399) p1400)) (node (node v0 v0) (node (node (node p1344 (node (node (node (node p1345 p1345) p1346) (node (node p1344 p1344) p1347)) (node (node p1345 p1345) p1346))) p1345) (node p1344 (node (node (node (node p1345 p1345) p1346) (node (node p1344 p1344) p1347)) (node (node p1345 p1345) p1346)))))) := by
            intro h
            obtain ⟨p1427, p1428, p1429, p1430, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hy115 : c3 (node p1399 (node (node (node (node v0 v0) (node (node (node p1344 (node (node (node (node p1345 p1345) p1346) (node (node p1344 p1344) p1347)) (node (node p1345 p1345) p1346))) p1345) (node p1344 (node (node (node (node p1345 p1345) p1346) (node (node p1344 p1344) p1347)) (node (node p1345 p1345) p1346))))) (node (node p1399 p1399) p1400)) (node (node v0 v0) (node (node (node p1344 (node (node (node (node p1345 p1345) p1346) (node (node p1344 p1344) p1347)) (node (node p1345 p1345) p1346))) p1345) (node p1344 (node (node (node (node p1345 p1345) p1346) (node (node p1344 p1344) p1347)) (node (node p1345 p1345) p1346))))))) (node (node (node (node v0 v0) (node (node (node p1344 (node (node (node (node p1345 p1345) p1346) (node (node p1344 p1344) p1347)) (node (node p1345 p1345) p1346))) p1345) (node p1344 (node (node (node (node p1345 p1345) p1346) (node (node p1344 p1344) p1347)) (node (node p1345 p1345) p1346))))) (node (node p1399 p1399) p1400)) (node (node v0 v0) (node (node (node p1344 (node (node (node (node p1345 p1345) p1346) (node (node p1344 p1344) p1347)) (node (node p1345 p1345) p1346))) p1345) (node p1344 (node (node (node (node p1345 p1345) p1346) (node (node p1344 p1344) p1347)) (node (node p1345 p1345) p1346)))))) := c3_intro p1399 v0 (node (node (node p1344 (node (node (node (node p1345 p1345) p1346) (node (node p1344 p1344) p1347)) (node (node p1345 p1345) p1346))) p1345) (node p1344 (node (node (node (node p1345 p1345) p1346) (node (node p1344 p1344) p1347)) (node (node p1345 p1345) p1346)))) p1400
          rw [op_c3 hn113 hn114 hy115]
          show v0 = v0
          rfl
        · have hn116 : ¬ c2 v1 (node (node v0 v0) (node (node (node p1344 (node (node (node (node p1345 p1345) p1346) (node (node p1344 p1344) p1347)) (node (node p1345 p1345) p1346))) p1345) (node p1344 (node (node (node (node p1345 p1345) p1346) (node (node p1344 p1344) p1347)) (node (node p1345 p1345) p1346))))) := by
            intro h
            obtain ⟨p1435, p1436, p1437, p1438, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn117 : ¬ c3 v1 (node (node v0 v0) (node (node (node p1344 (node (node (node (node p1345 p1345) p1346) (node (node p1344 p1344) p1347)) (node (node p1345 p1345) p1346))) p1345) (node p1344 (node (node (node (node p1345 p1345) p1346) (node (node p1344 p1344) p1347)) (node (node p1345 p1345) p1346))))) := by
            intro h
            obtain ⟨p1439, p1440, p1441, p1442, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn118 : ¬ c4 v1 (node (node v0 v0) (node (node (node p1344 (node (node (node (node p1345 p1345) p1346) (node (node p1344 p1344) p1347)) (node (node p1345 p1345) p1346))) p1345) (node p1344 (node (node (node (node p1345 p1345) p1346) (node (node p1344 p1344) p1347)) (node (node p1345 p1345) p1346))))) := by
            intro h
            obtain ⟨p1443, p1444, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hm108 hn116 hn117 hn118]
          show v0 = (op (op (node v1 (node (node v0 v0) (node (node (node p1344 (node (node (node (node p1345 p1345) p1346) (node (node p1344 p1344) p1347)) (node (node p1345 p1345) p1346))) p1345) (node p1344 (node (node (node (node p1345 p1345) p1346) (node (node p1344 p1344) p1347)) (node (node p1345 p1345) p1346)))))) v1) v1)
          have hn119 : ¬ c1 (node v1 (node (node v0 v0) (node (node (node p1344 (node (node (node (node p1345 p1345) p1346) (node (node p1344 p1344) p1347)) (node (node p1345 p1345) p1346))) p1345) (node p1344 (node (node (node (node p1345 p1345) p1346) (node (node p1344 p1344) p1347)) (node (node p1345 p1345) p1346)))))) v1 := by
            intro h
            obtain ⟨p1445, p1446, p1447, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn120 : ¬ c2 (node v1 (node (node v0 v0) (node (node (node p1344 (node (node (node (node p1345 p1345) p1346) (node (node p1344 p1344) p1347)) (node (node p1345 p1345) p1346))) p1345) (node p1344 (node (node (node (node p1345 p1345) p1346) (node (node p1344 p1344) p1347)) (node (node p1345 p1345) p1346)))))) v1 := by
            intro h
            obtain ⟨p1448, p1449, p1450, p1451, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn121 : ¬ c3 (node v1 (node (node v0 v0) (node (node (node p1344 (node (node (node (node p1345 p1345) p1346) (node (node p1344 p1344) p1347)) (node (node p1345 p1345) p1346))) p1345) (node p1344 (node (node (node (node p1345 p1345) p1346) (node (node p1344 p1344) p1347)) (node (node p1345 p1345) p1346)))))) v1 := by
            intro h
            obtain ⟨p1452, p1453, p1454, p1455, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn122 : ¬ c4 (node v1 (node (node v0 v0) (node (node (node p1344 (node (node (node (node p1345 p1345) p1346) (node (node p1344 p1344) p1347)) (node (node p1345 p1345) p1346))) p1345) (node p1344 (node (node (node (node p1345 p1345) p1346) (node (node p1344 p1344) p1347)) (node (node p1345 p1345) p1346)))))) v1 := by
            intro h
            obtain ⟨p1456, p1457, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn119 hn120 hn121 hn122]
          show v0 = (op (node (node v1 (node (node v0 v0) (node (node (node p1344 (node (node (node (node p1345 p1345) p1346) (node (node p1344 p1344) p1347)) (node (node p1345 p1345) p1346))) p1345) (node p1344 (node (node (node (node p1345 p1345) p1346) (node (node p1344 p1344) p1347)) (node (node p1345 p1345) p1346)))))) v1) v1)
          have hy123 : c1 (node (node v1 (node (node v0 v0) (node (node (node p1344 (node (node (node (node p1345 p1345) p1346) (node (node p1344 p1344) p1347)) (node (node p1345 p1345) p1346))) p1345) (node p1344 (node (node (node (node p1345 p1345) p1346) (node (node p1344 p1344) p1347)) (node (node p1345 p1345) p1346)))))) v1) v1 := c1_intro v1 v0 (node (node (node p1344 (node (node (node (node p1345 p1345) p1346) (node (node p1344 p1344) p1347)) (node (node p1345 p1345) p1346))) p1345) (node p1344 (node (node (node (node p1345 p1345) p1346) (node (node p1344 p1344) p1347)) (node (node p1345 p1345) p1346))))
          rw [op_c1 hy123]
          show v0 = v0
          rfl
      · by_cases hm124 : c4 v2 v3
        · obtain ⟨p1461, p1462, ea124, eb124⟩ := c4_elim hm124
          have e124_0 : (node p1461 (node p1461 (node (node (node (node p1461 p1461) p1462) (node (node p1461 p1461) p1462)) (node (node p1461 p1461) p1462)))) = v2 := by grind
          subst e124_0
          have e124_1 : (node p1461 (node (node (node (node p1461 p1461) p1462) (node (node p1461 p1461) p1462)) (node (node p1461 p1461) p1462))) = v3 := by grind
          subst e124_1
          rw [op_c4 hm5 hm66 hm95 hm124]
          show v0 = (op (op (op v1 (op (node v0 v0) (op (op (node p1461 (node p1461 (node (node (node (node p1461 p1461) p1462) (node (node p1461 p1461) p1462)) (node (node p1461 p1461) p1462)))) (node (node p1461 p1461) p1462)) (node p1461 (node p1461 (node (node (node (node p1461 p1461) p1462) (node (node p1461 p1461) p1462)) (node (node p1461 p1461) p1462))))))) v1) v1)
          have hn125 : ¬ c1 (node p1461 (node p1461 (node (node (node (node p1461 p1461) p1462) (node (node p1461 p1461) p1462)) (node (node p1461 p1461) p1462)))) (node (node p1461 p1461) p1462) := by
            intro h
            obtain ⟨p1476, p1477, p1478, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn126 : ¬ c2 (node p1461 (node p1461 (node (node (node (node p1461 p1461) p1462) (node (node p1461 p1461) p1462)) (node (node p1461 p1461) p1462)))) (node (node p1461 p1461) p1462) := by
            intro h
            obtain ⟨p1479, p1480, p1481, p1482, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn127 : ¬ c3 (node p1461 (node p1461 (node (node (node (node p1461 p1461) p1462) (node (node p1461 p1461) p1462)) (node (node p1461 p1461) p1462)))) (node (node p1461 p1461) p1462) := by
            intro h
            obtain ⟨p1483, p1484, p1485, p1486, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn128 : ¬ c4 (node p1461 (node p1461 (node (node (node (node p1461 p1461) p1462) (node (node p1461 p1461) p1462)) (node (node p1461 p1461) p1462)))) (node (node p1461 p1461) p1462) := by
            intro h
            obtain ⟨p1487, p1488, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn125 hn126 hn127 hn128]
          show v0 = (op (op (op v1 (op (node v0 v0) (op (node (node p1461 (node p1461 (node (node (node (node p1461 p1461) p1462) (node (node p1461 p1461) p1462)) (node (node p1461 p1461) p1462)))) (node (node p1461 p1461) p1462)) (node p1461 (node p1461 (node (node (node (node p1461 p1461) p1462) (node (node p1461 p1461) p1462)) (node (node p1461 p1461) p1462))))))) v1) v1)
          have hn129 : ¬ c1 (node (node p1461 (node p1461 (node (node (node (node p1461 p1461) p1462) (node (node p1461 p1461) p1462)) (node (node p1461 p1461) p1462)))) (node (node p1461 p1461) p1462)) (node p1461 (node p1461 (node (node (node (node p1461 p1461) p1462) (node (node p1461 p1461) p1462)) (node (node p1461 p1461) p1462)))) := by
            intro h
            obtain ⟨p1489, p1490, p1491, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn130 : ¬ c2 (node (node p1461 (node p1461 (node (node (node (node p1461 p1461) p1462) (node (node p1461 p1461) p1462)) (node (node p1461 p1461) p1462)))) (node (node p1461 p1461) p1462)) (node p1461 (node p1461 (node (node (node (node p1461 p1461) p1462) (node (node p1461 p1461) p1462)) (node (node p1461 p1461) p1462)))) := by
            intro h
            obtain ⟨p1492, p1493, p1494, p1495, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn131 : ¬ c3 (node (node p1461 (node p1461 (node (node (node (node p1461 p1461) p1462) (node (node p1461 p1461) p1462)) (node (node p1461 p1461) p1462)))) (node (node p1461 p1461) p1462)) (node p1461 (node p1461 (node (node (node (node p1461 p1461) p1462) (node (node p1461 p1461) p1462)) (node (node p1461 p1461) p1462)))) := by
            intro h
            obtain ⟨p1496, p1497, p1498, p1499, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn132 : ¬ c4 (node (node p1461 (node p1461 (node (node (node (node p1461 p1461) p1462) (node (node p1461 p1461) p1462)) (node (node p1461 p1461) p1462)))) (node (node p1461 p1461) p1462)) (node p1461 (node p1461 (node (node (node (node p1461 p1461) p1462) (node (node p1461 p1461) p1462)) (node (node p1461 p1461) p1462)))) := by
            intro h
            obtain ⟨p1500, p1501, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn129 hn130 hn131 hn132]
          show v0 = (op (op (op v1 (op (node v0 v0) (node (node (node p1461 (node p1461 (node (node (node (node p1461 p1461) p1462) (node (node p1461 p1461) p1462)) (node (node p1461 p1461) p1462)))) (node (node p1461 p1461) p1462)) (node p1461 (node p1461 (node (node (node (node p1461 p1461) p1462) (node (node p1461 p1461) p1462)) (node (node p1461 p1461) p1462))))))) v1) v1)
          have hn133 : ¬ c1 (node v0 v0) (node (node (node p1461 (node p1461 (node (node (node (node p1461 p1461) p1462) (node (node p1461 p1461) p1462)) (node (node p1461 p1461) p1462)))) (node (node p1461 p1461) p1462)) (node p1461 (node p1461 (node (node (node (node p1461 p1461) p1462) (node (node p1461 p1461) p1462)) (node (node p1461 p1461) p1462))))) := by
            intro h
            obtain ⟨p1502, p1503, p1504, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn134 : ¬ c2 (node v0 v0) (node (node (node p1461 (node p1461 (node (node (node (node p1461 p1461) p1462) (node (node p1461 p1461) p1462)) (node (node p1461 p1461) p1462)))) (node (node p1461 p1461) p1462)) (node p1461 (node p1461 (node (node (node (node p1461 p1461) p1462) (node (node p1461 p1461) p1462)) (node (node p1461 p1461) p1462))))) := by
            intro h
            obtain ⟨p1505, p1506, p1507, p1508, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn135 : ¬ c3 (node v0 v0) (node (node (node p1461 (node p1461 (node (node (node (node p1461 p1461) p1462) (node (node p1461 p1461) p1462)) (node (node p1461 p1461) p1462)))) (node (node p1461 p1461) p1462)) (node p1461 (node p1461 (node (node (node (node p1461 p1461) p1462) (node (node p1461 p1461) p1462)) (node (node p1461 p1461) p1462))))) := by
            intro h
            obtain ⟨p1509, p1510, p1511, p1512, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn136 : ¬ c4 (node v0 v0) (node (node (node p1461 (node p1461 (node (node (node (node p1461 p1461) p1462) (node (node p1461 p1461) p1462)) (node (node p1461 p1461) p1462)))) (node (node p1461 p1461) p1462)) (node p1461 (node p1461 (node (node (node (node p1461 p1461) p1462) (node (node p1461 p1461) p1462)) (node (node p1461 p1461) p1462))))) := by
            intro h
            obtain ⟨p1513, p1514, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn133 hn134 hn135 hn136]
          show v0 = (op (op (op v1 (node (node v0 v0) (node (node (node p1461 (node p1461 (node (node (node (node p1461 p1461) p1462) (node (node p1461 p1461) p1462)) (node (node p1461 p1461) p1462)))) (node (node p1461 p1461) p1462)) (node p1461 (node p1461 (node (node (node (node p1461 p1461) p1462) (node (node p1461 p1461) p1462)) (node (node p1461 p1461) p1462))))))) v1) v1)
          by_cases hm137 : c1 v1 (node (node v0 v0) (node (node (node p1461 (node p1461 (node (node (node (node p1461 p1461) p1462) (node (node p1461 p1461) p1462)) (node (node p1461 p1461) p1462)))) (node (node p1461 p1461) p1462)) (node p1461 (node p1461 (node (node (node (node p1461 p1461) p1462) (node (node p1461 p1461) p1462)) (node (node p1461 p1461) p1462))))))
          · obtain ⟨p1515, p1516, p1517, ea137, eb137⟩ := c1_elim hm137
            have e137_0 : (node (node (node (node v0 v0) (node (node (node p1461 (node p1461 (node (node (node (node p1461 p1461) p1462) (node (node p1461 p1461) p1462)) (node (node p1461 p1461) p1462)))) (node (node p1461 p1461) p1462)) (node p1461 (node p1461 (node (node (node (node p1461 p1461) p1462) (node (node p1461 p1461) p1462)) (node (node p1461 p1461) p1462)))))) (node (node p1516 p1516) p1517)) (node (node v0 v0) (node (node (node p1461 (node p1461 (node (node (node (node p1461 p1461) p1462) (node (node p1461 p1461) p1462)) (node (node p1461 p1461) p1462)))) (node (node p1461 p1461) p1462)) (node p1461 (node p1461 (node (node (node (node p1461 p1461) p1462) (node (node p1461 p1461) p1462)) (node (node p1461 p1461) p1462))))))) = v1 := by grind
            subst e137_0
            have e137_1 : (node (node v0 v0) (node (node (node p1461 (node p1461 (node (node (node (node p1461 p1461) p1462) (node (node p1461 p1461) p1462)) (node (node p1461 p1461) p1462)))) (node (node p1461 p1461) p1462)) (node p1461 (node p1461 (node (node (node (node p1461 p1461) p1462) (node (node p1461 p1461) p1462)) (node (node p1461 p1461) p1462)))))) = p1515 := by grind
            subst e137_1
            rw [op_c1 hm137]
            show v0 = (op (op p1516 (node (node (node (node v0 v0) (node (node (node p1461 (node p1461 (node (node (node (node p1461 p1461) p1462) (node (node p1461 p1461) p1462)) (node (node p1461 p1461) p1462)))) (node (node p1461 p1461) p1462)) (node p1461 (node p1461 (node (node (node (node p1461 p1461) p1462) (node (node p1461 p1461) p1462)) (node (node p1461 p1461) p1462)))))) (node (node p1516 p1516) p1517)) (node (node v0 v0) (node (node (node p1461 (node p1461 (node (node (node (node p1461 p1461) p1462) (node (node p1461 p1461) p1462)) (node (node p1461 p1461) p1462)))) (node (node p1461 p1461) p1462)) (node p1461 (node p1461 (node (node (node (node p1461 p1461) p1462) (node (node p1461 p1461) p1462)) (node (node p1461 p1461) p1462)))))))) (node (node (node (node v0 v0) (node (node (node p1461 (node p1461 (node (node (node (node p1461 p1461) p1462) (node (node p1461 p1461) p1462)) (node (node p1461 p1461) p1462)))) (node (node p1461 p1461) p1462)) (node p1461 (node p1461 (node (node (node (node p1461 p1461) p1462) (node (node p1461 p1461) p1462)) (node (node p1461 p1461) p1462)))))) (node (node p1516 p1516) p1517)) (node (node v0 v0) (node (node (node p1461 (node p1461 (node (node (node (node p1461 p1461) p1462) (node (node p1461 p1461) p1462)) (node (node p1461 p1461) p1462)))) (node (node p1461 p1461) p1462)) (node p1461 (node p1461 (node (node (node (node p1461 p1461) p1462) (node (node p1461 p1461) p1462)) (node (node p1461 p1461) p1462))))))))
            have hn138 : ¬ c1 p1516 (node (node (node (node v0 v0) (node (node (node p1461 (node p1461 (node (node (node (node p1461 p1461) p1462) (node (node p1461 p1461) p1462)) (node (node p1461 p1461) p1462)))) (node (node p1461 p1461) p1462)) (node p1461 (node p1461 (node (node (node (node p1461 p1461) p1462) (node (node p1461 p1461) p1462)) (node (node p1461 p1461) p1462)))))) (node (node p1516 p1516) p1517)) (node (node v0 v0) (node (node (node p1461 (node p1461 (node (node (node (node p1461 p1461) p1462) (node (node p1461 p1461) p1462)) (node (node p1461 p1461) p1462)))) (node (node p1461 p1461) p1462)) (node p1461 (node p1461 (node (node (node (node p1461 p1461) p1462) (node (node p1461 p1461) p1462)) (node (node p1461 p1461) p1462))))))) := by
              intro h
              obtain ⟨p1532, p1533, p1534, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn139 : ¬ c2 p1516 (node (node (node (node v0 v0) (node (node (node p1461 (node p1461 (node (node (node (node p1461 p1461) p1462) (node (node p1461 p1461) p1462)) (node (node p1461 p1461) p1462)))) (node (node p1461 p1461) p1462)) (node p1461 (node p1461 (node (node (node (node p1461 p1461) p1462) (node (node p1461 p1461) p1462)) (node (node p1461 p1461) p1462)))))) (node (node p1516 p1516) p1517)) (node (node v0 v0) (node (node (node p1461 (node p1461 (node (node (node (node p1461 p1461) p1462) (node (node p1461 p1461) p1462)) (node (node p1461 p1461) p1462)))) (node (node p1461 p1461) p1462)) (node p1461 (node p1461 (node (node (node (node p1461 p1461) p1462) (node (node p1461 p1461) p1462)) (node (node p1461 p1461) p1462))))))) := by
              intro h
              obtain ⟨p1535, p1536, p1537, p1538, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn140 : ¬ c3 p1516 (node (node (node (node v0 v0) (node (node (node p1461 (node p1461 (node (node (node (node p1461 p1461) p1462) (node (node p1461 p1461) p1462)) (node (node p1461 p1461) p1462)))) (node (node p1461 p1461) p1462)) (node p1461 (node p1461 (node (node (node (node p1461 p1461) p1462) (node (node p1461 p1461) p1462)) (node (node p1461 p1461) p1462)))))) (node (node p1516 p1516) p1517)) (node (node v0 v0) (node (node (node p1461 (node p1461 (node (node (node (node p1461 p1461) p1462) (node (node p1461 p1461) p1462)) (node (node p1461 p1461) p1462)))) (node (node p1461 p1461) p1462)) (node p1461 (node p1461 (node (node (node (node p1461 p1461) p1462) (node (node p1461 p1461) p1462)) (node (node p1461 p1461) p1462))))))) := by
              intro h
              obtain ⟨p1539, p1540, p1541, p1542, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn141 : ¬ c4 p1516 (node (node (node (node v0 v0) (node (node (node p1461 (node p1461 (node (node (node (node p1461 p1461) p1462) (node (node p1461 p1461) p1462)) (node (node p1461 p1461) p1462)))) (node (node p1461 p1461) p1462)) (node p1461 (node p1461 (node (node (node (node p1461 p1461) p1462) (node (node p1461 p1461) p1462)) (node (node p1461 p1461) p1462)))))) (node (node p1516 p1516) p1517)) (node (node v0 v0) (node (node (node p1461 (node p1461 (node (node (node (node p1461 p1461) p1462) (node (node p1461 p1461) p1462)) (node (node p1461 p1461) p1462)))) (node (node p1461 p1461) p1462)) (node p1461 (node p1461 (node (node (node (node p1461 p1461) p1462) (node (node p1461 p1461) p1462)) (node (node p1461 p1461) p1462))))))) := by
              intro h
              obtain ⟨p1543, p1544, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn138 hn139 hn140 hn141]
            show v0 = (op (node p1516 (node (node (node (node v0 v0) (node (node (node p1461 (node p1461 (node (node (node (node p1461 p1461) p1462) (node (node p1461 p1461) p1462)) (node (node p1461 p1461) p1462)))) (node (node p1461 p1461) p1462)) (node p1461 (node p1461 (node (node (node (node p1461 p1461) p1462) (node (node p1461 p1461) p1462)) (node (node p1461 p1461) p1462)))))) (node (node p1516 p1516) p1517)) (node (node v0 v0) (node (node (node p1461 (node p1461 (node (node (node (node p1461 p1461) p1462) (node (node p1461 p1461) p1462)) (node (node p1461 p1461) p1462)))) (node (node p1461 p1461) p1462)) (node p1461 (node p1461 (node (node (node (node p1461 p1461) p1462) (node (node p1461 p1461) p1462)) (node (node p1461 p1461) p1462)))))))) (node (node (node (node v0 v0) (node (node (node p1461 (node p1461 (node (node (node (node p1461 p1461) p1462) (node (node p1461 p1461) p1462)) (node (node p1461 p1461) p1462)))) (node (node p1461 p1461) p1462)) (node p1461 (node p1461 (node (node (node (node p1461 p1461) p1462) (node (node p1461 p1461) p1462)) (node (node p1461 p1461) p1462)))))) (node (node p1516 p1516) p1517)) (node (node v0 v0) (node (node (node p1461 (node p1461 (node (node (node (node p1461 p1461) p1462) (node (node p1461 p1461) p1462)) (node (node p1461 p1461) p1462)))) (node (node p1461 p1461) p1462)) (node p1461 (node p1461 (node (node (node (node p1461 p1461) p1462) (node (node p1461 p1461) p1462)) (node (node p1461 p1461) p1462))))))))
            have hn142 : ¬ c1 (node p1516 (node (node (node (node v0 v0) (node (node (node p1461 (node p1461 (node (node (node (node p1461 p1461) p1462) (node (node p1461 p1461) p1462)) (node (node p1461 p1461) p1462)))) (node (node p1461 p1461) p1462)) (node p1461 (node p1461 (node (node (node (node p1461 p1461) p1462) (node (node p1461 p1461) p1462)) (node (node p1461 p1461) p1462)))))) (node (node p1516 p1516) p1517)) (node (node v0 v0) (node (node (node p1461 (node p1461 (node (node (node (node p1461 p1461) p1462) (node (node p1461 p1461) p1462)) (node (node p1461 p1461) p1462)))) (node (node p1461 p1461) p1462)) (node p1461 (node p1461 (node (node (node (node p1461 p1461) p1462) (node (node p1461 p1461) p1462)) (node (node p1461 p1461) p1462)))))))) (node (node (node (node v0 v0) (node (node (node p1461 (node p1461 (node (node (node (node p1461 p1461) p1462) (node (node p1461 p1461) p1462)) (node (node p1461 p1461) p1462)))) (node (node p1461 p1461) p1462)) (node p1461 (node p1461 (node (node (node (node p1461 p1461) p1462) (node (node p1461 p1461) p1462)) (node (node p1461 p1461) p1462)))))) (node (node p1516 p1516) p1517)) (node (node v0 v0) (node (node (node p1461 (node p1461 (node (node (node (node p1461 p1461) p1462) (node (node p1461 p1461) p1462)) (node (node p1461 p1461) p1462)))) (node (node p1461 p1461) p1462)) (node p1461 (node p1461 (node (node (node (node p1461 p1461) p1462) (node (node p1461 p1461) p1462)) (node (node p1461 p1461) p1462))))))) := by
              intro h
              obtain ⟨p1545, p1546, p1547, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn143 : ¬ c2 (node p1516 (node (node (node (node v0 v0) (node (node (node p1461 (node p1461 (node (node (node (node p1461 p1461) p1462) (node (node p1461 p1461) p1462)) (node (node p1461 p1461) p1462)))) (node (node p1461 p1461) p1462)) (node p1461 (node p1461 (node (node (node (node p1461 p1461) p1462) (node (node p1461 p1461) p1462)) (node (node p1461 p1461) p1462)))))) (node (node p1516 p1516) p1517)) (node (node v0 v0) (node (node (node p1461 (node p1461 (node (node (node (node p1461 p1461) p1462) (node (node p1461 p1461) p1462)) (node (node p1461 p1461) p1462)))) (node (node p1461 p1461) p1462)) (node p1461 (node p1461 (node (node (node (node p1461 p1461) p1462) (node (node p1461 p1461) p1462)) (node (node p1461 p1461) p1462)))))))) (node (node (node (node v0 v0) (node (node (node p1461 (node p1461 (node (node (node (node p1461 p1461) p1462) (node (node p1461 p1461) p1462)) (node (node p1461 p1461) p1462)))) (node (node p1461 p1461) p1462)) (node p1461 (node p1461 (node (node (node (node p1461 p1461) p1462) (node (node p1461 p1461) p1462)) (node (node p1461 p1461) p1462)))))) (node (node p1516 p1516) p1517)) (node (node v0 v0) (node (node (node p1461 (node p1461 (node (node (node (node p1461 p1461) p1462) (node (node p1461 p1461) p1462)) (node (node p1461 p1461) p1462)))) (node (node p1461 p1461) p1462)) (node p1461 (node p1461 (node (node (node (node p1461 p1461) p1462) (node (node p1461 p1461) p1462)) (node (node p1461 p1461) p1462))))))) := by
              intro h
              obtain ⟨p1548, p1549, p1550, p1551, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hy144 : c3 (node p1516 (node (node (node (node v0 v0) (node (node (node p1461 (node p1461 (node (node (node (node p1461 p1461) p1462) (node (node p1461 p1461) p1462)) (node (node p1461 p1461) p1462)))) (node (node p1461 p1461) p1462)) (node p1461 (node p1461 (node (node (node (node p1461 p1461) p1462) (node (node p1461 p1461) p1462)) (node (node p1461 p1461) p1462)))))) (node (node p1516 p1516) p1517)) (node (node v0 v0) (node (node (node p1461 (node p1461 (node (node (node (node p1461 p1461) p1462) (node (node p1461 p1461) p1462)) (node (node p1461 p1461) p1462)))) (node (node p1461 p1461) p1462)) (node p1461 (node p1461 (node (node (node (node p1461 p1461) p1462) (node (node p1461 p1461) p1462)) (node (node p1461 p1461) p1462)))))))) (node (node (node (node v0 v0) (node (node (node p1461 (node p1461 (node (node (node (node p1461 p1461) p1462) (node (node p1461 p1461) p1462)) (node (node p1461 p1461) p1462)))) (node (node p1461 p1461) p1462)) (node p1461 (node p1461 (node (node (node (node p1461 p1461) p1462) (node (node p1461 p1461) p1462)) (node (node p1461 p1461) p1462)))))) (node (node p1516 p1516) p1517)) (node (node v0 v0) (node (node (node p1461 (node p1461 (node (node (node (node p1461 p1461) p1462) (node (node p1461 p1461) p1462)) (node (node p1461 p1461) p1462)))) (node (node p1461 p1461) p1462)) (node p1461 (node p1461 (node (node (node (node p1461 p1461) p1462) (node (node p1461 p1461) p1462)) (node (node p1461 p1461) p1462))))))) := c3_intro p1516 v0 (node (node (node p1461 (node p1461 (node (node (node (node p1461 p1461) p1462) (node (node p1461 p1461) p1462)) (node (node p1461 p1461) p1462)))) (node (node p1461 p1461) p1462)) (node p1461 (node p1461 (node (node (node (node p1461 p1461) p1462) (node (node p1461 p1461) p1462)) (node (node p1461 p1461) p1462))))) p1517
            rw [op_c3 hn142 hn143 hy144]
            show v0 = v0
            rfl
          · have hn145 : ¬ c2 v1 (node (node v0 v0) (node (node (node p1461 (node p1461 (node (node (node (node p1461 p1461) p1462) (node (node p1461 p1461) p1462)) (node (node p1461 p1461) p1462)))) (node (node p1461 p1461) p1462)) (node p1461 (node p1461 (node (node (node (node p1461 p1461) p1462) (node (node p1461 p1461) p1462)) (node (node p1461 p1461) p1462)))))) := by
              intro h
              obtain ⟨p1556, p1557, p1558, p1559, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn146 : ¬ c3 v1 (node (node v0 v0) (node (node (node p1461 (node p1461 (node (node (node (node p1461 p1461) p1462) (node (node p1461 p1461) p1462)) (node (node p1461 p1461) p1462)))) (node (node p1461 p1461) p1462)) (node p1461 (node p1461 (node (node (node (node p1461 p1461) p1462) (node (node p1461 p1461) p1462)) (node (node p1461 p1461) p1462)))))) := by
              intro h
              obtain ⟨p1560, p1561, p1562, p1563, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn147 : ¬ c4 v1 (node (node v0 v0) (node (node (node p1461 (node p1461 (node (node (node (node p1461 p1461) p1462) (node (node p1461 p1461) p1462)) (node (node p1461 p1461) p1462)))) (node (node p1461 p1461) p1462)) (node p1461 (node p1461 (node (node (node (node p1461 p1461) p1462) (node (node p1461 p1461) p1462)) (node (node p1461 p1461) p1462)))))) := by
              intro h
              obtain ⟨p1564, p1565, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hm137 hn145 hn146 hn147]
            show v0 = (op (op (node v1 (node (node v0 v0) (node (node (node p1461 (node p1461 (node (node (node (node p1461 p1461) p1462) (node (node p1461 p1461) p1462)) (node (node p1461 p1461) p1462)))) (node (node p1461 p1461) p1462)) (node p1461 (node p1461 (node (node (node (node p1461 p1461) p1462) (node (node p1461 p1461) p1462)) (node (node p1461 p1461) p1462))))))) v1) v1)
            have hn148 : ¬ c1 (node v1 (node (node v0 v0) (node (node (node p1461 (node p1461 (node (node (node (node p1461 p1461) p1462) (node (node p1461 p1461) p1462)) (node (node p1461 p1461) p1462)))) (node (node p1461 p1461) p1462)) (node p1461 (node p1461 (node (node (node (node p1461 p1461) p1462) (node (node p1461 p1461) p1462)) (node (node p1461 p1461) p1462))))))) v1 := by
              intro h
              obtain ⟨p1566, p1567, p1568, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn149 : ¬ c2 (node v1 (node (node v0 v0) (node (node (node p1461 (node p1461 (node (node (node (node p1461 p1461) p1462) (node (node p1461 p1461) p1462)) (node (node p1461 p1461) p1462)))) (node (node p1461 p1461) p1462)) (node p1461 (node p1461 (node (node (node (node p1461 p1461) p1462) (node (node p1461 p1461) p1462)) (node (node p1461 p1461) p1462))))))) v1 := by
              intro h
              obtain ⟨p1569, p1570, p1571, p1572, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn150 : ¬ c3 (node v1 (node (node v0 v0) (node (node (node p1461 (node p1461 (node (node (node (node p1461 p1461) p1462) (node (node p1461 p1461) p1462)) (node (node p1461 p1461) p1462)))) (node (node p1461 p1461) p1462)) (node p1461 (node p1461 (node (node (node (node p1461 p1461) p1462) (node (node p1461 p1461) p1462)) (node (node p1461 p1461) p1462))))))) v1 := by
              intro h
              obtain ⟨p1573, p1574, p1575, p1576, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn151 : ¬ c4 (node v1 (node (node v0 v0) (node (node (node p1461 (node p1461 (node (node (node (node p1461 p1461) p1462) (node (node p1461 p1461) p1462)) (node (node p1461 p1461) p1462)))) (node (node p1461 p1461) p1462)) (node p1461 (node p1461 (node (node (node (node p1461 p1461) p1462) (node (node p1461 p1461) p1462)) (node (node p1461 p1461) p1462))))))) v1 := by
              intro h
              obtain ⟨p1577, p1578, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn148 hn149 hn150 hn151]
            show v0 = (op (node (node v1 (node (node v0 v0) (node (node (node p1461 (node p1461 (node (node (node (node p1461 p1461) p1462) (node (node p1461 p1461) p1462)) (node (node p1461 p1461) p1462)))) (node (node p1461 p1461) p1462)) (node p1461 (node p1461 (node (node (node (node p1461 p1461) p1462) (node (node p1461 p1461) p1462)) (node (node p1461 p1461) p1462))))))) v1) v1)
            have hy152 : c1 (node (node v1 (node (node v0 v0) (node (node (node p1461 (node p1461 (node (node (node (node p1461 p1461) p1462) (node (node p1461 p1461) p1462)) (node (node p1461 p1461) p1462)))) (node (node p1461 p1461) p1462)) (node p1461 (node p1461 (node (node (node (node p1461 p1461) p1462) (node (node p1461 p1461) p1462)) (node (node p1461 p1461) p1462))))))) v1) v1 := c1_intro v1 v0 (node (node (node p1461 (node p1461 (node (node (node (node p1461 p1461) p1462) (node (node p1461 p1461) p1462)) (node (node p1461 p1461) p1462)))) (node (node p1461 p1461) p1462)) (node p1461 (node p1461 (node (node (node (node p1461 p1461) p1462) (node (node p1461 p1461) p1462)) (node (node p1461 p1461) p1462)))))
            rw [op_c1 hy152]
            show v0 = v0
            rfl
        · rw [op_free hm5 hm66 hm95 hm124]
          show v0 = (op (op (op v1 (op (node v0 v0) (op (op v2 (node v2 v3)) v2))) v1) v1)
          have hn153 : ¬ c1 v2 (node v2 v3) := by
            intro h
            obtain ⟨p1582, p1583, p1584, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn154 : ¬ c2 v2 (node v2 v3) := by
            intro h
            obtain ⟨p1585, p1586, p1587, p1588, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn155 : ¬ c3 v2 (node v2 v3) := by
            intro h
            obtain ⟨p1589, p1590, p1591, p1592, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn156 : ¬ c4 v2 (node v2 v3) := by
            intro h
            obtain ⟨p1593, p1594, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn153 hn154 hn155 hn156]
          show v0 = (op (op (op v1 (op (node v0 v0) (op (node v2 (node v2 v3)) v2))) v1) v1)
          have hn157 : ¬ c1 (node v2 (node v2 v3)) v2 := by
            intro h
            obtain ⟨p1595, p1596, p1597, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn158 : ¬ c2 (node v2 (node v2 v3)) v2 := by
            intro h
            obtain ⟨p1598, p1599, p1600, p1601, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn159 : ¬ c3 (node v2 (node v2 v3)) v2 := by
            intro h
            obtain ⟨p1602, p1603, p1604, p1605, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn160 : ¬ c4 (node v2 (node v2 v3)) v2 := by
            intro h
            obtain ⟨p1606, p1607, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn157 hn158 hn159 hn160]
          show v0 = (op (op (op v1 (op (node v0 v0) (node (node v2 (node v2 v3)) v2))) v1) v1)
          have hn161 : ¬ c1 (node v0 v0) (node (node v2 (node v2 v3)) v2) := by
            intro h
            obtain ⟨p1608, p1609, p1610, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn162 : ¬ c2 (node v0 v0) (node (node v2 (node v2 v3)) v2) := by
            intro h
            obtain ⟨p1611, p1612, p1613, p1614, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn163 : ¬ c3 (node v0 v0) (node (node v2 (node v2 v3)) v2) := by
            intro h
            obtain ⟨p1615, p1616, p1617, p1618, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn164 : ¬ c4 (node v0 v0) (node (node v2 (node v2 v3)) v2) := by
            intro h
            obtain ⟨p1619, p1620, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn161 hn162 hn163 hn164]
          show v0 = (op (op (op v1 (node (node v0 v0) (node (node v2 (node v2 v3)) v2))) v1) v1)
          by_cases hm165 : c1 v1 (node (node v0 v0) (node (node v2 (node v2 v3)) v2))
          · obtain ⟨p1621, p1622, p1623, ea165, eb165⟩ := c1_elim hm165
            have e165_0 : (node (node (node (node v0 v0) (node (node v2 (node v2 v3)) v2)) (node (node p1622 p1622) p1623)) (node (node v0 v0) (node (node v2 (node v2 v3)) v2))) = v1 := by grind
            subst e165_0
            have e165_1 : (node (node v0 v0) (node (node v2 (node v2 v3)) v2)) = p1621 := by grind
            subst e165_1
            rw [op_c1 hm165]
            show v0 = (op (op p1622 (node (node (node (node v0 v0) (node (node v2 (node v2 v3)) v2)) (node (node p1622 p1622) p1623)) (node (node v0 v0) (node (node v2 (node v2 v3)) v2)))) (node (node (node (node v0 v0) (node (node v2 (node v2 v3)) v2)) (node (node p1622 p1622) p1623)) (node (node v0 v0) (node (node v2 (node v2 v3)) v2))))
            have hn166 : ¬ c1 p1622 (node (node (node (node v0 v0) (node (node v2 (node v2 v3)) v2)) (node (node p1622 p1622) p1623)) (node (node v0 v0) (node (node v2 (node v2 v3)) v2))) := by
              intro h
              obtain ⟨p1640, p1641, p1642, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn167 : ¬ c2 p1622 (node (node (node (node v0 v0) (node (node v2 (node v2 v3)) v2)) (node (node p1622 p1622) p1623)) (node (node v0 v0) (node (node v2 (node v2 v3)) v2))) := by
              intro h
              obtain ⟨p1643, p1644, p1645, p1646, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn168 : ¬ c3 p1622 (node (node (node (node v0 v0) (node (node v2 (node v2 v3)) v2)) (node (node p1622 p1622) p1623)) (node (node v0 v0) (node (node v2 (node v2 v3)) v2))) := by
              intro h
              obtain ⟨p1647, p1648, p1649, p1650, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn169 : ¬ c4 p1622 (node (node (node (node v0 v0) (node (node v2 (node v2 v3)) v2)) (node (node p1622 p1622) p1623)) (node (node v0 v0) (node (node v2 (node v2 v3)) v2))) := by
              intro h
              obtain ⟨p1651, p1652, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn166 hn167 hn168 hn169]
            show v0 = (op (node p1622 (node (node (node (node v0 v0) (node (node v2 (node v2 v3)) v2)) (node (node p1622 p1622) p1623)) (node (node v0 v0) (node (node v2 (node v2 v3)) v2)))) (node (node (node (node v0 v0) (node (node v2 (node v2 v3)) v2)) (node (node p1622 p1622) p1623)) (node (node v0 v0) (node (node v2 (node v2 v3)) v2))))
            have hn170 : ¬ c1 (node p1622 (node (node (node (node v0 v0) (node (node v2 (node v2 v3)) v2)) (node (node p1622 p1622) p1623)) (node (node v0 v0) (node (node v2 (node v2 v3)) v2)))) (node (node (node (node v0 v0) (node (node v2 (node v2 v3)) v2)) (node (node p1622 p1622) p1623)) (node (node v0 v0) (node (node v2 (node v2 v3)) v2))) := by
              intro h
              obtain ⟨p1653, p1654, p1655, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn171 : ¬ c2 (node p1622 (node (node (node (node v0 v0) (node (node v2 (node v2 v3)) v2)) (node (node p1622 p1622) p1623)) (node (node v0 v0) (node (node v2 (node v2 v3)) v2)))) (node (node (node (node v0 v0) (node (node v2 (node v2 v3)) v2)) (node (node p1622 p1622) p1623)) (node (node v0 v0) (node (node v2 (node v2 v3)) v2))) := by
              intro h
              obtain ⟨p1656, p1657, p1658, p1659, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hy172 : c3 (node p1622 (node (node (node (node v0 v0) (node (node v2 (node v2 v3)) v2)) (node (node p1622 p1622) p1623)) (node (node v0 v0) (node (node v2 (node v2 v3)) v2)))) (node (node (node (node v0 v0) (node (node v2 (node v2 v3)) v2)) (node (node p1622 p1622) p1623)) (node (node v0 v0) (node (node v2 (node v2 v3)) v2))) := c3_intro p1622 v0 (node (node v2 (node v2 v3)) v2) p1623
            rw [op_c3 hn170 hn171 hy172]
            show v0 = v0
            rfl
          · have hn173 : ¬ c2 v1 (node (node v0 v0) (node (node v2 (node v2 v3)) v2)) := by
              intro h
              obtain ⟨p1664, p1665, p1666, p1667, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn174 : ¬ c3 v1 (node (node v0 v0) (node (node v2 (node v2 v3)) v2)) := by
              intro h
              obtain ⟨p1668, p1669, p1670, p1671, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn175 : ¬ c4 v1 (node (node v0 v0) (node (node v2 (node v2 v3)) v2)) := by
              intro h
              obtain ⟨p1672, p1673, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hm165 hn173 hn174 hn175]
            show v0 = (op (op (node v1 (node (node v0 v0) (node (node v2 (node v2 v3)) v2))) v1) v1)
            have hn176 : ¬ c1 (node v1 (node (node v0 v0) (node (node v2 (node v2 v3)) v2))) v1 := by
              intro h
              obtain ⟨p1674, p1675, p1676, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn177 : ¬ c2 (node v1 (node (node v0 v0) (node (node v2 (node v2 v3)) v2))) v1 := by
              intro h
              obtain ⟨p1677, p1678, p1679, p1680, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn178 : ¬ c3 (node v1 (node (node v0 v0) (node (node v2 (node v2 v3)) v2))) v1 := by
              intro h
              obtain ⟨p1681, p1682, p1683, p1684, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn179 : ¬ c4 (node v1 (node (node v0 v0) (node (node v2 (node v2 v3)) v2))) v1 := by
              intro h
              obtain ⟨p1685, p1686, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn176 hn177 hn178 hn179]
            show v0 = (op (node (node v1 (node (node v0 v0) (node (node v2 (node v2 v3)) v2))) v1) v1)
            have hy180 : c1 (node (node v1 (node (node v0 v0) (node (node v2 (node v2 v3)) v2))) v1) v1 := c1_intro v1 v0 (node (node v2 (node v2 v3)) v2)
            rw [op_c1 hy180]
            show v0 = v0
            rfl

end MDLab.TermModel.A2acbf13247

#print axioms MDLab.TermModel.A2acbf13247.law
