/-!
# A term model for  x = y*(((y*(x*z))*x)*(y*(x*(y*y))))  (4 rules)

Written by p8/leanmodel9.py from the exact completion (p8/kb9.py) of the law.  Carrier: all binary trees;
product: the first rule whose left side the pair matches, else the node.  Core Lean 4, no imports.
-/

namespace MDLab.TermModel.Ad6f94102aa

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

/-- rule 1:  X0 * (node X1 (node X0 (node (node X2 (node X3 (node X1 (node X3 X3)))) (node X0 X0))))  ->  (node X2 (node X3 (node X1 (node X3 X3)))) -/
def c1 (a b : Tr) : Prop := b = (node (l b) (node a (node (node (l (l (r (r b)))) (node (l (r (l (r (r b))))) (node (l b) (node (l (r (l (r (r b))))) (l (r (l (r (r b))))))))) (node a a))))

instance (a b : Tr) : Decidable (c1 a b) := by unfold c1; exact inferInstance

theorem c1_elim {a b : Tr} (h : c1 a b) : ∃ X0 X1 X2 X3, a = X0 ∧ b = (node X1 (node X0 (node (node X2 (node X3 (node X1 (node X3 X3)))) (node X0 X0)))) :=
  ⟨a, (l b), (l (l (r (r b)))), (l (r (l (r (r b))))), rfl, h⟩

theorem c1_intro (X0 X1 X2 X3 : Tr) : c1 X0 (node X1 (node X0 (node (node X2 (node X3 (node X1 (node X3 X3)))) (node X0 X0)))) := by
  simp [c1, l, r]

/-- rule 2:  X0 * (node (node X1 X2) (node X0 (node X2 (node X0 X0))))  ->  X2 -/
def c2 (a b : Tr) : Prop := b = (node (node (l (l b)) (r (l b))) (node a (node (r (l b)) (node a a))))

instance (a b : Tr) : Decidable (c2 a b) := by unfold c2; exact inferInstance

theorem c2_elim {a b : Tr} (h : c2 a b) : ∃ X0 X1 X2, a = X0 ∧ b = (node (node X1 X2) (node X0 (node X2 (node X0 X0)))) :=
  ⟨a, (l (l b)), (r (l b)), rfl, h⟩

theorem c2_intro (X0 X1 X2 : Tr) : c2 X0 (node (node X1 X2) (node X0 (node X2 (node X0 X0)))) := by
  simp [c2, l, r]

/-- rule 3:  X0 * (node (node (node X0 X1) X2) (node X0 (node X2 (node X0 X0))))  ->  X2 -/
def c3 (a b : Tr) : Prop := b = (node (node (node a (r (l (l b)))) (r (l b))) (node a (node (r (l b)) (node a a))))

instance (a b : Tr) : Decidable (c3 a b) := by unfold c3; exact inferInstance

theorem c3_elim {a b : Tr} (h : c3 a b) : ∃ X0 X1 X2, a = X0 ∧ b = (node (node (node X0 X1) X2) (node X0 (node X2 (node X0 X0)))) :=
  ⟨a, (r (l (l b))), (r (l b)), rfl, h⟩

theorem c3_intro (X0 X1 X2 : Tr) : c3 X0 (node (node (node X0 X1) X2) (node X0 (node X2 (node X0 X0)))) := by
  simp [c3, l, r]

/-- rule 4:  X0 * (node (node (node X0 (node X1 X2)) X1) (node X0 (node X1 (node X0 X0))))  ->  X1 -/
def c4 (a b : Tr) : Prop := b = (node (node (node a (node (l (r (l (l b)))) (r (r (l (l b)))))) (l (r (l (l b))))) (node a (node (l (r (l (l b)))) (node a a))))

instance (a b : Tr) : Decidable (c4 a b) := by unfold c4; exact inferInstance

theorem c4_elim {a b : Tr} (h : c4 a b) : ∃ X0 X1 X2, a = X0 ∧ b = (node (node (node X0 (node X1 X2)) X1) (node X0 (node X1 (node X0 X0)))) :=
  ⟨a, (l (r (l (l b)))), (r (r (l (l b)))), rfl, h⟩

theorem c4_intro (X0 X1 X2 : Tr) : c4 X0 (node (node (node X0 (node X1 X2)) X1) (node X0 (node X1 (node X0 X0)))) := by
  simp [c4, l, r]

def op (a b : Tr) : Tr := if c1 a b then (node (l (l (r (r b)))) (node (l (r (l (r (r b))))) (node (l b) (node (l (r (l (r (r b))))) (l (r (l (r (r b))))))))) else if c2 a b then (r (l b)) else if c3 a b then (r (l b)) else if c4 a b then (l (r (l (l b)))) else node a b

theorem op_free {a b : Tr} (h1 : ¬ c1 a b) (h2 : ¬ c2 a b) (h3 : ¬ c3 a b) (h4 : ¬ c4 a b) : op a b = node a b := by
  simp [op, h1, h2, h3, h4]

theorem op_c1 {a b : Tr} (h1 : c1 a b) : op a b = (node (l (l (r (r b)))) (node (l (r (l (r (r b))))) (node (l b) (node (l (r (l (r (r b))))) (l (r (l (r (r b))))))))) := by
  simp [op, h1]

theorem op_c2 {a b : Tr} (h1 : ¬ c1 a b) (h2 : c2 a b) : op a b = (r (l b)) := by
  simp [op, h1, h2]

theorem op_c3 {a b : Tr} (h1 : ¬ c1 a b) (h2 : ¬ c2 a b) (h3 : c3 a b) : op a b = (r (l b)) := by
  simp [op, h1, h2, h3]

theorem op_c4 {a b : Tr} (h1 : ¬ c1 a b) (h2 : ¬ c2 a b) (h3 : ¬ c3 a b) (h4 : c4 a b) : op a b = (l (r (l (l b)))) := by
  simp [op, h1, h2, h3, h4]

theorem law (v0 v1 v2 : Tr) : v0 = (op v1 (op (op (op v1 (op v0 v2)) v0) (op v1 (op v0 (op v1 v1))))) := by
  by_cases hm1 : c1 v0 v2
  · obtain ⟨p1000, p1001, p1002, p1003, ea1, eb1⟩ := c1_elim hm1
    have e1_0 : (node p1001 (node v0 (node (node p1002 (node p1003 (node p1001 (node p1003 p1003)))) (node v0 v0)))) = v2 := by grind
    subst e1_0
    have e1_1 : v0 = p1000 := by grind
    subst e1_1
    rw [op_c1 hm1]
    show v0 = (op v1 (op (op (op v1 (node p1002 (node p1003 (node p1001 (node p1003 p1003))))) v0) (op v1 (op v0 (op v1 v1)))))
    by_cases hm2 : c1 v1 (node p1002 (node p1003 (node p1001 (node p1003 p1003))))
    · obtain ⟨p1008, p1009, p1010, p1011, ea2, eb2⟩ := c1_elim hm2
      have e2_0 : (node p1010 (node p1011 (node p1002 (node p1011 p1011)))) = p1001 := by grind
      subst e2_0
      have e2_1 : v1 = p1003 := by grind
      subst e2_1
      have e2_2 : v1 = p1008 := by grind
      subst e2_2
      have e2_3 : p1002 = p1009 := by grind
      subst e2_3
      rw [op_c1 hm2]
      show v0 = (op v1 (op (op (node p1010 (node p1011 (node p1002 (node p1011 p1011)))) v0) (op v1 (op v0 (op v1 v1)))))
      by_cases hm3 : c1 (node p1010 (node p1011 (node p1002 (node p1011 p1011)))) v0
      · obtain ⟨p1016, p1017, p1018, p1019, ea3, eb3⟩ := c1_elim hm3
        have e3_0 : (node p1017 (node (node p1010 (node p1011 (node p1002 (node p1011 p1011)))) (node (node p1018 (node p1019 (node p1017 (node p1019 p1019)))) (node (node p1010 (node p1011 (node p1002 (node p1011 p1011)))) (node p1010 (node p1011 (node p1002 (node p1011 p1011)))))))) = v0 := by grind
        subst e3_0
        have e3_1 : (node p1010 (node p1011 (node p1002 (node p1011 p1011)))) = p1016 := by grind
        subst e3_1
        rw [op_c1 hm3]
        show (node p1017 (node (node p1010 (node p1011 (node p1002 (node p1011 p1011)))) (node (node p1018 (node p1019 (node p1017 (node p1019 p1019)))) (node (node p1010 (node p1011 (node p1002 (node p1011 p1011)))) (node p1010 (node p1011 (node p1002 (node p1011 p1011)))))))) = (op v1 (op (node p1018 (node p1019 (node p1017 (node p1019 p1019)))) (op v1 (op (node p1017 (node (node p1010 (node p1011 (node p1002 (node p1011 p1011)))) (node (node p1018 (node p1019 (node p1017 (node p1019 p1019)))) (node (node p1010 (node p1011 (node p1002 (node p1011 p1011)))) (node p1010 (node p1011 (node p1002 (node p1011 p1011)))))))) (op v1 v1)))))
        have hn4 : ¬ c1 v1 v1 := by
          intro h
          obtain ⟨p1024, p1025, p1026, p1027, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn5 : ¬ c2 v1 v1 := by
          intro h
          obtain ⟨p1028, p1029, p1030, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn6 : ¬ c3 v1 v1 := by
          intro h
          obtain ⟨p1031, p1032, p1033, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn7 : ¬ c4 v1 v1 := by
          intro h
          obtain ⟨p1034, p1035, p1036, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn4 hn5 hn6 hn7]
        show (node p1017 (node (node p1010 (node p1011 (node p1002 (node p1011 p1011)))) (node (node p1018 (node p1019 (node p1017 (node p1019 p1019)))) (node (node p1010 (node p1011 (node p1002 (node p1011 p1011)))) (node p1010 (node p1011 (node p1002 (node p1011 p1011)))))))) = (op v1 (op (node p1018 (node p1019 (node p1017 (node p1019 p1019)))) (op v1 (op (node p1017 (node (node p1010 (node p1011 (node p1002 (node p1011 p1011)))) (node (node p1018 (node p1019 (node p1017 (node p1019 p1019)))) (node (node p1010 (node p1011 (node p1002 (node p1011 p1011)))) (node p1010 (node p1011 (node p1002 (node p1011 p1011)))))))) (node v1 v1)))))
        have hn8 : ¬ c1 (node p1017 (node (node p1010 (node p1011 (node p1002 (node p1011 p1011)))) (node (node p1018 (node p1019 (node p1017 (node p1019 p1019)))) (node (node p1010 (node p1011 (node p1002 (node p1011 p1011)))) (node p1010 (node p1011 (node p1002 (node p1011 p1011)))))))) (node v1 v1) := by
          intro h
          obtain ⟨p1037, p1038, p1039, p1040, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn9 : ¬ c2 (node p1017 (node (node p1010 (node p1011 (node p1002 (node p1011 p1011)))) (node (node p1018 (node p1019 (node p1017 (node p1019 p1019)))) (node (node p1010 (node p1011 (node p1002 (node p1011 p1011)))) (node p1010 (node p1011 (node p1002 (node p1011 p1011)))))))) (node v1 v1) := by
          intro h
          obtain ⟨p1041, p1042, p1043, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn10 : ¬ c3 (node p1017 (node (node p1010 (node p1011 (node p1002 (node p1011 p1011)))) (node (node p1018 (node p1019 (node p1017 (node p1019 p1019)))) (node (node p1010 (node p1011 (node p1002 (node p1011 p1011)))) (node p1010 (node p1011 (node p1002 (node p1011 p1011)))))))) (node v1 v1) := by
          intro h
          obtain ⟨p1044, p1045, p1046, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn11 : ¬ c4 (node p1017 (node (node p1010 (node p1011 (node p1002 (node p1011 p1011)))) (node (node p1018 (node p1019 (node p1017 (node p1019 p1019)))) (node (node p1010 (node p1011 (node p1002 (node p1011 p1011)))) (node p1010 (node p1011 (node p1002 (node p1011 p1011)))))))) (node v1 v1) := by
          intro h
          obtain ⟨p1047, p1048, p1049, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn8 hn9 hn10 hn11]
        show (node p1017 (node (node p1010 (node p1011 (node p1002 (node p1011 p1011)))) (node (node p1018 (node p1019 (node p1017 (node p1019 p1019)))) (node (node p1010 (node p1011 (node p1002 (node p1011 p1011)))) (node p1010 (node p1011 (node p1002 (node p1011 p1011)))))))) = (op v1 (op (node p1018 (node p1019 (node p1017 (node p1019 p1019)))) (op v1 (node (node p1017 (node (node p1010 (node p1011 (node p1002 (node p1011 p1011)))) (node (node p1018 (node p1019 (node p1017 (node p1019 p1019)))) (node (node p1010 (node p1011 (node p1002 (node p1011 p1011)))) (node p1010 (node p1011 (node p1002 (node p1011 p1011)))))))) (node v1 v1)))))
        have hn12 : ¬ c1 v1 (node (node p1017 (node (node p1010 (node p1011 (node p1002 (node p1011 p1011)))) (node (node p1018 (node p1019 (node p1017 (node p1019 p1019)))) (node (node p1010 (node p1011 (node p1002 (node p1011 p1011)))) (node p1010 (node p1011 (node p1002 (node p1011 p1011)))))))) (node v1 v1)) := by
          intro h
          obtain ⟨p1050, p1051, p1052, p1053, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn13 : ¬ c2 v1 (node (node p1017 (node (node p1010 (node p1011 (node p1002 (node p1011 p1011)))) (node (node p1018 (node p1019 (node p1017 (node p1019 p1019)))) (node (node p1010 (node p1011 (node p1002 (node p1011 p1011)))) (node p1010 (node p1011 (node p1002 (node p1011 p1011)))))))) (node v1 v1)) := by
          intro h
          obtain ⟨p1054, p1055, p1056, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn14 : ¬ c3 v1 (node (node p1017 (node (node p1010 (node p1011 (node p1002 (node p1011 p1011)))) (node (node p1018 (node p1019 (node p1017 (node p1019 p1019)))) (node (node p1010 (node p1011 (node p1002 (node p1011 p1011)))) (node p1010 (node p1011 (node p1002 (node p1011 p1011)))))))) (node v1 v1)) := by
          intro h
          obtain ⟨p1057, p1058, p1059, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn15 : ¬ c4 v1 (node (node p1017 (node (node p1010 (node p1011 (node p1002 (node p1011 p1011)))) (node (node p1018 (node p1019 (node p1017 (node p1019 p1019)))) (node (node p1010 (node p1011 (node p1002 (node p1011 p1011)))) (node p1010 (node p1011 (node p1002 (node p1011 p1011)))))))) (node v1 v1)) := by
          intro h
          obtain ⟨p1060, p1061, p1062, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn12 hn13 hn14 hn15]
        show (node p1017 (node (node p1010 (node p1011 (node p1002 (node p1011 p1011)))) (node (node p1018 (node p1019 (node p1017 (node p1019 p1019)))) (node (node p1010 (node p1011 (node p1002 (node p1011 p1011)))) (node p1010 (node p1011 (node p1002 (node p1011 p1011)))))))) = (op v1 (op (node p1018 (node p1019 (node p1017 (node p1019 p1019)))) (node v1 (node (node p1017 (node (node p1010 (node p1011 (node p1002 (node p1011 p1011)))) (node (node p1018 (node p1019 (node p1017 (node p1019 p1019)))) (node (node p1010 (node p1011 (node p1002 (node p1011 p1011)))) (node p1010 (node p1011 (node p1002 (node p1011 p1011)))))))) (node v1 v1)))))
        have hn16 : ¬ c1 (node p1018 (node p1019 (node p1017 (node p1019 p1019)))) (node v1 (node (node p1017 (node (node p1010 (node p1011 (node p1002 (node p1011 p1011)))) (node (node p1018 (node p1019 (node p1017 (node p1019 p1019)))) (node (node p1010 (node p1011 (node p1002 (node p1011 p1011)))) (node p1010 (node p1011 (node p1002 (node p1011 p1011)))))))) (node v1 v1))) := by
          intro h
          obtain ⟨p1063, p1064, p1065, p1066, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn17 : ¬ c2 (node p1018 (node p1019 (node p1017 (node p1019 p1019)))) (node v1 (node (node p1017 (node (node p1010 (node p1011 (node p1002 (node p1011 p1011)))) (node (node p1018 (node p1019 (node p1017 (node p1019 p1019)))) (node (node p1010 (node p1011 (node p1002 (node p1011 p1011)))) (node p1010 (node p1011 (node p1002 (node p1011 p1011)))))))) (node v1 v1))) := by
          intro h
          obtain ⟨p1067, p1068, p1069, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn18 : ¬ c3 (node p1018 (node p1019 (node p1017 (node p1019 p1019)))) (node v1 (node (node p1017 (node (node p1010 (node p1011 (node p1002 (node p1011 p1011)))) (node (node p1018 (node p1019 (node p1017 (node p1019 p1019)))) (node (node p1010 (node p1011 (node p1002 (node p1011 p1011)))) (node p1010 (node p1011 (node p1002 (node p1011 p1011)))))))) (node v1 v1))) := by
          intro h
          obtain ⟨p1070, p1071, p1072, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn19 : ¬ c4 (node p1018 (node p1019 (node p1017 (node p1019 p1019)))) (node v1 (node (node p1017 (node (node p1010 (node p1011 (node p1002 (node p1011 p1011)))) (node (node p1018 (node p1019 (node p1017 (node p1019 p1019)))) (node (node p1010 (node p1011 (node p1002 (node p1011 p1011)))) (node p1010 (node p1011 (node p1002 (node p1011 p1011)))))))) (node v1 v1))) := by
          intro h
          obtain ⟨p1073, p1074, p1075, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn16 hn17 hn18 hn19]
        show (node p1017 (node (node p1010 (node p1011 (node p1002 (node p1011 p1011)))) (node (node p1018 (node p1019 (node p1017 (node p1019 p1019)))) (node (node p1010 (node p1011 (node p1002 (node p1011 p1011)))) (node p1010 (node p1011 (node p1002 (node p1011 p1011)))))))) = (op v1 (node (node p1018 (node p1019 (node p1017 (node p1019 p1019)))) (node v1 (node (node p1017 (node (node p1010 (node p1011 (node p1002 (node p1011 p1011)))) (node (node p1018 (node p1019 (node p1017 (node p1019 p1019)))) (node (node p1010 (node p1011 (node p1002 (node p1011 p1011)))) (node p1010 (node p1011 (node p1002 (node p1011 p1011)))))))) (node v1 v1)))))
        have hy20 : c1 v1 (node (node p1018 (node p1019 (node p1017 (node p1019 p1019)))) (node v1 (node (node p1017 (node (node p1010 (node p1011 (node p1002 (node p1011 p1011)))) (node (node p1018 (node p1019 (node p1017 (node p1019 p1019)))) (node (node p1010 (node p1011 (node p1002 (node p1011 p1011)))) (node p1010 (node p1011 (node p1002 (node p1011 p1011)))))))) (node v1 v1)))) := c1_intro v1 (node p1018 (node p1019 (node p1017 (node p1019 p1019)))) p1017 (node p1010 (node p1011 (node p1002 (node p1011 p1011))))
        rw [op_c1 hy20]
        show (node p1017 (node (node p1010 (node p1011 (node p1002 (node p1011 p1011)))) (node (node p1018 (node p1019 (node p1017 (node p1019 p1019)))) (node (node p1010 (node p1011 (node p1002 (node p1011 p1011)))) (node p1010 (node p1011 (node p1002 (node p1011 p1011)))))))) = (node p1017 (node (node p1010 (node p1011 (node p1002 (node p1011 p1011)))) (node (node p1018 (node p1019 (node p1017 (node p1019 p1019)))) (node (node p1010 (node p1011 (node p1002 (node p1011 p1011)))) (node p1010 (node p1011 (node p1002 (node p1011 p1011))))))))
        rfl
      · by_cases hm21 : c2 (node p1010 (node p1011 (node p1002 (node p1011 p1011)))) v0
        · obtain ⟨p1080, p1081, p1082, ea21, eb21⟩ := c2_elim hm21
          have e21_0 : (node (node p1081 p1082) (node (node p1010 (node p1011 (node p1002 (node p1011 p1011)))) (node p1082 (node (node p1010 (node p1011 (node p1002 (node p1011 p1011)))) (node p1010 (node p1011 (node p1002 (node p1011 p1011)))))))) = v0 := by grind
          subst e21_0
          have e21_1 : (node p1010 (node p1011 (node p1002 (node p1011 p1011)))) = p1080 := by grind
          subst e21_1
          rw [op_c2 hm3 hm21]
          show (node (node p1081 p1082) (node (node p1010 (node p1011 (node p1002 (node p1011 p1011)))) (node p1082 (node (node p1010 (node p1011 (node p1002 (node p1011 p1011)))) (node p1010 (node p1011 (node p1002 (node p1011 p1011)))))))) = (op v1 (op p1082 (op v1 (op (node (node p1081 p1082) (node (node p1010 (node p1011 (node p1002 (node p1011 p1011)))) (node p1082 (node (node p1010 (node p1011 (node p1002 (node p1011 p1011)))) (node p1010 (node p1011 (node p1002 (node p1011 p1011)))))))) (op v1 v1)))))
          have hn22 : ¬ c1 v1 v1 := by
            intro h
            obtain ⟨p1090, p1091, p1092, p1093, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn23 : ¬ c2 v1 v1 := by
            intro h
            obtain ⟨p1094, p1095, p1096, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn24 : ¬ c3 v1 v1 := by
            intro h
            obtain ⟨p1097, p1098, p1099, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn25 : ¬ c4 v1 v1 := by
            intro h
            obtain ⟨p1100, p1101, p1102, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn22 hn23 hn24 hn25]
          show (node (node p1081 p1082) (node (node p1010 (node p1011 (node p1002 (node p1011 p1011)))) (node p1082 (node (node p1010 (node p1011 (node p1002 (node p1011 p1011)))) (node p1010 (node p1011 (node p1002 (node p1011 p1011)))))))) = (op v1 (op p1082 (op v1 (op (node (node p1081 p1082) (node (node p1010 (node p1011 (node p1002 (node p1011 p1011)))) (node p1082 (node (node p1010 (node p1011 (node p1002 (node p1011 p1011)))) (node p1010 (node p1011 (node p1002 (node p1011 p1011)))))))) (node v1 v1)))))
          have hn26 : ¬ c1 (node (node p1081 p1082) (node (node p1010 (node p1011 (node p1002 (node p1011 p1011)))) (node p1082 (node (node p1010 (node p1011 (node p1002 (node p1011 p1011)))) (node p1010 (node p1011 (node p1002 (node p1011 p1011)))))))) (node v1 v1) := by
            intro h
            obtain ⟨p1103, p1104, p1105, p1106, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn27 : ¬ c2 (node (node p1081 p1082) (node (node p1010 (node p1011 (node p1002 (node p1011 p1011)))) (node p1082 (node (node p1010 (node p1011 (node p1002 (node p1011 p1011)))) (node p1010 (node p1011 (node p1002 (node p1011 p1011)))))))) (node v1 v1) := by
            intro h
            obtain ⟨p1107, p1108, p1109, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn28 : ¬ c3 (node (node p1081 p1082) (node (node p1010 (node p1011 (node p1002 (node p1011 p1011)))) (node p1082 (node (node p1010 (node p1011 (node p1002 (node p1011 p1011)))) (node p1010 (node p1011 (node p1002 (node p1011 p1011)))))))) (node v1 v1) := by
            intro h
            obtain ⟨p1110, p1111, p1112, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn29 : ¬ c4 (node (node p1081 p1082) (node (node p1010 (node p1011 (node p1002 (node p1011 p1011)))) (node p1082 (node (node p1010 (node p1011 (node p1002 (node p1011 p1011)))) (node p1010 (node p1011 (node p1002 (node p1011 p1011)))))))) (node v1 v1) := by
            intro h
            obtain ⟨p1113, p1114, p1115, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn26 hn27 hn28 hn29]
          show (node (node p1081 p1082) (node (node p1010 (node p1011 (node p1002 (node p1011 p1011)))) (node p1082 (node (node p1010 (node p1011 (node p1002 (node p1011 p1011)))) (node p1010 (node p1011 (node p1002 (node p1011 p1011)))))))) = (op v1 (op p1082 (op v1 (node (node (node p1081 p1082) (node (node p1010 (node p1011 (node p1002 (node p1011 p1011)))) (node p1082 (node (node p1010 (node p1011 (node p1002 (node p1011 p1011)))) (node p1010 (node p1011 (node p1002 (node p1011 p1011)))))))) (node v1 v1)))))
          have hn30 : ¬ c1 v1 (node (node (node p1081 p1082) (node (node p1010 (node p1011 (node p1002 (node p1011 p1011)))) (node p1082 (node (node p1010 (node p1011 (node p1002 (node p1011 p1011)))) (node p1010 (node p1011 (node p1002 (node p1011 p1011)))))))) (node v1 v1)) := by
            intro h
            obtain ⟨p1116, p1117, p1118, p1119, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn31 : ¬ c2 v1 (node (node (node p1081 p1082) (node (node p1010 (node p1011 (node p1002 (node p1011 p1011)))) (node p1082 (node (node p1010 (node p1011 (node p1002 (node p1011 p1011)))) (node p1010 (node p1011 (node p1002 (node p1011 p1011)))))))) (node v1 v1)) := by
            intro h
            obtain ⟨p1120, p1121, p1122, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn32 : ¬ c3 v1 (node (node (node p1081 p1082) (node (node p1010 (node p1011 (node p1002 (node p1011 p1011)))) (node p1082 (node (node p1010 (node p1011 (node p1002 (node p1011 p1011)))) (node p1010 (node p1011 (node p1002 (node p1011 p1011)))))))) (node v1 v1)) := by
            intro h
            obtain ⟨p1123, p1124, p1125, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn33 : ¬ c4 v1 (node (node (node p1081 p1082) (node (node p1010 (node p1011 (node p1002 (node p1011 p1011)))) (node p1082 (node (node p1010 (node p1011 (node p1002 (node p1011 p1011)))) (node p1010 (node p1011 (node p1002 (node p1011 p1011)))))))) (node v1 v1)) := by
            intro h
            obtain ⟨p1126, p1127, p1128, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn30 hn31 hn32 hn33]
          show (node (node p1081 p1082) (node (node p1010 (node p1011 (node p1002 (node p1011 p1011)))) (node p1082 (node (node p1010 (node p1011 (node p1002 (node p1011 p1011)))) (node p1010 (node p1011 (node p1002 (node p1011 p1011)))))))) = (op v1 (op p1082 (node v1 (node (node (node p1081 p1082) (node (node p1010 (node p1011 (node p1002 (node p1011 p1011)))) (node p1082 (node (node p1010 (node p1011 (node p1002 (node p1011 p1011)))) (node p1010 (node p1011 (node p1002 (node p1011 p1011)))))))) (node v1 v1)))))
          have hn34 : ¬ c1 p1082 (node v1 (node (node (node p1081 p1082) (node (node p1010 (node p1011 (node p1002 (node p1011 p1011)))) (node p1082 (node (node p1010 (node p1011 (node p1002 (node p1011 p1011)))) (node p1010 (node p1011 (node p1002 (node p1011 p1011)))))))) (node v1 v1))) := by
            intro h
            obtain ⟨p1129, p1130, p1131, p1132, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn35 : ¬ c2 p1082 (node v1 (node (node (node p1081 p1082) (node (node p1010 (node p1011 (node p1002 (node p1011 p1011)))) (node p1082 (node (node p1010 (node p1011 (node p1002 (node p1011 p1011)))) (node p1010 (node p1011 (node p1002 (node p1011 p1011)))))))) (node v1 v1))) := by
            intro h
            obtain ⟨p1133, p1134, p1135, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn36 : ¬ c3 p1082 (node v1 (node (node (node p1081 p1082) (node (node p1010 (node p1011 (node p1002 (node p1011 p1011)))) (node p1082 (node (node p1010 (node p1011 (node p1002 (node p1011 p1011)))) (node p1010 (node p1011 (node p1002 (node p1011 p1011)))))))) (node v1 v1))) := by
            intro h
            obtain ⟨p1136, p1137, p1138, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn37 : ¬ c4 p1082 (node v1 (node (node (node p1081 p1082) (node (node p1010 (node p1011 (node p1002 (node p1011 p1011)))) (node p1082 (node (node p1010 (node p1011 (node p1002 (node p1011 p1011)))) (node p1010 (node p1011 (node p1002 (node p1011 p1011)))))))) (node v1 v1))) := by
            intro h
            obtain ⟨p1139, p1140, p1141, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn34 hn35 hn36 hn37]
          show (node (node p1081 p1082) (node (node p1010 (node p1011 (node p1002 (node p1011 p1011)))) (node p1082 (node (node p1010 (node p1011 (node p1002 (node p1011 p1011)))) (node p1010 (node p1011 (node p1002 (node p1011 p1011)))))))) = (op v1 (node p1082 (node v1 (node (node (node p1081 p1082) (node (node p1010 (node p1011 (node p1002 (node p1011 p1011)))) (node p1082 (node (node p1010 (node p1011 (node p1002 (node p1011 p1011)))) (node p1010 (node p1011 (node p1002 (node p1011 p1011)))))))) (node v1 v1)))))
          have hy38 : c1 v1 (node p1082 (node v1 (node (node (node p1081 p1082) (node (node p1010 (node p1011 (node p1002 (node p1011 p1011)))) (node p1082 (node (node p1010 (node p1011 (node p1002 (node p1011 p1011)))) (node p1010 (node p1011 (node p1002 (node p1011 p1011)))))))) (node v1 v1)))) := c1_intro v1 p1082 (node p1081 p1082) (node p1010 (node p1011 (node p1002 (node p1011 p1011))))
          rw [op_c1 hy38]
          show (node (node p1081 p1082) (node (node p1010 (node p1011 (node p1002 (node p1011 p1011)))) (node p1082 (node (node p1010 (node p1011 (node p1002 (node p1011 p1011)))) (node p1010 (node p1011 (node p1002 (node p1011 p1011)))))))) = (node (node p1081 p1082) (node (node p1010 (node p1011 (node p1002 (node p1011 p1011)))) (node p1082 (node (node p1010 (node p1011 (node p1002 (node p1011 p1011)))) (node p1010 (node p1011 (node p1002 (node p1011 p1011))))))))
          rfl
        · have hn39 : ¬ c3 (node p1010 (node p1011 (node p1002 (node p1011 p1011)))) v0 := by
            intro h
            obtain ⟨p1146, p1147, p1148, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            have w := c2_intro (node p1010 (node p1011 (node p1002 (node p1011 p1011)))) (node (node p1010 (node p1011 (node p1002 (node p1011 p1011)))) p1147) p1148
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn40 : ¬ c4 (node p1010 (node p1011 (node p1002 (node p1011 p1011)))) v0 := by
            intro h
            obtain ⟨p1156, p1157, p1158, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            have w := c2_intro (node p1010 (node p1011 (node p1002 (node p1011 p1011)))) (node (node p1010 (node p1011 (node p1002 (node p1011 p1011)))) (node p1157 p1158)) p1157
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hm3 hm21 hn39 hn40]
          show v0 = (op v1 (op (node (node p1010 (node p1011 (node p1002 (node p1011 p1011)))) v0) (op v1 (op v0 (op v1 v1)))))
          have hn41 : ¬ c1 v1 v1 := by
            intro h
            obtain ⟨p1166, p1167, p1168, p1169, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn42 : ¬ c2 v1 v1 := by
            intro h
            obtain ⟨p1170, p1171, p1172, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn43 : ¬ c3 v1 v1 := by
            intro h
            obtain ⟨p1173, p1174, p1175, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn44 : ¬ c4 v1 v1 := by
            intro h
            obtain ⟨p1176, p1177, p1178, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn41 hn42 hn43 hn44]
          show v0 = (op v1 (op (node (node p1010 (node p1011 (node p1002 (node p1011 p1011)))) v0) (op v1 (op v0 (node v1 v1)))))
          have hn45 : ¬ c1 v0 (node v1 v1) := by
            intro h
            obtain ⟨p1179, p1180, p1181, p1182, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn46 : ¬ c2 v0 (node v1 v1) := by
            intro h
            obtain ⟨p1183, p1184, p1185, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn47 : ¬ c3 v0 (node v1 v1) := by
            intro h
            obtain ⟨p1186, p1187, p1188, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn48 : ¬ c4 v0 (node v1 v1) := by
            intro h
            obtain ⟨p1189, p1190, p1191, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn45 hn46 hn47 hn48]
          show v0 = (op v1 (op (node (node p1010 (node p1011 (node p1002 (node p1011 p1011)))) v0) (op v1 (node v0 (node v1 v1)))))
          have hn49 : ¬ c1 v1 (node v0 (node v1 v1)) := by
            intro h
            obtain ⟨p1192, p1193, p1194, p1195, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn50 : ¬ c2 v1 (node v0 (node v1 v1)) := by
            intro h
            obtain ⟨p1196, p1197, p1198, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn51 : ¬ c3 v1 (node v0 (node v1 v1)) := by
            intro h
            obtain ⟨p1199, p1200, p1201, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn52 : ¬ c4 v1 (node v0 (node v1 v1)) := by
            intro h
            obtain ⟨p1202, p1203, p1204, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn49 hn50 hn51 hn52]
          show v0 = (op v1 (op (node (node p1010 (node p1011 (node p1002 (node p1011 p1011)))) v0) (node v1 (node v0 (node v1 v1)))))
          have hn53 : ¬ c1 (node (node p1010 (node p1011 (node p1002 (node p1011 p1011)))) v0) (node v1 (node v0 (node v1 v1))) := by
            intro h
            obtain ⟨p1205, p1206, p1207, p1208, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn54 : ¬ c2 (node (node p1010 (node p1011 (node p1002 (node p1011 p1011)))) v0) (node v1 (node v0 (node v1 v1))) := by
            intro h
            obtain ⟨p1209, p1210, p1211, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn55 : ¬ c3 (node (node p1010 (node p1011 (node p1002 (node p1011 p1011)))) v0) (node v1 (node v0 (node v1 v1))) := by
            intro h
            obtain ⟨p1212, p1213, p1214, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn56 : ¬ c4 (node (node p1010 (node p1011 (node p1002 (node p1011 p1011)))) v0) (node v1 (node v0 (node v1 v1))) := by
            intro h
            obtain ⟨p1215, p1216, p1217, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn53 hn54 hn55 hn56]
          show v0 = (op v1 (node (node (node p1010 (node p1011 (node p1002 (node p1011 p1011)))) v0) (node v1 (node v0 (node v1 v1)))))
          have hn57 : ¬ c1 v1 (node (node (node p1010 (node p1011 (node p1002 (node p1011 p1011)))) v0) (node v1 (node v0 (node v1 v1)))) := by
            intro h
            obtain ⟨p1218, p1219, p1220, p1221, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hy58 : c2 v1 (node (node (node p1010 (node p1011 (node p1002 (node p1011 p1011)))) v0) (node v1 (node v0 (node v1 v1)))) := c2_intro v1 (node p1010 (node p1011 (node p1002 (node p1011 p1011)))) v0
          rw [op_c2 hn57 hy58]
          show v0 = v0
          rfl
    · by_cases hm59 : c2 v1 (node p1002 (node p1003 (node p1001 (node p1003 p1003))))
      · obtain ⟨p1225, p1226, p1227, ea59, eb59⟩ := c2_elim hm59
        have e59_0 : (node p1226 p1001) = p1002 := by grind
        subst e59_0
        have e59_1 : v1 = p1003 := by grind
        subst e59_1
        have e59_2 : v1 = p1225 := by grind
        subst e59_2
        have e59_3 : p1001 = p1227 := by grind
        subst e59_3
        rw [op_c2 hm2 hm59]
        show v0 = (op v1 (op (op p1001 v0) (op v1 (op v0 (op v1 v1)))))
        by_cases hm60 : c1 p1001 v0
        · obtain ⟨p1235, p1236, p1237, p1238, ea60, eb60⟩ := c1_elim hm60
          have e60_0 : (node p1236 (node p1001 (node (node p1237 (node p1238 (node p1236 (node p1238 p1238)))) (node p1001 p1001)))) = v0 := by grind
          subst e60_0
          have e60_1 : p1001 = p1235 := by grind
          subst e60_1
          rw [op_c1 hm60]
          show (node p1236 (node p1001 (node (node p1237 (node p1238 (node p1236 (node p1238 p1238)))) (node p1001 p1001)))) = (op v1 (op (node p1237 (node p1238 (node p1236 (node p1238 p1238)))) (op v1 (op (node p1236 (node p1001 (node (node p1237 (node p1238 (node p1236 (node p1238 p1238)))) (node p1001 p1001)))) (op v1 v1)))))
          have hn61 : ¬ c1 v1 v1 := by
            intro h
            obtain ⟨p1247, p1248, p1249, p1250, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn62 : ¬ c2 v1 v1 := by
            intro h
            obtain ⟨p1251, p1252, p1253, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn63 : ¬ c3 v1 v1 := by
            intro h
            obtain ⟨p1254, p1255, p1256, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn64 : ¬ c4 v1 v1 := by
            intro h
            obtain ⟨p1257, p1258, p1259, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn61 hn62 hn63 hn64]
          show (node p1236 (node p1001 (node (node p1237 (node p1238 (node p1236 (node p1238 p1238)))) (node p1001 p1001)))) = (op v1 (op (node p1237 (node p1238 (node p1236 (node p1238 p1238)))) (op v1 (op (node p1236 (node p1001 (node (node p1237 (node p1238 (node p1236 (node p1238 p1238)))) (node p1001 p1001)))) (node v1 v1)))))
          have hn65 : ¬ c1 (node p1236 (node p1001 (node (node p1237 (node p1238 (node p1236 (node p1238 p1238)))) (node p1001 p1001)))) (node v1 v1) := by
            intro h
            obtain ⟨p1260, p1261, p1262, p1263, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn66 : ¬ c2 (node p1236 (node p1001 (node (node p1237 (node p1238 (node p1236 (node p1238 p1238)))) (node p1001 p1001)))) (node v1 v1) := by
            intro h
            obtain ⟨p1264, p1265, p1266, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn67 : ¬ c3 (node p1236 (node p1001 (node (node p1237 (node p1238 (node p1236 (node p1238 p1238)))) (node p1001 p1001)))) (node v1 v1) := by
            intro h
            obtain ⟨p1267, p1268, p1269, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn68 : ¬ c4 (node p1236 (node p1001 (node (node p1237 (node p1238 (node p1236 (node p1238 p1238)))) (node p1001 p1001)))) (node v1 v1) := by
            intro h
            obtain ⟨p1270, p1271, p1272, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn65 hn66 hn67 hn68]
          show (node p1236 (node p1001 (node (node p1237 (node p1238 (node p1236 (node p1238 p1238)))) (node p1001 p1001)))) = (op v1 (op (node p1237 (node p1238 (node p1236 (node p1238 p1238)))) (op v1 (node (node p1236 (node p1001 (node (node p1237 (node p1238 (node p1236 (node p1238 p1238)))) (node p1001 p1001)))) (node v1 v1)))))
          have hn69 : ¬ c1 v1 (node (node p1236 (node p1001 (node (node p1237 (node p1238 (node p1236 (node p1238 p1238)))) (node p1001 p1001)))) (node v1 v1)) := by
            intro h
            obtain ⟨p1273, p1274, p1275, p1276, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn70 : ¬ c2 v1 (node (node p1236 (node p1001 (node (node p1237 (node p1238 (node p1236 (node p1238 p1238)))) (node p1001 p1001)))) (node v1 v1)) := by
            intro h
            obtain ⟨p1277, p1278, p1279, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn71 : ¬ c3 v1 (node (node p1236 (node p1001 (node (node p1237 (node p1238 (node p1236 (node p1238 p1238)))) (node p1001 p1001)))) (node v1 v1)) := by
            intro h
            obtain ⟨p1280, p1281, p1282, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn72 : ¬ c4 v1 (node (node p1236 (node p1001 (node (node p1237 (node p1238 (node p1236 (node p1238 p1238)))) (node p1001 p1001)))) (node v1 v1)) := by
            intro h
            obtain ⟨p1283, p1284, p1285, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn69 hn70 hn71 hn72]
          show (node p1236 (node p1001 (node (node p1237 (node p1238 (node p1236 (node p1238 p1238)))) (node p1001 p1001)))) = (op v1 (op (node p1237 (node p1238 (node p1236 (node p1238 p1238)))) (node v1 (node (node p1236 (node p1001 (node (node p1237 (node p1238 (node p1236 (node p1238 p1238)))) (node p1001 p1001)))) (node v1 v1)))))
          have hn73 : ¬ c1 (node p1237 (node p1238 (node p1236 (node p1238 p1238)))) (node v1 (node (node p1236 (node p1001 (node (node p1237 (node p1238 (node p1236 (node p1238 p1238)))) (node p1001 p1001)))) (node v1 v1))) := by
            intro h
            obtain ⟨p1286, p1287, p1288, p1289, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn74 : ¬ c2 (node p1237 (node p1238 (node p1236 (node p1238 p1238)))) (node v1 (node (node p1236 (node p1001 (node (node p1237 (node p1238 (node p1236 (node p1238 p1238)))) (node p1001 p1001)))) (node v1 v1))) := by
            intro h
            obtain ⟨p1290, p1291, p1292, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn75 : ¬ c3 (node p1237 (node p1238 (node p1236 (node p1238 p1238)))) (node v1 (node (node p1236 (node p1001 (node (node p1237 (node p1238 (node p1236 (node p1238 p1238)))) (node p1001 p1001)))) (node v1 v1))) := by
            intro h
            obtain ⟨p1293, p1294, p1295, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn76 : ¬ c4 (node p1237 (node p1238 (node p1236 (node p1238 p1238)))) (node v1 (node (node p1236 (node p1001 (node (node p1237 (node p1238 (node p1236 (node p1238 p1238)))) (node p1001 p1001)))) (node v1 v1))) := by
            intro h
            obtain ⟨p1296, p1297, p1298, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn73 hn74 hn75 hn76]
          show (node p1236 (node p1001 (node (node p1237 (node p1238 (node p1236 (node p1238 p1238)))) (node p1001 p1001)))) = (op v1 (node (node p1237 (node p1238 (node p1236 (node p1238 p1238)))) (node v1 (node (node p1236 (node p1001 (node (node p1237 (node p1238 (node p1236 (node p1238 p1238)))) (node p1001 p1001)))) (node v1 v1)))))
          have hy77 : c1 v1 (node (node p1237 (node p1238 (node p1236 (node p1238 p1238)))) (node v1 (node (node p1236 (node p1001 (node (node p1237 (node p1238 (node p1236 (node p1238 p1238)))) (node p1001 p1001)))) (node v1 v1)))) := c1_intro v1 (node p1237 (node p1238 (node p1236 (node p1238 p1238)))) p1236 p1001
          rw [op_c1 hy77]
          show (node p1236 (node p1001 (node (node p1237 (node p1238 (node p1236 (node p1238 p1238)))) (node p1001 p1001)))) = (node p1236 (node p1001 (node (node p1237 (node p1238 (node p1236 (node p1238 p1238)))) (node p1001 p1001))))
          rfl
        · by_cases hm78 : c2 p1001 v0
          · obtain ⟨p1303, p1304, p1305, ea78, eb78⟩ := c2_elim hm78
            have e78_0 : (node (node p1304 p1305) (node p1001 (node p1305 (node p1001 p1001)))) = v0 := by grind
            subst e78_0
            have e78_1 : p1001 = p1303 := by grind
            subst e78_1
            rw [op_c2 hm60 hm78]
            show (node (node p1304 p1305) (node p1001 (node p1305 (node p1001 p1001)))) = (op v1 (op p1305 (op v1 (op (node (node p1304 p1305) (node p1001 (node p1305 (node p1001 p1001)))) (op v1 v1)))))
            have hn79 : ¬ c1 v1 v1 := by
              intro h
              obtain ⟨p1317, p1318, p1319, p1320, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn80 : ¬ c2 v1 v1 := by
              intro h
              obtain ⟨p1321, p1322, p1323, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn81 : ¬ c3 v1 v1 := by
              intro h
              obtain ⟨p1324, p1325, p1326, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn82 : ¬ c4 v1 v1 := by
              intro h
              obtain ⟨p1327, p1328, p1329, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn79 hn80 hn81 hn82]
            show (node (node p1304 p1305) (node p1001 (node p1305 (node p1001 p1001)))) = (op v1 (op p1305 (op v1 (op (node (node p1304 p1305) (node p1001 (node p1305 (node p1001 p1001)))) (node v1 v1)))))
            have hn83 : ¬ c1 (node (node p1304 p1305) (node p1001 (node p1305 (node p1001 p1001)))) (node v1 v1) := by
              intro h
              obtain ⟨p1330, p1331, p1332, p1333, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn84 : ¬ c2 (node (node p1304 p1305) (node p1001 (node p1305 (node p1001 p1001)))) (node v1 v1) := by
              intro h
              obtain ⟨p1334, p1335, p1336, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn85 : ¬ c3 (node (node p1304 p1305) (node p1001 (node p1305 (node p1001 p1001)))) (node v1 v1) := by
              intro h
              obtain ⟨p1337, p1338, p1339, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn86 : ¬ c4 (node (node p1304 p1305) (node p1001 (node p1305 (node p1001 p1001)))) (node v1 v1) := by
              intro h
              obtain ⟨p1340, p1341, p1342, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn83 hn84 hn85 hn86]
            show (node (node p1304 p1305) (node p1001 (node p1305 (node p1001 p1001)))) = (op v1 (op p1305 (op v1 (node (node (node p1304 p1305) (node p1001 (node p1305 (node p1001 p1001)))) (node v1 v1)))))
            have hn87 : ¬ c1 v1 (node (node (node p1304 p1305) (node p1001 (node p1305 (node p1001 p1001)))) (node v1 v1)) := by
              intro h
              obtain ⟨p1343, p1344, p1345, p1346, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn88 : ¬ c2 v1 (node (node (node p1304 p1305) (node p1001 (node p1305 (node p1001 p1001)))) (node v1 v1)) := by
              intro h
              obtain ⟨p1347, p1348, p1349, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn89 : ¬ c3 v1 (node (node (node p1304 p1305) (node p1001 (node p1305 (node p1001 p1001)))) (node v1 v1)) := by
              intro h
              obtain ⟨p1350, p1351, p1352, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn90 : ¬ c4 v1 (node (node (node p1304 p1305) (node p1001 (node p1305 (node p1001 p1001)))) (node v1 v1)) := by
              intro h
              obtain ⟨p1353, p1354, p1355, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn87 hn88 hn89 hn90]
            show (node (node p1304 p1305) (node p1001 (node p1305 (node p1001 p1001)))) = (op v1 (op p1305 (node v1 (node (node (node p1304 p1305) (node p1001 (node p1305 (node p1001 p1001)))) (node v1 v1)))))
            have hn91 : ¬ c1 p1305 (node v1 (node (node (node p1304 p1305) (node p1001 (node p1305 (node p1001 p1001)))) (node v1 v1))) := by
              intro h
              obtain ⟨p1356, p1357, p1358, p1359, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn92 : ¬ c2 p1305 (node v1 (node (node (node p1304 p1305) (node p1001 (node p1305 (node p1001 p1001)))) (node v1 v1))) := by
              intro h
              obtain ⟨p1360, p1361, p1362, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn93 : ¬ c3 p1305 (node v1 (node (node (node p1304 p1305) (node p1001 (node p1305 (node p1001 p1001)))) (node v1 v1))) := by
              intro h
              obtain ⟨p1363, p1364, p1365, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn94 : ¬ c4 p1305 (node v1 (node (node (node p1304 p1305) (node p1001 (node p1305 (node p1001 p1001)))) (node v1 v1))) := by
              intro h
              obtain ⟨p1366, p1367, p1368, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn91 hn92 hn93 hn94]
            show (node (node p1304 p1305) (node p1001 (node p1305 (node p1001 p1001)))) = (op v1 (node p1305 (node v1 (node (node (node p1304 p1305) (node p1001 (node p1305 (node p1001 p1001)))) (node v1 v1)))))
            have hy95 : c1 v1 (node p1305 (node v1 (node (node (node p1304 p1305) (node p1001 (node p1305 (node p1001 p1001)))) (node v1 v1)))) := c1_intro v1 p1305 (node p1304 p1305) p1001
            rw [op_c1 hy95]
            show (node (node p1304 p1305) (node p1001 (node p1305 (node p1001 p1001)))) = (node (node p1304 p1305) (node p1001 (node p1305 (node p1001 p1001))))
            rfl
          · have hn96 : ¬ c3 p1001 v0 := by
              intro h
              obtain ⟨p1373, p1374, p1375, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              have w := c2_intro p1001 (node p1001 p1374) p1375
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn97 : ¬ c4 p1001 v0 := by
              intro h
              obtain ⟨p1387, p1388, p1389, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              have w := c2_intro p1001 (node p1001 (node p1388 p1389)) p1388
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hm60 hm78 hn96 hn97]
            show v0 = (op v1 (op (node p1001 v0) (op v1 (op v0 (op v1 v1)))))
            have hn98 : ¬ c1 v1 v1 := by
              intro h
              obtain ⟨p1401, p1402, p1403, p1404, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn99 : ¬ c2 v1 v1 := by
              intro h
              obtain ⟨p1405, p1406, p1407, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn100 : ¬ c3 v1 v1 := by
              intro h
              obtain ⟨p1408, p1409, p1410, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn101 : ¬ c4 v1 v1 := by
              intro h
              obtain ⟨p1411, p1412, p1413, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn98 hn99 hn100 hn101]
            show v0 = (op v1 (op (node p1001 v0) (op v1 (op v0 (node v1 v1)))))
            have hn102 : ¬ c1 v0 (node v1 v1) := by
              intro h
              obtain ⟨p1414, p1415, p1416, p1417, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn103 : ¬ c2 v0 (node v1 v1) := by
              intro h
              obtain ⟨p1418, p1419, p1420, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn104 : ¬ c3 v0 (node v1 v1) := by
              intro h
              obtain ⟨p1421, p1422, p1423, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn105 : ¬ c4 v0 (node v1 v1) := by
              intro h
              obtain ⟨p1424, p1425, p1426, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn102 hn103 hn104 hn105]
            show v0 = (op v1 (op (node p1001 v0) (op v1 (node v0 (node v1 v1)))))
            have hn106 : ¬ c1 v1 (node v0 (node v1 v1)) := by
              intro h
              obtain ⟨p1427, p1428, p1429, p1430, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn107 : ¬ c2 v1 (node v0 (node v1 v1)) := by
              intro h
              obtain ⟨p1431, p1432, p1433, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn108 : ¬ c3 v1 (node v0 (node v1 v1)) := by
              intro h
              obtain ⟨p1434, p1435, p1436, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn109 : ¬ c4 v1 (node v0 (node v1 v1)) := by
              intro h
              obtain ⟨p1437, p1438, p1439, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn106 hn107 hn108 hn109]
            show v0 = (op v1 (op (node p1001 v0) (node v1 (node v0 (node v1 v1)))))
            have hn110 : ¬ c1 (node p1001 v0) (node v1 (node v0 (node v1 v1))) := by
              intro h
              obtain ⟨p1440, p1441, p1442, p1443, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn111 : ¬ c2 (node p1001 v0) (node v1 (node v0 (node v1 v1))) := by
              intro h
              obtain ⟨p1444, p1445, p1446, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn112 : ¬ c3 (node p1001 v0) (node v1 (node v0 (node v1 v1))) := by
              intro h
              obtain ⟨p1447, p1448, p1449, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn113 : ¬ c4 (node p1001 v0) (node v1 (node v0 (node v1 v1))) := by
              intro h
              obtain ⟨p1450, p1451, p1452, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn110 hn111 hn112 hn113]
            show v0 = (op v1 (node (node p1001 v0) (node v1 (node v0 (node v1 v1)))))
            have hn114 : ¬ c1 v1 (node (node p1001 v0) (node v1 (node v0 (node v1 v1)))) := by
              intro h
              obtain ⟨p1453, p1454, p1455, p1456, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hy115 : c2 v1 (node (node p1001 v0) (node v1 (node v0 (node v1 v1)))) := c2_intro v1 p1001 v0
            rw [op_c2 hn114 hy115]
            show v0 = v0
            rfl
      · have hn116 : ¬ c3 v1 (node p1002 (node p1003 (node p1001 (node p1003 p1003)))) := by
          intro h
          obtain ⟨p1460, p1461, p1462, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          have w := c2_intro v1 (node v1 p1461) p1001
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn117 : ¬ c4 v1 (node p1002 (node p1003 (node p1001 (node p1003 p1003)))) := by
          intro h
          obtain ⟨p1470, p1471, p1472, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          have w := c2_intro v1 (node v1 (node p1001 p1472)) p1001
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hm2 hm59 hn116 hn117]
        show v0 = (op v1 (op (op (node v1 (node p1002 (node p1003 (node p1001 (node p1003 p1003))))) v0) (op v1 (op v0 (op v1 v1)))))
        by_cases hm118 : c1 (node v1 (node p1002 (node p1003 (node p1001 (node p1003 p1003))))) v0
        · obtain ⟨p1480, p1481, p1482, p1483, ea118, eb118⟩ := c1_elim hm118
          have e118_0 : (node p1481 (node (node v1 (node p1002 (node p1003 (node p1001 (node p1003 p1003))))) (node (node p1482 (node p1483 (node p1481 (node p1483 p1483)))) (node (node v1 (node p1002 (node p1003 (node p1001 (node p1003 p1003))))) (node v1 (node p1002 (node p1003 (node p1001 (node p1003 p1003))))))))) = v0 := by grind
          subst e118_0
          have e118_1 : (node v1 (node p1002 (node p1003 (node p1001 (node p1003 p1003))))) = p1480 := by grind
          subst e118_1
          rw [op_c1 hm118]
          show (node p1481 (node (node v1 (node p1002 (node p1003 (node p1001 (node p1003 p1003))))) (node (node p1482 (node p1483 (node p1481 (node p1483 p1483)))) (node (node v1 (node p1002 (node p1003 (node p1001 (node p1003 p1003))))) (node v1 (node p1002 (node p1003 (node p1001 (node p1003 p1003))))))))) = (op v1 (op (node p1482 (node p1483 (node p1481 (node p1483 p1483)))) (op v1 (op (node p1481 (node (node v1 (node p1002 (node p1003 (node p1001 (node p1003 p1003))))) (node (node p1482 (node p1483 (node p1481 (node p1483 p1483)))) (node (node v1 (node p1002 (node p1003 (node p1001 (node p1003 p1003))))) (node v1 (node p1002 (node p1003 (node p1001 (node p1003 p1003))))))))) (op v1 v1)))))
          have hn119 : ¬ c1 v1 v1 := by
            intro h
            obtain ⟨p1495, p1496, p1497, p1498, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn120 : ¬ c2 v1 v1 := by
            intro h
            obtain ⟨p1499, p1500, p1501, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn121 : ¬ c3 v1 v1 := by
            intro h
            obtain ⟨p1502, p1503, p1504, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn122 : ¬ c4 v1 v1 := by
            intro h
            obtain ⟨p1505, p1506, p1507, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn119 hn120 hn121 hn122]
          show (node p1481 (node (node v1 (node p1002 (node p1003 (node p1001 (node p1003 p1003))))) (node (node p1482 (node p1483 (node p1481 (node p1483 p1483)))) (node (node v1 (node p1002 (node p1003 (node p1001 (node p1003 p1003))))) (node v1 (node p1002 (node p1003 (node p1001 (node p1003 p1003))))))))) = (op v1 (op (node p1482 (node p1483 (node p1481 (node p1483 p1483)))) (op v1 (op (node p1481 (node (node v1 (node p1002 (node p1003 (node p1001 (node p1003 p1003))))) (node (node p1482 (node p1483 (node p1481 (node p1483 p1483)))) (node (node v1 (node p1002 (node p1003 (node p1001 (node p1003 p1003))))) (node v1 (node p1002 (node p1003 (node p1001 (node p1003 p1003))))))))) (node v1 v1)))))
          have hn123 : ¬ c1 (node p1481 (node (node v1 (node p1002 (node p1003 (node p1001 (node p1003 p1003))))) (node (node p1482 (node p1483 (node p1481 (node p1483 p1483)))) (node (node v1 (node p1002 (node p1003 (node p1001 (node p1003 p1003))))) (node v1 (node p1002 (node p1003 (node p1001 (node p1003 p1003))))))))) (node v1 v1) := by
            intro h
            obtain ⟨p1508, p1509, p1510, p1511, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn124 : ¬ c2 (node p1481 (node (node v1 (node p1002 (node p1003 (node p1001 (node p1003 p1003))))) (node (node p1482 (node p1483 (node p1481 (node p1483 p1483)))) (node (node v1 (node p1002 (node p1003 (node p1001 (node p1003 p1003))))) (node v1 (node p1002 (node p1003 (node p1001 (node p1003 p1003))))))))) (node v1 v1) := by
            intro h
            obtain ⟨p1512, p1513, p1514, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn125 : ¬ c3 (node p1481 (node (node v1 (node p1002 (node p1003 (node p1001 (node p1003 p1003))))) (node (node p1482 (node p1483 (node p1481 (node p1483 p1483)))) (node (node v1 (node p1002 (node p1003 (node p1001 (node p1003 p1003))))) (node v1 (node p1002 (node p1003 (node p1001 (node p1003 p1003))))))))) (node v1 v1) := by
            intro h
            obtain ⟨p1515, p1516, p1517, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn126 : ¬ c4 (node p1481 (node (node v1 (node p1002 (node p1003 (node p1001 (node p1003 p1003))))) (node (node p1482 (node p1483 (node p1481 (node p1483 p1483)))) (node (node v1 (node p1002 (node p1003 (node p1001 (node p1003 p1003))))) (node v1 (node p1002 (node p1003 (node p1001 (node p1003 p1003))))))))) (node v1 v1) := by
            intro h
            obtain ⟨p1518, p1519, p1520, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn123 hn124 hn125 hn126]
          show (node p1481 (node (node v1 (node p1002 (node p1003 (node p1001 (node p1003 p1003))))) (node (node p1482 (node p1483 (node p1481 (node p1483 p1483)))) (node (node v1 (node p1002 (node p1003 (node p1001 (node p1003 p1003))))) (node v1 (node p1002 (node p1003 (node p1001 (node p1003 p1003))))))))) = (op v1 (op (node p1482 (node p1483 (node p1481 (node p1483 p1483)))) (op v1 (node (node p1481 (node (node v1 (node p1002 (node p1003 (node p1001 (node p1003 p1003))))) (node (node p1482 (node p1483 (node p1481 (node p1483 p1483)))) (node (node v1 (node p1002 (node p1003 (node p1001 (node p1003 p1003))))) (node v1 (node p1002 (node p1003 (node p1001 (node p1003 p1003))))))))) (node v1 v1)))))
          have hn127 : ¬ c1 v1 (node (node p1481 (node (node v1 (node p1002 (node p1003 (node p1001 (node p1003 p1003))))) (node (node p1482 (node p1483 (node p1481 (node p1483 p1483)))) (node (node v1 (node p1002 (node p1003 (node p1001 (node p1003 p1003))))) (node v1 (node p1002 (node p1003 (node p1001 (node p1003 p1003))))))))) (node v1 v1)) := by
            intro h
            obtain ⟨p1521, p1522, p1523, p1524, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn128 : ¬ c2 v1 (node (node p1481 (node (node v1 (node p1002 (node p1003 (node p1001 (node p1003 p1003))))) (node (node p1482 (node p1483 (node p1481 (node p1483 p1483)))) (node (node v1 (node p1002 (node p1003 (node p1001 (node p1003 p1003))))) (node v1 (node p1002 (node p1003 (node p1001 (node p1003 p1003))))))))) (node v1 v1)) := by
            intro h
            obtain ⟨p1525, p1526, p1527, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn129 : ¬ c3 v1 (node (node p1481 (node (node v1 (node p1002 (node p1003 (node p1001 (node p1003 p1003))))) (node (node p1482 (node p1483 (node p1481 (node p1483 p1483)))) (node (node v1 (node p1002 (node p1003 (node p1001 (node p1003 p1003))))) (node v1 (node p1002 (node p1003 (node p1001 (node p1003 p1003))))))))) (node v1 v1)) := by
            intro h
            obtain ⟨p1528, p1529, p1530, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn130 : ¬ c4 v1 (node (node p1481 (node (node v1 (node p1002 (node p1003 (node p1001 (node p1003 p1003))))) (node (node p1482 (node p1483 (node p1481 (node p1483 p1483)))) (node (node v1 (node p1002 (node p1003 (node p1001 (node p1003 p1003))))) (node v1 (node p1002 (node p1003 (node p1001 (node p1003 p1003))))))))) (node v1 v1)) := by
            intro h
            obtain ⟨p1531, p1532, p1533, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn127 hn128 hn129 hn130]
          show (node p1481 (node (node v1 (node p1002 (node p1003 (node p1001 (node p1003 p1003))))) (node (node p1482 (node p1483 (node p1481 (node p1483 p1483)))) (node (node v1 (node p1002 (node p1003 (node p1001 (node p1003 p1003))))) (node v1 (node p1002 (node p1003 (node p1001 (node p1003 p1003))))))))) = (op v1 (op (node p1482 (node p1483 (node p1481 (node p1483 p1483)))) (node v1 (node (node p1481 (node (node v1 (node p1002 (node p1003 (node p1001 (node p1003 p1003))))) (node (node p1482 (node p1483 (node p1481 (node p1483 p1483)))) (node (node v1 (node p1002 (node p1003 (node p1001 (node p1003 p1003))))) (node v1 (node p1002 (node p1003 (node p1001 (node p1003 p1003))))))))) (node v1 v1)))))
          have hn131 : ¬ c1 (node p1482 (node p1483 (node p1481 (node p1483 p1483)))) (node v1 (node (node p1481 (node (node v1 (node p1002 (node p1003 (node p1001 (node p1003 p1003))))) (node (node p1482 (node p1483 (node p1481 (node p1483 p1483)))) (node (node v1 (node p1002 (node p1003 (node p1001 (node p1003 p1003))))) (node v1 (node p1002 (node p1003 (node p1001 (node p1003 p1003))))))))) (node v1 v1))) := by
            intro h
            obtain ⟨p1534, p1535, p1536, p1537, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn132 : ¬ c2 (node p1482 (node p1483 (node p1481 (node p1483 p1483)))) (node v1 (node (node p1481 (node (node v1 (node p1002 (node p1003 (node p1001 (node p1003 p1003))))) (node (node p1482 (node p1483 (node p1481 (node p1483 p1483)))) (node (node v1 (node p1002 (node p1003 (node p1001 (node p1003 p1003))))) (node v1 (node p1002 (node p1003 (node p1001 (node p1003 p1003))))))))) (node v1 v1))) := by
            intro h
            obtain ⟨p1538, p1539, p1540, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn133 : ¬ c3 (node p1482 (node p1483 (node p1481 (node p1483 p1483)))) (node v1 (node (node p1481 (node (node v1 (node p1002 (node p1003 (node p1001 (node p1003 p1003))))) (node (node p1482 (node p1483 (node p1481 (node p1483 p1483)))) (node (node v1 (node p1002 (node p1003 (node p1001 (node p1003 p1003))))) (node v1 (node p1002 (node p1003 (node p1001 (node p1003 p1003))))))))) (node v1 v1))) := by
            intro h
            obtain ⟨p1541, p1542, p1543, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn134 : ¬ c4 (node p1482 (node p1483 (node p1481 (node p1483 p1483)))) (node v1 (node (node p1481 (node (node v1 (node p1002 (node p1003 (node p1001 (node p1003 p1003))))) (node (node p1482 (node p1483 (node p1481 (node p1483 p1483)))) (node (node v1 (node p1002 (node p1003 (node p1001 (node p1003 p1003))))) (node v1 (node p1002 (node p1003 (node p1001 (node p1003 p1003))))))))) (node v1 v1))) := by
            intro h
            obtain ⟨p1544, p1545, p1546, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn131 hn132 hn133 hn134]
          show (node p1481 (node (node v1 (node p1002 (node p1003 (node p1001 (node p1003 p1003))))) (node (node p1482 (node p1483 (node p1481 (node p1483 p1483)))) (node (node v1 (node p1002 (node p1003 (node p1001 (node p1003 p1003))))) (node v1 (node p1002 (node p1003 (node p1001 (node p1003 p1003))))))))) = (op v1 (node (node p1482 (node p1483 (node p1481 (node p1483 p1483)))) (node v1 (node (node p1481 (node (node v1 (node p1002 (node p1003 (node p1001 (node p1003 p1003))))) (node (node p1482 (node p1483 (node p1481 (node p1483 p1483)))) (node (node v1 (node p1002 (node p1003 (node p1001 (node p1003 p1003))))) (node v1 (node p1002 (node p1003 (node p1001 (node p1003 p1003))))))))) (node v1 v1)))))
          have hy135 : c1 v1 (node (node p1482 (node p1483 (node p1481 (node p1483 p1483)))) (node v1 (node (node p1481 (node (node v1 (node p1002 (node p1003 (node p1001 (node p1003 p1003))))) (node (node p1482 (node p1483 (node p1481 (node p1483 p1483)))) (node (node v1 (node p1002 (node p1003 (node p1001 (node p1003 p1003))))) (node v1 (node p1002 (node p1003 (node p1001 (node p1003 p1003))))))))) (node v1 v1)))) := c1_intro v1 (node p1482 (node p1483 (node p1481 (node p1483 p1483)))) p1481 (node v1 (node p1002 (node p1003 (node p1001 (node p1003 p1003)))))
          rw [op_c1 hy135]
          show (node p1481 (node (node v1 (node p1002 (node p1003 (node p1001 (node p1003 p1003))))) (node (node p1482 (node p1483 (node p1481 (node p1483 p1483)))) (node (node v1 (node p1002 (node p1003 (node p1001 (node p1003 p1003))))) (node v1 (node p1002 (node p1003 (node p1001 (node p1003 p1003))))))))) = (node p1481 (node (node v1 (node p1002 (node p1003 (node p1001 (node p1003 p1003))))) (node (node p1482 (node p1483 (node p1481 (node p1483 p1483)))) (node (node v1 (node p1002 (node p1003 (node p1001 (node p1003 p1003))))) (node v1 (node p1002 (node p1003 (node p1001 (node p1003 p1003)))))))))
          rfl
        · by_cases hm136 : c2 (node v1 (node p1002 (node p1003 (node p1001 (node p1003 p1003))))) v0
          · obtain ⟨p1551, p1552, p1553, ea136, eb136⟩ := c2_elim hm136
            have e136_0 : (node (node p1552 p1553) (node (node v1 (node p1002 (node p1003 (node p1001 (node p1003 p1003))))) (node p1553 (node (node v1 (node p1002 (node p1003 (node p1001 (node p1003 p1003))))) (node v1 (node p1002 (node p1003 (node p1001 (node p1003 p1003))))))))) = v0 := by grind
            subst e136_0
            have e136_1 : (node v1 (node p1002 (node p1003 (node p1001 (node p1003 p1003))))) = p1551 := by grind
            subst e136_1
            rw [op_c2 hm118 hm136]
            show (node (node p1552 p1553) (node (node v1 (node p1002 (node p1003 (node p1001 (node p1003 p1003))))) (node p1553 (node (node v1 (node p1002 (node p1003 (node p1001 (node p1003 p1003))))) (node v1 (node p1002 (node p1003 (node p1001 (node p1003 p1003))))))))) = (op v1 (op p1553 (op v1 (op (node (node p1552 p1553) (node (node v1 (node p1002 (node p1003 (node p1001 (node p1003 p1003))))) (node p1553 (node (node v1 (node p1002 (node p1003 (node p1001 (node p1003 p1003))))) (node v1 (node p1002 (node p1003 (node p1001 (node p1003 p1003))))))))) (op v1 v1)))))
            have hn137 : ¬ c1 v1 v1 := by
              intro h
              obtain ⟨p1568, p1569, p1570, p1571, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn138 : ¬ c2 v1 v1 := by
              intro h
              obtain ⟨p1572, p1573, p1574, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn139 : ¬ c3 v1 v1 := by
              intro h
              obtain ⟨p1575, p1576, p1577, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn140 : ¬ c4 v1 v1 := by
              intro h
              obtain ⟨p1578, p1579, p1580, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn137 hn138 hn139 hn140]
            show (node (node p1552 p1553) (node (node v1 (node p1002 (node p1003 (node p1001 (node p1003 p1003))))) (node p1553 (node (node v1 (node p1002 (node p1003 (node p1001 (node p1003 p1003))))) (node v1 (node p1002 (node p1003 (node p1001 (node p1003 p1003))))))))) = (op v1 (op p1553 (op v1 (op (node (node p1552 p1553) (node (node v1 (node p1002 (node p1003 (node p1001 (node p1003 p1003))))) (node p1553 (node (node v1 (node p1002 (node p1003 (node p1001 (node p1003 p1003))))) (node v1 (node p1002 (node p1003 (node p1001 (node p1003 p1003))))))))) (node v1 v1)))))
            have hn141 : ¬ c1 (node (node p1552 p1553) (node (node v1 (node p1002 (node p1003 (node p1001 (node p1003 p1003))))) (node p1553 (node (node v1 (node p1002 (node p1003 (node p1001 (node p1003 p1003))))) (node v1 (node p1002 (node p1003 (node p1001 (node p1003 p1003))))))))) (node v1 v1) := by
              intro h
              obtain ⟨p1581, p1582, p1583, p1584, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn142 : ¬ c2 (node (node p1552 p1553) (node (node v1 (node p1002 (node p1003 (node p1001 (node p1003 p1003))))) (node p1553 (node (node v1 (node p1002 (node p1003 (node p1001 (node p1003 p1003))))) (node v1 (node p1002 (node p1003 (node p1001 (node p1003 p1003))))))))) (node v1 v1) := by
              intro h
              obtain ⟨p1585, p1586, p1587, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn143 : ¬ c3 (node (node p1552 p1553) (node (node v1 (node p1002 (node p1003 (node p1001 (node p1003 p1003))))) (node p1553 (node (node v1 (node p1002 (node p1003 (node p1001 (node p1003 p1003))))) (node v1 (node p1002 (node p1003 (node p1001 (node p1003 p1003))))))))) (node v1 v1) := by
              intro h
              obtain ⟨p1588, p1589, p1590, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn144 : ¬ c4 (node (node p1552 p1553) (node (node v1 (node p1002 (node p1003 (node p1001 (node p1003 p1003))))) (node p1553 (node (node v1 (node p1002 (node p1003 (node p1001 (node p1003 p1003))))) (node v1 (node p1002 (node p1003 (node p1001 (node p1003 p1003))))))))) (node v1 v1) := by
              intro h
              obtain ⟨p1591, p1592, p1593, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn141 hn142 hn143 hn144]
            show (node (node p1552 p1553) (node (node v1 (node p1002 (node p1003 (node p1001 (node p1003 p1003))))) (node p1553 (node (node v1 (node p1002 (node p1003 (node p1001 (node p1003 p1003))))) (node v1 (node p1002 (node p1003 (node p1001 (node p1003 p1003))))))))) = (op v1 (op p1553 (op v1 (node (node (node p1552 p1553) (node (node v1 (node p1002 (node p1003 (node p1001 (node p1003 p1003))))) (node p1553 (node (node v1 (node p1002 (node p1003 (node p1001 (node p1003 p1003))))) (node v1 (node p1002 (node p1003 (node p1001 (node p1003 p1003))))))))) (node v1 v1)))))
            have hn145 : ¬ c1 v1 (node (node (node p1552 p1553) (node (node v1 (node p1002 (node p1003 (node p1001 (node p1003 p1003))))) (node p1553 (node (node v1 (node p1002 (node p1003 (node p1001 (node p1003 p1003))))) (node v1 (node p1002 (node p1003 (node p1001 (node p1003 p1003))))))))) (node v1 v1)) := by
              intro h
              obtain ⟨p1594, p1595, p1596, p1597, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn146 : ¬ c2 v1 (node (node (node p1552 p1553) (node (node v1 (node p1002 (node p1003 (node p1001 (node p1003 p1003))))) (node p1553 (node (node v1 (node p1002 (node p1003 (node p1001 (node p1003 p1003))))) (node v1 (node p1002 (node p1003 (node p1001 (node p1003 p1003))))))))) (node v1 v1)) := by
              intro h
              obtain ⟨p1598, p1599, p1600, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn147 : ¬ c3 v1 (node (node (node p1552 p1553) (node (node v1 (node p1002 (node p1003 (node p1001 (node p1003 p1003))))) (node p1553 (node (node v1 (node p1002 (node p1003 (node p1001 (node p1003 p1003))))) (node v1 (node p1002 (node p1003 (node p1001 (node p1003 p1003))))))))) (node v1 v1)) := by
              intro h
              obtain ⟨p1601, p1602, p1603, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn148 : ¬ c4 v1 (node (node (node p1552 p1553) (node (node v1 (node p1002 (node p1003 (node p1001 (node p1003 p1003))))) (node p1553 (node (node v1 (node p1002 (node p1003 (node p1001 (node p1003 p1003))))) (node v1 (node p1002 (node p1003 (node p1001 (node p1003 p1003))))))))) (node v1 v1)) := by
              intro h
              obtain ⟨p1604, p1605, p1606, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn145 hn146 hn147 hn148]
            show (node (node p1552 p1553) (node (node v1 (node p1002 (node p1003 (node p1001 (node p1003 p1003))))) (node p1553 (node (node v1 (node p1002 (node p1003 (node p1001 (node p1003 p1003))))) (node v1 (node p1002 (node p1003 (node p1001 (node p1003 p1003))))))))) = (op v1 (op p1553 (node v1 (node (node (node p1552 p1553) (node (node v1 (node p1002 (node p1003 (node p1001 (node p1003 p1003))))) (node p1553 (node (node v1 (node p1002 (node p1003 (node p1001 (node p1003 p1003))))) (node v1 (node p1002 (node p1003 (node p1001 (node p1003 p1003))))))))) (node v1 v1)))))
            have hn149 : ¬ c1 p1553 (node v1 (node (node (node p1552 p1553) (node (node v1 (node p1002 (node p1003 (node p1001 (node p1003 p1003))))) (node p1553 (node (node v1 (node p1002 (node p1003 (node p1001 (node p1003 p1003))))) (node v1 (node p1002 (node p1003 (node p1001 (node p1003 p1003))))))))) (node v1 v1))) := by
              intro h
              obtain ⟨p1607, p1608, p1609, p1610, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn150 : ¬ c2 p1553 (node v1 (node (node (node p1552 p1553) (node (node v1 (node p1002 (node p1003 (node p1001 (node p1003 p1003))))) (node p1553 (node (node v1 (node p1002 (node p1003 (node p1001 (node p1003 p1003))))) (node v1 (node p1002 (node p1003 (node p1001 (node p1003 p1003))))))))) (node v1 v1))) := by
              intro h
              obtain ⟨p1611, p1612, p1613, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn151 : ¬ c3 p1553 (node v1 (node (node (node p1552 p1553) (node (node v1 (node p1002 (node p1003 (node p1001 (node p1003 p1003))))) (node p1553 (node (node v1 (node p1002 (node p1003 (node p1001 (node p1003 p1003))))) (node v1 (node p1002 (node p1003 (node p1001 (node p1003 p1003))))))))) (node v1 v1))) := by
              intro h
              obtain ⟨p1614, p1615, p1616, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn152 : ¬ c4 p1553 (node v1 (node (node (node p1552 p1553) (node (node v1 (node p1002 (node p1003 (node p1001 (node p1003 p1003))))) (node p1553 (node (node v1 (node p1002 (node p1003 (node p1001 (node p1003 p1003))))) (node v1 (node p1002 (node p1003 (node p1001 (node p1003 p1003))))))))) (node v1 v1))) := by
              intro h
              obtain ⟨p1617, p1618, p1619, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn149 hn150 hn151 hn152]
            show (node (node p1552 p1553) (node (node v1 (node p1002 (node p1003 (node p1001 (node p1003 p1003))))) (node p1553 (node (node v1 (node p1002 (node p1003 (node p1001 (node p1003 p1003))))) (node v1 (node p1002 (node p1003 (node p1001 (node p1003 p1003))))))))) = (op v1 (node p1553 (node v1 (node (node (node p1552 p1553) (node (node v1 (node p1002 (node p1003 (node p1001 (node p1003 p1003))))) (node p1553 (node (node v1 (node p1002 (node p1003 (node p1001 (node p1003 p1003))))) (node v1 (node p1002 (node p1003 (node p1001 (node p1003 p1003))))))))) (node v1 v1)))))
            have hy153 : c1 v1 (node p1553 (node v1 (node (node (node p1552 p1553) (node (node v1 (node p1002 (node p1003 (node p1001 (node p1003 p1003))))) (node p1553 (node (node v1 (node p1002 (node p1003 (node p1001 (node p1003 p1003))))) (node v1 (node p1002 (node p1003 (node p1001 (node p1003 p1003))))))))) (node v1 v1)))) := c1_intro v1 p1553 (node p1552 p1553) (node v1 (node p1002 (node p1003 (node p1001 (node p1003 p1003)))))
            rw [op_c1 hy153]
            show (node (node p1552 p1553) (node (node v1 (node p1002 (node p1003 (node p1001 (node p1003 p1003))))) (node p1553 (node (node v1 (node p1002 (node p1003 (node p1001 (node p1003 p1003))))) (node v1 (node p1002 (node p1003 (node p1001 (node p1003 p1003))))))))) = (node (node p1552 p1553) (node (node v1 (node p1002 (node p1003 (node p1001 (node p1003 p1003))))) (node p1553 (node (node v1 (node p1002 (node p1003 (node p1001 (node p1003 p1003))))) (node v1 (node p1002 (node p1003 (node p1001 (node p1003 p1003)))))))))
            rfl
          · have hn154 : ¬ c3 (node v1 (node p1002 (node p1003 (node p1001 (node p1003 p1003))))) v0 := by
              intro h
              obtain ⟨p1624, p1625, p1626, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              have w := c2_intro (node v1 (node p1002 (node p1003 (node p1001 (node p1003 p1003))))) (node (node v1 (node p1002 (node p1003 (node p1001 (node p1003 p1003))))) p1625) p1626
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn155 : ¬ c4 (node v1 (node p1002 (node p1003 (node p1001 (node p1003 p1003))))) v0 := by
              intro h
              obtain ⟨p1641, p1642, p1643, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              have w := c2_intro (node v1 (node p1002 (node p1003 (node p1001 (node p1003 p1003))))) (node (node v1 (node p1002 (node p1003 (node p1001 (node p1003 p1003))))) (node p1642 p1643)) p1642
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hm118 hm136 hn154 hn155]
            show v0 = (op v1 (op (node (node v1 (node p1002 (node p1003 (node p1001 (node p1003 p1003))))) v0) (op v1 (op v0 (op v1 v1)))))
            have hn156 : ¬ c1 v1 v1 := by
              intro h
              obtain ⟨p1658, p1659, p1660, p1661, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn157 : ¬ c2 v1 v1 := by
              intro h
              obtain ⟨p1662, p1663, p1664, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn158 : ¬ c3 v1 v1 := by
              intro h
              obtain ⟨p1665, p1666, p1667, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn159 : ¬ c4 v1 v1 := by
              intro h
              obtain ⟨p1668, p1669, p1670, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn156 hn157 hn158 hn159]
            show v0 = (op v1 (op (node (node v1 (node p1002 (node p1003 (node p1001 (node p1003 p1003))))) v0) (op v1 (op v0 (node v1 v1)))))
            have hn160 : ¬ c1 v0 (node v1 v1) := by
              intro h
              obtain ⟨p1671, p1672, p1673, p1674, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn161 : ¬ c2 v0 (node v1 v1) := by
              intro h
              obtain ⟨p1675, p1676, p1677, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn162 : ¬ c3 v0 (node v1 v1) := by
              intro h
              obtain ⟨p1678, p1679, p1680, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn163 : ¬ c4 v0 (node v1 v1) := by
              intro h
              obtain ⟨p1681, p1682, p1683, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn160 hn161 hn162 hn163]
            show v0 = (op v1 (op (node (node v1 (node p1002 (node p1003 (node p1001 (node p1003 p1003))))) v0) (op v1 (node v0 (node v1 v1)))))
            have hn164 : ¬ c1 v1 (node v0 (node v1 v1)) := by
              intro h
              obtain ⟨p1684, p1685, p1686, p1687, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn165 : ¬ c2 v1 (node v0 (node v1 v1)) := by
              intro h
              obtain ⟨p1688, p1689, p1690, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn166 : ¬ c3 v1 (node v0 (node v1 v1)) := by
              intro h
              obtain ⟨p1691, p1692, p1693, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn167 : ¬ c4 v1 (node v0 (node v1 v1)) := by
              intro h
              obtain ⟨p1694, p1695, p1696, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn164 hn165 hn166 hn167]
            show v0 = (op v1 (op (node (node v1 (node p1002 (node p1003 (node p1001 (node p1003 p1003))))) v0) (node v1 (node v0 (node v1 v1)))))
            have hn168 : ¬ c1 (node (node v1 (node p1002 (node p1003 (node p1001 (node p1003 p1003))))) v0) (node v1 (node v0 (node v1 v1))) := by
              intro h
              obtain ⟨p1697, p1698, p1699, p1700, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn169 : ¬ c2 (node (node v1 (node p1002 (node p1003 (node p1001 (node p1003 p1003))))) v0) (node v1 (node v0 (node v1 v1))) := by
              intro h
              obtain ⟨p1701, p1702, p1703, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn170 : ¬ c3 (node (node v1 (node p1002 (node p1003 (node p1001 (node p1003 p1003))))) v0) (node v1 (node v0 (node v1 v1))) := by
              intro h
              obtain ⟨p1704, p1705, p1706, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn171 : ¬ c4 (node (node v1 (node p1002 (node p1003 (node p1001 (node p1003 p1003))))) v0) (node v1 (node v0 (node v1 v1))) := by
              intro h
              obtain ⟨p1707, p1708, p1709, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn168 hn169 hn170 hn171]
            show v0 = (op v1 (node (node (node v1 (node p1002 (node p1003 (node p1001 (node p1003 p1003))))) v0) (node v1 (node v0 (node v1 v1)))))
            have hn172 : ¬ c1 v1 (node (node (node v1 (node p1002 (node p1003 (node p1001 (node p1003 p1003))))) v0) (node v1 (node v0 (node v1 v1)))) := by
              intro h
              obtain ⟨p1710, p1711, p1712, p1713, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hy173 : c2 v1 (node (node (node v1 (node p1002 (node p1003 (node p1001 (node p1003 p1003))))) v0) (node v1 (node v0 (node v1 v1)))) := c2_intro v1 (node v1 (node p1002 (node p1003 (node p1001 (node p1003 p1003))))) v0
            rw [op_c2 hn172 hy173]
            show v0 = v0
            rfl
  · by_cases hm174 : c2 v0 v2
    · obtain ⟨p1717, p1718, p1719, ea174, eb174⟩ := c2_elim hm174
      have e174_0 : (node (node p1718 p1719) (node v0 (node p1719 (node v0 v0)))) = v2 := by grind
      subst e174_0
      have e174_1 : v0 = p1717 := by grind
      subst e174_1
      rw [op_c2 hm1 hm174]
      show v0 = (op v1 (op (op (op v1 p1719) v0) (op v1 (op v0 (op v1 v1)))))
      by_cases hm175 : c1 v1 p1719
      · obtain ⟨p1727, p1728, p1729, p1730, ea175, eb175⟩ := c1_elim hm175
        have e175_0 : (node p1728 (node v1 (node (node p1729 (node p1730 (node p1728 (node p1730 p1730)))) (node v1 v1)))) = p1719 := by grind
        subst e175_0
        have e175_1 : v1 = p1727 := by grind
        subst e175_1
        rw [op_c1 hm175]
        show v0 = (op v1 (op (op (node p1729 (node p1730 (node p1728 (node p1730 p1730)))) v0) (op v1 (op v0 (op v1 v1)))))
        by_cases hm176 : c1 (node p1729 (node p1730 (node p1728 (node p1730 p1730)))) v0
        · obtain ⟨p1739, p1740, p1741, p1742, ea176, eb176⟩ := c1_elim hm176
          have e176_0 : (node p1740 (node (node p1729 (node p1730 (node p1728 (node p1730 p1730)))) (node (node p1741 (node p1742 (node p1740 (node p1742 p1742)))) (node (node p1729 (node p1730 (node p1728 (node p1730 p1730)))) (node p1729 (node p1730 (node p1728 (node p1730 p1730)))))))) = v0 := by grind
          subst e176_0
          have e176_1 : (node p1729 (node p1730 (node p1728 (node p1730 p1730)))) = p1739 := by grind
          subst e176_1
          rw [op_c1 hm176]
          show (node p1740 (node (node p1729 (node p1730 (node p1728 (node p1730 p1730)))) (node (node p1741 (node p1742 (node p1740 (node p1742 p1742)))) (node (node p1729 (node p1730 (node p1728 (node p1730 p1730)))) (node p1729 (node p1730 (node p1728 (node p1730 p1730)))))))) = (op v1 (op (node p1741 (node p1742 (node p1740 (node p1742 p1742)))) (op v1 (op (node p1740 (node (node p1729 (node p1730 (node p1728 (node p1730 p1730)))) (node (node p1741 (node p1742 (node p1740 (node p1742 p1742)))) (node (node p1729 (node p1730 (node p1728 (node p1730 p1730)))) (node p1729 (node p1730 (node p1728 (node p1730 p1730)))))))) (op v1 v1)))))
          have hn177 : ¬ c1 v1 v1 := by
            intro h
            obtain ⟨p1751, p1752, p1753, p1754, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn178 : ¬ c2 v1 v1 := by
            intro h
            obtain ⟨p1755, p1756, p1757, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn179 : ¬ c3 v1 v1 := by
            intro h
            obtain ⟨p1758, p1759, p1760, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn180 : ¬ c4 v1 v1 := by
            intro h
            obtain ⟨p1761, p1762, p1763, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn177 hn178 hn179 hn180]
          show (node p1740 (node (node p1729 (node p1730 (node p1728 (node p1730 p1730)))) (node (node p1741 (node p1742 (node p1740 (node p1742 p1742)))) (node (node p1729 (node p1730 (node p1728 (node p1730 p1730)))) (node p1729 (node p1730 (node p1728 (node p1730 p1730)))))))) = (op v1 (op (node p1741 (node p1742 (node p1740 (node p1742 p1742)))) (op v1 (op (node p1740 (node (node p1729 (node p1730 (node p1728 (node p1730 p1730)))) (node (node p1741 (node p1742 (node p1740 (node p1742 p1742)))) (node (node p1729 (node p1730 (node p1728 (node p1730 p1730)))) (node p1729 (node p1730 (node p1728 (node p1730 p1730)))))))) (node v1 v1)))))
          have hn181 : ¬ c1 (node p1740 (node (node p1729 (node p1730 (node p1728 (node p1730 p1730)))) (node (node p1741 (node p1742 (node p1740 (node p1742 p1742)))) (node (node p1729 (node p1730 (node p1728 (node p1730 p1730)))) (node p1729 (node p1730 (node p1728 (node p1730 p1730)))))))) (node v1 v1) := by
            intro h
            obtain ⟨p1764, p1765, p1766, p1767, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn182 : ¬ c2 (node p1740 (node (node p1729 (node p1730 (node p1728 (node p1730 p1730)))) (node (node p1741 (node p1742 (node p1740 (node p1742 p1742)))) (node (node p1729 (node p1730 (node p1728 (node p1730 p1730)))) (node p1729 (node p1730 (node p1728 (node p1730 p1730)))))))) (node v1 v1) := by
            intro h
            obtain ⟨p1768, p1769, p1770, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn183 : ¬ c3 (node p1740 (node (node p1729 (node p1730 (node p1728 (node p1730 p1730)))) (node (node p1741 (node p1742 (node p1740 (node p1742 p1742)))) (node (node p1729 (node p1730 (node p1728 (node p1730 p1730)))) (node p1729 (node p1730 (node p1728 (node p1730 p1730)))))))) (node v1 v1) := by
            intro h
            obtain ⟨p1771, p1772, p1773, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn184 : ¬ c4 (node p1740 (node (node p1729 (node p1730 (node p1728 (node p1730 p1730)))) (node (node p1741 (node p1742 (node p1740 (node p1742 p1742)))) (node (node p1729 (node p1730 (node p1728 (node p1730 p1730)))) (node p1729 (node p1730 (node p1728 (node p1730 p1730)))))))) (node v1 v1) := by
            intro h
            obtain ⟨p1774, p1775, p1776, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn181 hn182 hn183 hn184]
          show (node p1740 (node (node p1729 (node p1730 (node p1728 (node p1730 p1730)))) (node (node p1741 (node p1742 (node p1740 (node p1742 p1742)))) (node (node p1729 (node p1730 (node p1728 (node p1730 p1730)))) (node p1729 (node p1730 (node p1728 (node p1730 p1730)))))))) = (op v1 (op (node p1741 (node p1742 (node p1740 (node p1742 p1742)))) (op v1 (node (node p1740 (node (node p1729 (node p1730 (node p1728 (node p1730 p1730)))) (node (node p1741 (node p1742 (node p1740 (node p1742 p1742)))) (node (node p1729 (node p1730 (node p1728 (node p1730 p1730)))) (node p1729 (node p1730 (node p1728 (node p1730 p1730)))))))) (node v1 v1)))))
          have hn185 : ¬ c1 v1 (node (node p1740 (node (node p1729 (node p1730 (node p1728 (node p1730 p1730)))) (node (node p1741 (node p1742 (node p1740 (node p1742 p1742)))) (node (node p1729 (node p1730 (node p1728 (node p1730 p1730)))) (node p1729 (node p1730 (node p1728 (node p1730 p1730)))))))) (node v1 v1)) := by
            intro h
            obtain ⟨p1777, p1778, p1779, p1780, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn186 : ¬ c2 v1 (node (node p1740 (node (node p1729 (node p1730 (node p1728 (node p1730 p1730)))) (node (node p1741 (node p1742 (node p1740 (node p1742 p1742)))) (node (node p1729 (node p1730 (node p1728 (node p1730 p1730)))) (node p1729 (node p1730 (node p1728 (node p1730 p1730)))))))) (node v1 v1)) := by
            intro h
            obtain ⟨p1781, p1782, p1783, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn187 : ¬ c3 v1 (node (node p1740 (node (node p1729 (node p1730 (node p1728 (node p1730 p1730)))) (node (node p1741 (node p1742 (node p1740 (node p1742 p1742)))) (node (node p1729 (node p1730 (node p1728 (node p1730 p1730)))) (node p1729 (node p1730 (node p1728 (node p1730 p1730)))))))) (node v1 v1)) := by
            intro h
            obtain ⟨p1784, p1785, p1786, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn188 : ¬ c4 v1 (node (node p1740 (node (node p1729 (node p1730 (node p1728 (node p1730 p1730)))) (node (node p1741 (node p1742 (node p1740 (node p1742 p1742)))) (node (node p1729 (node p1730 (node p1728 (node p1730 p1730)))) (node p1729 (node p1730 (node p1728 (node p1730 p1730)))))))) (node v1 v1)) := by
            intro h
            obtain ⟨p1787, p1788, p1789, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn185 hn186 hn187 hn188]
          show (node p1740 (node (node p1729 (node p1730 (node p1728 (node p1730 p1730)))) (node (node p1741 (node p1742 (node p1740 (node p1742 p1742)))) (node (node p1729 (node p1730 (node p1728 (node p1730 p1730)))) (node p1729 (node p1730 (node p1728 (node p1730 p1730)))))))) = (op v1 (op (node p1741 (node p1742 (node p1740 (node p1742 p1742)))) (node v1 (node (node p1740 (node (node p1729 (node p1730 (node p1728 (node p1730 p1730)))) (node (node p1741 (node p1742 (node p1740 (node p1742 p1742)))) (node (node p1729 (node p1730 (node p1728 (node p1730 p1730)))) (node p1729 (node p1730 (node p1728 (node p1730 p1730)))))))) (node v1 v1)))))
          have hn189 : ¬ c1 (node p1741 (node p1742 (node p1740 (node p1742 p1742)))) (node v1 (node (node p1740 (node (node p1729 (node p1730 (node p1728 (node p1730 p1730)))) (node (node p1741 (node p1742 (node p1740 (node p1742 p1742)))) (node (node p1729 (node p1730 (node p1728 (node p1730 p1730)))) (node p1729 (node p1730 (node p1728 (node p1730 p1730)))))))) (node v1 v1))) := by
            intro h
            obtain ⟨p1790, p1791, p1792, p1793, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn190 : ¬ c2 (node p1741 (node p1742 (node p1740 (node p1742 p1742)))) (node v1 (node (node p1740 (node (node p1729 (node p1730 (node p1728 (node p1730 p1730)))) (node (node p1741 (node p1742 (node p1740 (node p1742 p1742)))) (node (node p1729 (node p1730 (node p1728 (node p1730 p1730)))) (node p1729 (node p1730 (node p1728 (node p1730 p1730)))))))) (node v1 v1))) := by
            intro h
            obtain ⟨p1794, p1795, p1796, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn191 : ¬ c3 (node p1741 (node p1742 (node p1740 (node p1742 p1742)))) (node v1 (node (node p1740 (node (node p1729 (node p1730 (node p1728 (node p1730 p1730)))) (node (node p1741 (node p1742 (node p1740 (node p1742 p1742)))) (node (node p1729 (node p1730 (node p1728 (node p1730 p1730)))) (node p1729 (node p1730 (node p1728 (node p1730 p1730)))))))) (node v1 v1))) := by
            intro h
            obtain ⟨p1797, p1798, p1799, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn192 : ¬ c4 (node p1741 (node p1742 (node p1740 (node p1742 p1742)))) (node v1 (node (node p1740 (node (node p1729 (node p1730 (node p1728 (node p1730 p1730)))) (node (node p1741 (node p1742 (node p1740 (node p1742 p1742)))) (node (node p1729 (node p1730 (node p1728 (node p1730 p1730)))) (node p1729 (node p1730 (node p1728 (node p1730 p1730)))))))) (node v1 v1))) := by
            intro h
            obtain ⟨p1800, p1801, p1802, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn189 hn190 hn191 hn192]
          show (node p1740 (node (node p1729 (node p1730 (node p1728 (node p1730 p1730)))) (node (node p1741 (node p1742 (node p1740 (node p1742 p1742)))) (node (node p1729 (node p1730 (node p1728 (node p1730 p1730)))) (node p1729 (node p1730 (node p1728 (node p1730 p1730)))))))) = (op v1 (node (node p1741 (node p1742 (node p1740 (node p1742 p1742)))) (node v1 (node (node p1740 (node (node p1729 (node p1730 (node p1728 (node p1730 p1730)))) (node (node p1741 (node p1742 (node p1740 (node p1742 p1742)))) (node (node p1729 (node p1730 (node p1728 (node p1730 p1730)))) (node p1729 (node p1730 (node p1728 (node p1730 p1730)))))))) (node v1 v1)))))
          have hy193 : c1 v1 (node (node p1741 (node p1742 (node p1740 (node p1742 p1742)))) (node v1 (node (node p1740 (node (node p1729 (node p1730 (node p1728 (node p1730 p1730)))) (node (node p1741 (node p1742 (node p1740 (node p1742 p1742)))) (node (node p1729 (node p1730 (node p1728 (node p1730 p1730)))) (node p1729 (node p1730 (node p1728 (node p1730 p1730)))))))) (node v1 v1)))) := c1_intro v1 (node p1741 (node p1742 (node p1740 (node p1742 p1742)))) p1740 (node p1729 (node p1730 (node p1728 (node p1730 p1730))))
          rw [op_c1 hy193]
          show (node p1740 (node (node p1729 (node p1730 (node p1728 (node p1730 p1730)))) (node (node p1741 (node p1742 (node p1740 (node p1742 p1742)))) (node (node p1729 (node p1730 (node p1728 (node p1730 p1730)))) (node p1729 (node p1730 (node p1728 (node p1730 p1730)))))))) = (node p1740 (node (node p1729 (node p1730 (node p1728 (node p1730 p1730)))) (node (node p1741 (node p1742 (node p1740 (node p1742 p1742)))) (node (node p1729 (node p1730 (node p1728 (node p1730 p1730)))) (node p1729 (node p1730 (node p1728 (node p1730 p1730))))))))
          rfl
        · by_cases hm194 : c2 (node p1729 (node p1730 (node p1728 (node p1730 p1730)))) v0
          · obtain ⟨p1807, p1808, p1809, ea194, eb194⟩ := c2_elim hm194
            have e194_0 : (node (node p1808 p1809) (node (node p1729 (node p1730 (node p1728 (node p1730 p1730)))) (node p1809 (node (node p1729 (node p1730 (node p1728 (node p1730 p1730)))) (node p1729 (node p1730 (node p1728 (node p1730 p1730)))))))) = v0 := by grind
            subst e194_0
            have e194_1 : (node p1729 (node p1730 (node p1728 (node p1730 p1730)))) = p1807 := by grind
            subst e194_1
            rw [op_c2 hm176 hm194]
            show (node (node p1808 p1809) (node (node p1729 (node p1730 (node p1728 (node p1730 p1730)))) (node p1809 (node (node p1729 (node p1730 (node p1728 (node p1730 p1730)))) (node p1729 (node p1730 (node p1728 (node p1730 p1730)))))))) = (op v1 (op p1809 (op v1 (op (node (node p1808 p1809) (node (node p1729 (node p1730 (node p1728 (node p1730 p1730)))) (node p1809 (node (node p1729 (node p1730 (node p1728 (node p1730 p1730)))) (node p1729 (node p1730 (node p1728 (node p1730 p1730)))))))) (op v1 v1)))))
            have hn195 : ¬ c1 v1 v1 := by
              intro h
              obtain ⟨p1821, p1822, p1823, p1824, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn196 : ¬ c2 v1 v1 := by
              intro h
              obtain ⟨p1825, p1826, p1827, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn197 : ¬ c3 v1 v1 := by
              intro h
              obtain ⟨p1828, p1829, p1830, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn198 : ¬ c4 v1 v1 := by
              intro h
              obtain ⟨p1831, p1832, p1833, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn195 hn196 hn197 hn198]
            show (node (node p1808 p1809) (node (node p1729 (node p1730 (node p1728 (node p1730 p1730)))) (node p1809 (node (node p1729 (node p1730 (node p1728 (node p1730 p1730)))) (node p1729 (node p1730 (node p1728 (node p1730 p1730)))))))) = (op v1 (op p1809 (op v1 (op (node (node p1808 p1809) (node (node p1729 (node p1730 (node p1728 (node p1730 p1730)))) (node p1809 (node (node p1729 (node p1730 (node p1728 (node p1730 p1730)))) (node p1729 (node p1730 (node p1728 (node p1730 p1730)))))))) (node v1 v1)))))
            have hn199 : ¬ c1 (node (node p1808 p1809) (node (node p1729 (node p1730 (node p1728 (node p1730 p1730)))) (node p1809 (node (node p1729 (node p1730 (node p1728 (node p1730 p1730)))) (node p1729 (node p1730 (node p1728 (node p1730 p1730)))))))) (node v1 v1) := by
              intro h
              obtain ⟨p1834, p1835, p1836, p1837, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn200 : ¬ c2 (node (node p1808 p1809) (node (node p1729 (node p1730 (node p1728 (node p1730 p1730)))) (node p1809 (node (node p1729 (node p1730 (node p1728 (node p1730 p1730)))) (node p1729 (node p1730 (node p1728 (node p1730 p1730)))))))) (node v1 v1) := by
              intro h
              obtain ⟨p1838, p1839, p1840, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn201 : ¬ c3 (node (node p1808 p1809) (node (node p1729 (node p1730 (node p1728 (node p1730 p1730)))) (node p1809 (node (node p1729 (node p1730 (node p1728 (node p1730 p1730)))) (node p1729 (node p1730 (node p1728 (node p1730 p1730)))))))) (node v1 v1) := by
              intro h
              obtain ⟨p1841, p1842, p1843, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn202 : ¬ c4 (node (node p1808 p1809) (node (node p1729 (node p1730 (node p1728 (node p1730 p1730)))) (node p1809 (node (node p1729 (node p1730 (node p1728 (node p1730 p1730)))) (node p1729 (node p1730 (node p1728 (node p1730 p1730)))))))) (node v1 v1) := by
              intro h
              obtain ⟨p1844, p1845, p1846, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn199 hn200 hn201 hn202]
            show (node (node p1808 p1809) (node (node p1729 (node p1730 (node p1728 (node p1730 p1730)))) (node p1809 (node (node p1729 (node p1730 (node p1728 (node p1730 p1730)))) (node p1729 (node p1730 (node p1728 (node p1730 p1730)))))))) = (op v1 (op p1809 (op v1 (node (node (node p1808 p1809) (node (node p1729 (node p1730 (node p1728 (node p1730 p1730)))) (node p1809 (node (node p1729 (node p1730 (node p1728 (node p1730 p1730)))) (node p1729 (node p1730 (node p1728 (node p1730 p1730)))))))) (node v1 v1)))))
            have hn203 : ¬ c1 v1 (node (node (node p1808 p1809) (node (node p1729 (node p1730 (node p1728 (node p1730 p1730)))) (node p1809 (node (node p1729 (node p1730 (node p1728 (node p1730 p1730)))) (node p1729 (node p1730 (node p1728 (node p1730 p1730)))))))) (node v1 v1)) := by
              intro h
              obtain ⟨p1847, p1848, p1849, p1850, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn204 : ¬ c2 v1 (node (node (node p1808 p1809) (node (node p1729 (node p1730 (node p1728 (node p1730 p1730)))) (node p1809 (node (node p1729 (node p1730 (node p1728 (node p1730 p1730)))) (node p1729 (node p1730 (node p1728 (node p1730 p1730)))))))) (node v1 v1)) := by
              intro h
              obtain ⟨p1851, p1852, p1853, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn205 : ¬ c3 v1 (node (node (node p1808 p1809) (node (node p1729 (node p1730 (node p1728 (node p1730 p1730)))) (node p1809 (node (node p1729 (node p1730 (node p1728 (node p1730 p1730)))) (node p1729 (node p1730 (node p1728 (node p1730 p1730)))))))) (node v1 v1)) := by
              intro h
              obtain ⟨p1854, p1855, p1856, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn206 : ¬ c4 v1 (node (node (node p1808 p1809) (node (node p1729 (node p1730 (node p1728 (node p1730 p1730)))) (node p1809 (node (node p1729 (node p1730 (node p1728 (node p1730 p1730)))) (node p1729 (node p1730 (node p1728 (node p1730 p1730)))))))) (node v1 v1)) := by
              intro h
              obtain ⟨p1857, p1858, p1859, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn203 hn204 hn205 hn206]
            show (node (node p1808 p1809) (node (node p1729 (node p1730 (node p1728 (node p1730 p1730)))) (node p1809 (node (node p1729 (node p1730 (node p1728 (node p1730 p1730)))) (node p1729 (node p1730 (node p1728 (node p1730 p1730)))))))) = (op v1 (op p1809 (node v1 (node (node (node p1808 p1809) (node (node p1729 (node p1730 (node p1728 (node p1730 p1730)))) (node p1809 (node (node p1729 (node p1730 (node p1728 (node p1730 p1730)))) (node p1729 (node p1730 (node p1728 (node p1730 p1730)))))))) (node v1 v1)))))
            have hn207 : ¬ c1 p1809 (node v1 (node (node (node p1808 p1809) (node (node p1729 (node p1730 (node p1728 (node p1730 p1730)))) (node p1809 (node (node p1729 (node p1730 (node p1728 (node p1730 p1730)))) (node p1729 (node p1730 (node p1728 (node p1730 p1730)))))))) (node v1 v1))) := by
              intro h
              obtain ⟨p1860, p1861, p1862, p1863, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn208 : ¬ c2 p1809 (node v1 (node (node (node p1808 p1809) (node (node p1729 (node p1730 (node p1728 (node p1730 p1730)))) (node p1809 (node (node p1729 (node p1730 (node p1728 (node p1730 p1730)))) (node p1729 (node p1730 (node p1728 (node p1730 p1730)))))))) (node v1 v1))) := by
              intro h
              obtain ⟨p1864, p1865, p1866, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn209 : ¬ c3 p1809 (node v1 (node (node (node p1808 p1809) (node (node p1729 (node p1730 (node p1728 (node p1730 p1730)))) (node p1809 (node (node p1729 (node p1730 (node p1728 (node p1730 p1730)))) (node p1729 (node p1730 (node p1728 (node p1730 p1730)))))))) (node v1 v1))) := by
              intro h
              obtain ⟨p1867, p1868, p1869, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn210 : ¬ c4 p1809 (node v1 (node (node (node p1808 p1809) (node (node p1729 (node p1730 (node p1728 (node p1730 p1730)))) (node p1809 (node (node p1729 (node p1730 (node p1728 (node p1730 p1730)))) (node p1729 (node p1730 (node p1728 (node p1730 p1730)))))))) (node v1 v1))) := by
              intro h
              obtain ⟨p1870, p1871, p1872, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn207 hn208 hn209 hn210]
            show (node (node p1808 p1809) (node (node p1729 (node p1730 (node p1728 (node p1730 p1730)))) (node p1809 (node (node p1729 (node p1730 (node p1728 (node p1730 p1730)))) (node p1729 (node p1730 (node p1728 (node p1730 p1730)))))))) = (op v1 (node p1809 (node v1 (node (node (node p1808 p1809) (node (node p1729 (node p1730 (node p1728 (node p1730 p1730)))) (node p1809 (node (node p1729 (node p1730 (node p1728 (node p1730 p1730)))) (node p1729 (node p1730 (node p1728 (node p1730 p1730)))))))) (node v1 v1)))))
            have hy211 : c1 v1 (node p1809 (node v1 (node (node (node p1808 p1809) (node (node p1729 (node p1730 (node p1728 (node p1730 p1730)))) (node p1809 (node (node p1729 (node p1730 (node p1728 (node p1730 p1730)))) (node p1729 (node p1730 (node p1728 (node p1730 p1730)))))))) (node v1 v1)))) := c1_intro v1 p1809 (node p1808 p1809) (node p1729 (node p1730 (node p1728 (node p1730 p1730))))
            rw [op_c1 hy211]
            show (node (node p1808 p1809) (node (node p1729 (node p1730 (node p1728 (node p1730 p1730)))) (node p1809 (node (node p1729 (node p1730 (node p1728 (node p1730 p1730)))) (node p1729 (node p1730 (node p1728 (node p1730 p1730)))))))) = (node (node p1808 p1809) (node (node p1729 (node p1730 (node p1728 (node p1730 p1730)))) (node p1809 (node (node p1729 (node p1730 (node p1728 (node p1730 p1730)))) (node p1729 (node p1730 (node p1728 (node p1730 p1730))))))))
            rfl
          · have hn212 : ¬ c3 (node p1729 (node p1730 (node p1728 (node p1730 p1730)))) v0 := by
              intro h
              obtain ⟨p1877, p1878, p1879, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              have w := c2_intro (node p1729 (node p1730 (node p1728 (node p1730 p1730)))) (node (node p1729 (node p1730 (node p1728 (node p1730 p1730)))) p1878) p1879
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn213 : ¬ c4 (node p1729 (node p1730 (node p1728 (node p1730 p1730)))) v0 := by
              intro h
              obtain ⟨p1891, p1892, p1893, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              have w := c2_intro (node p1729 (node p1730 (node p1728 (node p1730 p1730)))) (node (node p1729 (node p1730 (node p1728 (node p1730 p1730)))) (node p1892 p1893)) p1892
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hm176 hm194 hn212 hn213]
            show v0 = (op v1 (op (node (node p1729 (node p1730 (node p1728 (node p1730 p1730)))) v0) (op v1 (op v0 (op v1 v1)))))
            have hn214 : ¬ c1 v1 v1 := by
              intro h
              obtain ⟨p1905, p1906, p1907, p1908, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn215 : ¬ c2 v1 v1 := by
              intro h
              obtain ⟨p1909, p1910, p1911, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn216 : ¬ c3 v1 v1 := by
              intro h
              obtain ⟨p1912, p1913, p1914, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn217 : ¬ c4 v1 v1 := by
              intro h
              obtain ⟨p1915, p1916, p1917, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn214 hn215 hn216 hn217]
            show v0 = (op v1 (op (node (node p1729 (node p1730 (node p1728 (node p1730 p1730)))) v0) (op v1 (op v0 (node v1 v1)))))
            have hn218 : ¬ c1 v0 (node v1 v1) := by
              intro h
              obtain ⟨p1918, p1919, p1920, p1921, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn219 : ¬ c2 v0 (node v1 v1) := by
              intro h
              obtain ⟨p1922, p1923, p1924, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn220 : ¬ c3 v0 (node v1 v1) := by
              intro h
              obtain ⟨p1925, p1926, p1927, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn221 : ¬ c4 v0 (node v1 v1) := by
              intro h
              obtain ⟨p1928, p1929, p1930, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn218 hn219 hn220 hn221]
            show v0 = (op v1 (op (node (node p1729 (node p1730 (node p1728 (node p1730 p1730)))) v0) (op v1 (node v0 (node v1 v1)))))
            have hn222 : ¬ c1 v1 (node v0 (node v1 v1)) := by
              intro h
              obtain ⟨p1931, p1932, p1933, p1934, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn223 : ¬ c2 v1 (node v0 (node v1 v1)) := by
              intro h
              obtain ⟨p1935, p1936, p1937, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn224 : ¬ c3 v1 (node v0 (node v1 v1)) := by
              intro h
              obtain ⟨p1938, p1939, p1940, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn225 : ¬ c4 v1 (node v0 (node v1 v1)) := by
              intro h
              obtain ⟨p1941, p1942, p1943, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn222 hn223 hn224 hn225]
            show v0 = (op v1 (op (node (node p1729 (node p1730 (node p1728 (node p1730 p1730)))) v0) (node v1 (node v0 (node v1 v1)))))
            have hn226 : ¬ c1 (node (node p1729 (node p1730 (node p1728 (node p1730 p1730)))) v0) (node v1 (node v0 (node v1 v1))) := by
              intro h
              obtain ⟨p1944, p1945, p1946, p1947, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn227 : ¬ c2 (node (node p1729 (node p1730 (node p1728 (node p1730 p1730)))) v0) (node v1 (node v0 (node v1 v1))) := by
              intro h
              obtain ⟨p1948, p1949, p1950, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn228 : ¬ c3 (node (node p1729 (node p1730 (node p1728 (node p1730 p1730)))) v0) (node v1 (node v0 (node v1 v1))) := by
              intro h
              obtain ⟨p1951, p1952, p1953, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn229 : ¬ c4 (node (node p1729 (node p1730 (node p1728 (node p1730 p1730)))) v0) (node v1 (node v0 (node v1 v1))) := by
              intro h
              obtain ⟨p1954, p1955, p1956, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn226 hn227 hn228 hn229]
            show v0 = (op v1 (node (node (node p1729 (node p1730 (node p1728 (node p1730 p1730)))) v0) (node v1 (node v0 (node v1 v1)))))
            have hn230 : ¬ c1 v1 (node (node (node p1729 (node p1730 (node p1728 (node p1730 p1730)))) v0) (node v1 (node v0 (node v1 v1)))) := by
              intro h
              obtain ⟨p1957, p1958, p1959, p1960, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hy231 : c2 v1 (node (node (node p1729 (node p1730 (node p1728 (node p1730 p1730)))) v0) (node v1 (node v0 (node v1 v1)))) := c2_intro v1 (node p1729 (node p1730 (node p1728 (node p1730 p1730)))) v0
            rw [op_c2 hn230 hy231]
            show v0 = v0
            rfl
      · by_cases hm232 : c2 v1 p1719
        · obtain ⟨p1964, p1965, p1966, ea232, eb232⟩ := c2_elim hm232
          have e232_0 : (node (node p1965 p1966) (node v1 (node p1966 (node v1 v1)))) = p1719 := by grind
          subst e232_0
          have e232_1 : v1 = p1964 := by grind
          subst e232_1
          rw [op_c2 hm175 hm232]
          show v0 = (op v1 (op (op p1966 v0) (op v1 (op v0 (op v1 v1)))))
          by_cases hm233 : c1 p1966 v0
          · obtain ⟨p1978, p1979, p1980, p1981, ea233, eb233⟩ := c1_elim hm233
            have e233_0 : (node p1979 (node p1966 (node (node p1980 (node p1981 (node p1979 (node p1981 p1981)))) (node p1966 p1966)))) = v0 := by grind
            subst e233_0
            have e233_1 : p1966 = p1978 := by grind
            subst e233_1
            rw [op_c1 hm233]
            show (node p1979 (node p1966 (node (node p1980 (node p1981 (node p1979 (node p1981 p1981)))) (node p1966 p1966)))) = (op v1 (op (node p1980 (node p1981 (node p1979 (node p1981 p1981)))) (op v1 (op (node p1979 (node p1966 (node (node p1980 (node p1981 (node p1979 (node p1981 p1981)))) (node p1966 p1966)))) (op v1 v1)))))
            have hn234 : ¬ c1 v1 v1 := by
              intro h
              obtain ⟨p1994, p1995, p1996, p1997, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn235 : ¬ c2 v1 v1 := by
              intro h
              obtain ⟨p1998, p1999, p2000, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn236 : ¬ c3 v1 v1 := by
              intro h
              obtain ⟨p2001, p2002, p2003, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn237 : ¬ c4 v1 v1 := by
              intro h
              obtain ⟨p2004, p2005, p2006, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn234 hn235 hn236 hn237]
            show (node p1979 (node p1966 (node (node p1980 (node p1981 (node p1979 (node p1981 p1981)))) (node p1966 p1966)))) = (op v1 (op (node p1980 (node p1981 (node p1979 (node p1981 p1981)))) (op v1 (op (node p1979 (node p1966 (node (node p1980 (node p1981 (node p1979 (node p1981 p1981)))) (node p1966 p1966)))) (node v1 v1)))))
            have hn238 : ¬ c1 (node p1979 (node p1966 (node (node p1980 (node p1981 (node p1979 (node p1981 p1981)))) (node p1966 p1966)))) (node v1 v1) := by
              intro h
              obtain ⟨p2007, p2008, p2009, p2010, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn239 : ¬ c2 (node p1979 (node p1966 (node (node p1980 (node p1981 (node p1979 (node p1981 p1981)))) (node p1966 p1966)))) (node v1 v1) := by
              intro h
              obtain ⟨p2011, p2012, p2013, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn240 : ¬ c3 (node p1979 (node p1966 (node (node p1980 (node p1981 (node p1979 (node p1981 p1981)))) (node p1966 p1966)))) (node v1 v1) := by
              intro h
              obtain ⟨p2014, p2015, p2016, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn241 : ¬ c4 (node p1979 (node p1966 (node (node p1980 (node p1981 (node p1979 (node p1981 p1981)))) (node p1966 p1966)))) (node v1 v1) := by
              intro h
              obtain ⟨p2017, p2018, p2019, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn238 hn239 hn240 hn241]
            show (node p1979 (node p1966 (node (node p1980 (node p1981 (node p1979 (node p1981 p1981)))) (node p1966 p1966)))) = (op v1 (op (node p1980 (node p1981 (node p1979 (node p1981 p1981)))) (op v1 (node (node p1979 (node p1966 (node (node p1980 (node p1981 (node p1979 (node p1981 p1981)))) (node p1966 p1966)))) (node v1 v1)))))
            have hn242 : ¬ c1 v1 (node (node p1979 (node p1966 (node (node p1980 (node p1981 (node p1979 (node p1981 p1981)))) (node p1966 p1966)))) (node v1 v1)) := by
              intro h
              obtain ⟨p2020, p2021, p2022, p2023, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn243 : ¬ c2 v1 (node (node p1979 (node p1966 (node (node p1980 (node p1981 (node p1979 (node p1981 p1981)))) (node p1966 p1966)))) (node v1 v1)) := by
              intro h
              obtain ⟨p2024, p2025, p2026, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn244 : ¬ c3 v1 (node (node p1979 (node p1966 (node (node p1980 (node p1981 (node p1979 (node p1981 p1981)))) (node p1966 p1966)))) (node v1 v1)) := by
              intro h
              obtain ⟨p2027, p2028, p2029, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn245 : ¬ c4 v1 (node (node p1979 (node p1966 (node (node p1980 (node p1981 (node p1979 (node p1981 p1981)))) (node p1966 p1966)))) (node v1 v1)) := by
              intro h
              obtain ⟨p2030, p2031, p2032, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn242 hn243 hn244 hn245]
            show (node p1979 (node p1966 (node (node p1980 (node p1981 (node p1979 (node p1981 p1981)))) (node p1966 p1966)))) = (op v1 (op (node p1980 (node p1981 (node p1979 (node p1981 p1981)))) (node v1 (node (node p1979 (node p1966 (node (node p1980 (node p1981 (node p1979 (node p1981 p1981)))) (node p1966 p1966)))) (node v1 v1)))))
            have hn246 : ¬ c1 (node p1980 (node p1981 (node p1979 (node p1981 p1981)))) (node v1 (node (node p1979 (node p1966 (node (node p1980 (node p1981 (node p1979 (node p1981 p1981)))) (node p1966 p1966)))) (node v1 v1))) := by
              intro h
              obtain ⟨p2033, p2034, p2035, p2036, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn247 : ¬ c2 (node p1980 (node p1981 (node p1979 (node p1981 p1981)))) (node v1 (node (node p1979 (node p1966 (node (node p1980 (node p1981 (node p1979 (node p1981 p1981)))) (node p1966 p1966)))) (node v1 v1))) := by
              intro h
              obtain ⟨p2037, p2038, p2039, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn248 : ¬ c3 (node p1980 (node p1981 (node p1979 (node p1981 p1981)))) (node v1 (node (node p1979 (node p1966 (node (node p1980 (node p1981 (node p1979 (node p1981 p1981)))) (node p1966 p1966)))) (node v1 v1))) := by
              intro h
              obtain ⟨p2040, p2041, p2042, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn249 : ¬ c4 (node p1980 (node p1981 (node p1979 (node p1981 p1981)))) (node v1 (node (node p1979 (node p1966 (node (node p1980 (node p1981 (node p1979 (node p1981 p1981)))) (node p1966 p1966)))) (node v1 v1))) := by
              intro h
              obtain ⟨p2043, p2044, p2045, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn246 hn247 hn248 hn249]
            show (node p1979 (node p1966 (node (node p1980 (node p1981 (node p1979 (node p1981 p1981)))) (node p1966 p1966)))) = (op v1 (node (node p1980 (node p1981 (node p1979 (node p1981 p1981)))) (node v1 (node (node p1979 (node p1966 (node (node p1980 (node p1981 (node p1979 (node p1981 p1981)))) (node p1966 p1966)))) (node v1 v1)))))
            have hy250 : c1 v1 (node (node p1980 (node p1981 (node p1979 (node p1981 p1981)))) (node v1 (node (node p1979 (node p1966 (node (node p1980 (node p1981 (node p1979 (node p1981 p1981)))) (node p1966 p1966)))) (node v1 v1)))) := c1_intro v1 (node p1980 (node p1981 (node p1979 (node p1981 p1981)))) p1979 p1966
            rw [op_c1 hy250]
            show (node p1979 (node p1966 (node (node p1980 (node p1981 (node p1979 (node p1981 p1981)))) (node p1966 p1966)))) = (node p1979 (node p1966 (node (node p1980 (node p1981 (node p1979 (node p1981 p1981)))) (node p1966 p1966))))
            rfl
          · by_cases hm251 : c2 p1966 v0
            · obtain ⟨p2050, p2051, p2052, ea251, eb251⟩ := c2_elim hm251
              have e251_0 : (node (node p2051 p2052) (node p1966 (node p2052 (node p1966 p1966)))) = v0 := by grind
              subst e251_0
              have e251_1 : p1966 = p2050 := by grind
              subst e251_1
              rw [op_c2 hm233 hm251]
              show (node (node p2051 p2052) (node p1966 (node p2052 (node p1966 p1966)))) = (op v1 (op p2052 (op v1 (op (node (node p2051 p2052) (node p1966 (node p2052 (node p1966 p1966)))) (op v1 v1)))))
              have hn252 : ¬ c1 v1 v1 := by
                intro h
                obtain ⟨p2068, p2069, p2070, p2071, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn253 : ¬ c2 v1 v1 := by
                intro h
                obtain ⟨p2072, p2073, p2074, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn254 : ¬ c3 v1 v1 := by
                intro h
                obtain ⟨p2075, p2076, p2077, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn255 : ¬ c4 v1 v1 := by
                intro h
                obtain ⟨p2078, p2079, p2080, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn252 hn253 hn254 hn255]
              show (node (node p2051 p2052) (node p1966 (node p2052 (node p1966 p1966)))) = (op v1 (op p2052 (op v1 (op (node (node p2051 p2052) (node p1966 (node p2052 (node p1966 p1966)))) (node v1 v1)))))
              have hn256 : ¬ c1 (node (node p2051 p2052) (node p1966 (node p2052 (node p1966 p1966)))) (node v1 v1) := by
                intro h
                obtain ⟨p2081, p2082, p2083, p2084, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn257 : ¬ c2 (node (node p2051 p2052) (node p1966 (node p2052 (node p1966 p1966)))) (node v1 v1) := by
                intro h
                obtain ⟨p2085, p2086, p2087, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn258 : ¬ c3 (node (node p2051 p2052) (node p1966 (node p2052 (node p1966 p1966)))) (node v1 v1) := by
                intro h
                obtain ⟨p2088, p2089, p2090, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn259 : ¬ c4 (node (node p2051 p2052) (node p1966 (node p2052 (node p1966 p1966)))) (node v1 v1) := by
                intro h
                obtain ⟨p2091, p2092, p2093, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn256 hn257 hn258 hn259]
              show (node (node p2051 p2052) (node p1966 (node p2052 (node p1966 p1966)))) = (op v1 (op p2052 (op v1 (node (node (node p2051 p2052) (node p1966 (node p2052 (node p1966 p1966)))) (node v1 v1)))))
              have hn260 : ¬ c1 v1 (node (node (node p2051 p2052) (node p1966 (node p2052 (node p1966 p1966)))) (node v1 v1)) := by
                intro h
                obtain ⟨p2094, p2095, p2096, p2097, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn261 : ¬ c2 v1 (node (node (node p2051 p2052) (node p1966 (node p2052 (node p1966 p1966)))) (node v1 v1)) := by
                intro h
                obtain ⟨p2098, p2099, p2100, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn262 : ¬ c3 v1 (node (node (node p2051 p2052) (node p1966 (node p2052 (node p1966 p1966)))) (node v1 v1)) := by
                intro h
                obtain ⟨p2101, p2102, p2103, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn263 : ¬ c4 v1 (node (node (node p2051 p2052) (node p1966 (node p2052 (node p1966 p1966)))) (node v1 v1)) := by
                intro h
                obtain ⟨p2104, p2105, p2106, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn260 hn261 hn262 hn263]
              show (node (node p2051 p2052) (node p1966 (node p2052 (node p1966 p1966)))) = (op v1 (op p2052 (node v1 (node (node (node p2051 p2052) (node p1966 (node p2052 (node p1966 p1966)))) (node v1 v1)))))
              have hn264 : ¬ c1 p2052 (node v1 (node (node (node p2051 p2052) (node p1966 (node p2052 (node p1966 p1966)))) (node v1 v1))) := by
                intro h
                obtain ⟨p2107, p2108, p2109, p2110, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn265 : ¬ c2 p2052 (node v1 (node (node (node p2051 p2052) (node p1966 (node p2052 (node p1966 p1966)))) (node v1 v1))) := by
                intro h
                obtain ⟨p2111, p2112, p2113, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn266 : ¬ c3 p2052 (node v1 (node (node (node p2051 p2052) (node p1966 (node p2052 (node p1966 p1966)))) (node v1 v1))) := by
                intro h
                obtain ⟨p2114, p2115, p2116, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn267 : ¬ c4 p2052 (node v1 (node (node (node p2051 p2052) (node p1966 (node p2052 (node p1966 p1966)))) (node v1 v1))) := by
                intro h
                obtain ⟨p2117, p2118, p2119, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn264 hn265 hn266 hn267]
              show (node (node p2051 p2052) (node p1966 (node p2052 (node p1966 p1966)))) = (op v1 (node p2052 (node v1 (node (node (node p2051 p2052) (node p1966 (node p2052 (node p1966 p1966)))) (node v1 v1)))))
              have hy268 : c1 v1 (node p2052 (node v1 (node (node (node p2051 p2052) (node p1966 (node p2052 (node p1966 p1966)))) (node v1 v1)))) := c1_intro v1 p2052 (node p2051 p2052) p1966
              rw [op_c1 hy268]
              show (node (node p2051 p2052) (node p1966 (node p2052 (node p1966 p1966)))) = (node (node p2051 p2052) (node p1966 (node p2052 (node p1966 p1966))))
              rfl
            · have hn269 : ¬ c3 p1966 v0 := by
                intro h
                obtain ⟨p2124, p2125, p2126, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                have w := c2_intro p1966 (node p1966 p2125) p2126
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn270 : ¬ c4 p1966 v0 := by
                intro h
                obtain ⟨p2142, p2143, p2144, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                have w := c2_intro p1966 (node p1966 (node p2143 p2144)) p2143
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hm233 hm251 hn269 hn270]
              show v0 = (op v1 (op (node p1966 v0) (op v1 (op v0 (op v1 v1)))))
              have hn271 : ¬ c1 v1 v1 := by
                intro h
                obtain ⟨p2160, p2161, p2162, p2163, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn272 : ¬ c2 v1 v1 := by
                intro h
                obtain ⟨p2164, p2165, p2166, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn273 : ¬ c3 v1 v1 := by
                intro h
                obtain ⟨p2167, p2168, p2169, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn274 : ¬ c4 v1 v1 := by
                intro h
                obtain ⟨p2170, p2171, p2172, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn271 hn272 hn273 hn274]
              show v0 = (op v1 (op (node p1966 v0) (op v1 (op v0 (node v1 v1)))))
              have hn275 : ¬ c1 v0 (node v1 v1) := by
                intro h
                obtain ⟨p2173, p2174, p2175, p2176, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn276 : ¬ c2 v0 (node v1 v1) := by
                intro h
                obtain ⟨p2177, p2178, p2179, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn277 : ¬ c3 v0 (node v1 v1) := by
                intro h
                obtain ⟨p2180, p2181, p2182, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn278 : ¬ c4 v0 (node v1 v1) := by
                intro h
                obtain ⟨p2183, p2184, p2185, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn275 hn276 hn277 hn278]
              show v0 = (op v1 (op (node p1966 v0) (op v1 (node v0 (node v1 v1)))))
              have hn279 : ¬ c1 v1 (node v0 (node v1 v1)) := by
                intro h
                obtain ⟨p2186, p2187, p2188, p2189, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn280 : ¬ c2 v1 (node v0 (node v1 v1)) := by
                intro h
                obtain ⟨p2190, p2191, p2192, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn281 : ¬ c3 v1 (node v0 (node v1 v1)) := by
                intro h
                obtain ⟨p2193, p2194, p2195, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn282 : ¬ c4 v1 (node v0 (node v1 v1)) := by
                intro h
                obtain ⟨p2196, p2197, p2198, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn279 hn280 hn281 hn282]
              show v0 = (op v1 (op (node p1966 v0) (node v1 (node v0 (node v1 v1)))))
              have hn283 : ¬ c1 (node p1966 v0) (node v1 (node v0 (node v1 v1))) := by
                intro h
                obtain ⟨p2199, p2200, p2201, p2202, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn284 : ¬ c2 (node p1966 v0) (node v1 (node v0 (node v1 v1))) := by
                intro h
                obtain ⟨p2203, p2204, p2205, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn285 : ¬ c3 (node p1966 v0) (node v1 (node v0 (node v1 v1))) := by
                intro h
                obtain ⟨p2206, p2207, p2208, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn286 : ¬ c4 (node p1966 v0) (node v1 (node v0 (node v1 v1))) := by
                intro h
                obtain ⟨p2209, p2210, p2211, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn283 hn284 hn285 hn286]
              show v0 = (op v1 (node (node p1966 v0) (node v1 (node v0 (node v1 v1)))))
              have hn287 : ¬ c1 v1 (node (node p1966 v0) (node v1 (node v0 (node v1 v1)))) := by
                intro h
                obtain ⟨p2212, p2213, p2214, p2215, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hy288 : c2 v1 (node (node p1966 v0) (node v1 (node v0 (node v1 v1)))) := c2_intro v1 p1966 v0
              rw [op_c2 hn287 hy288]
              show v0 = v0
              rfl
        · have hn289 : ¬ c3 v1 p1719 := by
            intro h
            obtain ⟨p2219, p2220, p2221, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            have w := c2_intro v1 (node v1 p2220) p2221
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn290 : ¬ c4 v1 p1719 := by
            intro h
            obtain ⟨p2233, p2234, p2235, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            have w := c2_intro v1 (node v1 (node p2234 p2235)) p2234
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hm175 hm232 hn289 hn290]
          show v0 = (op v1 (op (op (node v1 p1719) v0) (op v1 (op v0 (op v1 v1)))))
          by_cases hm291 : c1 (node v1 p1719) v0
          · obtain ⟨p2247, p2248, p2249, p2250, ea291, eb291⟩ := c1_elim hm291
            have e291_0 : (node p2248 (node (node v1 p1719) (node (node p2249 (node p2250 (node p2248 (node p2250 p2250)))) (node (node v1 p1719) (node v1 p1719))))) = v0 := by grind
            subst e291_0
            have e291_1 : (node v1 p1719) = p2247 := by grind
            subst e291_1
            rw [op_c1 hm291]
            show (node p2248 (node (node v1 p1719) (node (node p2249 (node p2250 (node p2248 (node p2250 p2250)))) (node (node v1 p1719) (node v1 p1719))))) = (op v1 (op (node p2249 (node p2250 (node p2248 (node p2250 p2250)))) (op v1 (op (node p2248 (node (node v1 p1719) (node (node p2249 (node p2250 (node p2248 (node p2250 p2250)))) (node (node v1 p1719) (node v1 p1719))))) (op v1 v1)))))
            have hn292 : ¬ c1 v1 v1 := by
              intro h
              obtain ⟨p2266, p2267, p2268, p2269, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn293 : ¬ c2 v1 v1 := by
              intro h
              obtain ⟨p2270, p2271, p2272, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn294 : ¬ c3 v1 v1 := by
              intro h
              obtain ⟨p2273, p2274, p2275, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn295 : ¬ c4 v1 v1 := by
              intro h
              obtain ⟨p2276, p2277, p2278, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn292 hn293 hn294 hn295]
            show (node p2248 (node (node v1 p1719) (node (node p2249 (node p2250 (node p2248 (node p2250 p2250)))) (node (node v1 p1719) (node v1 p1719))))) = (op v1 (op (node p2249 (node p2250 (node p2248 (node p2250 p2250)))) (op v1 (op (node p2248 (node (node v1 p1719) (node (node p2249 (node p2250 (node p2248 (node p2250 p2250)))) (node (node v1 p1719) (node v1 p1719))))) (node v1 v1)))))
            have hn296 : ¬ c1 (node p2248 (node (node v1 p1719) (node (node p2249 (node p2250 (node p2248 (node p2250 p2250)))) (node (node v1 p1719) (node v1 p1719))))) (node v1 v1) := by
              intro h
              obtain ⟨p2279, p2280, p2281, p2282, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn297 : ¬ c2 (node p2248 (node (node v1 p1719) (node (node p2249 (node p2250 (node p2248 (node p2250 p2250)))) (node (node v1 p1719) (node v1 p1719))))) (node v1 v1) := by
              intro h
              obtain ⟨p2283, p2284, p2285, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn298 : ¬ c3 (node p2248 (node (node v1 p1719) (node (node p2249 (node p2250 (node p2248 (node p2250 p2250)))) (node (node v1 p1719) (node v1 p1719))))) (node v1 v1) := by
              intro h
              obtain ⟨p2286, p2287, p2288, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn299 : ¬ c4 (node p2248 (node (node v1 p1719) (node (node p2249 (node p2250 (node p2248 (node p2250 p2250)))) (node (node v1 p1719) (node v1 p1719))))) (node v1 v1) := by
              intro h
              obtain ⟨p2289, p2290, p2291, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn296 hn297 hn298 hn299]
            show (node p2248 (node (node v1 p1719) (node (node p2249 (node p2250 (node p2248 (node p2250 p2250)))) (node (node v1 p1719) (node v1 p1719))))) = (op v1 (op (node p2249 (node p2250 (node p2248 (node p2250 p2250)))) (op v1 (node (node p2248 (node (node v1 p1719) (node (node p2249 (node p2250 (node p2248 (node p2250 p2250)))) (node (node v1 p1719) (node v1 p1719))))) (node v1 v1)))))
            have hn300 : ¬ c1 v1 (node (node p2248 (node (node v1 p1719) (node (node p2249 (node p2250 (node p2248 (node p2250 p2250)))) (node (node v1 p1719) (node v1 p1719))))) (node v1 v1)) := by
              intro h
              obtain ⟨p2292, p2293, p2294, p2295, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn301 : ¬ c2 v1 (node (node p2248 (node (node v1 p1719) (node (node p2249 (node p2250 (node p2248 (node p2250 p2250)))) (node (node v1 p1719) (node v1 p1719))))) (node v1 v1)) := by
              intro h
              obtain ⟨p2296, p2297, p2298, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn302 : ¬ c3 v1 (node (node p2248 (node (node v1 p1719) (node (node p2249 (node p2250 (node p2248 (node p2250 p2250)))) (node (node v1 p1719) (node v1 p1719))))) (node v1 v1)) := by
              intro h
              obtain ⟨p2299, p2300, p2301, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn303 : ¬ c4 v1 (node (node p2248 (node (node v1 p1719) (node (node p2249 (node p2250 (node p2248 (node p2250 p2250)))) (node (node v1 p1719) (node v1 p1719))))) (node v1 v1)) := by
              intro h
              obtain ⟨p2302, p2303, p2304, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn300 hn301 hn302 hn303]
            show (node p2248 (node (node v1 p1719) (node (node p2249 (node p2250 (node p2248 (node p2250 p2250)))) (node (node v1 p1719) (node v1 p1719))))) = (op v1 (op (node p2249 (node p2250 (node p2248 (node p2250 p2250)))) (node v1 (node (node p2248 (node (node v1 p1719) (node (node p2249 (node p2250 (node p2248 (node p2250 p2250)))) (node (node v1 p1719) (node v1 p1719))))) (node v1 v1)))))
            have hn304 : ¬ c1 (node p2249 (node p2250 (node p2248 (node p2250 p2250)))) (node v1 (node (node p2248 (node (node v1 p1719) (node (node p2249 (node p2250 (node p2248 (node p2250 p2250)))) (node (node v1 p1719) (node v1 p1719))))) (node v1 v1))) := by
              intro h
              obtain ⟨p2305, p2306, p2307, p2308, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn305 : ¬ c2 (node p2249 (node p2250 (node p2248 (node p2250 p2250)))) (node v1 (node (node p2248 (node (node v1 p1719) (node (node p2249 (node p2250 (node p2248 (node p2250 p2250)))) (node (node v1 p1719) (node v1 p1719))))) (node v1 v1))) := by
              intro h
              obtain ⟨p2309, p2310, p2311, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn306 : ¬ c3 (node p2249 (node p2250 (node p2248 (node p2250 p2250)))) (node v1 (node (node p2248 (node (node v1 p1719) (node (node p2249 (node p2250 (node p2248 (node p2250 p2250)))) (node (node v1 p1719) (node v1 p1719))))) (node v1 v1))) := by
              intro h
              obtain ⟨p2312, p2313, p2314, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn307 : ¬ c4 (node p2249 (node p2250 (node p2248 (node p2250 p2250)))) (node v1 (node (node p2248 (node (node v1 p1719) (node (node p2249 (node p2250 (node p2248 (node p2250 p2250)))) (node (node v1 p1719) (node v1 p1719))))) (node v1 v1))) := by
              intro h
              obtain ⟨p2315, p2316, p2317, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn304 hn305 hn306 hn307]
            show (node p2248 (node (node v1 p1719) (node (node p2249 (node p2250 (node p2248 (node p2250 p2250)))) (node (node v1 p1719) (node v1 p1719))))) = (op v1 (node (node p2249 (node p2250 (node p2248 (node p2250 p2250)))) (node v1 (node (node p2248 (node (node v1 p1719) (node (node p2249 (node p2250 (node p2248 (node p2250 p2250)))) (node (node v1 p1719) (node v1 p1719))))) (node v1 v1)))))
            have hy308 : c1 v1 (node (node p2249 (node p2250 (node p2248 (node p2250 p2250)))) (node v1 (node (node p2248 (node (node v1 p1719) (node (node p2249 (node p2250 (node p2248 (node p2250 p2250)))) (node (node v1 p1719) (node v1 p1719))))) (node v1 v1)))) := c1_intro v1 (node p2249 (node p2250 (node p2248 (node p2250 p2250)))) p2248 (node v1 p1719)
            rw [op_c1 hy308]
            show (node p2248 (node (node v1 p1719) (node (node p2249 (node p2250 (node p2248 (node p2250 p2250)))) (node (node v1 p1719) (node v1 p1719))))) = (node p2248 (node (node v1 p1719) (node (node p2249 (node p2250 (node p2248 (node p2250 p2250)))) (node (node v1 p1719) (node v1 p1719)))))
            rfl
          · by_cases hm309 : c2 (node v1 p1719) v0
            · obtain ⟨p2322, p2323, p2324, ea309, eb309⟩ := c2_elim hm309
              have e309_0 : (node (node p2323 p2324) (node (node v1 p1719) (node p2324 (node (node v1 p1719) (node v1 p1719))))) = v0 := by grind
              subst e309_0
              have e309_1 : (node v1 p1719) = p2322 := by grind
              subst e309_1
              rw [op_c2 hm291 hm309]
              show (node (node p2323 p2324) (node (node v1 p1719) (node p2324 (node (node v1 p1719) (node v1 p1719))))) = (op v1 (op p2324 (op v1 (op (node (node p2323 p2324) (node (node v1 p1719) (node p2324 (node (node v1 p1719) (node v1 p1719))))) (op v1 v1)))))
              have hn310 : ¬ c1 v1 v1 := by
                intro h
                obtain ⟨p2343, p2344, p2345, p2346, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn311 : ¬ c2 v1 v1 := by
                intro h
                obtain ⟨p2347, p2348, p2349, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn312 : ¬ c3 v1 v1 := by
                intro h
                obtain ⟨p2350, p2351, p2352, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn313 : ¬ c4 v1 v1 := by
                intro h
                obtain ⟨p2353, p2354, p2355, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn310 hn311 hn312 hn313]
              show (node (node p2323 p2324) (node (node v1 p1719) (node p2324 (node (node v1 p1719) (node v1 p1719))))) = (op v1 (op p2324 (op v1 (op (node (node p2323 p2324) (node (node v1 p1719) (node p2324 (node (node v1 p1719) (node v1 p1719))))) (node v1 v1)))))
              have hn314 : ¬ c1 (node (node p2323 p2324) (node (node v1 p1719) (node p2324 (node (node v1 p1719) (node v1 p1719))))) (node v1 v1) := by
                intro h
                obtain ⟨p2356, p2357, p2358, p2359, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn315 : ¬ c2 (node (node p2323 p2324) (node (node v1 p1719) (node p2324 (node (node v1 p1719) (node v1 p1719))))) (node v1 v1) := by
                intro h
                obtain ⟨p2360, p2361, p2362, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn316 : ¬ c3 (node (node p2323 p2324) (node (node v1 p1719) (node p2324 (node (node v1 p1719) (node v1 p1719))))) (node v1 v1) := by
                intro h
                obtain ⟨p2363, p2364, p2365, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn317 : ¬ c4 (node (node p2323 p2324) (node (node v1 p1719) (node p2324 (node (node v1 p1719) (node v1 p1719))))) (node v1 v1) := by
                intro h
                obtain ⟨p2366, p2367, p2368, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn314 hn315 hn316 hn317]
              show (node (node p2323 p2324) (node (node v1 p1719) (node p2324 (node (node v1 p1719) (node v1 p1719))))) = (op v1 (op p2324 (op v1 (node (node (node p2323 p2324) (node (node v1 p1719) (node p2324 (node (node v1 p1719) (node v1 p1719))))) (node v1 v1)))))
              have hn318 : ¬ c1 v1 (node (node (node p2323 p2324) (node (node v1 p1719) (node p2324 (node (node v1 p1719) (node v1 p1719))))) (node v1 v1)) := by
                intro h
                obtain ⟨p2369, p2370, p2371, p2372, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn319 : ¬ c2 v1 (node (node (node p2323 p2324) (node (node v1 p1719) (node p2324 (node (node v1 p1719) (node v1 p1719))))) (node v1 v1)) := by
                intro h
                obtain ⟨p2373, p2374, p2375, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn320 : ¬ c3 v1 (node (node (node p2323 p2324) (node (node v1 p1719) (node p2324 (node (node v1 p1719) (node v1 p1719))))) (node v1 v1)) := by
                intro h
                obtain ⟨p2376, p2377, p2378, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn321 : ¬ c4 v1 (node (node (node p2323 p2324) (node (node v1 p1719) (node p2324 (node (node v1 p1719) (node v1 p1719))))) (node v1 v1)) := by
                intro h
                obtain ⟨p2379, p2380, p2381, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn318 hn319 hn320 hn321]
              show (node (node p2323 p2324) (node (node v1 p1719) (node p2324 (node (node v1 p1719) (node v1 p1719))))) = (op v1 (op p2324 (node v1 (node (node (node p2323 p2324) (node (node v1 p1719) (node p2324 (node (node v1 p1719) (node v1 p1719))))) (node v1 v1)))))
              have hn322 : ¬ c1 p2324 (node v1 (node (node (node p2323 p2324) (node (node v1 p1719) (node p2324 (node (node v1 p1719) (node v1 p1719))))) (node v1 v1))) := by
                intro h
                obtain ⟨p2382, p2383, p2384, p2385, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn323 : ¬ c2 p2324 (node v1 (node (node (node p2323 p2324) (node (node v1 p1719) (node p2324 (node (node v1 p1719) (node v1 p1719))))) (node v1 v1))) := by
                intro h
                obtain ⟨p2386, p2387, p2388, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn324 : ¬ c3 p2324 (node v1 (node (node (node p2323 p2324) (node (node v1 p1719) (node p2324 (node (node v1 p1719) (node v1 p1719))))) (node v1 v1))) := by
                intro h
                obtain ⟨p2389, p2390, p2391, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn325 : ¬ c4 p2324 (node v1 (node (node (node p2323 p2324) (node (node v1 p1719) (node p2324 (node (node v1 p1719) (node v1 p1719))))) (node v1 v1))) := by
                intro h
                obtain ⟨p2392, p2393, p2394, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn322 hn323 hn324 hn325]
              show (node (node p2323 p2324) (node (node v1 p1719) (node p2324 (node (node v1 p1719) (node v1 p1719))))) = (op v1 (node p2324 (node v1 (node (node (node p2323 p2324) (node (node v1 p1719) (node p2324 (node (node v1 p1719) (node v1 p1719))))) (node v1 v1)))))
              have hy326 : c1 v1 (node p2324 (node v1 (node (node (node p2323 p2324) (node (node v1 p1719) (node p2324 (node (node v1 p1719) (node v1 p1719))))) (node v1 v1)))) := c1_intro v1 p2324 (node p2323 p2324) (node v1 p1719)
              rw [op_c1 hy326]
              show (node (node p2323 p2324) (node (node v1 p1719) (node p2324 (node (node v1 p1719) (node v1 p1719))))) = (node (node p2323 p2324) (node (node v1 p1719) (node p2324 (node (node v1 p1719) (node v1 p1719)))))
              rfl
            · have hn327 : ¬ c3 (node v1 p1719) v0 := by
                intro h
                obtain ⟨p2399, p2400, p2401, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                have w := c2_intro (node v1 p1719) (node (node v1 p1719) p2400) p2401
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn328 : ¬ c4 (node v1 p1719) v0 := by
                intro h
                obtain ⟨p2420, p2421, p2422, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                have w := c2_intro (node v1 p1719) (node (node v1 p1719) (node p2421 p2422)) p2421
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hm291 hm309 hn327 hn328]
              show v0 = (op v1 (op (node (node v1 p1719) v0) (op v1 (op v0 (op v1 v1)))))
              have hn329 : ¬ c1 v1 v1 := by
                intro h
                obtain ⟨p2441, p2442, p2443, p2444, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn330 : ¬ c2 v1 v1 := by
                intro h
                obtain ⟨p2445, p2446, p2447, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn331 : ¬ c3 v1 v1 := by
                intro h
                obtain ⟨p2448, p2449, p2450, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn332 : ¬ c4 v1 v1 := by
                intro h
                obtain ⟨p2451, p2452, p2453, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn329 hn330 hn331 hn332]
              show v0 = (op v1 (op (node (node v1 p1719) v0) (op v1 (op v0 (node v1 v1)))))
              have hn333 : ¬ c1 v0 (node v1 v1) := by
                intro h
                obtain ⟨p2454, p2455, p2456, p2457, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn334 : ¬ c2 v0 (node v1 v1) := by
                intro h
                obtain ⟨p2458, p2459, p2460, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn335 : ¬ c3 v0 (node v1 v1) := by
                intro h
                obtain ⟨p2461, p2462, p2463, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn336 : ¬ c4 v0 (node v1 v1) := by
                intro h
                obtain ⟨p2464, p2465, p2466, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn333 hn334 hn335 hn336]
              show v0 = (op v1 (op (node (node v1 p1719) v0) (op v1 (node v0 (node v1 v1)))))
              have hn337 : ¬ c1 v1 (node v0 (node v1 v1)) := by
                intro h
                obtain ⟨p2467, p2468, p2469, p2470, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn338 : ¬ c2 v1 (node v0 (node v1 v1)) := by
                intro h
                obtain ⟨p2471, p2472, p2473, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn339 : ¬ c3 v1 (node v0 (node v1 v1)) := by
                intro h
                obtain ⟨p2474, p2475, p2476, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn340 : ¬ c4 v1 (node v0 (node v1 v1)) := by
                intro h
                obtain ⟨p2477, p2478, p2479, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn337 hn338 hn339 hn340]
              show v0 = (op v1 (op (node (node v1 p1719) v0) (node v1 (node v0 (node v1 v1)))))
              have hn341 : ¬ c1 (node (node v1 p1719) v0) (node v1 (node v0 (node v1 v1))) := by
                intro h
                obtain ⟨p2480, p2481, p2482, p2483, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn342 : ¬ c2 (node (node v1 p1719) v0) (node v1 (node v0 (node v1 v1))) := by
                intro h
                obtain ⟨p2484, p2485, p2486, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn343 : ¬ c3 (node (node v1 p1719) v0) (node v1 (node v0 (node v1 v1))) := by
                intro h
                obtain ⟨p2487, p2488, p2489, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn344 : ¬ c4 (node (node v1 p1719) v0) (node v1 (node v0 (node v1 v1))) := by
                intro h
                obtain ⟨p2490, p2491, p2492, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn341 hn342 hn343 hn344]
              show v0 = (op v1 (node (node (node v1 p1719) v0) (node v1 (node v0 (node v1 v1)))))
              have hn345 : ¬ c1 v1 (node (node (node v1 p1719) v0) (node v1 (node v0 (node v1 v1)))) := by
                intro h
                obtain ⟨p2493, p2494, p2495, p2496, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hy346 : c2 v1 (node (node (node v1 p1719) v0) (node v1 (node v0 (node v1 v1)))) := c2_intro v1 (node v1 p1719) v0
              rw [op_c2 hn345 hy346]
              show v0 = v0
              rfl
    · have hn347 : ¬ c3 v0 v2 := by
        intro h
        obtain ⟨p2500, p2501, p2502, ea, eb⟩ := c3_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        have w := c2_intro v0 (node v0 p2501) p2502
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn348 : ¬ c4 v0 v2 := by
        intro h
        obtain ⟨p2510, p2511, p2512, ea, eb⟩ := c4_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        have w := c2_intro v0 (node v0 (node p2511 p2512)) p2511
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      rw [op_free hm1 hm174 hn347 hn348]
      show v0 = (op v1 (op (op (op v1 (node v0 v2)) v0) (op v1 (op v0 (op v1 v1)))))
      by_cases hm349 : c1 v1 (node v0 v2)
      · obtain ⟨p2520, p2521, p2522, p2523, ea349, eb349⟩ := c1_elim hm349
        have e349_0 : (node v1 (node (node p2522 (node p2523 (node v0 (node p2523 p2523)))) (node v1 v1))) = v2 := by grind
        subst e349_0
        have e349_1 : v1 = p2520 := by grind
        subst e349_1
        have e349_2 : v0 = p2521 := by grind
        subst e349_2
        rw [op_c1 hm349]
        show v0 = (op v1 (op (op (node p2522 (node p2523 (node v0 (node p2523 p2523)))) v0) (op v1 (op v0 (op v1 v1)))))
        have hn350 : ¬ c1 (node p2522 (node p2523 (node v0 (node p2523 p2523)))) v0 := by
          intro h
          obtain ⟨p2535, p2536, p2537, p2538, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn351 : ¬ c2 (node p2522 (node p2523 (node v0 (node p2523 p2523)))) v0 := by
          intro h
          obtain ⟨p2539, p2540, p2541, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn352 : ¬ c3 (node p2522 (node p2523 (node v0 (node p2523 p2523)))) v0 := by
          intro h
          obtain ⟨p2542, p2543, p2544, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn353 : ¬ c4 (node p2522 (node p2523 (node v0 (node p2523 p2523)))) v0 := by
          intro h
          obtain ⟨p2545, p2546, p2547, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn350 hn351 hn352 hn353]
        show v0 = (op v1 (op (node (node p2522 (node p2523 (node v0 (node p2523 p2523)))) v0) (op v1 (op v0 (op v1 v1)))))
        have hn354 : ¬ c1 v1 v1 := by
          intro h
          obtain ⟨p2548, p2549, p2550, p2551, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn355 : ¬ c2 v1 v1 := by
          intro h
          obtain ⟨p2552, p2553, p2554, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn356 : ¬ c3 v1 v1 := by
          intro h
          obtain ⟨p2555, p2556, p2557, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn357 : ¬ c4 v1 v1 := by
          intro h
          obtain ⟨p2558, p2559, p2560, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn354 hn355 hn356 hn357]
        show v0 = (op v1 (op (node (node p2522 (node p2523 (node v0 (node p2523 p2523)))) v0) (op v1 (op v0 (node v1 v1)))))
        have hn358 : ¬ c1 v0 (node v1 v1) := by
          intro h
          obtain ⟨p2561, p2562, p2563, p2564, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn359 : ¬ c2 v0 (node v1 v1) := by
          intro h
          obtain ⟨p2565, p2566, p2567, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn360 : ¬ c3 v0 (node v1 v1) := by
          intro h
          obtain ⟨p2568, p2569, p2570, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn361 : ¬ c4 v0 (node v1 v1) := by
          intro h
          obtain ⟨p2571, p2572, p2573, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn358 hn359 hn360 hn361]
        show v0 = (op v1 (op (node (node p2522 (node p2523 (node v0 (node p2523 p2523)))) v0) (op v1 (node v0 (node v1 v1)))))
        have hn362 : ¬ c1 v1 (node v0 (node v1 v1)) := by
          intro h
          obtain ⟨p2574, p2575, p2576, p2577, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn363 : ¬ c2 v1 (node v0 (node v1 v1)) := by
          intro h
          obtain ⟨p2578, p2579, p2580, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn364 : ¬ c3 v1 (node v0 (node v1 v1)) := by
          intro h
          obtain ⟨p2581, p2582, p2583, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn365 : ¬ c4 v1 (node v0 (node v1 v1)) := by
          intro h
          obtain ⟨p2584, p2585, p2586, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn362 hn363 hn364 hn365]
        show v0 = (op v1 (op (node (node p2522 (node p2523 (node v0 (node p2523 p2523)))) v0) (node v1 (node v0 (node v1 v1)))))
        have hn366 : ¬ c1 (node (node p2522 (node p2523 (node v0 (node p2523 p2523)))) v0) (node v1 (node v0 (node v1 v1))) := by
          intro h
          obtain ⟨p2587, p2588, p2589, p2590, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn367 : ¬ c2 (node (node p2522 (node p2523 (node v0 (node p2523 p2523)))) v0) (node v1 (node v0 (node v1 v1))) := by
          intro h
          obtain ⟨p2591, p2592, p2593, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn368 : ¬ c3 (node (node p2522 (node p2523 (node v0 (node p2523 p2523)))) v0) (node v1 (node v0 (node v1 v1))) := by
          intro h
          obtain ⟨p2594, p2595, p2596, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn369 : ¬ c4 (node (node p2522 (node p2523 (node v0 (node p2523 p2523)))) v0) (node v1 (node v0 (node v1 v1))) := by
          intro h
          obtain ⟨p2597, p2598, p2599, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn366 hn367 hn368 hn369]
        show v0 = (op v1 (node (node (node p2522 (node p2523 (node v0 (node p2523 p2523)))) v0) (node v1 (node v0 (node v1 v1)))))
        have hn370 : ¬ c1 v1 (node (node (node p2522 (node p2523 (node v0 (node p2523 p2523)))) v0) (node v1 (node v0 (node v1 v1)))) := by
          intro h
          obtain ⟨p2600, p2601, p2602, p2603, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hy371 : c2 v1 (node (node (node p2522 (node p2523 (node v0 (node p2523 p2523)))) v0) (node v1 (node v0 (node v1 v1)))) := c2_intro v1 (node p2522 (node p2523 (node v0 (node p2523 p2523)))) v0
        rw [op_c2 hn370 hy371]
        show v0 = v0
        rfl
      · by_cases hm372 : c2 v1 (node v0 v2)
        · obtain ⟨p2607, p2608, p2609, ea372, eb372⟩ := c2_elim hm372
          have e372_0 : (node p2608 p2609) = v0 := by grind
          subst e372_0
          have e372_1 : (node v1 (node p2609 (node v1 v1))) = v2 := by grind
          subst e372_1
          have e372_2 : v1 = p2607 := by grind
          subst e372_2
          rw [op_c2 hm349 hm372]
          show (node p2608 p2609) = (op v1 (op (op p2609 (node p2608 p2609)) (op v1 (op (node p2608 p2609) (op v1 v1)))))
          have hn373 : ¬ c1 p2609 (node p2608 p2609) := by
            intro h
            obtain ⟨p2624, p2625, p2626, p2627, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn374 : ¬ c2 p2609 (node p2608 p2609) := by
            intro h
            obtain ⟨p2628, p2629, p2630, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn375 : ¬ c3 p2609 (node p2608 p2609) := by
            intro h
            obtain ⟨p2631, p2632, p2633, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn376 : ¬ c4 p2609 (node p2608 p2609) := by
            intro h
            obtain ⟨p2634, p2635, p2636, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn373 hn374 hn375 hn376]
          show (node p2608 p2609) = (op v1 (op (node p2609 (node p2608 p2609)) (op v1 (op (node p2608 p2609) (op v1 v1)))))
          have hn377 : ¬ c1 v1 v1 := by
            intro h
            obtain ⟨p2637, p2638, p2639, p2640, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn378 : ¬ c2 v1 v1 := by
            intro h
            obtain ⟨p2641, p2642, p2643, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn379 : ¬ c3 v1 v1 := by
            intro h
            obtain ⟨p2644, p2645, p2646, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn380 : ¬ c4 v1 v1 := by
            intro h
            obtain ⟨p2647, p2648, p2649, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn377 hn378 hn379 hn380]
          show (node p2608 p2609) = (op v1 (op (node p2609 (node p2608 p2609)) (op v1 (op (node p2608 p2609) (node v1 v1)))))
          have hn381 : ¬ c1 (node p2608 p2609) (node v1 v1) := by
            intro h
            obtain ⟨p2650, p2651, p2652, p2653, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn382 : ¬ c2 (node p2608 p2609) (node v1 v1) := by
            intro h
            obtain ⟨p2654, p2655, p2656, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn383 : ¬ c3 (node p2608 p2609) (node v1 v1) := by
            intro h
            obtain ⟨p2657, p2658, p2659, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn384 : ¬ c4 (node p2608 p2609) (node v1 v1) := by
            intro h
            obtain ⟨p2660, p2661, p2662, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn381 hn382 hn383 hn384]
          show (node p2608 p2609) = (op v1 (op (node p2609 (node p2608 p2609)) (op v1 (node (node p2608 p2609) (node v1 v1)))))
          have hn385 : ¬ c1 v1 (node (node p2608 p2609) (node v1 v1)) := by
            intro h
            obtain ⟨p2663, p2664, p2665, p2666, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn386 : ¬ c2 v1 (node (node p2608 p2609) (node v1 v1)) := by
            intro h
            obtain ⟨p2667, p2668, p2669, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn387 : ¬ c3 v1 (node (node p2608 p2609) (node v1 v1)) := by
            intro h
            obtain ⟨p2670, p2671, p2672, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn388 : ¬ c4 v1 (node (node p2608 p2609) (node v1 v1)) := by
            intro h
            obtain ⟨p2673, p2674, p2675, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn385 hn386 hn387 hn388]
          show (node p2608 p2609) = (op v1 (op (node p2609 (node p2608 p2609)) (node v1 (node (node p2608 p2609) (node v1 v1)))))
          have hn389 : ¬ c1 (node p2609 (node p2608 p2609)) (node v1 (node (node p2608 p2609) (node v1 v1))) := by
            intro h
            obtain ⟨p2676, p2677, p2678, p2679, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn390 : ¬ c2 (node p2609 (node p2608 p2609)) (node v1 (node (node p2608 p2609) (node v1 v1))) := by
            intro h
            obtain ⟨p2680, p2681, p2682, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn391 : ¬ c3 (node p2609 (node p2608 p2609)) (node v1 (node (node p2608 p2609) (node v1 v1))) := by
            intro h
            obtain ⟨p2683, p2684, p2685, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn392 : ¬ c4 (node p2609 (node p2608 p2609)) (node v1 (node (node p2608 p2609) (node v1 v1))) := by
            intro h
            obtain ⟨p2686, p2687, p2688, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn389 hn390 hn391 hn392]
          show (node p2608 p2609) = (op v1 (node (node p2609 (node p2608 p2609)) (node v1 (node (node p2608 p2609) (node v1 v1)))))
          have hn393 : ¬ c1 v1 (node (node p2609 (node p2608 p2609)) (node v1 (node (node p2608 p2609) (node v1 v1)))) := by
            intro h
            obtain ⟨p2689, p2690, p2691, p2692, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hy394 : c2 v1 (node (node p2609 (node p2608 p2609)) (node v1 (node (node p2608 p2609) (node v1 v1)))) := c2_intro v1 p2609 (node p2608 p2609)
          rw [op_c2 hn393 hy394]
          show (node p2608 p2609) = (node p2608 p2609)
          rfl
        · have hn395 : ¬ c3 v1 (node v0 v2) := by
            intro h
            obtain ⟨p2696, p2697, p2698, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            have w := c2_intro v1 (node v1 p2697) p2698
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn396 : ¬ c4 v1 (node v0 v2) := by
            intro h
            obtain ⟨p2713, p2714, p2715, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            have w := c2_intro v1 (node v1 (node p2714 p2715)) p2714
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hm349 hm372 hn395 hn396]
          show v0 = (op v1 (op (op (node v1 (node v0 v2)) v0) (op v1 (op v0 (op v1 v1)))))
          have hn397 : ¬ c1 (node v1 (node v0 v2)) v0 := by
            intro h
            obtain ⟨p2730, p2731, p2732, p2733, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn398 : ¬ c2 (node v1 (node v0 v2)) v0 := by
            intro h
            obtain ⟨p2734, p2735, p2736, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn399 : ¬ c3 (node v1 (node v0 v2)) v0 := by
            intro h
            obtain ⟨p2737, p2738, p2739, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn400 : ¬ c4 (node v1 (node v0 v2)) v0 := by
            intro h
            obtain ⟨p2740, p2741, p2742, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn397 hn398 hn399 hn400]
          show v0 = (op v1 (op (node (node v1 (node v0 v2)) v0) (op v1 (op v0 (op v1 v1)))))
          have hn401 : ¬ c1 v1 v1 := by
            intro h
            obtain ⟨p2743, p2744, p2745, p2746, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn402 : ¬ c2 v1 v1 := by
            intro h
            obtain ⟨p2747, p2748, p2749, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn403 : ¬ c3 v1 v1 := by
            intro h
            obtain ⟨p2750, p2751, p2752, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn404 : ¬ c4 v1 v1 := by
            intro h
            obtain ⟨p2753, p2754, p2755, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn401 hn402 hn403 hn404]
          show v0 = (op v1 (op (node (node v1 (node v0 v2)) v0) (op v1 (op v0 (node v1 v1)))))
          have hn405 : ¬ c1 v0 (node v1 v1) := by
            intro h
            obtain ⟨p2756, p2757, p2758, p2759, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn406 : ¬ c2 v0 (node v1 v1) := by
            intro h
            obtain ⟨p2760, p2761, p2762, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn407 : ¬ c3 v0 (node v1 v1) := by
            intro h
            obtain ⟨p2763, p2764, p2765, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn408 : ¬ c4 v0 (node v1 v1) := by
            intro h
            obtain ⟨p2766, p2767, p2768, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn405 hn406 hn407 hn408]
          show v0 = (op v1 (op (node (node v1 (node v0 v2)) v0) (op v1 (node v0 (node v1 v1)))))
          have hn409 : ¬ c1 v1 (node v0 (node v1 v1)) := by
            intro h
            obtain ⟨p2769, p2770, p2771, p2772, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn410 : ¬ c2 v1 (node v0 (node v1 v1)) := by
            intro h
            obtain ⟨p2773, p2774, p2775, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn411 : ¬ c3 v1 (node v0 (node v1 v1)) := by
            intro h
            obtain ⟨p2776, p2777, p2778, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn412 : ¬ c4 v1 (node v0 (node v1 v1)) := by
            intro h
            obtain ⟨p2779, p2780, p2781, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn409 hn410 hn411 hn412]
          show v0 = (op v1 (op (node (node v1 (node v0 v2)) v0) (node v1 (node v0 (node v1 v1)))))
          have hn413 : ¬ c1 (node (node v1 (node v0 v2)) v0) (node v1 (node v0 (node v1 v1))) := by
            intro h
            obtain ⟨p2782, p2783, p2784, p2785, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn414 : ¬ c2 (node (node v1 (node v0 v2)) v0) (node v1 (node v0 (node v1 v1))) := by
            intro h
            obtain ⟨p2786, p2787, p2788, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn415 : ¬ c3 (node (node v1 (node v0 v2)) v0) (node v1 (node v0 (node v1 v1))) := by
            intro h
            obtain ⟨p2789, p2790, p2791, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn416 : ¬ c4 (node (node v1 (node v0 v2)) v0) (node v1 (node v0 (node v1 v1))) := by
            intro h
            obtain ⟨p2792, p2793, p2794, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn413 hn414 hn415 hn416]
          show v0 = (op v1 (node (node (node v1 (node v0 v2)) v0) (node v1 (node v0 (node v1 v1)))))
          have hn417 : ¬ c1 v1 (node (node (node v1 (node v0 v2)) v0) (node v1 (node v0 (node v1 v1)))) := by
            intro h
            obtain ⟨p2795, p2796, p2797, p2798, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hy418 : c2 v1 (node (node (node v1 (node v0 v2)) v0) (node v1 (node v0 (node v1 v1)))) := c2_intro v1 (node v1 (node v0 v2)) v0
          rw [op_c2 hn417 hy418]
          show v0 = v0
          rfl

end MDLab.TermModel.Ad6f94102aa

#print axioms MDLab.TermModel.Ad6f94102aa.law
