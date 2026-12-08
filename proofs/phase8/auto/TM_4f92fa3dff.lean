/-!
# A term model for  x = y*(((z*w)*x)*(y*(x*(y*y))))  (3 rules)

Written by p8/leanmodel9.py from the exact completion (p8/kb9.py) of the law.  Carrier: all binary trees;
product: the first rule whose left side the pair matches, else the node.  Core Lean 4, no imports.
-/

namespace MDLab.TermModel.A4f92fa3dff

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

/-- rule 3:  X0 * (node (node (node X1 X2) X3) (node X0 (node X3 (node X0 X0))))  ->  X3 -/
def c3 (a b : Tr) : Prop := b = (node (node (node (l (l (l b))) (r (l (l b)))) (r (l b))) (node a (node (r (l b)) (node a a))))

instance (a b : Tr) : Decidable (c3 a b) := by unfold c3; exact inferInstance

theorem c3_elim {a b : Tr} (h : c3 a b) : ∃ X0 X1 X2 X3, a = X0 ∧ b = (node (node (node X1 X2) X3) (node X0 (node X3 (node X0 X0)))) :=
  ⟨a, (l (l (l b))), (r (l (l b))), (r (l b)), rfl, h⟩

theorem c3_intro (X0 X1 X2 X3 : Tr) : c3 X0 (node (node (node X1 X2) X3) (node X0 (node X3 (node X0 X0)))) := by
  simp [c3, l, r]

def op (a b : Tr) : Tr := if c1 a b then (node (l (l (r (r b)))) (node (l (r (l (r (r b))))) (node (l b) (node (l (r (l (r (r b))))) (l (r (l (r (r b))))))))) else if c2 a b then (r (l b)) else if c3 a b then (r (l b)) else node a b

theorem op_free {a b : Tr} (h1 : ¬ c1 a b) (h2 : ¬ c2 a b) (h3 : ¬ c3 a b) : op a b = node a b := by
  simp [op, h1, h2, h3]

theorem op_c1 {a b : Tr} (h1 : c1 a b) : op a b = (node (l (l (r (r b)))) (node (l (r (l (r (r b))))) (node (l b) (node (l (r (l (r (r b))))) (l (r (l (r (r b))))))))) := by
  simp [op, h1]

theorem op_c2 {a b : Tr} (h1 : ¬ c1 a b) (h2 : c2 a b) : op a b = (r (l b)) := by
  simp [op, h1, h2]

theorem op_c3 {a b : Tr} (h1 : ¬ c1 a b) (h2 : ¬ c2 a b) (h3 : c3 a b) : op a b = (r (l b)) := by
  simp [op, h1, h2, h3]

theorem law (v0 v1 v2 v3 : Tr) : v0 = (op v1 (op (op (op v2 v3) v0) (op v1 (op v0 (op v1 v1))))) := by
  by_cases hm1 : c1 v2 v3
  · obtain ⟨p1000, p1001, p1002, p1003, ea1, eb1⟩ := c1_elim hm1
    have e1_0 : (node p1001 (node v2 (node (node p1002 (node p1003 (node p1001 (node p1003 p1003)))) (node v2 v2)))) = v3 := by grind
    subst e1_0
    have e1_1 : v2 = p1000 := by grind
    subst e1_1
    rw [op_c1 hm1]
    show v0 = (op v1 (op (op (node p1002 (node p1003 (node p1001 (node p1003 p1003)))) v0) (op v1 (op v0 (op v1 v1)))))
    by_cases hm2 : c1 (node p1002 (node p1003 (node p1001 (node p1003 p1003)))) v0
    · obtain ⟨p1008, p1009, p1010, p1011, ea2, eb2⟩ := c1_elim hm2
      have e2_0 : (node p1009 (node (node p1002 (node p1003 (node p1001 (node p1003 p1003)))) (node (node p1010 (node p1011 (node p1009 (node p1011 p1011)))) (node (node p1002 (node p1003 (node p1001 (node p1003 p1003)))) (node p1002 (node p1003 (node p1001 (node p1003 p1003)))))))) = v0 := by grind
      subst e2_0
      have e2_1 : (node p1002 (node p1003 (node p1001 (node p1003 p1003)))) = p1008 := by grind
      subst e2_1
      rw [op_c1 hm2]
      show (node p1009 (node (node p1002 (node p1003 (node p1001 (node p1003 p1003)))) (node (node p1010 (node p1011 (node p1009 (node p1011 p1011)))) (node (node p1002 (node p1003 (node p1001 (node p1003 p1003)))) (node p1002 (node p1003 (node p1001 (node p1003 p1003)))))))) = (op v1 (op (node p1010 (node p1011 (node p1009 (node p1011 p1011)))) (op v1 (op (node p1009 (node (node p1002 (node p1003 (node p1001 (node p1003 p1003)))) (node (node p1010 (node p1011 (node p1009 (node p1011 p1011)))) (node (node p1002 (node p1003 (node p1001 (node p1003 p1003)))) (node p1002 (node p1003 (node p1001 (node p1003 p1003)))))))) (op v1 v1)))))
      have hn3 : ¬ c1 v1 v1 := by
        intro h
        obtain ⟨p1016, p1017, p1018, p1019, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn4 : ¬ c2 v1 v1 := by
        intro h
        obtain ⟨p1020, p1021, p1022, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn5 : ¬ c3 v1 v1 := by
        intro h
        obtain ⟨p1023, p1024, p1025, p1026, ea, eb⟩ := c3_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      rw [op_free hn3 hn4 hn5]
      show (node p1009 (node (node p1002 (node p1003 (node p1001 (node p1003 p1003)))) (node (node p1010 (node p1011 (node p1009 (node p1011 p1011)))) (node (node p1002 (node p1003 (node p1001 (node p1003 p1003)))) (node p1002 (node p1003 (node p1001 (node p1003 p1003)))))))) = (op v1 (op (node p1010 (node p1011 (node p1009 (node p1011 p1011)))) (op v1 (op (node p1009 (node (node p1002 (node p1003 (node p1001 (node p1003 p1003)))) (node (node p1010 (node p1011 (node p1009 (node p1011 p1011)))) (node (node p1002 (node p1003 (node p1001 (node p1003 p1003)))) (node p1002 (node p1003 (node p1001 (node p1003 p1003)))))))) (node v1 v1)))))
      have hn6 : ¬ c1 (node p1009 (node (node p1002 (node p1003 (node p1001 (node p1003 p1003)))) (node (node p1010 (node p1011 (node p1009 (node p1011 p1011)))) (node (node p1002 (node p1003 (node p1001 (node p1003 p1003)))) (node p1002 (node p1003 (node p1001 (node p1003 p1003)))))))) (node v1 v1) := by
        intro h
        obtain ⟨p1027, p1028, p1029, p1030, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn7 : ¬ c2 (node p1009 (node (node p1002 (node p1003 (node p1001 (node p1003 p1003)))) (node (node p1010 (node p1011 (node p1009 (node p1011 p1011)))) (node (node p1002 (node p1003 (node p1001 (node p1003 p1003)))) (node p1002 (node p1003 (node p1001 (node p1003 p1003)))))))) (node v1 v1) := by
        intro h
        obtain ⟨p1031, p1032, p1033, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn8 : ¬ c3 (node p1009 (node (node p1002 (node p1003 (node p1001 (node p1003 p1003)))) (node (node p1010 (node p1011 (node p1009 (node p1011 p1011)))) (node (node p1002 (node p1003 (node p1001 (node p1003 p1003)))) (node p1002 (node p1003 (node p1001 (node p1003 p1003)))))))) (node v1 v1) := by
        intro h
        obtain ⟨p1034, p1035, p1036, p1037, ea, eb⟩ := c3_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      rw [op_free hn6 hn7 hn8]
      show (node p1009 (node (node p1002 (node p1003 (node p1001 (node p1003 p1003)))) (node (node p1010 (node p1011 (node p1009 (node p1011 p1011)))) (node (node p1002 (node p1003 (node p1001 (node p1003 p1003)))) (node p1002 (node p1003 (node p1001 (node p1003 p1003)))))))) = (op v1 (op (node p1010 (node p1011 (node p1009 (node p1011 p1011)))) (op v1 (node (node p1009 (node (node p1002 (node p1003 (node p1001 (node p1003 p1003)))) (node (node p1010 (node p1011 (node p1009 (node p1011 p1011)))) (node (node p1002 (node p1003 (node p1001 (node p1003 p1003)))) (node p1002 (node p1003 (node p1001 (node p1003 p1003)))))))) (node v1 v1)))))
      have hn9 : ¬ c1 v1 (node (node p1009 (node (node p1002 (node p1003 (node p1001 (node p1003 p1003)))) (node (node p1010 (node p1011 (node p1009 (node p1011 p1011)))) (node (node p1002 (node p1003 (node p1001 (node p1003 p1003)))) (node p1002 (node p1003 (node p1001 (node p1003 p1003)))))))) (node v1 v1)) := by
        intro h
        obtain ⟨p1038, p1039, p1040, p1041, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn10 : ¬ c2 v1 (node (node p1009 (node (node p1002 (node p1003 (node p1001 (node p1003 p1003)))) (node (node p1010 (node p1011 (node p1009 (node p1011 p1011)))) (node (node p1002 (node p1003 (node p1001 (node p1003 p1003)))) (node p1002 (node p1003 (node p1001 (node p1003 p1003)))))))) (node v1 v1)) := by
        intro h
        obtain ⟨p1042, p1043, p1044, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn11 : ¬ c3 v1 (node (node p1009 (node (node p1002 (node p1003 (node p1001 (node p1003 p1003)))) (node (node p1010 (node p1011 (node p1009 (node p1011 p1011)))) (node (node p1002 (node p1003 (node p1001 (node p1003 p1003)))) (node p1002 (node p1003 (node p1001 (node p1003 p1003)))))))) (node v1 v1)) := by
        intro h
        obtain ⟨p1045, p1046, p1047, p1048, ea, eb⟩ := c3_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      rw [op_free hn9 hn10 hn11]
      show (node p1009 (node (node p1002 (node p1003 (node p1001 (node p1003 p1003)))) (node (node p1010 (node p1011 (node p1009 (node p1011 p1011)))) (node (node p1002 (node p1003 (node p1001 (node p1003 p1003)))) (node p1002 (node p1003 (node p1001 (node p1003 p1003)))))))) = (op v1 (op (node p1010 (node p1011 (node p1009 (node p1011 p1011)))) (node v1 (node (node p1009 (node (node p1002 (node p1003 (node p1001 (node p1003 p1003)))) (node (node p1010 (node p1011 (node p1009 (node p1011 p1011)))) (node (node p1002 (node p1003 (node p1001 (node p1003 p1003)))) (node p1002 (node p1003 (node p1001 (node p1003 p1003)))))))) (node v1 v1)))))
      have hn12 : ¬ c1 (node p1010 (node p1011 (node p1009 (node p1011 p1011)))) (node v1 (node (node p1009 (node (node p1002 (node p1003 (node p1001 (node p1003 p1003)))) (node (node p1010 (node p1011 (node p1009 (node p1011 p1011)))) (node (node p1002 (node p1003 (node p1001 (node p1003 p1003)))) (node p1002 (node p1003 (node p1001 (node p1003 p1003)))))))) (node v1 v1))) := by
        intro h
        obtain ⟨p1049, p1050, p1051, p1052, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn13 : ¬ c2 (node p1010 (node p1011 (node p1009 (node p1011 p1011)))) (node v1 (node (node p1009 (node (node p1002 (node p1003 (node p1001 (node p1003 p1003)))) (node (node p1010 (node p1011 (node p1009 (node p1011 p1011)))) (node (node p1002 (node p1003 (node p1001 (node p1003 p1003)))) (node p1002 (node p1003 (node p1001 (node p1003 p1003)))))))) (node v1 v1))) := by
        intro h
        obtain ⟨p1053, p1054, p1055, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn14 : ¬ c3 (node p1010 (node p1011 (node p1009 (node p1011 p1011)))) (node v1 (node (node p1009 (node (node p1002 (node p1003 (node p1001 (node p1003 p1003)))) (node (node p1010 (node p1011 (node p1009 (node p1011 p1011)))) (node (node p1002 (node p1003 (node p1001 (node p1003 p1003)))) (node p1002 (node p1003 (node p1001 (node p1003 p1003)))))))) (node v1 v1))) := by
        intro h
        obtain ⟨p1056, p1057, p1058, p1059, ea, eb⟩ := c3_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      rw [op_free hn12 hn13 hn14]
      show (node p1009 (node (node p1002 (node p1003 (node p1001 (node p1003 p1003)))) (node (node p1010 (node p1011 (node p1009 (node p1011 p1011)))) (node (node p1002 (node p1003 (node p1001 (node p1003 p1003)))) (node p1002 (node p1003 (node p1001 (node p1003 p1003)))))))) = (op v1 (node (node p1010 (node p1011 (node p1009 (node p1011 p1011)))) (node v1 (node (node p1009 (node (node p1002 (node p1003 (node p1001 (node p1003 p1003)))) (node (node p1010 (node p1011 (node p1009 (node p1011 p1011)))) (node (node p1002 (node p1003 (node p1001 (node p1003 p1003)))) (node p1002 (node p1003 (node p1001 (node p1003 p1003)))))))) (node v1 v1)))))
      have hy15 : c1 v1 (node (node p1010 (node p1011 (node p1009 (node p1011 p1011)))) (node v1 (node (node p1009 (node (node p1002 (node p1003 (node p1001 (node p1003 p1003)))) (node (node p1010 (node p1011 (node p1009 (node p1011 p1011)))) (node (node p1002 (node p1003 (node p1001 (node p1003 p1003)))) (node p1002 (node p1003 (node p1001 (node p1003 p1003)))))))) (node v1 v1)))) := c1_intro v1 (node p1010 (node p1011 (node p1009 (node p1011 p1011)))) p1009 (node p1002 (node p1003 (node p1001 (node p1003 p1003))))
      rw [op_c1 hy15]
      show (node p1009 (node (node p1002 (node p1003 (node p1001 (node p1003 p1003)))) (node (node p1010 (node p1011 (node p1009 (node p1011 p1011)))) (node (node p1002 (node p1003 (node p1001 (node p1003 p1003)))) (node p1002 (node p1003 (node p1001 (node p1003 p1003)))))))) = (node p1009 (node (node p1002 (node p1003 (node p1001 (node p1003 p1003)))) (node (node p1010 (node p1011 (node p1009 (node p1011 p1011)))) (node (node p1002 (node p1003 (node p1001 (node p1003 p1003)))) (node p1002 (node p1003 (node p1001 (node p1003 p1003))))))))
      rfl
    · by_cases hm16 : c2 (node p1002 (node p1003 (node p1001 (node p1003 p1003)))) v0
      · obtain ⟨p1064, p1065, p1066, ea16, eb16⟩ := c2_elim hm16
        have e16_0 : (node (node p1065 p1066) (node (node p1002 (node p1003 (node p1001 (node p1003 p1003)))) (node p1066 (node (node p1002 (node p1003 (node p1001 (node p1003 p1003)))) (node p1002 (node p1003 (node p1001 (node p1003 p1003)))))))) = v0 := by grind
        subst e16_0
        have e16_1 : (node p1002 (node p1003 (node p1001 (node p1003 p1003)))) = p1064 := by grind
        subst e16_1
        rw [op_c2 hm2 hm16]
        show (node (node p1065 p1066) (node (node p1002 (node p1003 (node p1001 (node p1003 p1003)))) (node p1066 (node (node p1002 (node p1003 (node p1001 (node p1003 p1003)))) (node p1002 (node p1003 (node p1001 (node p1003 p1003)))))))) = (op v1 (op p1066 (op v1 (op (node (node p1065 p1066) (node (node p1002 (node p1003 (node p1001 (node p1003 p1003)))) (node p1066 (node (node p1002 (node p1003 (node p1001 (node p1003 p1003)))) (node p1002 (node p1003 (node p1001 (node p1003 p1003)))))))) (op v1 v1)))))
        have hn17 : ¬ c1 v1 v1 := by
          intro h
          obtain ⟨p1074, p1075, p1076, p1077, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn18 : ¬ c2 v1 v1 := by
          intro h
          obtain ⟨p1078, p1079, p1080, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn19 : ¬ c3 v1 v1 := by
          intro h
          obtain ⟨p1081, p1082, p1083, p1084, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn17 hn18 hn19]
        show (node (node p1065 p1066) (node (node p1002 (node p1003 (node p1001 (node p1003 p1003)))) (node p1066 (node (node p1002 (node p1003 (node p1001 (node p1003 p1003)))) (node p1002 (node p1003 (node p1001 (node p1003 p1003)))))))) = (op v1 (op p1066 (op v1 (op (node (node p1065 p1066) (node (node p1002 (node p1003 (node p1001 (node p1003 p1003)))) (node p1066 (node (node p1002 (node p1003 (node p1001 (node p1003 p1003)))) (node p1002 (node p1003 (node p1001 (node p1003 p1003)))))))) (node v1 v1)))))
        have hn20 : ¬ c1 (node (node p1065 p1066) (node (node p1002 (node p1003 (node p1001 (node p1003 p1003)))) (node p1066 (node (node p1002 (node p1003 (node p1001 (node p1003 p1003)))) (node p1002 (node p1003 (node p1001 (node p1003 p1003)))))))) (node v1 v1) := by
          intro h
          obtain ⟨p1085, p1086, p1087, p1088, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn21 : ¬ c2 (node (node p1065 p1066) (node (node p1002 (node p1003 (node p1001 (node p1003 p1003)))) (node p1066 (node (node p1002 (node p1003 (node p1001 (node p1003 p1003)))) (node p1002 (node p1003 (node p1001 (node p1003 p1003)))))))) (node v1 v1) := by
          intro h
          obtain ⟨p1089, p1090, p1091, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn22 : ¬ c3 (node (node p1065 p1066) (node (node p1002 (node p1003 (node p1001 (node p1003 p1003)))) (node p1066 (node (node p1002 (node p1003 (node p1001 (node p1003 p1003)))) (node p1002 (node p1003 (node p1001 (node p1003 p1003)))))))) (node v1 v1) := by
          intro h
          obtain ⟨p1092, p1093, p1094, p1095, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn20 hn21 hn22]
        show (node (node p1065 p1066) (node (node p1002 (node p1003 (node p1001 (node p1003 p1003)))) (node p1066 (node (node p1002 (node p1003 (node p1001 (node p1003 p1003)))) (node p1002 (node p1003 (node p1001 (node p1003 p1003)))))))) = (op v1 (op p1066 (op v1 (node (node (node p1065 p1066) (node (node p1002 (node p1003 (node p1001 (node p1003 p1003)))) (node p1066 (node (node p1002 (node p1003 (node p1001 (node p1003 p1003)))) (node p1002 (node p1003 (node p1001 (node p1003 p1003)))))))) (node v1 v1)))))
        have hn23 : ¬ c1 v1 (node (node (node p1065 p1066) (node (node p1002 (node p1003 (node p1001 (node p1003 p1003)))) (node p1066 (node (node p1002 (node p1003 (node p1001 (node p1003 p1003)))) (node p1002 (node p1003 (node p1001 (node p1003 p1003)))))))) (node v1 v1)) := by
          intro h
          obtain ⟨p1096, p1097, p1098, p1099, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn24 : ¬ c2 v1 (node (node (node p1065 p1066) (node (node p1002 (node p1003 (node p1001 (node p1003 p1003)))) (node p1066 (node (node p1002 (node p1003 (node p1001 (node p1003 p1003)))) (node p1002 (node p1003 (node p1001 (node p1003 p1003)))))))) (node v1 v1)) := by
          intro h
          obtain ⟨p1100, p1101, p1102, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn25 : ¬ c3 v1 (node (node (node p1065 p1066) (node (node p1002 (node p1003 (node p1001 (node p1003 p1003)))) (node p1066 (node (node p1002 (node p1003 (node p1001 (node p1003 p1003)))) (node p1002 (node p1003 (node p1001 (node p1003 p1003)))))))) (node v1 v1)) := by
          intro h
          obtain ⟨p1103, p1104, p1105, p1106, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn23 hn24 hn25]
        show (node (node p1065 p1066) (node (node p1002 (node p1003 (node p1001 (node p1003 p1003)))) (node p1066 (node (node p1002 (node p1003 (node p1001 (node p1003 p1003)))) (node p1002 (node p1003 (node p1001 (node p1003 p1003)))))))) = (op v1 (op p1066 (node v1 (node (node (node p1065 p1066) (node (node p1002 (node p1003 (node p1001 (node p1003 p1003)))) (node p1066 (node (node p1002 (node p1003 (node p1001 (node p1003 p1003)))) (node p1002 (node p1003 (node p1001 (node p1003 p1003)))))))) (node v1 v1)))))
        have hn26 : ¬ c1 p1066 (node v1 (node (node (node p1065 p1066) (node (node p1002 (node p1003 (node p1001 (node p1003 p1003)))) (node p1066 (node (node p1002 (node p1003 (node p1001 (node p1003 p1003)))) (node p1002 (node p1003 (node p1001 (node p1003 p1003)))))))) (node v1 v1))) := by
          intro h
          obtain ⟨p1107, p1108, p1109, p1110, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn27 : ¬ c2 p1066 (node v1 (node (node (node p1065 p1066) (node (node p1002 (node p1003 (node p1001 (node p1003 p1003)))) (node p1066 (node (node p1002 (node p1003 (node p1001 (node p1003 p1003)))) (node p1002 (node p1003 (node p1001 (node p1003 p1003)))))))) (node v1 v1))) := by
          intro h
          obtain ⟨p1111, p1112, p1113, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn28 : ¬ c3 p1066 (node v1 (node (node (node p1065 p1066) (node (node p1002 (node p1003 (node p1001 (node p1003 p1003)))) (node p1066 (node (node p1002 (node p1003 (node p1001 (node p1003 p1003)))) (node p1002 (node p1003 (node p1001 (node p1003 p1003)))))))) (node v1 v1))) := by
          intro h
          obtain ⟨p1114, p1115, p1116, p1117, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn26 hn27 hn28]
        show (node (node p1065 p1066) (node (node p1002 (node p1003 (node p1001 (node p1003 p1003)))) (node p1066 (node (node p1002 (node p1003 (node p1001 (node p1003 p1003)))) (node p1002 (node p1003 (node p1001 (node p1003 p1003)))))))) = (op v1 (node p1066 (node v1 (node (node (node p1065 p1066) (node (node p1002 (node p1003 (node p1001 (node p1003 p1003)))) (node p1066 (node (node p1002 (node p1003 (node p1001 (node p1003 p1003)))) (node p1002 (node p1003 (node p1001 (node p1003 p1003)))))))) (node v1 v1)))))
        have hy29 : c1 v1 (node p1066 (node v1 (node (node (node p1065 p1066) (node (node p1002 (node p1003 (node p1001 (node p1003 p1003)))) (node p1066 (node (node p1002 (node p1003 (node p1001 (node p1003 p1003)))) (node p1002 (node p1003 (node p1001 (node p1003 p1003)))))))) (node v1 v1)))) := c1_intro v1 p1066 (node p1065 p1066) (node p1002 (node p1003 (node p1001 (node p1003 p1003))))
        rw [op_c1 hy29]
        show (node (node p1065 p1066) (node (node p1002 (node p1003 (node p1001 (node p1003 p1003)))) (node p1066 (node (node p1002 (node p1003 (node p1001 (node p1003 p1003)))) (node p1002 (node p1003 (node p1001 (node p1003 p1003)))))))) = (node (node p1065 p1066) (node (node p1002 (node p1003 (node p1001 (node p1003 p1003)))) (node p1066 (node (node p1002 (node p1003 (node p1001 (node p1003 p1003)))) (node p1002 (node p1003 (node p1001 (node p1003 p1003))))))))
        rfl
      · have hn30 : ¬ c3 (node p1002 (node p1003 (node p1001 (node p1003 p1003)))) v0 := by
          intro h
          obtain ⟨p1122, p1123, p1124, p1125, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          have w := c2_intro (node p1002 (node p1003 (node p1001 (node p1003 p1003)))) (node p1123 p1124) p1125
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hm2 hm16 hn30]
        show v0 = (op v1 (op (node (node p1002 (node p1003 (node p1001 (node p1003 p1003)))) v0) (op v1 (op v0 (op v1 v1)))))
        have hn31 : ¬ c1 v1 v1 := by
          intro h
          obtain ⟨p1133, p1134, p1135, p1136, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn32 : ¬ c2 v1 v1 := by
          intro h
          obtain ⟨p1137, p1138, p1139, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn33 : ¬ c3 v1 v1 := by
          intro h
          obtain ⟨p1140, p1141, p1142, p1143, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn31 hn32 hn33]
        show v0 = (op v1 (op (node (node p1002 (node p1003 (node p1001 (node p1003 p1003)))) v0) (op v1 (op v0 (node v1 v1)))))
        have hn34 : ¬ c1 v0 (node v1 v1) := by
          intro h
          obtain ⟨p1144, p1145, p1146, p1147, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn35 : ¬ c2 v0 (node v1 v1) := by
          intro h
          obtain ⟨p1148, p1149, p1150, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn36 : ¬ c3 v0 (node v1 v1) := by
          intro h
          obtain ⟨p1151, p1152, p1153, p1154, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn34 hn35 hn36]
        show v0 = (op v1 (op (node (node p1002 (node p1003 (node p1001 (node p1003 p1003)))) v0) (op v1 (node v0 (node v1 v1)))))
        have hn37 : ¬ c1 v1 (node v0 (node v1 v1)) := by
          intro h
          obtain ⟨p1155, p1156, p1157, p1158, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn38 : ¬ c2 v1 (node v0 (node v1 v1)) := by
          intro h
          obtain ⟨p1159, p1160, p1161, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn39 : ¬ c3 v1 (node v0 (node v1 v1)) := by
          intro h
          obtain ⟨p1162, p1163, p1164, p1165, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn37 hn38 hn39]
        show v0 = (op v1 (op (node (node p1002 (node p1003 (node p1001 (node p1003 p1003)))) v0) (node v1 (node v0 (node v1 v1)))))
        have hn40 : ¬ c1 (node (node p1002 (node p1003 (node p1001 (node p1003 p1003)))) v0) (node v1 (node v0 (node v1 v1))) := by
          intro h
          obtain ⟨p1166, p1167, p1168, p1169, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn41 : ¬ c2 (node (node p1002 (node p1003 (node p1001 (node p1003 p1003)))) v0) (node v1 (node v0 (node v1 v1))) := by
          intro h
          obtain ⟨p1170, p1171, p1172, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn42 : ¬ c3 (node (node p1002 (node p1003 (node p1001 (node p1003 p1003)))) v0) (node v1 (node v0 (node v1 v1))) := by
          intro h
          obtain ⟨p1173, p1174, p1175, p1176, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn40 hn41 hn42]
        show v0 = (op v1 (node (node (node p1002 (node p1003 (node p1001 (node p1003 p1003)))) v0) (node v1 (node v0 (node v1 v1)))))
        have hn43 : ¬ c1 v1 (node (node (node p1002 (node p1003 (node p1001 (node p1003 p1003)))) v0) (node v1 (node v0 (node v1 v1)))) := by
          intro h
          obtain ⟨p1177, p1178, p1179, p1180, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hy44 : c2 v1 (node (node (node p1002 (node p1003 (node p1001 (node p1003 p1003)))) v0) (node v1 (node v0 (node v1 v1)))) := c2_intro v1 (node p1002 (node p1003 (node p1001 (node p1003 p1003)))) v0
        rw [op_c2 hn43 hy44]
        show v0 = v0
        rfl
  · by_cases hm45 : c2 v2 v3
    · obtain ⟨p1184, p1185, p1186, ea45, eb45⟩ := c2_elim hm45
      have e45_0 : (node (node p1185 p1186) (node v2 (node p1186 (node v2 v2)))) = v3 := by grind
      subst e45_0
      have e45_1 : v2 = p1184 := by grind
      subst e45_1
      rw [op_c2 hm1 hm45]
      show v0 = (op v1 (op (op p1186 v0) (op v1 (op v0 (op v1 v1)))))
      by_cases hm46 : c1 p1186 v0
      · obtain ⟨p1194, p1195, p1196, p1197, ea46, eb46⟩ := c1_elim hm46
        have e46_0 : (node p1195 (node p1186 (node (node p1196 (node p1197 (node p1195 (node p1197 p1197)))) (node p1186 p1186)))) = v0 := by grind
        subst e46_0
        have e46_1 : p1186 = p1194 := by grind
        subst e46_1
        rw [op_c1 hm46]
        show (node p1195 (node p1186 (node (node p1196 (node p1197 (node p1195 (node p1197 p1197)))) (node p1186 p1186)))) = (op v1 (op (node p1196 (node p1197 (node p1195 (node p1197 p1197)))) (op v1 (op (node p1195 (node p1186 (node (node p1196 (node p1197 (node p1195 (node p1197 p1197)))) (node p1186 p1186)))) (op v1 v1)))))
        have hn47 : ¬ c1 v1 v1 := by
          intro h
          obtain ⟨p1206, p1207, p1208, p1209, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn48 : ¬ c2 v1 v1 := by
          intro h
          obtain ⟨p1210, p1211, p1212, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn49 : ¬ c3 v1 v1 := by
          intro h
          obtain ⟨p1213, p1214, p1215, p1216, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn47 hn48 hn49]
        show (node p1195 (node p1186 (node (node p1196 (node p1197 (node p1195 (node p1197 p1197)))) (node p1186 p1186)))) = (op v1 (op (node p1196 (node p1197 (node p1195 (node p1197 p1197)))) (op v1 (op (node p1195 (node p1186 (node (node p1196 (node p1197 (node p1195 (node p1197 p1197)))) (node p1186 p1186)))) (node v1 v1)))))
        have hn50 : ¬ c1 (node p1195 (node p1186 (node (node p1196 (node p1197 (node p1195 (node p1197 p1197)))) (node p1186 p1186)))) (node v1 v1) := by
          intro h
          obtain ⟨p1217, p1218, p1219, p1220, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn51 : ¬ c2 (node p1195 (node p1186 (node (node p1196 (node p1197 (node p1195 (node p1197 p1197)))) (node p1186 p1186)))) (node v1 v1) := by
          intro h
          obtain ⟨p1221, p1222, p1223, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn52 : ¬ c3 (node p1195 (node p1186 (node (node p1196 (node p1197 (node p1195 (node p1197 p1197)))) (node p1186 p1186)))) (node v1 v1) := by
          intro h
          obtain ⟨p1224, p1225, p1226, p1227, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn50 hn51 hn52]
        show (node p1195 (node p1186 (node (node p1196 (node p1197 (node p1195 (node p1197 p1197)))) (node p1186 p1186)))) = (op v1 (op (node p1196 (node p1197 (node p1195 (node p1197 p1197)))) (op v1 (node (node p1195 (node p1186 (node (node p1196 (node p1197 (node p1195 (node p1197 p1197)))) (node p1186 p1186)))) (node v1 v1)))))
        have hn53 : ¬ c1 v1 (node (node p1195 (node p1186 (node (node p1196 (node p1197 (node p1195 (node p1197 p1197)))) (node p1186 p1186)))) (node v1 v1)) := by
          intro h
          obtain ⟨p1228, p1229, p1230, p1231, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn54 : ¬ c2 v1 (node (node p1195 (node p1186 (node (node p1196 (node p1197 (node p1195 (node p1197 p1197)))) (node p1186 p1186)))) (node v1 v1)) := by
          intro h
          obtain ⟨p1232, p1233, p1234, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn55 : ¬ c3 v1 (node (node p1195 (node p1186 (node (node p1196 (node p1197 (node p1195 (node p1197 p1197)))) (node p1186 p1186)))) (node v1 v1)) := by
          intro h
          obtain ⟨p1235, p1236, p1237, p1238, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn53 hn54 hn55]
        show (node p1195 (node p1186 (node (node p1196 (node p1197 (node p1195 (node p1197 p1197)))) (node p1186 p1186)))) = (op v1 (op (node p1196 (node p1197 (node p1195 (node p1197 p1197)))) (node v1 (node (node p1195 (node p1186 (node (node p1196 (node p1197 (node p1195 (node p1197 p1197)))) (node p1186 p1186)))) (node v1 v1)))))
        have hn56 : ¬ c1 (node p1196 (node p1197 (node p1195 (node p1197 p1197)))) (node v1 (node (node p1195 (node p1186 (node (node p1196 (node p1197 (node p1195 (node p1197 p1197)))) (node p1186 p1186)))) (node v1 v1))) := by
          intro h
          obtain ⟨p1239, p1240, p1241, p1242, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn57 : ¬ c2 (node p1196 (node p1197 (node p1195 (node p1197 p1197)))) (node v1 (node (node p1195 (node p1186 (node (node p1196 (node p1197 (node p1195 (node p1197 p1197)))) (node p1186 p1186)))) (node v1 v1))) := by
          intro h
          obtain ⟨p1243, p1244, p1245, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn58 : ¬ c3 (node p1196 (node p1197 (node p1195 (node p1197 p1197)))) (node v1 (node (node p1195 (node p1186 (node (node p1196 (node p1197 (node p1195 (node p1197 p1197)))) (node p1186 p1186)))) (node v1 v1))) := by
          intro h
          obtain ⟨p1246, p1247, p1248, p1249, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn56 hn57 hn58]
        show (node p1195 (node p1186 (node (node p1196 (node p1197 (node p1195 (node p1197 p1197)))) (node p1186 p1186)))) = (op v1 (node (node p1196 (node p1197 (node p1195 (node p1197 p1197)))) (node v1 (node (node p1195 (node p1186 (node (node p1196 (node p1197 (node p1195 (node p1197 p1197)))) (node p1186 p1186)))) (node v1 v1)))))
        have hy59 : c1 v1 (node (node p1196 (node p1197 (node p1195 (node p1197 p1197)))) (node v1 (node (node p1195 (node p1186 (node (node p1196 (node p1197 (node p1195 (node p1197 p1197)))) (node p1186 p1186)))) (node v1 v1)))) := c1_intro v1 (node p1196 (node p1197 (node p1195 (node p1197 p1197)))) p1195 p1186
        rw [op_c1 hy59]
        show (node p1195 (node p1186 (node (node p1196 (node p1197 (node p1195 (node p1197 p1197)))) (node p1186 p1186)))) = (node p1195 (node p1186 (node (node p1196 (node p1197 (node p1195 (node p1197 p1197)))) (node p1186 p1186))))
        rfl
      · by_cases hm60 : c2 p1186 v0
        · obtain ⟨p1254, p1255, p1256, ea60, eb60⟩ := c2_elim hm60
          have e60_0 : (node (node p1255 p1256) (node p1186 (node p1256 (node p1186 p1186)))) = v0 := by grind
          subst e60_0
          have e60_1 : p1186 = p1254 := by grind
          subst e60_1
          rw [op_c2 hm46 hm60]
          show (node (node p1255 p1256) (node p1186 (node p1256 (node p1186 p1186)))) = (op v1 (op p1256 (op v1 (op (node (node p1255 p1256) (node p1186 (node p1256 (node p1186 p1186)))) (op v1 v1)))))
          have hn61 : ¬ c1 v1 v1 := by
            intro h
            obtain ⟨p1268, p1269, p1270, p1271, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn62 : ¬ c2 v1 v1 := by
            intro h
            obtain ⟨p1272, p1273, p1274, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn63 : ¬ c3 v1 v1 := by
            intro h
            obtain ⟨p1275, p1276, p1277, p1278, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn61 hn62 hn63]
          show (node (node p1255 p1256) (node p1186 (node p1256 (node p1186 p1186)))) = (op v1 (op p1256 (op v1 (op (node (node p1255 p1256) (node p1186 (node p1256 (node p1186 p1186)))) (node v1 v1)))))
          have hn64 : ¬ c1 (node (node p1255 p1256) (node p1186 (node p1256 (node p1186 p1186)))) (node v1 v1) := by
            intro h
            obtain ⟨p1279, p1280, p1281, p1282, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn65 : ¬ c2 (node (node p1255 p1256) (node p1186 (node p1256 (node p1186 p1186)))) (node v1 v1) := by
            intro h
            obtain ⟨p1283, p1284, p1285, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn66 : ¬ c3 (node (node p1255 p1256) (node p1186 (node p1256 (node p1186 p1186)))) (node v1 v1) := by
            intro h
            obtain ⟨p1286, p1287, p1288, p1289, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn64 hn65 hn66]
          show (node (node p1255 p1256) (node p1186 (node p1256 (node p1186 p1186)))) = (op v1 (op p1256 (op v1 (node (node (node p1255 p1256) (node p1186 (node p1256 (node p1186 p1186)))) (node v1 v1)))))
          have hn67 : ¬ c1 v1 (node (node (node p1255 p1256) (node p1186 (node p1256 (node p1186 p1186)))) (node v1 v1)) := by
            intro h
            obtain ⟨p1290, p1291, p1292, p1293, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn68 : ¬ c2 v1 (node (node (node p1255 p1256) (node p1186 (node p1256 (node p1186 p1186)))) (node v1 v1)) := by
            intro h
            obtain ⟨p1294, p1295, p1296, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn69 : ¬ c3 v1 (node (node (node p1255 p1256) (node p1186 (node p1256 (node p1186 p1186)))) (node v1 v1)) := by
            intro h
            obtain ⟨p1297, p1298, p1299, p1300, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn67 hn68 hn69]
          show (node (node p1255 p1256) (node p1186 (node p1256 (node p1186 p1186)))) = (op v1 (op p1256 (node v1 (node (node (node p1255 p1256) (node p1186 (node p1256 (node p1186 p1186)))) (node v1 v1)))))
          have hn70 : ¬ c1 p1256 (node v1 (node (node (node p1255 p1256) (node p1186 (node p1256 (node p1186 p1186)))) (node v1 v1))) := by
            intro h
            obtain ⟨p1301, p1302, p1303, p1304, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn71 : ¬ c2 p1256 (node v1 (node (node (node p1255 p1256) (node p1186 (node p1256 (node p1186 p1186)))) (node v1 v1))) := by
            intro h
            obtain ⟨p1305, p1306, p1307, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn72 : ¬ c3 p1256 (node v1 (node (node (node p1255 p1256) (node p1186 (node p1256 (node p1186 p1186)))) (node v1 v1))) := by
            intro h
            obtain ⟨p1308, p1309, p1310, p1311, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn70 hn71 hn72]
          show (node (node p1255 p1256) (node p1186 (node p1256 (node p1186 p1186)))) = (op v1 (node p1256 (node v1 (node (node (node p1255 p1256) (node p1186 (node p1256 (node p1186 p1186)))) (node v1 v1)))))
          have hy73 : c1 v1 (node p1256 (node v1 (node (node (node p1255 p1256) (node p1186 (node p1256 (node p1186 p1186)))) (node v1 v1)))) := c1_intro v1 p1256 (node p1255 p1256) p1186
          rw [op_c1 hy73]
          show (node (node p1255 p1256) (node p1186 (node p1256 (node p1186 p1186)))) = (node (node p1255 p1256) (node p1186 (node p1256 (node p1186 p1186))))
          rfl
        · have hn74 : ¬ c3 p1186 v0 := by
            intro h
            obtain ⟨p1316, p1317, p1318, p1319, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            have w := c2_intro p1186 (node p1317 p1318) p1319
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hm46 hm60 hn74]
          show v0 = (op v1 (op (node p1186 v0) (op v1 (op v0 (op v1 v1)))))
          have hn75 : ¬ c1 v1 v1 := by
            intro h
            obtain ⟨p1331, p1332, p1333, p1334, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn76 : ¬ c2 v1 v1 := by
            intro h
            obtain ⟨p1335, p1336, p1337, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn77 : ¬ c3 v1 v1 := by
            intro h
            obtain ⟨p1338, p1339, p1340, p1341, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn75 hn76 hn77]
          show v0 = (op v1 (op (node p1186 v0) (op v1 (op v0 (node v1 v1)))))
          have hn78 : ¬ c1 v0 (node v1 v1) := by
            intro h
            obtain ⟨p1342, p1343, p1344, p1345, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn79 : ¬ c2 v0 (node v1 v1) := by
            intro h
            obtain ⟨p1346, p1347, p1348, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn80 : ¬ c3 v0 (node v1 v1) := by
            intro h
            obtain ⟨p1349, p1350, p1351, p1352, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn78 hn79 hn80]
          show v0 = (op v1 (op (node p1186 v0) (op v1 (node v0 (node v1 v1)))))
          have hn81 : ¬ c1 v1 (node v0 (node v1 v1)) := by
            intro h
            obtain ⟨p1353, p1354, p1355, p1356, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn82 : ¬ c2 v1 (node v0 (node v1 v1)) := by
            intro h
            obtain ⟨p1357, p1358, p1359, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn83 : ¬ c3 v1 (node v0 (node v1 v1)) := by
            intro h
            obtain ⟨p1360, p1361, p1362, p1363, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn81 hn82 hn83]
          show v0 = (op v1 (op (node p1186 v0) (node v1 (node v0 (node v1 v1)))))
          have hn84 : ¬ c1 (node p1186 v0) (node v1 (node v0 (node v1 v1))) := by
            intro h
            obtain ⟨p1364, p1365, p1366, p1367, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn85 : ¬ c2 (node p1186 v0) (node v1 (node v0 (node v1 v1))) := by
            intro h
            obtain ⟨p1368, p1369, p1370, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn86 : ¬ c3 (node p1186 v0) (node v1 (node v0 (node v1 v1))) := by
            intro h
            obtain ⟨p1371, p1372, p1373, p1374, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn84 hn85 hn86]
          show v0 = (op v1 (node (node p1186 v0) (node v1 (node v0 (node v1 v1)))))
          have hn87 : ¬ c1 v1 (node (node p1186 v0) (node v1 (node v0 (node v1 v1)))) := by
            intro h
            obtain ⟨p1375, p1376, p1377, p1378, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hy88 : c2 v1 (node (node p1186 v0) (node v1 (node v0 (node v1 v1)))) := c2_intro v1 p1186 v0
          rw [op_c2 hn87 hy88]
          show v0 = v0
          rfl
    · have hn89 : ¬ c3 v2 v3 := by
        intro h
        obtain ⟨p1382, p1383, p1384, p1385, ea, eb⟩ := c3_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        have w := c2_intro v2 (node p1383 p1384) p1385
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      rw [op_free hm1 hm45 hn89]
      show v0 = (op v1 (op (op (node v2 v3) v0) (op v1 (op v0 (op v1 v1)))))
      by_cases hm90 : c1 (node v2 v3) v0
      · obtain ⟨p1393, p1394, p1395, p1396, ea90, eb90⟩ := c1_elim hm90
        have e90_0 : (node p1394 (node (node v2 v3) (node (node p1395 (node p1396 (node p1394 (node p1396 p1396)))) (node (node v2 v3) (node v2 v3))))) = v0 := by grind
        subst e90_0
        have e90_1 : (node v2 v3) = p1393 := by grind
        subst e90_1
        rw [op_c1 hm90]
        show (node p1394 (node (node v2 v3) (node (node p1395 (node p1396 (node p1394 (node p1396 p1396)))) (node (node v2 v3) (node v2 v3))))) = (op v1 (op (node p1395 (node p1396 (node p1394 (node p1396 p1396)))) (op v1 (op (node p1394 (node (node v2 v3) (node (node p1395 (node p1396 (node p1394 (node p1396 p1396)))) (node (node v2 v3) (node v2 v3))))) (op v1 v1)))))
        have hn91 : ¬ c1 v1 v1 := by
          intro h
          obtain ⟨p1408, p1409, p1410, p1411, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn92 : ¬ c2 v1 v1 := by
          intro h
          obtain ⟨p1412, p1413, p1414, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn93 : ¬ c3 v1 v1 := by
          intro h
          obtain ⟨p1415, p1416, p1417, p1418, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn91 hn92 hn93]
        show (node p1394 (node (node v2 v3) (node (node p1395 (node p1396 (node p1394 (node p1396 p1396)))) (node (node v2 v3) (node v2 v3))))) = (op v1 (op (node p1395 (node p1396 (node p1394 (node p1396 p1396)))) (op v1 (op (node p1394 (node (node v2 v3) (node (node p1395 (node p1396 (node p1394 (node p1396 p1396)))) (node (node v2 v3) (node v2 v3))))) (node v1 v1)))))
        have hn94 : ¬ c1 (node p1394 (node (node v2 v3) (node (node p1395 (node p1396 (node p1394 (node p1396 p1396)))) (node (node v2 v3) (node v2 v3))))) (node v1 v1) := by
          intro h
          obtain ⟨p1419, p1420, p1421, p1422, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn95 : ¬ c2 (node p1394 (node (node v2 v3) (node (node p1395 (node p1396 (node p1394 (node p1396 p1396)))) (node (node v2 v3) (node v2 v3))))) (node v1 v1) := by
          intro h
          obtain ⟨p1423, p1424, p1425, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn96 : ¬ c3 (node p1394 (node (node v2 v3) (node (node p1395 (node p1396 (node p1394 (node p1396 p1396)))) (node (node v2 v3) (node v2 v3))))) (node v1 v1) := by
          intro h
          obtain ⟨p1426, p1427, p1428, p1429, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn94 hn95 hn96]
        show (node p1394 (node (node v2 v3) (node (node p1395 (node p1396 (node p1394 (node p1396 p1396)))) (node (node v2 v3) (node v2 v3))))) = (op v1 (op (node p1395 (node p1396 (node p1394 (node p1396 p1396)))) (op v1 (node (node p1394 (node (node v2 v3) (node (node p1395 (node p1396 (node p1394 (node p1396 p1396)))) (node (node v2 v3) (node v2 v3))))) (node v1 v1)))))
        have hn97 : ¬ c1 v1 (node (node p1394 (node (node v2 v3) (node (node p1395 (node p1396 (node p1394 (node p1396 p1396)))) (node (node v2 v3) (node v2 v3))))) (node v1 v1)) := by
          intro h
          obtain ⟨p1430, p1431, p1432, p1433, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn98 : ¬ c2 v1 (node (node p1394 (node (node v2 v3) (node (node p1395 (node p1396 (node p1394 (node p1396 p1396)))) (node (node v2 v3) (node v2 v3))))) (node v1 v1)) := by
          intro h
          obtain ⟨p1434, p1435, p1436, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn99 : ¬ c3 v1 (node (node p1394 (node (node v2 v3) (node (node p1395 (node p1396 (node p1394 (node p1396 p1396)))) (node (node v2 v3) (node v2 v3))))) (node v1 v1)) := by
          intro h
          obtain ⟨p1437, p1438, p1439, p1440, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn97 hn98 hn99]
        show (node p1394 (node (node v2 v3) (node (node p1395 (node p1396 (node p1394 (node p1396 p1396)))) (node (node v2 v3) (node v2 v3))))) = (op v1 (op (node p1395 (node p1396 (node p1394 (node p1396 p1396)))) (node v1 (node (node p1394 (node (node v2 v3) (node (node p1395 (node p1396 (node p1394 (node p1396 p1396)))) (node (node v2 v3) (node v2 v3))))) (node v1 v1)))))
        have hn100 : ¬ c1 (node p1395 (node p1396 (node p1394 (node p1396 p1396)))) (node v1 (node (node p1394 (node (node v2 v3) (node (node p1395 (node p1396 (node p1394 (node p1396 p1396)))) (node (node v2 v3) (node v2 v3))))) (node v1 v1))) := by
          intro h
          obtain ⟨p1441, p1442, p1443, p1444, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn101 : ¬ c2 (node p1395 (node p1396 (node p1394 (node p1396 p1396)))) (node v1 (node (node p1394 (node (node v2 v3) (node (node p1395 (node p1396 (node p1394 (node p1396 p1396)))) (node (node v2 v3) (node v2 v3))))) (node v1 v1))) := by
          intro h
          obtain ⟨p1445, p1446, p1447, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn102 : ¬ c3 (node p1395 (node p1396 (node p1394 (node p1396 p1396)))) (node v1 (node (node p1394 (node (node v2 v3) (node (node p1395 (node p1396 (node p1394 (node p1396 p1396)))) (node (node v2 v3) (node v2 v3))))) (node v1 v1))) := by
          intro h
          obtain ⟨p1448, p1449, p1450, p1451, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn100 hn101 hn102]
        show (node p1394 (node (node v2 v3) (node (node p1395 (node p1396 (node p1394 (node p1396 p1396)))) (node (node v2 v3) (node v2 v3))))) = (op v1 (node (node p1395 (node p1396 (node p1394 (node p1396 p1396)))) (node v1 (node (node p1394 (node (node v2 v3) (node (node p1395 (node p1396 (node p1394 (node p1396 p1396)))) (node (node v2 v3) (node v2 v3))))) (node v1 v1)))))
        have hy103 : c1 v1 (node (node p1395 (node p1396 (node p1394 (node p1396 p1396)))) (node v1 (node (node p1394 (node (node v2 v3) (node (node p1395 (node p1396 (node p1394 (node p1396 p1396)))) (node (node v2 v3) (node v2 v3))))) (node v1 v1)))) := c1_intro v1 (node p1395 (node p1396 (node p1394 (node p1396 p1396)))) p1394 (node v2 v3)
        rw [op_c1 hy103]
        show (node p1394 (node (node v2 v3) (node (node p1395 (node p1396 (node p1394 (node p1396 p1396)))) (node (node v2 v3) (node v2 v3))))) = (node p1394 (node (node v2 v3) (node (node p1395 (node p1396 (node p1394 (node p1396 p1396)))) (node (node v2 v3) (node v2 v3)))))
        rfl
      · by_cases hm104 : c2 (node v2 v3) v0
        · obtain ⟨p1456, p1457, p1458, ea104, eb104⟩ := c2_elim hm104
          have e104_0 : (node (node p1457 p1458) (node (node v2 v3) (node p1458 (node (node v2 v3) (node v2 v3))))) = v0 := by grind
          subst e104_0
          have e104_1 : (node v2 v3) = p1456 := by grind
          subst e104_1
          rw [op_c2 hm90 hm104]
          show (node (node p1457 p1458) (node (node v2 v3) (node p1458 (node (node v2 v3) (node v2 v3))))) = (op v1 (op p1458 (op v1 (op (node (node p1457 p1458) (node (node v2 v3) (node p1458 (node (node v2 v3) (node v2 v3))))) (op v1 v1)))))
          have hn105 : ¬ c1 v1 v1 := by
            intro h
            obtain ⟨p1473, p1474, p1475, p1476, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn106 : ¬ c2 v1 v1 := by
            intro h
            obtain ⟨p1477, p1478, p1479, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn107 : ¬ c3 v1 v1 := by
            intro h
            obtain ⟨p1480, p1481, p1482, p1483, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn105 hn106 hn107]
          show (node (node p1457 p1458) (node (node v2 v3) (node p1458 (node (node v2 v3) (node v2 v3))))) = (op v1 (op p1458 (op v1 (op (node (node p1457 p1458) (node (node v2 v3) (node p1458 (node (node v2 v3) (node v2 v3))))) (node v1 v1)))))
          have hn108 : ¬ c1 (node (node p1457 p1458) (node (node v2 v3) (node p1458 (node (node v2 v3) (node v2 v3))))) (node v1 v1) := by
            intro h
            obtain ⟨p1484, p1485, p1486, p1487, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn109 : ¬ c2 (node (node p1457 p1458) (node (node v2 v3) (node p1458 (node (node v2 v3) (node v2 v3))))) (node v1 v1) := by
            intro h
            obtain ⟨p1488, p1489, p1490, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn110 : ¬ c3 (node (node p1457 p1458) (node (node v2 v3) (node p1458 (node (node v2 v3) (node v2 v3))))) (node v1 v1) := by
            intro h
            obtain ⟨p1491, p1492, p1493, p1494, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn108 hn109 hn110]
          show (node (node p1457 p1458) (node (node v2 v3) (node p1458 (node (node v2 v3) (node v2 v3))))) = (op v1 (op p1458 (op v1 (node (node (node p1457 p1458) (node (node v2 v3) (node p1458 (node (node v2 v3) (node v2 v3))))) (node v1 v1)))))
          have hn111 : ¬ c1 v1 (node (node (node p1457 p1458) (node (node v2 v3) (node p1458 (node (node v2 v3) (node v2 v3))))) (node v1 v1)) := by
            intro h
            obtain ⟨p1495, p1496, p1497, p1498, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn112 : ¬ c2 v1 (node (node (node p1457 p1458) (node (node v2 v3) (node p1458 (node (node v2 v3) (node v2 v3))))) (node v1 v1)) := by
            intro h
            obtain ⟨p1499, p1500, p1501, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn113 : ¬ c3 v1 (node (node (node p1457 p1458) (node (node v2 v3) (node p1458 (node (node v2 v3) (node v2 v3))))) (node v1 v1)) := by
            intro h
            obtain ⟨p1502, p1503, p1504, p1505, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn111 hn112 hn113]
          show (node (node p1457 p1458) (node (node v2 v3) (node p1458 (node (node v2 v3) (node v2 v3))))) = (op v1 (op p1458 (node v1 (node (node (node p1457 p1458) (node (node v2 v3) (node p1458 (node (node v2 v3) (node v2 v3))))) (node v1 v1)))))
          have hn114 : ¬ c1 p1458 (node v1 (node (node (node p1457 p1458) (node (node v2 v3) (node p1458 (node (node v2 v3) (node v2 v3))))) (node v1 v1))) := by
            intro h
            obtain ⟨p1506, p1507, p1508, p1509, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn115 : ¬ c2 p1458 (node v1 (node (node (node p1457 p1458) (node (node v2 v3) (node p1458 (node (node v2 v3) (node v2 v3))))) (node v1 v1))) := by
            intro h
            obtain ⟨p1510, p1511, p1512, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn116 : ¬ c3 p1458 (node v1 (node (node (node p1457 p1458) (node (node v2 v3) (node p1458 (node (node v2 v3) (node v2 v3))))) (node v1 v1))) := by
            intro h
            obtain ⟨p1513, p1514, p1515, p1516, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn114 hn115 hn116]
          show (node (node p1457 p1458) (node (node v2 v3) (node p1458 (node (node v2 v3) (node v2 v3))))) = (op v1 (node p1458 (node v1 (node (node (node p1457 p1458) (node (node v2 v3) (node p1458 (node (node v2 v3) (node v2 v3))))) (node v1 v1)))))
          have hy117 : c1 v1 (node p1458 (node v1 (node (node (node p1457 p1458) (node (node v2 v3) (node p1458 (node (node v2 v3) (node v2 v3))))) (node v1 v1)))) := c1_intro v1 p1458 (node p1457 p1458) (node v2 v3)
          rw [op_c1 hy117]
          show (node (node p1457 p1458) (node (node v2 v3) (node p1458 (node (node v2 v3) (node v2 v3))))) = (node (node p1457 p1458) (node (node v2 v3) (node p1458 (node (node v2 v3) (node v2 v3)))))
          rfl
        · have hn118 : ¬ c3 (node v2 v3) v0 := by
            intro h
            obtain ⟨p1521, p1522, p1523, p1524, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            have w := c2_intro (node v2 v3) (node p1522 p1523) p1524
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hm90 hm104 hn118]
          show v0 = (op v1 (op (node (node v2 v3) v0) (op v1 (op v0 (op v1 v1)))))
          have hn119 : ¬ c1 v1 v1 := by
            intro h
            obtain ⟨p1539, p1540, p1541, p1542, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn120 : ¬ c2 v1 v1 := by
            intro h
            obtain ⟨p1543, p1544, p1545, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn121 : ¬ c3 v1 v1 := by
            intro h
            obtain ⟨p1546, p1547, p1548, p1549, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn119 hn120 hn121]
          show v0 = (op v1 (op (node (node v2 v3) v0) (op v1 (op v0 (node v1 v1)))))
          have hn122 : ¬ c1 v0 (node v1 v1) := by
            intro h
            obtain ⟨p1550, p1551, p1552, p1553, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn123 : ¬ c2 v0 (node v1 v1) := by
            intro h
            obtain ⟨p1554, p1555, p1556, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn124 : ¬ c3 v0 (node v1 v1) := by
            intro h
            obtain ⟨p1557, p1558, p1559, p1560, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn122 hn123 hn124]
          show v0 = (op v1 (op (node (node v2 v3) v0) (op v1 (node v0 (node v1 v1)))))
          have hn125 : ¬ c1 v1 (node v0 (node v1 v1)) := by
            intro h
            obtain ⟨p1561, p1562, p1563, p1564, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn126 : ¬ c2 v1 (node v0 (node v1 v1)) := by
            intro h
            obtain ⟨p1565, p1566, p1567, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn127 : ¬ c3 v1 (node v0 (node v1 v1)) := by
            intro h
            obtain ⟨p1568, p1569, p1570, p1571, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn125 hn126 hn127]
          show v0 = (op v1 (op (node (node v2 v3) v0) (node v1 (node v0 (node v1 v1)))))
          have hn128 : ¬ c1 (node (node v2 v3) v0) (node v1 (node v0 (node v1 v1))) := by
            intro h
            obtain ⟨p1572, p1573, p1574, p1575, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn129 : ¬ c2 (node (node v2 v3) v0) (node v1 (node v0 (node v1 v1))) := by
            intro h
            obtain ⟨p1576, p1577, p1578, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn130 : ¬ c3 (node (node v2 v3) v0) (node v1 (node v0 (node v1 v1))) := by
            intro h
            obtain ⟨p1579, p1580, p1581, p1582, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn128 hn129 hn130]
          show v0 = (op v1 (node (node (node v2 v3) v0) (node v1 (node v0 (node v1 v1)))))
          have hn131 : ¬ c1 v1 (node (node (node v2 v3) v0) (node v1 (node v0 (node v1 v1)))) := by
            intro h
            obtain ⟨p1583, p1584, p1585, p1586, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hy132 : c2 v1 (node (node (node v2 v3) v0) (node v1 (node v0 (node v1 v1)))) := c2_intro v1 (node v2 v3) v0
          rw [op_c2 hn131 hy132]
          show v0 = v0
          rfl

end MDLab.TermModel.A4f92fa3dff

#print axioms MDLab.TermModel.A4f92fa3dff.law
