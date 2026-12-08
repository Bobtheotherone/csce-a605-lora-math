/-!
# A term model for  x = (((((y*y)*x)*(x*z))*y)*x)*y  (2 rules)

Written by p8/leanmodel9.py from the exact completion (p8/kb9.py) of the law.  Carrier: all binary trees;
product: the first rule whose left side the pair matches, else the node.  Core Lean 4, no imports.
-/

namespace MDLab.TermModel.A49485c6722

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

/-- rule 1:  (node (node (node (node (node X0 X0) X1) (node X1 X2)) X0) X1) * X0  ->  X1 -/
def c1 (a b : Tr) : Prop := a = (node (node (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (r (l (l (l a))))) (node (r (l (l (l a)))) (r (r (l (l a)))))) (l (l (l (l (l a)))))) (r (l (l (l a))))) ∧ b = (l (l (l (l (l a)))))

instance (a b : Tr) : Decidable (c1 a b) := by unfold c1; exact inferInstance

theorem c1_elim {a b : Tr} (h : c1 a b) : ∃ X0 X1 X2, a = (node (node (node (node (node X0 X0) X1) (node X1 X2)) X0) X1) ∧ b = X0 :=
  ⟨(l (l (l (l (l a))))), (r (l (l (l a)))), (r (r (l (l a)))), h.1, h.2⟩

theorem c1_intro (X0 X1 X2 : Tr) : c1 (node (node (node (node (node X0 X0) X1) (node X1 X2)) X0) X1) X0 := by
  simp [c1, l, r]

/-- rule 2:  (node (node (node (node (node X0 X0) (node (node (node (node (node X1 X1) X2) X3) X1) X2)) X2) X0) (node (node (node (node (node X1 X1) X2) X3) X1) X2)) * X0  ->  (node (node (node (node (node X1 X1) X2) X3) X1) X2) -/
def c2 (a b : Tr) : Prop := a = (node (node (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (node (node (node (node (l (l (l (l (l (r (l (l (l a))))))))) (l (l (l (l (l (r (l (l (l a)))))))))) (r (l (l (l (r (l (l (l a))))))))) (r (l (l (r (l (l (l a)))))))) (l (l (l (l (l (r (l (l (l a)))))))))) (r (l (l (l (r (l (l (l a)))))))))) (r (l (l (l (r (l (l (l a))))))))) (l (l (l (l (l a)))))) (node (node (node (node (node (l (l (l (l (l (r (l (l (l a))))))))) (l (l (l (l (l (r (l (l (l a)))))))))) (r (l (l (l (r (l (l (l a))))))))) (r (l (l (r (l (l (l a)))))))) (l (l (l (l (l (r (l (l (l a)))))))))) (r (l (l (l (r (l (l (l a)))))))))) ∧ b = (l (l (l (l (l a)))))

instance (a b : Tr) : Decidable (c2 a b) := by unfold c2; exact inferInstance

theorem c2_elim {a b : Tr} (h : c2 a b) : ∃ X0 X1 X2 X3, a = (node (node (node (node (node X0 X0) (node (node (node (node (node X1 X1) X2) X3) X1) X2)) X2) X0) (node (node (node (node (node X1 X1) X2) X3) X1) X2)) ∧ b = X0 :=
  ⟨(l (l (l (l (l a))))), (l (l (l (l (l (r (l (l (l a))))))))), (r (l (l (l (r (l (l (l a)))))))), (r (l (l (r (l (l (l a))))))), h.1, h.2⟩

theorem c2_intro (X0 X1 X2 X3 : Tr) : c2 (node (node (node (node (node X0 X0) (node (node (node (node (node X1 X1) X2) X3) X1) X2)) X2) X0) (node (node (node (node (node X1 X1) X2) X3) X1) X2)) X0 := by
  simp [c2, l, r]

def op (a b : Tr) : Tr := if c1 a b then (r (l (l (l a)))) else if c2 a b then (node (node (node (node (node (l (l (l (l (l (r (l (l (l a))))))))) (l (l (l (l (l (r (l (l (l a)))))))))) (r (l (l (l (r (l (l (l a))))))))) (r (l (l (r (l (l (l a)))))))) (l (l (l (l (l (r (l (l (l a)))))))))) (r (l (l (l (r (l (l (l a))))))))) else node a b

theorem op_free {a b : Tr} (h1 : ¬ c1 a b) (h2 : ¬ c2 a b) : op a b = node a b := by
  simp [op, h1, h2]

theorem op_c1 {a b : Tr} (h1 : c1 a b) : op a b = (r (l (l (l a)))) := by
  simp [op, h1]

theorem op_c2 {a b : Tr} (h1 : ¬ c1 a b) (h2 : c2 a b) : op a b = (node (node (node (node (node (l (l (l (l (l (r (l (l (l a))))))))) (l (l (l (l (l (r (l (l (l a)))))))))) (r (l (l (l (r (l (l (l a))))))))) (r (l (l (r (l (l (l a)))))))) (l (l (l (l (l (r (l (l (l a)))))))))) (r (l (l (l (r (l (l (l a))))))))) := by
  simp [op, h1, h2]

theorem law (v0 v1 v2 : Tr) : v0 = (op (op (op (op (op (op v1 v1) v0) (op v0 v2)) v1) v0) v1) := by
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
    obtain ⟨p1003, p1004, p1005, p1006, ea, eb⟩ := c2_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  rw [op_free hn1 hn2]
  show v0 = (op (op (op (op (op (node v1 v1) v0) (op v0 v2)) v1) v0) v1)
  have hn3 : ¬ c1 (node v1 v1) v0 := by
    intro h
    obtain ⟨p1007, p1008, p1009, ea, eb⟩ := c1_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  have hn4 : ¬ c2 (node v1 v1) v0 := by
    intro h
    obtain ⟨p1010, p1011, p1012, p1013, ea, eb⟩ := c2_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  rw [op_free hn3 hn4]
  show v0 = (op (op (op (op (node (node v1 v1) v0) (op v0 v2)) v1) v0) v1)
  by_cases hm5 : c1 v0 v2
  · obtain ⟨p1014, p1015, p1016, ea5, eb5⟩ := c1_elim hm5
    have e5_0 : (node (node (node (node (node v2 v2) p1015) (node p1015 p1016)) v2) p1015) = v0 := by grind
    subst e5_0
    have e5_1 : v2 = p1014 := by grind
    subst e5_1
    rw [op_c1 hm5]
    show (node (node (node (node (node v2 v2) p1015) (node p1015 p1016)) v2) p1015) = (op (op (op (op (node (node v1 v1) (node (node (node (node (node v2 v2) p1015) (node p1015 p1016)) v2) p1015)) p1015) v1) (node (node (node (node (node v2 v2) p1015) (node p1015 p1016)) v2) p1015)) v1)
    have hn6 : ¬ c1 (node (node v1 v1) (node (node (node (node (node v2 v2) p1015) (node p1015 p1016)) v2) p1015)) p1015 := by
      intro h
      obtain ⟨p1020, p1021, p1022, ea, eb⟩ := c1_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    have hn7 : ¬ c2 (node (node v1 v1) (node (node (node (node (node v2 v2) p1015) (node p1015 p1016)) v2) p1015)) p1015 := by
      intro h
      obtain ⟨p1023, p1024, p1025, p1026, ea, eb⟩ := c2_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    rw [op_free hn6 hn7]
    show (node (node (node (node (node v2 v2) p1015) (node p1015 p1016)) v2) p1015) = (op (op (op (node (node (node v1 v1) (node (node (node (node (node v2 v2) p1015) (node p1015 p1016)) v2) p1015)) p1015) v1) (node (node (node (node (node v2 v2) p1015) (node p1015 p1016)) v2) p1015)) v1)
    have hn8 : ¬ c1 (node (node (node v1 v1) (node (node (node (node (node v2 v2) p1015) (node p1015 p1016)) v2) p1015)) p1015) v1 := by
      intro h
      obtain ⟨p1027, p1028, p1029, ea, eb⟩ := c1_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    have hn9 : ¬ c2 (node (node (node v1 v1) (node (node (node (node (node v2 v2) p1015) (node p1015 p1016)) v2) p1015)) p1015) v1 := by
      intro h
      obtain ⟨p1030, p1031, p1032, p1033, ea, eb⟩ := c2_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    rw [op_free hn8 hn9]
    show (node (node (node (node (node v2 v2) p1015) (node p1015 p1016)) v2) p1015) = (op (op (node (node (node (node v1 v1) (node (node (node (node (node v2 v2) p1015) (node p1015 p1016)) v2) p1015)) p1015) v1) (node (node (node (node (node v2 v2) p1015) (node p1015 p1016)) v2) p1015)) v1)
    have hn10 : ¬ c1 (node (node (node (node v1 v1) (node (node (node (node (node v2 v2) p1015) (node p1015 p1016)) v2) p1015)) p1015) v1) (node (node (node (node (node v2 v2) p1015) (node p1015 p1016)) v2) p1015) := by
      intro h
      obtain ⟨p1034, p1035, p1036, ea, eb⟩ := c1_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    have hn11 : ¬ c2 (node (node (node (node v1 v1) (node (node (node (node (node v2 v2) p1015) (node p1015 p1016)) v2) p1015)) p1015) v1) (node (node (node (node (node v2 v2) p1015) (node p1015 p1016)) v2) p1015) := by
      intro h
      obtain ⟨p1037, p1038, p1039, p1040, ea, eb⟩ := c2_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    rw [op_free hn10 hn11]
    show (node (node (node (node (node v2 v2) p1015) (node p1015 p1016)) v2) p1015) = (op (node (node (node (node (node v1 v1) (node (node (node (node (node v2 v2) p1015) (node p1015 p1016)) v2) p1015)) p1015) v1) (node (node (node (node (node v2 v2) p1015) (node p1015 p1016)) v2) p1015)) v1)
    have hn12 : ¬ c1 (node (node (node (node (node v1 v1) (node (node (node (node (node v2 v2) p1015) (node p1015 p1016)) v2) p1015)) p1015) v1) (node (node (node (node (node v2 v2) p1015) (node p1015 p1016)) v2) p1015)) v1 := by
      intro h
      obtain ⟨p1041, p1042, p1043, ea, eb⟩ := c1_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    have hy13 : c2 (node (node (node (node (node v1 v1) (node (node (node (node (node v2 v2) p1015) (node p1015 p1016)) v2) p1015)) p1015) v1) (node (node (node (node (node v2 v2) p1015) (node p1015 p1016)) v2) p1015)) v1 := c2_intro v1 v2 p1015 (node p1015 p1016)
    rw [op_c2 hn12 hy13]
    show (node (node (node (node (node v2 v2) p1015) (node p1015 p1016)) v2) p1015) = (node (node (node (node (node v2 v2) p1015) (node p1015 p1016)) v2) p1015)
    rfl
  · by_cases hm14 : c2 v0 v2
    · obtain ⟨p1048, p1049, p1050, p1051, ea14, eb14⟩ := c2_elim hm14
      have e14_0 : (node (node (node (node (node v2 v2) (node (node (node (node (node p1049 p1049) p1050) p1051) p1049) p1050)) p1050) v2) (node (node (node (node (node p1049 p1049) p1050) p1051) p1049) p1050)) = v0 := by grind
      subst e14_0
      have e14_1 : v2 = p1048 := by grind
      subst e14_1
      rw [op_c2 hm5 hm14]
      show (node (node (node (node (node v2 v2) (node (node (node (node (node p1049 p1049) p1050) p1051) p1049) p1050)) p1050) v2) (node (node (node (node (node p1049 p1049) p1050) p1051) p1049) p1050)) = (op (op (op (op (node (node v1 v1) (node (node (node (node (node v2 v2) (node (node (node (node (node p1049 p1049) p1050) p1051) p1049) p1050)) p1050) v2) (node (node (node (node (node p1049 p1049) p1050) p1051) p1049) p1050))) (node (node (node (node (node p1049 p1049) p1050) p1051) p1049) p1050)) v1) (node (node (node (node (node v2 v2) (node (node (node (node (node p1049 p1049) p1050) p1051) p1049) p1050)) p1050) v2) (node (node (node (node (node p1049 p1049) p1050) p1051) p1049) p1050))) v1)
      have hn15 : ¬ c1 (node (node v1 v1) (node (node (node (node (node v2 v2) (node (node (node (node (node p1049 p1049) p1050) p1051) p1049) p1050)) p1050) v2) (node (node (node (node (node p1049 p1049) p1050) p1051) p1049) p1050))) (node (node (node (node (node p1049 p1049) p1050) p1051) p1049) p1050) := by
        intro h
        obtain ⟨p1059, p1060, p1061, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn16 : ¬ c2 (node (node v1 v1) (node (node (node (node (node v2 v2) (node (node (node (node (node p1049 p1049) p1050) p1051) p1049) p1050)) p1050) v2) (node (node (node (node (node p1049 p1049) p1050) p1051) p1049) p1050))) (node (node (node (node (node p1049 p1049) p1050) p1051) p1049) p1050) := by
        intro h
        obtain ⟨p1062, p1063, p1064, p1065, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      rw [op_free hn15 hn16]
      show (node (node (node (node (node v2 v2) (node (node (node (node (node p1049 p1049) p1050) p1051) p1049) p1050)) p1050) v2) (node (node (node (node (node p1049 p1049) p1050) p1051) p1049) p1050)) = (op (op (op (node (node (node v1 v1) (node (node (node (node (node v2 v2) (node (node (node (node (node p1049 p1049) p1050) p1051) p1049) p1050)) p1050) v2) (node (node (node (node (node p1049 p1049) p1050) p1051) p1049) p1050))) (node (node (node (node (node p1049 p1049) p1050) p1051) p1049) p1050)) v1) (node (node (node (node (node v2 v2) (node (node (node (node (node p1049 p1049) p1050) p1051) p1049) p1050)) p1050) v2) (node (node (node (node (node p1049 p1049) p1050) p1051) p1049) p1050))) v1)
      have hn17 : ¬ c1 (node (node (node v1 v1) (node (node (node (node (node v2 v2) (node (node (node (node (node p1049 p1049) p1050) p1051) p1049) p1050)) p1050) v2) (node (node (node (node (node p1049 p1049) p1050) p1051) p1049) p1050))) (node (node (node (node (node p1049 p1049) p1050) p1051) p1049) p1050)) v1 := by
        intro h
        obtain ⟨p1066, p1067, p1068, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn18 : ¬ c2 (node (node (node v1 v1) (node (node (node (node (node v2 v2) (node (node (node (node (node p1049 p1049) p1050) p1051) p1049) p1050)) p1050) v2) (node (node (node (node (node p1049 p1049) p1050) p1051) p1049) p1050))) (node (node (node (node (node p1049 p1049) p1050) p1051) p1049) p1050)) v1 := by
        intro h
        obtain ⟨p1069, p1070, p1071, p1072, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      rw [op_free hn17 hn18]
      show (node (node (node (node (node v2 v2) (node (node (node (node (node p1049 p1049) p1050) p1051) p1049) p1050)) p1050) v2) (node (node (node (node (node p1049 p1049) p1050) p1051) p1049) p1050)) = (op (op (node (node (node (node v1 v1) (node (node (node (node (node v2 v2) (node (node (node (node (node p1049 p1049) p1050) p1051) p1049) p1050)) p1050) v2) (node (node (node (node (node p1049 p1049) p1050) p1051) p1049) p1050))) (node (node (node (node (node p1049 p1049) p1050) p1051) p1049) p1050)) v1) (node (node (node (node (node v2 v2) (node (node (node (node (node p1049 p1049) p1050) p1051) p1049) p1050)) p1050) v2) (node (node (node (node (node p1049 p1049) p1050) p1051) p1049) p1050))) v1)
      have hn19 : ¬ c1 (node (node (node (node v1 v1) (node (node (node (node (node v2 v2) (node (node (node (node (node p1049 p1049) p1050) p1051) p1049) p1050)) p1050) v2) (node (node (node (node (node p1049 p1049) p1050) p1051) p1049) p1050))) (node (node (node (node (node p1049 p1049) p1050) p1051) p1049) p1050)) v1) (node (node (node (node (node v2 v2) (node (node (node (node (node p1049 p1049) p1050) p1051) p1049) p1050)) p1050) v2) (node (node (node (node (node p1049 p1049) p1050) p1051) p1049) p1050)) := by
        intro h
        obtain ⟨p1073, p1074, p1075, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn20 : ¬ c2 (node (node (node (node v1 v1) (node (node (node (node (node v2 v2) (node (node (node (node (node p1049 p1049) p1050) p1051) p1049) p1050)) p1050) v2) (node (node (node (node (node p1049 p1049) p1050) p1051) p1049) p1050))) (node (node (node (node (node p1049 p1049) p1050) p1051) p1049) p1050)) v1) (node (node (node (node (node v2 v2) (node (node (node (node (node p1049 p1049) p1050) p1051) p1049) p1050)) p1050) v2) (node (node (node (node (node p1049 p1049) p1050) p1051) p1049) p1050)) := by
        intro h
        obtain ⟨p1076, p1077, p1078, p1079, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      rw [op_free hn19 hn20]
      show (node (node (node (node (node v2 v2) (node (node (node (node (node p1049 p1049) p1050) p1051) p1049) p1050)) p1050) v2) (node (node (node (node (node p1049 p1049) p1050) p1051) p1049) p1050)) = (op (node (node (node (node (node v1 v1) (node (node (node (node (node v2 v2) (node (node (node (node (node p1049 p1049) p1050) p1051) p1049) p1050)) p1050) v2) (node (node (node (node (node p1049 p1049) p1050) p1051) p1049) p1050))) (node (node (node (node (node p1049 p1049) p1050) p1051) p1049) p1050)) v1) (node (node (node (node (node v2 v2) (node (node (node (node (node p1049 p1049) p1050) p1051) p1049) p1050)) p1050) v2) (node (node (node (node (node p1049 p1049) p1050) p1051) p1049) p1050))) v1)
      have hn21 : ¬ c1 (node (node (node (node (node v1 v1) (node (node (node (node (node v2 v2) (node (node (node (node (node p1049 p1049) p1050) p1051) p1049) p1050)) p1050) v2) (node (node (node (node (node p1049 p1049) p1050) p1051) p1049) p1050))) (node (node (node (node (node p1049 p1049) p1050) p1051) p1049) p1050)) v1) (node (node (node (node (node v2 v2) (node (node (node (node (node p1049 p1049) p1050) p1051) p1049) p1050)) p1050) v2) (node (node (node (node (node p1049 p1049) p1050) p1051) p1049) p1050))) v1 := by
        intro h
        obtain ⟨p1080, p1081, p1082, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hy22 : c2 (node (node (node (node (node v1 v1) (node (node (node (node (node v2 v2) (node (node (node (node (node p1049 p1049) p1050) p1051) p1049) p1050)) p1050) v2) (node (node (node (node (node p1049 p1049) p1050) p1051) p1049) p1050))) (node (node (node (node (node p1049 p1049) p1050) p1051) p1049) p1050)) v1) (node (node (node (node (node v2 v2) (node (node (node (node (node p1049 p1049) p1050) p1051) p1049) p1050)) p1050) v2) (node (node (node (node (node p1049 p1049) p1050) p1051) p1049) p1050))) v1 := c2_intro v1 v2 (node (node (node (node (node p1049 p1049) p1050) p1051) p1049) p1050) p1050
      rw [op_c2 hn21 hy22]
      show (node (node (node (node (node v2 v2) (node (node (node (node (node p1049 p1049) p1050) p1051) p1049) p1050)) p1050) v2) (node (node (node (node (node p1049 p1049) p1050) p1051) p1049) p1050)) = (node (node (node (node (node v2 v2) (node (node (node (node (node p1049 p1049) p1050) p1051) p1049) p1050)) p1050) v2) (node (node (node (node (node p1049 p1049) p1050) p1051) p1049) p1050))
      rfl
    · rw [op_free hm5 hm14]
      show v0 = (op (op (op (op (node (node v1 v1) v0) (node v0 v2)) v1) v0) v1)
      have hn23 : ¬ c1 (node (node v1 v1) v0) (node v0 v2) := by
        intro h
        obtain ⟨p1087, p1088, p1089, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn24 : ¬ c2 (node (node v1 v1) v0) (node v0 v2) := by
        intro h
        obtain ⟨p1090, p1091, p1092, p1093, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      rw [op_free hn23 hn24]
      show v0 = (op (op (op (node (node (node v1 v1) v0) (node v0 v2)) v1) v0) v1)
      have hn25 : ¬ c1 (node (node (node v1 v1) v0) (node v0 v2)) v1 := by
        intro h
        obtain ⟨p1094, p1095, p1096, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn26 : ¬ c2 (node (node (node v1 v1) v0) (node v0 v2)) v1 := by
        intro h
        obtain ⟨p1097, p1098, p1099, p1100, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      rw [op_free hn25 hn26]
      show v0 = (op (op (node (node (node (node v1 v1) v0) (node v0 v2)) v1) v0) v1)
      have hn27 : ¬ c1 (node (node (node (node v1 v1) v0) (node v0 v2)) v1) v0 := by
        intro h
        obtain ⟨p1101, p1102, p1103, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn28 : ¬ c2 (node (node (node (node v1 v1) v0) (node v0 v2)) v1) v0 := by
        intro h
        obtain ⟨p1104, p1105, p1106, p1107, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      rw [op_free hn27 hn28]
      show v0 = (op (node (node (node (node (node v1 v1) v0) (node v0 v2)) v1) v0) v1)
      have hy29 : c1 (node (node (node (node (node v1 v1) v0) (node v0 v2)) v1) v0) v1 := c1_intro v1 v0 v2
      rw [op_c1 hy29]
      show v0 = v0
      rfl

end MDLab.TermModel.A49485c6722

#print axioms MDLab.TermModel.A49485c6722.law
