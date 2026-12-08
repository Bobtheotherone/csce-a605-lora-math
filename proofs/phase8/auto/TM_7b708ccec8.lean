/-!
# A term model for  x = (y*x)*((x*((z*(y*y))*y))*y)  (2 rules)

Written by p8/leanmodel9.py from the exact completion (p8/kb9.py) of the law.  Carrier: all binary trees;
product: the first rule whose left side the pair matches, else the node.  Core Lean 4, no imports.
-/

namespace MDLab.TermModel.A7b708ccec8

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

/-- rule 1:  (node X0 X1) * (node (node X1 (node (node X2 (node X0 X0)) X0)) X0)  ->  X1 -/
def c1 (a b : Tr) : Prop := a = (node (l a) (r a)) ∧ b = (node (node (r a) (node (node (l (l (r (l b)))) (node (l a) (l a))) (l a))) (l a))

instance (a b : Tr) : Decidable (c1 a b) := by unfold c1; exact inferInstance

theorem c1_elim {a b : Tr} (h : c1 a b) : ∃ X0 X1 X2, a = (node X0 X1) ∧ b = (node (node X1 (node (node X2 (node X0 X0)) X0)) X0) :=
  ⟨(l a), (r a), (l (l (r (l b)))), h.1, h.2⟩

theorem c1_intro (X0 X1 X2 : Tr) : c1 (node X0 X1) (node (node X1 (node (node X2 (node X0 X0)) X0)) X0) := by
  simp [c1, l, r]

/-- rule 2:  X0 * (node (node (node (node X0 (node (node X1 (node X2 X2)) X2)) X2) (node (node X3 (node X4 X4)) X4)) X4)  ->  (node (node X0 (node (node X1 (node X2 X2)) X2)) X2) -/
def c2 (a b : Tr) : Prop := b = (node (node (node (node a (node (node (l (l (r (l (l (l b)))))) (node (l (r (l (r (l (l (l b))))))) (l (r (l (r (l (l (l b))))))))) (l (r (l (r (l (l (l b))))))))) (l (r (l (r (l (l (l b)))))))) (node (node (l (l (r (l b)))) (node (l (r (l (r (l b))))) (l (r (l (r (l b))))))) (l (r (l (r (l b))))))) (l (r (l (r (l b))))))

instance (a b : Tr) : Decidable (c2 a b) := by unfold c2; exact inferInstance

theorem c2_elim {a b : Tr} (h : c2 a b) : ∃ X0 X1 X2 X3 X4, a = X0 ∧ b = (node (node (node (node X0 (node (node X1 (node X2 X2)) X2)) X2) (node (node X3 (node X4 X4)) X4)) X4) :=
  ⟨a, (l (l (r (l (l (l b)))))), (l (r (l (r (l (l (l b))))))), (l (l (r (l b)))), (l (r (l (r (l b))))), rfl, h⟩

theorem c2_intro (X0 X1 X2 X3 X4 : Tr) : c2 X0 (node (node (node (node X0 (node (node X1 (node X2 X2)) X2)) X2) (node (node X3 (node X4 X4)) X4)) X4) := by
  simp [c2, l, r]

def op (a b : Tr) : Tr := if c1 a b then (r a) else if c2 a b then (node (node a (node (node (l (l (r (l (l (l b)))))) (node (l (r (l (r (l (l (l b))))))) (l (r (l (r (l (l (l b))))))))) (l (r (l (r (l (l (l b))))))))) (l (r (l (r (l (l (l b)))))))) else node a b

theorem op_free {a b : Tr} (h1 : ¬ c1 a b) (h2 : ¬ c2 a b) : op a b = node a b := by
  simp [op, h1, h2]

theorem op_c1 {a b : Tr} (h1 : c1 a b) : op a b = (r a) := by
  simp [op, h1]

theorem op_c2 {a b : Tr} (h1 : ¬ c1 a b) (h2 : c2 a b) : op a b = (node (node a (node (node (l (l (r (l (l (l b)))))) (node (l (r (l (r (l (l (l b))))))) (l (r (l (r (l (l (l b))))))))) (l (r (l (r (l (l (l b))))))))) (l (r (l (r (l (l (l b)))))))) := by
  simp [op, h1, h2]

theorem law (v0 v1 v2 : Tr) : v0 = (op (op v1 v0) (op (op v0 (op (op v2 (op v1 v1)) v1)) v1)) := by
  by_cases hm1 : c1 v1 v0
  · obtain ⟨p1000, p1001, p1002, ea1, eb1⟩ := c1_elim hm1
    have e1_0 : (node (node p1001 (node (node p1002 (node p1000 p1000)) p1000)) p1000) = v0 := by grind
    subst e1_0
    have e1_1 : (node p1000 p1001) = v1 := by grind
    subst e1_1
    rw [op_c1 hm1]
    show (node (node p1001 (node (node p1002 (node p1000 p1000)) p1000)) p1000) = (op p1001 (op (op (node (node p1001 (node (node p1002 (node p1000 p1000)) p1000)) p1000) (op (op v2 (op (node p1000 p1001) (node p1000 p1001))) (node p1000 p1001))) (node p1000 p1001)))
    have hn2 : ¬ c1 (node p1000 p1001) (node p1000 p1001) := by
      intro h
      obtain ⟨p1006, p1007, p1008, ea, eb⟩ := c1_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    have hn3 : ¬ c2 (node p1000 p1001) (node p1000 p1001) := by
      intro h
      obtain ⟨p1009, p1010, p1011, p1012, p1013, ea, eb⟩ := c2_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    rw [op_free hn2 hn3]
    show (node (node p1001 (node (node p1002 (node p1000 p1000)) p1000)) p1000) = (op p1001 (op (op (node (node p1001 (node (node p1002 (node p1000 p1000)) p1000)) p1000) (op (op v2 (node (node p1000 p1001) (node p1000 p1001))) (node p1000 p1001))) (node p1000 p1001)))
    have hn4 : ¬ c1 v2 (node (node p1000 p1001) (node p1000 p1001)) := by
      intro h
      obtain ⟨p1014, p1015, p1016, ea, eb⟩ := c1_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    have hn5 : ¬ c2 v2 (node (node p1000 p1001) (node p1000 p1001)) := by
      intro h
      obtain ⟨p1017, p1018, p1019, p1020, p1021, ea, eb⟩ := c2_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    rw [op_free hn4 hn5]
    show (node (node p1001 (node (node p1002 (node p1000 p1000)) p1000)) p1000) = (op p1001 (op (op (node (node p1001 (node (node p1002 (node p1000 p1000)) p1000)) p1000) (op (node v2 (node (node p1000 p1001) (node p1000 p1001))) (node p1000 p1001))) (node p1000 p1001)))
    have hn6 : ¬ c1 (node v2 (node (node p1000 p1001) (node p1000 p1001))) (node p1000 p1001) := by
      intro h
      obtain ⟨p1022, p1023, p1024, ea, eb⟩ := c1_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    have hn7 : ¬ c2 (node v2 (node (node p1000 p1001) (node p1000 p1001))) (node p1000 p1001) := by
      intro h
      obtain ⟨p1025, p1026, p1027, p1028, p1029, ea, eb⟩ := c2_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    rw [op_free hn6 hn7]
    show (node (node p1001 (node (node p1002 (node p1000 p1000)) p1000)) p1000) = (op p1001 (op (op (node (node p1001 (node (node p1002 (node p1000 p1000)) p1000)) p1000) (node (node v2 (node (node p1000 p1001) (node p1000 p1001))) (node p1000 p1001))) (node p1000 p1001)))
    have hn8 : ¬ c1 (node (node p1001 (node (node p1002 (node p1000 p1000)) p1000)) p1000) (node (node v2 (node (node p1000 p1001) (node p1000 p1001))) (node p1000 p1001)) := by
      intro h
      obtain ⟨p1030, p1031, p1032, ea, eb⟩ := c1_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    have hn9 : ¬ c2 (node (node p1001 (node (node p1002 (node p1000 p1000)) p1000)) p1000) (node (node v2 (node (node p1000 p1001) (node p1000 p1001))) (node p1000 p1001)) := by
      intro h
      obtain ⟨p1033, p1034, p1035, p1036, p1037, ea, eb⟩ := c2_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    rw [op_free hn8 hn9]
    show (node (node p1001 (node (node p1002 (node p1000 p1000)) p1000)) p1000) = (op p1001 (op (node (node (node p1001 (node (node p1002 (node p1000 p1000)) p1000)) p1000) (node (node v2 (node (node p1000 p1001) (node p1000 p1001))) (node p1000 p1001))) (node p1000 p1001)))
    have hn10 : ¬ c1 (node (node (node p1001 (node (node p1002 (node p1000 p1000)) p1000)) p1000) (node (node v2 (node (node p1000 p1001) (node p1000 p1001))) (node p1000 p1001))) (node p1000 p1001) := by
      intro h
      obtain ⟨p1038, p1039, p1040, ea, eb⟩ := c1_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    have hn11 : ¬ c2 (node (node (node p1001 (node (node p1002 (node p1000 p1000)) p1000)) p1000) (node (node v2 (node (node p1000 p1001) (node p1000 p1001))) (node p1000 p1001))) (node p1000 p1001) := by
      intro h
      obtain ⟨p1041, p1042, p1043, p1044, p1045, ea, eb⟩ := c2_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    rw [op_free hn10 hn11]
    show (node (node p1001 (node (node p1002 (node p1000 p1000)) p1000)) p1000) = (op p1001 (node (node (node (node p1001 (node (node p1002 (node p1000 p1000)) p1000)) p1000) (node (node v2 (node (node p1000 p1001) (node p1000 p1001))) (node p1000 p1001))) (node p1000 p1001)))
    have hn12 : ¬ c1 p1001 (node (node (node (node p1001 (node (node p1002 (node p1000 p1000)) p1000)) p1000) (node (node v2 (node (node p1000 p1001) (node p1000 p1001))) (node p1000 p1001))) (node p1000 p1001)) := by
      intro h
      obtain ⟨p1046, p1047, p1048, ea, eb⟩ := c1_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    have hy13 : c2 p1001 (node (node (node (node p1001 (node (node p1002 (node p1000 p1000)) p1000)) p1000) (node (node v2 (node (node p1000 p1001) (node p1000 p1001))) (node p1000 p1001))) (node p1000 p1001)) := c2_intro p1001 p1002 p1000 v2 (node p1000 p1001)
    rw [op_c2 hn12 hy13]
    show (node (node p1001 (node (node p1002 (node p1000 p1000)) p1000)) p1000) = (node (node p1001 (node (node p1002 (node p1000 p1000)) p1000)) p1000)
    rfl
  · by_cases hm14 : c2 v1 v0
    · obtain ⟨p1054, p1055, p1056, p1057, p1058, ea14, eb14⟩ := c2_elim hm14
      have e14_0 : (node (node (node (node v1 (node (node p1055 (node p1056 p1056)) p1056)) p1056) (node (node p1057 (node p1058 p1058)) p1058)) p1058) = v0 := by grind
      subst e14_0
      have e14_1 : v1 = p1054 := by grind
      subst e14_1
      rw [op_c2 hm1 hm14]
      show (node (node (node (node v1 (node (node p1055 (node p1056 p1056)) p1056)) p1056) (node (node p1057 (node p1058 p1058)) p1058)) p1058) = (op (node (node v1 (node (node p1055 (node p1056 p1056)) p1056)) p1056) (op (op (node (node (node (node v1 (node (node p1055 (node p1056 p1056)) p1056)) p1056) (node (node p1057 (node p1058 p1058)) p1058)) p1058) (op (op v2 (op v1 v1)) v1)) v1))
      have hn15 : ¬ c1 v1 v1 := by
        intro h
        obtain ⟨p1067, p1068, p1069, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn16 : ¬ c2 v1 v1 := by
        intro h
        obtain ⟨p1070, p1071, p1072, p1073, p1074, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      rw [op_free hn15 hn16]
      show (node (node (node (node v1 (node (node p1055 (node p1056 p1056)) p1056)) p1056) (node (node p1057 (node p1058 p1058)) p1058)) p1058) = (op (node (node v1 (node (node p1055 (node p1056 p1056)) p1056)) p1056) (op (op (node (node (node (node v1 (node (node p1055 (node p1056 p1056)) p1056)) p1056) (node (node p1057 (node p1058 p1058)) p1058)) p1058) (op (op v2 (node v1 v1)) v1)) v1))
      have hn17 : ¬ c1 v2 (node v1 v1) := by
        intro h
        obtain ⟨p1075, p1076, p1077, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn18 : ¬ c2 v2 (node v1 v1) := by
        intro h
        obtain ⟨p1078, p1079, p1080, p1081, p1082, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      rw [op_free hn17 hn18]
      show (node (node (node (node v1 (node (node p1055 (node p1056 p1056)) p1056)) p1056) (node (node p1057 (node p1058 p1058)) p1058)) p1058) = (op (node (node v1 (node (node p1055 (node p1056 p1056)) p1056)) p1056) (op (op (node (node (node (node v1 (node (node p1055 (node p1056 p1056)) p1056)) p1056) (node (node p1057 (node p1058 p1058)) p1058)) p1058) (op (node v2 (node v1 v1)) v1)) v1))
      have hn19 : ¬ c1 (node v2 (node v1 v1)) v1 := by
        intro h
        obtain ⟨p1083, p1084, p1085, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn20 : ¬ c2 (node v2 (node v1 v1)) v1 := by
        intro h
        obtain ⟨p1086, p1087, p1088, p1089, p1090, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      rw [op_free hn19 hn20]
      show (node (node (node (node v1 (node (node p1055 (node p1056 p1056)) p1056)) p1056) (node (node p1057 (node p1058 p1058)) p1058)) p1058) = (op (node (node v1 (node (node p1055 (node p1056 p1056)) p1056)) p1056) (op (op (node (node (node (node v1 (node (node p1055 (node p1056 p1056)) p1056)) p1056) (node (node p1057 (node p1058 p1058)) p1058)) p1058) (node (node v2 (node v1 v1)) v1)) v1))
      have hn21 : ¬ c1 (node (node (node (node v1 (node (node p1055 (node p1056 p1056)) p1056)) p1056) (node (node p1057 (node p1058 p1058)) p1058)) p1058) (node (node v2 (node v1 v1)) v1) := by
        intro h
        obtain ⟨p1091, p1092, p1093, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn22 : ¬ c2 (node (node (node (node v1 (node (node p1055 (node p1056 p1056)) p1056)) p1056) (node (node p1057 (node p1058 p1058)) p1058)) p1058) (node (node v2 (node v1 v1)) v1) := by
        intro h
        obtain ⟨p1094, p1095, p1096, p1097, p1098, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      rw [op_free hn21 hn22]
      show (node (node (node (node v1 (node (node p1055 (node p1056 p1056)) p1056)) p1056) (node (node p1057 (node p1058 p1058)) p1058)) p1058) = (op (node (node v1 (node (node p1055 (node p1056 p1056)) p1056)) p1056) (op (node (node (node (node (node v1 (node (node p1055 (node p1056 p1056)) p1056)) p1056) (node (node p1057 (node p1058 p1058)) p1058)) p1058) (node (node v2 (node v1 v1)) v1)) v1))
      have hn23 : ¬ c1 (node (node (node (node (node v1 (node (node p1055 (node p1056 p1056)) p1056)) p1056) (node (node p1057 (node p1058 p1058)) p1058)) p1058) (node (node v2 (node v1 v1)) v1)) v1 := by
        intro h
        obtain ⟨p1099, p1100, p1101, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn24 : ¬ c2 (node (node (node (node (node v1 (node (node p1055 (node p1056 p1056)) p1056)) p1056) (node (node p1057 (node p1058 p1058)) p1058)) p1058) (node (node v2 (node v1 v1)) v1)) v1 := by
        intro h
        obtain ⟨p1102, p1103, p1104, p1105, p1106, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      rw [op_free hn23 hn24]
      show (node (node (node (node v1 (node (node p1055 (node p1056 p1056)) p1056)) p1056) (node (node p1057 (node p1058 p1058)) p1058)) p1058) = (op (node (node v1 (node (node p1055 (node p1056 p1056)) p1056)) p1056) (node (node (node (node (node (node v1 (node (node p1055 (node p1056 p1056)) p1056)) p1056) (node (node p1057 (node p1058 p1058)) p1058)) p1058) (node (node v2 (node v1 v1)) v1)) v1))
      have hn25 : ¬ c1 (node (node v1 (node (node p1055 (node p1056 p1056)) p1056)) p1056) (node (node (node (node (node (node v1 (node (node p1055 (node p1056 p1056)) p1056)) p1056) (node (node p1057 (node p1058 p1058)) p1058)) p1058) (node (node v2 (node v1 v1)) v1)) v1) := by
        intro h
        obtain ⟨p1107, p1108, p1109, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hy26 : c2 (node (node v1 (node (node p1055 (node p1056 p1056)) p1056)) p1056) (node (node (node (node (node (node v1 (node (node p1055 (node p1056 p1056)) p1056)) p1056) (node (node p1057 (node p1058 p1058)) p1058)) p1058) (node (node v2 (node v1 v1)) v1)) v1) := c2_intro (node (node v1 (node (node p1055 (node p1056 p1056)) p1056)) p1056) p1057 p1058 v2 v1
      rw [op_c2 hn25 hy26]
      show (node (node (node (node v1 (node (node p1055 (node p1056 p1056)) p1056)) p1056) (node (node p1057 (node p1058 p1058)) p1058)) p1058) = (node (node (node (node v1 (node (node p1055 (node p1056 p1056)) p1056)) p1056) (node (node p1057 (node p1058 p1058)) p1058)) p1058)
      rfl
    · rw [op_free hm1 hm14]
      show v0 = (op (node v1 v0) (op (op v0 (op (op v2 (op v1 v1)) v1)) v1))
      have hn27 : ¬ c1 v1 v1 := by
        intro h
        obtain ⟨p1115, p1116, p1117, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn28 : ¬ c2 v1 v1 := by
        intro h
        obtain ⟨p1118, p1119, p1120, p1121, p1122, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      rw [op_free hn27 hn28]
      show v0 = (op (node v1 v0) (op (op v0 (op (op v2 (node v1 v1)) v1)) v1))
      have hn29 : ¬ c1 v2 (node v1 v1) := by
        intro h
        obtain ⟨p1123, p1124, p1125, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn30 : ¬ c2 v2 (node v1 v1) := by
        intro h
        obtain ⟨p1126, p1127, p1128, p1129, p1130, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      rw [op_free hn29 hn30]
      show v0 = (op (node v1 v0) (op (op v0 (op (node v2 (node v1 v1)) v1)) v1))
      have hn31 : ¬ c1 (node v2 (node v1 v1)) v1 := by
        intro h
        obtain ⟨p1131, p1132, p1133, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn32 : ¬ c2 (node v2 (node v1 v1)) v1 := by
        intro h
        obtain ⟨p1134, p1135, p1136, p1137, p1138, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      rw [op_free hn31 hn32]
      show v0 = (op (node v1 v0) (op (op v0 (node (node v2 (node v1 v1)) v1)) v1))
      have hn33 : ¬ c1 v0 (node (node v2 (node v1 v1)) v1) := by
        intro h
        obtain ⟨p1139, p1140, p1141, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn34 : ¬ c2 v0 (node (node v2 (node v1 v1)) v1) := by
        intro h
        obtain ⟨p1142, p1143, p1144, p1145, p1146, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      rw [op_free hn33 hn34]
      show v0 = (op (node v1 v0) (op (node v0 (node (node v2 (node v1 v1)) v1)) v1))
      have hn35 : ¬ c1 (node v0 (node (node v2 (node v1 v1)) v1)) v1 := by
        intro h
        obtain ⟨p1147, p1148, p1149, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn36 : ¬ c2 (node v0 (node (node v2 (node v1 v1)) v1)) v1 := by
        intro h
        obtain ⟨p1150, p1151, p1152, p1153, p1154, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      rw [op_free hn35 hn36]
      show v0 = (op (node v1 v0) (node (node v0 (node (node v2 (node v1 v1)) v1)) v1))
      have hy37 : c1 (node v1 v0) (node (node v0 (node (node v2 (node v1 v1)) v1)) v1) := c1_intro v1 v0 v2
      rw [op_c1 hy37]
      show v0 = v0
      rfl

end MDLab.TermModel.A7b708ccec8

#print axioms MDLab.TermModel.A7b708ccec8.law
