/-!
# A term model for  x = (((y*y)*z)*(y*(y*(x*x))))*y  (3 rules)

Written by p8/leanmodel9.py from the exact completion (p8/kb9.py) of the law.  Carrier: all binary trees;
product: the first rule whose left side the pair matches, else the node.  Core Lean 4, no imports.
-/

namespace MDLab.TermModel.A6b6f2ac926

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

/-- rule 1:  (node (node (node X0 X0) X1) (node X0 (node X0 (node X2 X2)))) * X0  ->  X2 -/
def c1 (a b : Tr) : Prop := a = (node (node (node (l (l (l a))) (l (l (l a)))) (r (l a))) (node (l (l (l a))) (node (l (l (l a))) (node (l (r (r (r a)))) (l (r (r (r a)))))))) ∧ b = (l (l (l a)))

instance (a b : Tr) : Decidable (c1 a b) := by unfold c1; exact inferInstance

theorem c1_elim {a b : Tr} (h : c1 a b) : ∃ X0 X1 X2, a = (node (node (node X0 X0) X1) (node X0 (node X0 (node X2 X2)))) ∧ b = X0 :=
  ⟨(l (l (l a))), (r (l a)), (l (r (r (r a)))), h.1, h.2⟩

theorem c1_intro (X0 X1 X2 : Tr) : c1 (node (node (node X0 X0) X1) (node X0 (node X0 (node X2 X2)))) X0 := by
  simp [c1, l, r]

/-- rule 2:  (node (node (node (node (node (node (node X0 X0) (node X0 X0)) X1) (node (node X0 X0) (node (node X0 X0) (node X2 X2)))) (node (node (node (node X0 X0) (node X0 X0)) X1) (node (node X0 X0) (node (node X0 X0) (node X2 X2))))) X3) (node (node (node (node (node X0 X0) (node X0 X0)) X1) (node (node X0 X0) (node (node X0 X0) (node X2 X2)))) X2)) * (node (node (node (node X0 X0) (node X0 X0)) X1) (node (node X0 X0) (node (node X0 X0) (node X2 X2))))  ->  X0 -/
def c2 (a b : Tr) : Prop := a = (node (node (node (node (node (node (node (l (l (l (l (l (l (l a))))))) (l (l (l (l (l (l (l a)))))))) (node (l (l (l (l (l (l (l a))))))) (l (l (l (l (l (l (l a))))))))) (r (l (l (l (l a)))))) (node (node (l (l (l (l (l (l (l a))))))) (l (l (l (l (l (l (l a)))))))) (node (node (l (l (l (l (l (l (l a))))))) (l (l (l (l (l (l (l a)))))))) (node (l (r (r (r (l (l (l a))))))) (l (r (r (r (l (l (l a))))))))))) (node (node (node (node (l (l (l (l (l (l (l a))))))) (l (l (l (l (l (l (l a)))))))) (node (l (l (l (l (l (l (l a))))))) (l (l (l (l (l (l (l a))))))))) (r (l (l (l (l a)))))) (node (node (l (l (l (l (l (l (l a))))))) (l (l (l (l (l (l (l a)))))))) (node (node (l (l (l (l (l (l (l a))))))) (l (l (l (l (l (l (l a)))))))) (node (l (r (r (r (l (l (l a))))))) (l (r (r (r (l (l (l a)))))))))))) (r (l a))) (node (node (node (node (node (l (l (l (l (l (l (l a))))))) (l (l (l (l (l (l (l a)))))))) (node (l (l (l (l (l (l (l a))))))) (l (l (l (l (l (l (l a))))))))) (r (l (l (l (l a)))))) (node (node (l (l (l (l (l (l (l a))))))) (l (l (l (l (l (l (l a)))))))) (node (node (l (l (l (l (l (l (l a))))))) (l (l (l (l (l (l (l a)))))))) (node (l (r (r (r (l (l (l a))))))) (l (r (r (r (l (l (l a))))))))))) (l (r (r (r (l (l (l a))))))))) ∧ b = (node (node (node (node (l (l (l (l (l (l (l a))))))) (l (l (l (l (l (l (l a)))))))) (node (l (l (l (l (l (l (l a))))))) (l (l (l (l (l (l (l a))))))))) (r (l (l (l (l a)))))) (node (node (l (l (l (l (l (l (l a))))))) (l (l (l (l (l (l (l a)))))))) (node (node (l (l (l (l (l (l (l a))))))) (l (l (l (l (l (l (l a)))))))) (node (l (r (r (r (l (l (l a))))))) (l (r (r (r (l (l (l a)))))))))))

instance (a b : Tr) : Decidable (c2 a b) := by unfold c2; exact inferInstance

theorem c2_elim {a b : Tr} (h : c2 a b) : ∃ X0 X1 X2 X3, a = (node (node (node (node (node (node (node X0 X0) (node X0 X0)) X1) (node (node X0 X0) (node (node X0 X0) (node X2 X2)))) (node (node (node (node X0 X0) (node X0 X0)) X1) (node (node X0 X0) (node (node X0 X0) (node X2 X2))))) X3) (node (node (node (node (node X0 X0) (node X0 X0)) X1) (node (node X0 X0) (node (node X0 X0) (node X2 X2)))) X2)) ∧ b = (node (node (node (node X0 X0) (node X0 X0)) X1) (node (node X0 X0) (node (node X0 X0) (node X2 X2)))) :=
  ⟨(l (l (l (l (l (l (l a))))))), (r (l (l (l (l a))))), (l (r (r (r (l (l (l a))))))), (r (l a)), h.1, h.2⟩

theorem c2_intro (X0 X1 X2 X3 : Tr) : c2 (node (node (node (node (node (node (node X0 X0) (node X0 X0)) X1) (node (node X0 X0) (node (node X0 X0) (node X2 X2)))) (node (node (node (node X0 X0) (node X0 X0)) X1) (node (node X0 X0) (node (node X0 X0) (node X2 X2))))) X3) (node (node (node (node (node X0 X0) (node X0 X0)) X1) (node (node X0 X0) (node (node X0 X0) (node X2 X2)))) X2)) (node (node (node (node X0 X0) (node X0 X0)) X1) (node (node X0 X0) (node (node X0 X0) (node X2 X2)))) := by
  simp [c2, l, r]

/-- rule 3:  (node (node (node (node (node (node (node X0 X0) (node X0 X0)) X1) (node (node X0 X0) (node (node X0 X0) (node (node X0 X0) (node X0 X0))))) (node (node (node (node X0 X0) (node X0 X0)) X1) (node (node X0 X0) (node (node X0 X0) (node (node X0 X0) (node X0 X0)))))) X2) (node X0 X0)) * (node (node (node (node X0 X0) (node X0 X0)) X1) (node (node X0 X0) (node (node X0 X0) (node (node X0 X0) (node X0 X0)))))  ->  X0 -/
def c3 (a b : Tr) : Prop := a = (node (node (node (node (node (node (node (l (l (l (l (l (l (l a))))))) (l (l (l (l (l (l (l a)))))))) (node (l (l (l (l (l (l (l a))))))) (l (l (l (l (l (l (l a))))))))) (r (l (l (l (l a)))))) (node (node (l (l (l (l (l (l (l a))))))) (l (l (l (l (l (l (l a)))))))) (node (node (l (l (l (l (l (l (l a))))))) (l (l (l (l (l (l (l a)))))))) (node (node (l (l (l (l (l (l (l a))))))) (l (l (l (l (l (l (l a)))))))) (node (l (l (l (l (l (l (l a))))))) (l (l (l (l (l (l (l a)))))))))))) (node (node (node (node (l (l (l (l (l (l (l a))))))) (l (l (l (l (l (l (l a)))))))) (node (l (l (l (l (l (l (l a))))))) (l (l (l (l (l (l (l a))))))))) (r (l (l (l (l a)))))) (node (node (l (l (l (l (l (l (l a))))))) (l (l (l (l (l (l (l a)))))))) (node (node (l (l (l (l (l (l (l a))))))) (l (l (l (l (l (l (l a)))))))) (node (node (l (l (l (l (l (l (l a))))))) (l (l (l (l (l (l (l a)))))))) (node (l (l (l (l (l (l (l a))))))) (l (l (l (l (l (l (l a))))))))))))) (r (l a))) (node (l (l (l (l (l (l (l a))))))) (l (l (l (l (l (l (l a))))))))) ∧ b = (node (node (node (node (l (l (l (l (l (l (l a))))))) (l (l (l (l (l (l (l a)))))))) (node (l (l (l (l (l (l (l a))))))) (l (l (l (l (l (l (l a))))))))) (r (l (l (l (l a)))))) (node (node (l (l (l (l (l (l (l a))))))) (l (l (l (l (l (l (l a)))))))) (node (node (l (l (l (l (l (l (l a))))))) (l (l (l (l (l (l (l a)))))))) (node (node (l (l (l (l (l (l (l a))))))) (l (l (l (l (l (l (l a)))))))) (node (l (l (l (l (l (l (l a))))))) (l (l (l (l (l (l (l a))))))))))))

instance (a b : Tr) : Decidable (c3 a b) := by unfold c3; exact inferInstance

theorem c3_elim {a b : Tr} (h : c3 a b) : ∃ X0 X1 X2, a = (node (node (node (node (node (node (node X0 X0) (node X0 X0)) X1) (node (node X0 X0) (node (node X0 X0) (node (node X0 X0) (node X0 X0))))) (node (node (node (node X0 X0) (node X0 X0)) X1) (node (node X0 X0) (node (node X0 X0) (node (node X0 X0) (node X0 X0)))))) X2) (node X0 X0)) ∧ b = (node (node (node (node X0 X0) (node X0 X0)) X1) (node (node X0 X0) (node (node X0 X0) (node (node X0 X0) (node X0 X0))))) :=
  ⟨(l (l (l (l (l (l (l a))))))), (r (l (l (l (l a))))), (r (l a)), h.1, h.2⟩

theorem c3_intro (X0 X1 X2 : Tr) : c3 (node (node (node (node (node (node (node X0 X0) (node X0 X0)) X1) (node (node X0 X0) (node (node X0 X0) (node (node X0 X0) (node X0 X0))))) (node (node (node (node X0 X0) (node X0 X0)) X1) (node (node X0 X0) (node (node X0 X0) (node (node X0 X0) (node X0 X0)))))) X2) (node X0 X0)) (node (node (node (node X0 X0) (node X0 X0)) X1) (node (node X0 X0) (node (node X0 X0) (node (node X0 X0) (node X0 X0))))) := by
  simp [c3, l, r]

def op (a b : Tr) : Tr := if c1 a b then (l (r (r (r a)))) else if c2 a b then (l (l (l (l (l (l (l a))))))) else if c3 a b then (l (l (l (l (l (l (l a))))))) else node a b

theorem op_free {a b : Tr} (h1 : ¬ c1 a b) (h2 : ¬ c2 a b) (h3 : ¬ c3 a b) : op a b = node a b := by
  simp [op, h1, h2, h3]

theorem op_c1 {a b : Tr} (h1 : c1 a b) : op a b = (l (r (r (r a)))) := by
  simp [op, h1]

theorem op_c2 {a b : Tr} (h1 : ¬ c1 a b) (h2 : c2 a b) : op a b = (l (l (l (l (l (l (l a))))))) := by
  simp [op, h1, h2]

theorem op_c3 {a b : Tr} (h1 : ¬ c1 a b) (h2 : ¬ c2 a b) (h3 : c3 a b) : op a b = (l (l (l (l (l (l (l a))))))) := by
  simp [op, h1, h2, h3]

theorem law (v0 v1 v2 : Tr) : v0 = (op (op (op (op v1 v1) v2) (op v1 (op v1 (op v0 v0)))) v1) := by
  have hn1 : ¬ c1 v1 v1 := by
    intro h
    obtain ⟨p1000, p1001, p1002, ea, eb⟩ := c1_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    grind [sz]
  have hn2 : ¬ c2 v1 v1 := by
    intro h
    obtain ⟨p1003, p1004, p1005, p1006, ea, eb⟩ := c2_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    grind [sz]
  have hn3 : ¬ c3 v1 v1 := by
    intro h
    obtain ⟨p1007, p1008, p1009, ea, eb⟩ := c3_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    grind [sz]
  rw [op_free hn1 hn2 hn3]
  show v0 = (op (op (op (node v1 v1) v2) (op v1 (op v1 (op v0 v0)))) v1)
  have hn4 : ¬ c1 (node v1 v1) v2 := by
    intro h
    obtain ⟨p1010, p1011, p1012, ea, eb⟩ := c1_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    grind [sz]
  have hn5 : ¬ c2 (node v1 v1) v2 := by
    intro h
    obtain ⟨p1013, p1014, p1015, p1016, ea, eb⟩ := c2_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    grind [sz]
  have hn6 : ¬ c3 (node v1 v1) v2 := by
    intro h
    obtain ⟨p1017, p1018, p1019, ea, eb⟩ := c3_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    grind [sz]
  rw [op_free hn4 hn5 hn6]
  show v0 = (op (op (node (node v1 v1) v2) (op v1 (op v1 (op v0 v0)))) v1)
  have hn7 : ¬ c1 v0 v0 := by
    intro h
    obtain ⟨p1020, p1021, p1022, ea, eb⟩ := c1_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    grind [sz]
  have hn8 : ¬ c2 v0 v0 := by
    intro h
    obtain ⟨p1023, p1024, p1025, p1026, ea, eb⟩ := c2_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    grind [sz]
  have hn9 : ¬ c3 v0 v0 := by
    intro h
    obtain ⟨p1027, p1028, p1029, ea, eb⟩ := c3_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    grind [sz]
  rw [op_free hn7 hn8 hn9]
  show v0 = (op (op (node (node v1 v1) v2) (op v1 (op v1 (node v0 v0)))) v1)
  by_cases hm10 : c1 v1 (node v0 v0)
  · obtain ⟨p1030, p1031, p1032, ea10, eb10⟩ := c1_elim hm10
    have e10_0 : (node (node (node (node v0 v0) (node v0 v0)) p1031) (node (node v0 v0) (node (node v0 v0) (node p1032 p1032)))) = v1 := by grind
    subst e10_0
    have e10_1 : (node v0 v0) = p1030 := by grind
    subst e10_1
    rw [op_c1 hm10]
    show v0 = (op (op (node (node (node (node (node (node v0 v0) (node v0 v0)) p1031) (node (node v0 v0) (node (node v0 v0) (node p1032 p1032)))) (node (node (node (node v0 v0) (node v0 v0)) p1031) (node (node v0 v0) (node (node v0 v0) (node p1032 p1032))))) v2) (op (node (node (node (node v0 v0) (node v0 v0)) p1031) (node (node v0 v0) (node (node v0 v0) (node p1032 p1032)))) p1032)) (node (node (node (node v0 v0) (node v0 v0)) p1031) (node (node v0 v0) (node (node v0 v0) (node p1032 p1032)))))
    by_cases hm11 : c1 (node (node (node (node v0 v0) (node v0 v0)) p1031) (node (node v0 v0) (node (node v0 v0) (node p1032 p1032)))) p1032
    · obtain ⟨p1036, p1037, p1038, ea11, eb11⟩ := c1_elim hm11
      have e11_0 : (node v0 v0) = p1032 := by grind
      subst e11_0
      have e11_1 : (node v0 v0) = p1036 := by grind
      subst e11_1
      have e11_2 : p1031 = p1037 := by grind
      subst e11_2
      have e11_3 : (node v0 v0) = p1038 := by grind
      subst e11_3
      rw [op_c1 hm11]
      show v0 = (op (op (node (node (node (node (node (node v0 v0) (node v0 v0)) p1031) (node (node v0 v0) (node (node v0 v0) (node (node v0 v0) (node v0 v0))))) (node (node (node (node v0 v0) (node v0 v0)) p1031) (node (node v0 v0) (node (node v0 v0) (node (node v0 v0) (node v0 v0)))))) v2) (node v0 v0)) (node (node (node (node v0 v0) (node v0 v0)) p1031) (node (node v0 v0) (node (node v0 v0) (node (node v0 v0) (node v0 v0))))))
      have hn12 : ¬ c1 (node (node (node (node (node (node v0 v0) (node v0 v0)) p1031) (node (node v0 v0) (node (node v0 v0) (node (node v0 v0) (node v0 v0))))) (node (node (node (node v0 v0) (node v0 v0)) p1031) (node (node v0 v0) (node (node v0 v0) (node (node v0 v0) (node v0 v0)))))) v2) (node v0 v0) := by
        intro h
        obtain ⟨p1042, p1043, p1044, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        grind [sz]
      have hn13 : ¬ c2 (node (node (node (node (node (node v0 v0) (node v0 v0)) p1031) (node (node v0 v0) (node (node v0 v0) (node (node v0 v0) (node v0 v0))))) (node (node (node (node v0 v0) (node v0 v0)) p1031) (node (node v0 v0) (node (node v0 v0) (node (node v0 v0) (node v0 v0)))))) v2) (node v0 v0) := by
        intro h
        obtain ⟨p1045, p1046, p1047, p1048, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        grind [sz]
      have hn14 : ¬ c3 (node (node (node (node (node (node v0 v0) (node v0 v0)) p1031) (node (node v0 v0) (node (node v0 v0) (node (node v0 v0) (node v0 v0))))) (node (node (node (node v0 v0) (node v0 v0)) p1031) (node (node v0 v0) (node (node v0 v0) (node (node v0 v0) (node v0 v0)))))) v2) (node v0 v0) := by
        intro h
        obtain ⟨p1049, p1050, p1051, ea, eb⟩ := c3_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        grind [sz]
      rw [op_free hn12 hn13 hn14]
      show v0 = (op (node (node (node (node (node (node (node v0 v0) (node v0 v0)) p1031) (node (node v0 v0) (node (node v0 v0) (node (node v0 v0) (node v0 v0))))) (node (node (node (node v0 v0) (node v0 v0)) p1031) (node (node v0 v0) (node (node v0 v0) (node (node v0 v0) (node v0 v0)))))) v2) (node v0 v0)) (node (node (node (node v0 v0) (node v0 v0)) p1031) (node (node v0 v0) (node (node v0 v0) (node (node v0 v0) (node v0 v0))))))
      have hn15 : ¬ c1 (node (node (node (node (node (node (node v0 v0) (node v0 v0)) p1031) (node (node v0 v0) (node (node v0 v0) (node (node v0 v0) (node v0 v0))))) (node (node (node (node v0 v0) (node v0 v0)) p1031) (node (node v0 v0) (node (node v0 v0) (node (node v0 v0) (node v0 v0)))))) v2) (node v0 v0)) (node (node (node (node v0 v0) (node v0 v0)) p1031) (node (node v0 v0) (node (node v0 v0) (node (node v0 v0) (node v0 v0))))) := by
        intro h
        obtain ⟨p1052, p1053, p1054, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        grind [sz]
      have hn16 : ¬ c2 (node (node (node (node (node (node (node v0 v0) (node v0 v0)) p1031) (node (node v0 v0) (node (node v0 v0) (node (node v0 v0) (node v0 v0))))) (node (node (node (node v0 v0) (node v0 v0)) p1031) (node (node v0 v0) (node (node v0 v0) (node (node v0 v0) (node v0 v0)))))) v2) (node v0 v0)) (node (node (node (node v0 v0) (node v0 v0)) p1031) (node (node v0 v0) (node (node v0 v0) (node (node v0 v0) (node v0 v0))))) := by
        intro h
        obtain ⟨p1055, p1056, p1057, p1058, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        grind [sz]
      have hy17 : c3 (node (node (node (node (node (node (node v0 v0) (node v0 v0)) p1031) (node (node v0 v0) (node (node v0 v0) (node (node v0 v0) (node v0 v0))))) (node (node (node (node v0 v0) (node v0 v0)) p1031) (node (node v0 v0) (node (node v0 v0) (node (node v0 v0) (node v0 v0)))))) v2) (node v0 v0)) (node (node (node (node v0 v0) (node v0 v0)) p1031) (node (node v0 v0) (node (node v0 v0) (node (node v0 v0) (node v0 v0))))) := c3_intro v0 p1031 v2
      rw [op_c3 hn15 hn16 hy17]
      show v0 = v0
      rfl
    · have hn18 : ¬ c2 (node (node (node (node v0 v0) (node v0 v0)) p1031) (node (node v0 v0) (node (node v0 v0) (node p1032 p1032)))) p1032 := by
        intro h
        obtain ⟨p1062, p1063, p1064, p1065, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        grind [sz]
      have hn19 : ¬ c3 (node (node (node (node v0 v0) (node v0 v0)) p1031) (node (node v0 v0) (node (node v0 v0) (node p1032 p1032)))) p1032 := by
        intro h
        obtain ⟨p1066, p1067, p1068, ea, eb⟩ := c3_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        grind [sz]
      rw [op_free hm11 hn18 hn19]
      show v0 = (op (op (node (node (node (node (node (node v0 v0) (node v0 v0)) p1031) (node (node v0 v0) (node (node v0 v0) (node p1032 p1032)))) (node (node (node (node v0 v0) (node v0 v0)) p1031) (node (node v0 v0) (node (node v0 v0) (node p1032 p1032))))) v2) (node (node (node (node (node v0 v0) (node v0 v0)) p1031) (node (node v0 v0) (node (node v0 v0) (node p1032 p1032)))) p1032)) (node (node (node (node v0 v0) (node v0 v0)) p1031) (node (node v0 v0) (node (node v0 v0) (node p1032 p1032)))))
      have hn20 : ¬ c1 (node (node (node (node (node (node v0 v0) (node v0 v0)) p1031) (node (node v0 v0) (node (node v0 v0) (node p1032 p1032)))) (node (node (node (node v0 v0) (node v0 v0)) p1031) (node (node v0 v0) (node (node v0 v0) (node p1032 p1032))))) v2) (node (node (node (node (node v0 v0) (node v0 v0)) p1031) (node (node v0 v0) (node (node v0 v0) (node p1032 p1032)))) p1032) := by
        intro h
        obtain ⟨p1069, p1070, p1071, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        grind [sz]
      have hn21 : ¬ c2 (node (node (node (node (node (node v0 v0) (node v0 v0)) p1031) (node (node v0 v0) (node (node v0 v0) (node p1032 p1032)))) (node (node (node (node v0 v0) (node v0 v0)) p1031) (node (node v0 v0) (node (node v0 v0) (node p1032 p1032))))) v2) (node (node (node (node (node v0 v0) (node v0 v0)) p1031) (node (node v0 v0) (node (node v0 v0) (node p1032 p1032)))) p1032) := by
        intro h
        obtain ⟨p1072, p1073, p1074, p1075, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        grind [sz]
      have hn22 : ¬ c3 (node (node (node (node (node (node v0 v0) (node v0 v0)) p1031) (node (node v0 v0) (node (node v0 v0) (node p1032 p1032)))) (node (node (node (node v0 v0) (node v0 v0)) p1031) (node (node v0 v0) (node (node v0 v0) (node p1032 p1032))))) v2) (node (node (node (node (node v0 v0) (node v0 v0)) p1031) (node (node v0 v0) (node (node v0 v0) (node p1032 p1032)))) p1032) := by
        intro h
        obtain ⟨p1076, p1077, p1078, ea, eb⟩ := c3_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        grind [sz]
      rw [op_free hn20 hn21 hn22]
      show v0 = (op (node (node (node (node (node (node (node v0 v0) (node v0 v0)) p1031) (node (node v0 v0) (node (node v0 v0) (node p1032 p1032)))) (node (node (node (node v0 v0) (node v0 v0)) p1031) (node (node v0 v0) (node (node v0 v0) (node p1032 p1032))))) v2) (node (node (node (node (node v0 v0) (node v0 v0)) p1031) (node (node v0 v0) (node (node v0 v0) (node p1032 p1032)))) p1032)) (node (node (node (node v0 v0) (node v0 v0)) p1031) (node (node v0 v0) (node (node v0 v0) (node p1032 p1032)))))
      have hn23 : ¬ c1 (node (node (node (node (node (node (node v0 v0) (node v0 v0)) p1031) (node (node v0 v0) (node (node v0 v0) (node p1032 p1032)))) (node (node (node (node v0 v0) (node v0 v0)) p1031) (node (node v0 v0) (node (node v0 v0) (node p1032 p1032))))) v2) (node (node (node (node (node v0 v0) (node v0 v0)) p1031) (node (node v0 v0) (node (node v0 v0) (node p1032 p1032)))) p1032)) (node (node (node (node v0 v0) (node v0 v0)) p1031) (node (node v0 v0) (node (node v0 v0) (node p1032 p1032)))) := by
        intro h
        obtain ⟨p1079, p1080, p1081, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        grind [sz]
      have hy24 : c2 (node (node (node (node (node (node (node v0 v0) (node v0 v0)) p1031) (node (node v0 v0) (node (node v0 v0) (node p1032 p1032)))) (node (node (node (node v0 v0) (node v0 v0)) p1031) (node (node v0 v0) (node (node v0 v0) (node p1032 p1032))))) v2) (node (node (node (node (node v0 v0) (node v0 v0)) p1031) (node (node v0 v0) (node (node v0 v0) (node p1032 p1032)))) p1032)) (node (node (node (node v0 v0) (node v0 v0)) p1031) (node (node v0 v0) (node (node v0 v0) (node p1032 p1032)))) := c2_intro v0 p1031 p1032 v2
      rw [op_c2 hn23 hy24]
      show v0 = v0
      rfl
  · have hn25 : ¬ c2 v1 (node v0 v0) := by
      intro h
      obtain ⟨p1086, p1087, p1088, p1089, ea, eb⟩ := c2_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      grind [sz]
    have hn26 : ¬ c3 v1 (node v0 v0) := by
      intro h
      obtain ⟨p1090, p1091, p1092, ea, eb⟩ := c3_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      grind [sz]
    rw [op_free hm10 hn25 hn26]
    show v0 = (op (op (node (node v1 v1) v2) (op v1 (node v1 (node v0 v0)))) v1)
    have hn27 : ¬ c1 v1 (node v1 (node v0 v0)) := by
      intro h
      obtain ⟨p1093, p1094, p1095, ea, eb⟩ := c1_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      grind [sz]
    have hn28 : ¬ c2 v1 (node v1 (node v0 v0)) := by
      intro h
      obtain ⟨p1096, p1097, p1098, p1099, ea, eb⟩ := c2_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      grind [sz]
    have hn29 : ¬ c3 v1 (node v1 (node v0 v0)) := by
      intro h
      obtain ⟨p1100, p1101, p1102, ea, eb⟩ := c3_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      grind [sz]
    rw [op_free hn27 hn28 hn29]
    show v0 = (op (op (node (node v1 v1) v2) (node v1 (node v1 (node v0 v0)))) v1)
    have hn30 : ¬ c1 (node (node v1 v1) v2) (node v1 (node v1 (node v0 v0))) := by
      intro h
      obtain ⟨p1103, p1104, p1105, ea, eb⟩ := c1_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      grind [sz]
    have hn31 : ¬ c2 (node (node v1 v1) v2) (node v1 (node v1 (node v0 v0))) := by
      intro h
      obtain ⟨p1106, p1107, p1108, p1109, ea, eb⟩ := c2_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      grind [sz]
    have hn32 : ¬ c3 (node (node v1 v1) v2) (node v1 (node v1 (node v0 v0))) := by
      intro h
      obtain ⟨p1110, p1111, p1112, ea, eb⟩ := c3_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      grind [sz]
    rw [op_free hn30 hn31 hn32]
    show v0 = (op (node (node (node v1 v1) v2) (node v1 (node v1 (node v0 v0)))) v1)
    have hy33 : c1 (node (node (node v1 v1) v2) (node v1 (node v1 (node v0 v0)))) v1 := c1_intro v1 v2 v0
    rw [op_c1 hy33]
    show v0 = v0
    rfl

end MDLab.TermModel.A6b6f2ac926

#print axioms MDLab.TermModel.A6b6f2ac926.law
