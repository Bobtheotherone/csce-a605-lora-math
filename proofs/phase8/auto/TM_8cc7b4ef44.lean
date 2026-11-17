/-!
# A term model for  x = ((y*z)*y)*(x*(y*(y*(y*y))))  (5 rules)

Written by p8/leanmodel9.py from the exact completion (p8/kb9.py) of the law.  Carrier: all binary trees;
product: the first rule whose left side the pair matches, else the node.  Core Lean 4, no imports.
-/

namespace MDLab.TermModel.A8cc7b4ef44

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

/-- rule 1:  (node (node X0 X1) X0) * (node X2 (node X0 (node X0 (node X0 X0))))  ->  X2 -/
def c1 (a b : Tr) : Prop := a = (node (node (l (l a)) (r (l a))) (l (l a))) ∧ b = (node (l b) (node (l (l a)) (node (l (l a)) (node (l (l a)) (l (l a))))))

instance (a b : Tr) : Decidable (c1 a b) := by unfold c1; exact inferInstance

theorem c1_elim {a b : Tr} (h : c1 a b) : ∃ X0 X1 X2, a = (node (node X0 X1) X0) ∧ b = (node X2 (node X0 (node X0 (node X0 X0)))) :=
  ⟨(l (l a)), (r (l a)), (l b), h.1, h.2⟩

theorem c1_intro (X0 X1 X2 : Tr) : c1 (node (node X0 X1) X0) (node X2 (node X0 (node X0 (node X0 X0)))) := by
  simp [c1, l, r]

/-- rule 2:  (node X0 (node (node X1 X2) X1)) * (node X3 (node (node (node X1 X2) X1) (node (node (node X1 X2) X1) (node (node (node X1 X2) X1) (node (node X1 X2) X1)))))  ->  X3 -/
def c2 (a b : Tr) : Prop := a = (node (l a) (node (node (l (l (r a))) (r (l (r a)))) (l (l (r a))))) ∧ b = (node (l b) (node (node (node (l (l (r a))) (r (l (r a)))) (l (l (r a)))) (node (node (node (l (l (r a))) (r (l (r a)))) (l (l (r a)))) (node (node (node (l (l (r a))) (r (l (r a)))) (l (l (r a)))) (node (node (l (l (r a))) (r (l (r a)))) (l (l (r a))))))))

instance (a b : Tr) : Decidable (c2 a b) := by unfold c2; exact inferInstance

theorem c2_elim {a b : Tr} (h : c2 a b) : ∃ X0 X1 X2 X3, a = (node X0 (node (node X1 X2) X1)) ∧ b = (node X3 (node (node (node X1 X2) X1) (node (node (node X1 X2) X1) (node (node (node X1 X2) X1) (node (node X1 X2) X1))))) :=
  ⟨(l a), (l (l (r a))), (r (l (r a))), (l b), h.1, h.2⟩

theorem c2_intro (X0 X1 X2 X3 : Tr) : c2 (node X0 (node (node X1 X2) X1)) (node X3 (node (node (node X1 X2) X1) (node (node (node X1 X2) X1) (node (node (node X1 X2) X1) (node (node X1 X2) X1))))) := by
  simp [c2, l, r]

/-- rule 3:  X0 * (node X1 (node (node X0 (node X0 (node X0 (node X0 X0)))) (node (node X0 (node X0 (node X0 (node X0 X0)))) (node (node X0 (node X0 (node X0 (node X0 X0)))) (node X0 (node X0 (node X0 (node X0 X0))))))))  ->  X1 -/
def c3 (a b : Tr) : Prop := b = (node (l b) (node (node a (node a (node a (node a a)))) (node (node a (node a (node a (node a a)))) (node (node a (node a (node a (node a a)))) (node a (node a (node a (node a a))))))))

instance (a b : Tr) : Decidable (c3 a b) := by unfold c3; exact inferInstance

theorem c3_elim {a b : Tr} (h : c3 a b) : ∃ X0 X1, a = X0 ∧ b = (node X1 (node (node X0 (node X0 (node X0 (node X0 X0)))) (node (node X0 (node X0 (node X0 (node X0 X0)))) (node (node X0 (node X0 (node X0 (node X0 X0)))) (node X0 (node X0 (node X0 (node X0 X0)))))))) :=
  ⟨a, (l b), rfl, h⟩

theorem c3_intro (X0 X1 : Tr) : c3 X0 (node X1 (node (node X0 (node X0 (node X0 (node X0 X0)))) (node (node X0 (node X0 (node X0 (node X0 X0)))) (node (node X0 (node X0 (node X0 (node X0 X0)))) (node X0 (node X0 (node X0 (node X0 X0)))))))) := by
  simp [c3, l, r]

/-- rule 4:  (node X0 X1) * (node X2 (node X1 (node X1 (node X1 X1))))  ->  X2 -/
def c4 (a b : Tr) : Prop := a = (node (l a) (r a)) ∧ b = (node (l b) (node (r a) (node (r a) (node (r a) (r a)))))

instance (a b : Tr) : Decidable (c4 a b) := by unfold c4; exact inferInstance

theorem c4_elim {a b : Tr} (h : c4 a b) : ∃ X0 X1 X2, a = (node X0 X1) ∧ b = (node X2 (node X1 (node X1 (node X1 X1)))) :=
  ⟨(l a), (r a), (l b), h.1, h.2⟩

theorem c4_intro (X0 X1 X2 : Tr) : c4 (node X0 X1) (node X2 (node X1 (node X1 (node X1 X1)))) := by
  simp [c4, l, r]

/-- rule 5:  X0 * (node X1 (node (node X0 (node X2 (node X2 (node X2 X2)))) (node (node X0 (node X2 (node X2 (node X2 X2)))) (node (node X0 (node X2 (node X2 (node X2 X2)))) (node X0 (node X2 (node X2 (node X2 X2))))))))  ->  X1 -/
def c5 (a b : Tr) : Prop := b = (node (l b) (node (node a (node (l (r (l (r b)))) (node (l (r (l (r b)))) (node (l (r (l (r b)))) (l (r (l (r b)))))))) (node (node a (node (l (r (l (r b)))) (node (l (r (l (r b)))) (node (l (r (l (r b)))) (l (r (l (r b)))))))) (node (node a (node (l (r (l (r b)))) (node (l (r (l (r b)))) (node (l (r (l (r b)))) (l (r (l (r b)))))))) (node a (node (l (r (l (r b)))) (node (l (r (l (r b)))) (node (l (r (l (r b)))) (l (r (l (r b))))))))))))

instance (a b : Tr) : Decidable (c5 a b) := by unfold c5; exact inferInstance

theorem c5_elim {a b : Tr} (h : c5 a b) : ∃ X0 X1 X2, a = X0 ∧ b = (node X1 (node (node X0 (node X2 (node X2 (node X2 X2)))) (node (node X0 (node X2 (node X2 (node X2 X2)))) (node (node X0 (node X2 (node X2 (node X2 X2)))) (node X0 (node X2 (node X2 (node X2 X2)))))))) :=
  ⟨a, (l b), (l (r (l (r b)))), rfl, h⟩

theorem c5_intro (X0 X1 X2 : Tr) : c5 X0 (node X1 (node (node X0 (node X2 (node X2 (node X2 X2)))) (node (node X0 (node X2 (node X2 (node X2 X2)))) (node (node X0 (node X2 (node X2 (node X2 X2)))) (node X0 (node X2 (node X2 (node X2 X2)))))))) := by
  simp [c5, l, r]

def op (a b : Tr) : Tr := if c1 a b then (l b) else if c2 a b then (l b) else if c3 a b then (l b) else if c4 a b then (l b) else if c5 a b then (l b) else node a b

theorem op_free {a b : Tr} (h1 : ¬ c1 a b) (h2 : ¬ c2 a b) (h3 : ¬ c3 a b) (h4 : ¬ c4 a b) (h5 : ¬ c5 a b) : op a b = node a b := by
  simp [op, h1, h2, h3, h4, h5]

theorem op_c1 {a b : Tr} (h1 : c1 a b) : op a b = (l b) := by
  simp [op, h1]

theorem op_c2 {a b : Tr} (h1 : ¬ c1 a b) (h2 : c2 a b) : op a b = (l b) := by
  simp [op, h1, h2]

theorem op_c3 {a b : Tr} (h1 : ¬ c1 a b) (h2 : ¬ c2 a b) (h3 : c3 a b) : op a b = (l b) := by
  simp [op, h1, h2, h3]

theorem op_c4 {a b : Tr} (h1 : ¬ c1 a b) (h2 : ¬ c2 a b) (h3 : ¬ c3 a b) (h4 : c4 a b) : op a b = (l b) := by
  simp [op, h1, h2, h3, h4]

theorem op_c5 {a b : Tr} (h1 : ¬ c1 a b) (h2 : ¬ c2 a b) (h3 : ¬ c3 a b) (h4 : ¬ c4 a b) (h5 : c5 a b) : op a b = (l b) := by
  simp [op, h1, h2, h3, h4, h5]

theorem law (v0 v1 v2 : Tr) : v0 = (op (op (op v1 v2) v1) (op v0 (op v1 (op v1 (op v1 v1))))) := by
  by_cases hm1 : c1 v1 v2
  · obtain ⟨p1000, p1001, p1002, ea1, eb1⟩ := c1_elim hm1
    have e1_0 : (node (node p1000 p1001) p1000) = v1 := by grind
    subst e1_0
    have e1_1 : (node p1002 (node p1000 (node p1000 (node p1000 p1000)))) = v2 := by grind
    subst e1_1
    rw [op_c1 hm1]
    show v0 = (op (op p1002 (node (node p1000 p1001) p1000)) (op v0 (op (node (node p1000 p1001) p1000) (op (node (node p1000 p1001) p1000) (op (node (node p1000 p1001) p1000) (node (node p1000 p1001) p1000))))))
    by_cases hm2 : c1 p1002 (node (node p1000 p1001) p1000)
    · obtain ⟨p1006, p1007, p1008, ea2, eb2⟩ := c1_elim hm2
      have e2_0 : (node p1006 (node p1006 (node p1006 p1006))) = p1000 := by grind
      subst e2_0
      have e2_1 : (node (node p1006 p1007) p1006) = p1002 := by grind
      subst e2_1
      have e2_2 : (node (node p1006 (node p1006 (node p1006 p1006))) p1001) = p1008 := by grind
      subst e2_2
      rw [op_c1 hm2]
      show v0 = (op (node (node p1006 (node p1006 (node p1006 p1006))) p1001) (op v0 (op (node (node (node p1006 (node p1006 (node p1006 p1006))) p1001) (node p1006 (node p1006 (node p1006 p1006)))) (op (node (node (node p1006 (node p1006 (node p1006 p1006))) p1001) (node p1006 (node p1006 (node p1006 p1006)))) (op (node (node (node p1006 (node p1006 (node p1006 p1006))) p1001) (node p1006 (node p1006 (node p1006 p1006)))) (node (node (node p1006 (node p1006 (node p1006 p1006))) p1001) (node p1006 (node p1006 (node p1006 p1006)))))))))
      have hn3 : ¬ c1 (node (node (node p1006 (node p1006 (node p1006 p1006))) p1001) (node p1006 (node p1006 (node p1006 p1006)))) (node (node (node p1006 (node p1006 (node p1006 p1006))) p1001) (node p1006 (node p1006 (node p1006 p1006)))) := by
        intro h
        obtain ⟨p1012, p1013, p1014, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        grind [sz]
      have hn4 : ¬ c2 (node (node (node p1006 (node p1006 (node p1006 p1006))) p1001) (node p1006 (node p1006 (node p1006 p1006)))) (node (node (node p1006 (node p1006 (node p1006 p1006))) p1001) (node p1006 (node p1006 (node p1006 p1006)))) := by
        intro h
        obtain ⟨p1015, p1016, p1017, p1018, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        grind [sz]
      have hn5 : ¬ c3 (node (node (node p1006 (node p1006 (node p1006 p1006))) p1001) (node p1006 (node p1006 (node p1006 p1006)))) (node (node (node p1006 (node p1006 (node p1006 p1006))) p1001) (node p1006 (node p1006 (node p1006 p1006)))) := by
        intro h
        obtain ⟨p1019, p1020, ea, eb⟩ := c3_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        grind [sz]
      have hn6 : ¬ c4 (node (node (node p1006 (node p1006 (node p1006 p1006))) p1001) (node p1006 (node p1006 (node p1006 p1006)))) (node (node (node p1006 (node p1006 (node p1006 p1006))) p1001) (node p1006 (node p1006 (node p1006 p1006)))) := by
        intro h
        obtain ⟨p1021, p1022, p1023, ea, eb⟩ := c4_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        grind [sz]
      have hn7 : ¬ c5 (node (node (node p1006 (node p1006 (node p1006 p1006))) p1001) (node p1006 (node p1006 (node p1006 p1006)))) (node (node (node p1006 (node p1006 (node p1006 p1006))) p1001) (node p1006 (node p1006 (node p1006 p1006)))) := by
        intro h
        obtain ⟨p1024, p1025, p1026, ea, eb⟩ := c5_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        grind [sz]
      rw [op_free hn3 hn4 hn5 hn6 hn7]
      show v0 = (op (node (node p1006 (node p1006 (node p1006 p1006))) p1001) (op v0 (op (node (node (node p1006 (node p1006 (node p1006 p1006))) p1001) (node p1006 (node p1006 (node p1006 p1006)))) (op (node (node (node p1006 (node p1006 (node p1006 p1006))) p1001) (node p1006 (node p1006 (node p1006 p1006)))) (node (node (node (node p1006 (node p1006 (node p1006 p1006))) p1001) (node p1006 (node p1006 (node p1006 p1006)))) (node (node (node p1006 (node p1006 (node p1006 p1006))) p1001) (node p1006 (node p1006 (node p1006 p1006)))))))))
      have hn8 : ¬ c1 (node (node (node p1006 (node p1006 (node p1006 p1006))) p1001) (node p1006 (node p1006 (node p1006 p1006)))) (node (node (node (node p1006 (node p1006 (node p1006 p1006))) p1001) (node p1006 (node p1006 (node p1006 p1006)))) (node (node (node p1006 (node p1006 (node p1006 p1006))) p1001) (node p1006 (node p1006 (node p1006 p1006))))) := by
        intro h
        obtain ⟨p1027, p1028, p1029, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        grind [sz]
      have hn9 : ¬ c2 (node (node (node p1006 (node p1006 (node p1006 p1006))) p1001) (node p1006 (node p1006 (node p1006 p1006)))) (node (node (node (node p1006 (node p1006 (node p1006 p1006))) p1001) (node p1006 (node p1006 (node p1006 p1006)))) (node (node (node p1006 (node p1006 (node p1006 p1006))) p1001) (node p1006 (node p1006 (node p1006 p1006))))) := by
        intro h
        obtain ⟨p1030, p1031, p1032, p1033, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        grind [sz]
      have hn10 : ¬ c3 (node (node (node p1006 (node p1006 (node p1006 p1006))) p1001) (node p1006 (node p1006 (node p1006 p1006)))) (node (node (node (node p1006 (node p1006 (node p1006 p1006))) p1001) (node p1006 (node p1006 (node p1006 p1006)))) (node (node (node p1006 (node p1006 (node p1006 p1006))) p1001) (node p1006 (node p1006 (node p1006 p1006))))) := by
        intro h
        obtain ⟨p1034, p1035, ea, eb⟩ := c3_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        grind [sz]
      have hn11 : ¬ c4 (node (node (node p1006 (node p1006 (node p1006 p1006))) p1001) (node p1006 (node p1006 (node p1006 p1006)))) (node (node (node (node p1006 (node p1006 (node p1006 p1006))) p1001) (node p1006 (node p1006 (node p1006 p1006)))) (node (node (node p1006 (node p1006 (node p1006 p1006))) p1001) (node p1006 (node p1006 (node p1006 p1006))))) := by
        intro h
        obtain ⟨p1036, p1037, p1038, ea, eb⟩ := c4_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        grind [sz]
      have hn12 : ¬ c5 (node (node (node p1006 (node p1006 (node p1006 p1006))) p1001) (node p1006 (node p1006 (node p1006 p1006)))) (node (node (node (node p1006 (node p1006 (node p1006 p1006))) p1001) (node p1006 (node p1006 (node p1006 p1006)))) (node (node (node p1006 (node p1006 (node p1006 p1006))) p1001) (node p1006 (node p1006 (node p1006 p1006))))) := by
        intro h
        obtain ⟨p1039, p1040, p1041, ea, eb⟩ := c5_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        grind [sz]
      rw [op_free hn8 hn9 hn10 hn11 hn12]
      show v0 = (op (node (node p1006 (node p1006 (node p1006 p1006))) p1001) (op v0 (op (node (node (node p1006 (node p1006 (node p1006 p1006))) p1001) (node p1006 (node p1006 (node p1006 p1006)))) (node (node (node (node p1006 (node p1006 (node p1006 p1006))) p1001) (node p1006 (node p1006 (node p1006 p1006)))) (node (node (node (node p1006 (node p1006 (node p1006 p1006))) p1001) (node p1006 (node p1006 (node p1006 p1006)))) (node (node (node p1006 (node p1006 (node p1006 p1006))) p1001) (node p1006 (node p1006 (node p1006 p1006)))))))))
      have hn13 : ¬ c1 (node (node (node p1006 (node p1006 (node p1006 p1006))) p1001) (node p1006 (node p1006 (node p1006 p1006)))) (node (node (node (node p1006 (node p1006 (node p1006 p1006))) p1001) (node p1006 (node p1006 (node p1006 p1006)))) (node (node (node (node p1006 (node p1006 (node p1006 p1006))) p1001) (node p1006 (node p1006 (node p1006 p1006)))) (node (node (node p1006 (node p1006 (node p1006 p1006))) p1001) (node p1006 (node p1006 (node p1006 p1006)))))) := by
        intro h
        obtain ⟨p1042, p1043, p1044, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        grind [sz]
      have hn14 : ¬ c2 (node (node (node p1006 (node p1006 (node p1006 p1006))) p1001) (node p1006 (node p1006 (node p1006 p1006)))) (node (node (node (node p1006 (node p1006 (node p1006 p1006))) p1001) (node p1006 (node p1006 (node p1006 p1006)))) (node (node (node (node p1006 (node p1006 (node p1006 p1006))) p1001) (node p1006 (node p1006 (node p1006 p1006)))) (node (node (node p1006 (node p1006 (node p1006 p1006))) p1001) (node p1006 (node p1006 (node p1006 p1006)))))) := by
        intro h
        obtain ⟨p1045, p1046, p1047, p1048, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        grind [sz]
      have hn15 : ¬ c3 (node (node (node p1006 (node p1006 (node p1006 p1006))) p1001) (node p1006 (node p1006 (node p1006 p1006)))) (node (node (node (node p1006 (node p1006 (node p1006 p1006))) p1001) (node p1006 (node p1006 (node p1006 p1006)))) (node (node (node (node p1006 (node p1006 (node p1006 p1006))) p1001) (node p1006 (node p1006 (node p1006 p1006)))) (node (node (node p1006 (node p1006 (node p1006 p1006))) p1001) (node p1006 (node p1006 (node p1006 p1006)))))) := by
        intro h
        obtain ⟨p1049, p1050, ea, eb⟩ := c3_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        grind [sz]
      have hn16 : ¬ c4 (node (node (node p1006 (node p1006 (node p1006 p1006))) p1001) (node p1006 (node p1006 (node p1006 p1006)))) (node (node (node (node p1006 (node p1006 (node p1006 p1006))) p1001) (node p1006 (node p1006 (node p1006 p1006)))) (node (node (node (node p1006 (node p1006 (node p1006 p1006))) p1001) (node p1006 (node p1006 (node p1006 p1006)))) (node (node (node p1006 (node p1006 (node p1006 p1006))) p1001) (node p1006 (node p1006 (node p1006 p1006)))))) := by
        intro h
        obtain ⟨p1051, p1052, p1053, ea, eb⟩ := c4_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        grind [sz]
      have hn17 : ¬ c5 (node (node (node p1006 (node p1006 (node p1006 p1006))) p1001) (node p1006 (node p1006 (node p1006 p1006)))) (node (node (node (node p1006 (node p1006 (node p1006 p1006))) p1001) (node p1006 (node p1006 (node p1006 p1006)))) (node (node (node (node p1006 (node p1006 (node p1006 p1006))) p1001) (node p1006 (node p1006 (node p1006 p1006)))) (node (node (node p1006 (node p1006 (node p1006 p1006))) p1001) (node p1006 (node p1006 (node p1006 p1006)))))) := by
        intro h
        obtain ⟨p1054, p1055, p1056, ea, eb⟩ := c5_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        grind [sz]
      rw [op_free hn13 hn14 hn15 hn16 hn17]
      show v0 = (op (node (node p1006 (node p1006 (node p1006 p1006))) p1001) (op v0 (node (node (node (node p1006 (node p1006 (node p1006 p1006))) p1001) (node p1006 (node p1006 (node p1006 p1006)))) (node (node (node (node p1006 (node p1006 (node p1006 p1006))) p1001) (node p1006 (node p1006 (node p1006 p1006)))) (node (node (node (node p1006 (node p1006 (node p1006 p1006))) p1001) (node p1006 (node p1006 (node p1006 p1006)))) (node (node (node p1006 (node p1006 (node p1006 p1006))) p1001) (node p1006 (node p1006 (node p1006 p1006)))))))))
      have hn18 : ¬ c1 v0 (node (node (node (node p1006 (node p1006 (node p1006 p1006))) p1001) (node p1006 (node p1006 (node p1006 p1006)))) (node (node (node (node p1006 (node p1006 (node p1006 p1006))) p1001) (node p1006 (node p1006 (node p1006 p1006)))) (node (node (node (node p1006 (node p1006 (node p1006 p1006))) p1001) (node p1006 (node p1006 (node p1006 p1006)))) (node (node (node p1006 (node p1006 (node p1006 p1006))) p1001) (node p1006 (node p1006 (node p1006 p1006))))))) := by
        intro h
        obtain ⟨p1057, p1058, p1059, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        grind [sz]
      have hn19 : ¬ c2 v0 (node (node (node (node p1006 (node p1006 (node p1006 p1006))) p1001) (node p1006 (node p1006 (node p1006 p1006)))) (node (node (node (node p1006 (node p1006 (node p1006 p1006))) p1001) (node p1006 (node p1006 (node p1006 p1006)))) (node (node (node (node p1006 (node p1006 (node p1006 p1006))) p1001) (node p1006 (node p1006 (node p1006 p1006)))) (node (node (node p1006 (node p1006 (node p1006 p1006))) p1001) (node p1006 (node p1006 (node p1006 p1006))))))) := by
        intro h
        obtain ⟨p1060, p1061, p1062, p1063, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        grind [sz]
      have hn20 : ¬ c3 v0 (node (node (node (node p1006 (node p1006 (node p1006 p1006))) p1001) (node p1006 (node p1006 (node p1006 p1006)))) (node (node (node (node p1006 (node p1006 (node p1006 p1006))) p1001) (node p1006 (node p1006 (node p1006 p1006)))) (node (node (node (node p1006 (node p1006 (node p1006 p1006))) p1001) (node p1006 (node p1006 (node p1006 p1006)))) (node (node (node p1006 (node p1006 (node p1006 p1006))) p1001) (node p1006 (node p1006 (node p1006 p1006))))))) := by
        intro h
        obtain ⟨p1064, p1065, ea, eb⟩ := c3_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        grind [sz]
      have hn21 : ¬ c4 v0 (node (node (node (node p1006 (node p1006 (node p1006 p1006))) p1001) (node p1006 (node p1006 (node p1006 p1006)))) (node (node (node (node p1006 (node p1006 (node p1006 p1006))) p1001) (node p1006 (node p1006 (node p1006 p1006)))) (node (node (node (node p1006 (node p1006 (node p1006 p1006))) p1001) (node p1006 (node p1006 (node p1006 p1006)))) (node (node (node p1006 (node p1006 (node p1006 p1006))) p1001) (node p1006 (node p1006 (node p1006 p1006))))))) := by
        intro h
        obtain ⟨p1066, p1067, p1068, ea, eb⟩ := c4_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        grind [sz]
      have hn22 : ¬ c5 v0 (node (node (node (node p1006 (node p1006 (node p1006 p1006))) p1001) (node p1006 (node p1006 (node p1006 p1006)))) (node (node (node (node p1006 (node p1006 (node p1006 p1006))) p1001) (node p1006 (node p1006 (node p1006 p1006)))) (node (node (node (node p1006 (node p1006 (node p1006 p1006))) p1001) (node p1006 (node p1006 (node p1006 p1006)))) (node (node (node p1006 (node p1006 (node p1006 p1006))) p1001) (node p1006 (node p1006 (node p1006 p1006))))))) := by
        intro h
        obtain ⟨p1069, p1070, p1071, ea, eb⟩ := c5_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        grind [sz]
      rw [op_free hn18 hn19 hn20 hn21 hn22]
      show v0 = (op (node (node p1006 (node p1006 (node p1006 p1006))) p1001) (node v0 (node (node (node (node p1006 (node p1006 (node p1006 p1006))) p1001) (node p1006 (node p1006 (node p1006 p1006)))) (node (node (node (node p1006 (node p1006 (node p1006 p1006))) p1001) (node p1006 (node p1006 (node p1006 p1006)))) (node (node (node (node p1006 (node p1006 (node p1006 p1006))) p1001) (node p1006 (node p1006 (node p1006 p1006)))) (node (node (node p1006 (node p1006 (node p1006 p1006))) p1001) (node p1006 (node p1006 (node p1006 p1006)))))))))
      have hn23 : ¬ c1 (node (node p1006 (node p1006 (node p1006 p1006))) p1001) (node v0 (node (node (node (node p1006 (node p1006 (node p1006 p1006))) p1001) (node p1006 (node p1006 (node p1006 p1006)))) (node (node (node (node p1006 (node p1006 (node p1006 p1006))) p1001) (node p1006 (node p1006 (node p1006 p1006)))) (node (node (node (node p1006 (node p1006 (node p1006 p1006))) p1001) (node p1006 (node p1006 (node p1006 p1006)))) (node (node (node p1006 (node p1006 (node p1006 p1006))) p1001) (node p1006 (node p1006 (node p1006 p1006)))))))) := by
        intro h
        obtain ⟨p1072, p1073, p1074, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        grind [sz]
      have hn24 : ¬ c2 (node (node p1006 (node p1006 (node p1006 p1006))) p1001) (node v0 (node (node (node (node p1006 (node p1006 (node p1006 p1006))) p1001) (node p1006 (node p1006 (node p1006 p1006)))) (node (node (node (node p1006 (node p1006 (node p1006 p1006))) p1001) (node p1006 (node p1006 (node p1006 p1006)))) (node (node (node (node p1006 (node p1006 (node p1006 p1006))) p1001) (node p1006 (node p1006 (node p1006 p1006)))) (node (node (node p1006 (node p1006 (node p1006 p1006))) p1001) (node p1006 (node p1006 (node p1006 p1006)))))))) := by
        intro h
        obtain ⟨p1075, p1076, p1077, p1078, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        grind [sz]
      have hn25 : ¬ c3 (node (node p1006 (node p1006 (node p1006 p1006))) p1001) (node v0 (node (node (node (node p1006 (node p1006 (node p1006 p1006))) p1001) (node p1006 (node p1006 (node p1006 p1006)))) (node (node (node (node p1006 (node p1006 (node p1006 p1006))) p1001) (node p1006 (node p1006 (node p1006 p1006)))) (node (node (node (node p1006 (node p1006 (node p1006 p1006))) p1001) (node p1006 (node p1006 (node p1006 p1006)))) (node (node (node p1006 (node p1006 (node p1006 p1006))) p1001) (node p1006 (node p1006 (node p1006 p1006)))))))) := by
        intro h
        obtain ⟨p1079, p1080, ea, eb⟩ := c3_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        grind [sz]
      have hn26 : ¬ c4 (node (node p1006 (node p1006 (node p1006 p1006))) p1001) (node v0 (node (node (node (node p1006 (node p1006 (node p1006 p1006))) p1001) (node p1006 (node p1006 (node p1006 p1006)))) (node (node (node (node p1006 (node p1006 (node p1006 p1006))) p1001) (node p1006 (node p1006 (node p1006 p1006)))) (node (node (node (node p1006 (node p1006 (node p1006 p1006))) p1001) (node p1006 (node p1006 (node p1006 p1006)))) (node (node (node p1006 (node p1006 (node p1006 p1006))) p1001) (node p1006 (node p1006 (node p1006 p1006)))))))) := by
        intro h
        obtain ⟨p1081, p1082, p1083, ea, eb⟩ := c4_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        grind [sz]
      have hy27 : c5 (node (node p1006 (node p1006 (node p1006 p1006))) p1001) (node v0 (node (node (node (node p1006 (node p1006 (node p1006 p1006))) p1001) (node p1006 (node p1006 (node p1006 p1006)))) (node (node (node (node p1006 (node p1006 (node p1006 p1006))) p1001) (node p1006 (node p1006 (node p1006 p1006)))) (node (node (node (node p1006 (node p1006 (node p1006 p1006))) p1001) (node p1006 (node p1006 (node p1006 p1006)))) (node (node (node p1006 (node p1006 (node p1006 p1006))) p1001) (node p1006 (node p1006 (node p1006 p1006)))))))) := c5_intro (node (node p1006 (node p1006 (node p1006 p1006))) p1001) v0 p1006
      rw [op_c5 hn23 hn24 hn25 hn26 hy27]
      show v0 = v0
      rfl
    · by_cases hm28 : c2 p1002 (node (node p1000 p1001) p1000)
      · obtain ⟨p1087, p1088, p1089, p1090, ea28, eb28⟩ := c2_elim hm28
        have e28_0 : (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088)))) = p1000 := by grind
        subst e28_0
        have e28_1 : (node p1087 (node (node p1088 p1089) p1088)) = p1002 := by grind
        subst e28_1
        have e28_2 : (node (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088)))) p1001) = p1090 := by grind
        subst e28_2
        rw [op_c2 hm2 hm28]
        show v0 = (op (node (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088)))) p1001) (op v0 (op (node (node (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088)))) p1001) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088))))) (op (node (node (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088)))) p1001) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088))))) (op (node (node (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088)))) p1001) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088))))) (node (node (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088)))) p1001) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088))))))))))
        have hn29 : ¬ c1 (node (node (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088)))) p1001) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088))))) (node (node (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088)))) p1001) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088))))) := by
          intro h
          obtain ⟨p1098, p1099, p1100, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        have hn30 : ¬ c2 (node (node (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088)))) p1001) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088))))) (node (node (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088)))) p1001) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088))))) := by
          intro h
          obtain ⟨p1101, p1102, p1103, p1104, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        have hn31 : ¬ c3 (node (node (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088)))) p1001) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088))))) (node (node (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088)))) p1001) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088))))) := by
          intro h
          obtain ⟨p1105, p1106, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        have hn32 : ¬ c4 (node (node (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088)))) p1001) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088))))) (node (node (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088)))) p1001) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088))))) := by
          intro h
          obtain ⟨p1107, p1108, p1109, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        have hn33 : ¬ c5 (node (node (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088)))) p1001) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088))))) (node (node (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088)))) p1001) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088))))) := by
          intro h
          obtain ⟨p1110, p1111, p1112, ea, eb⟩ := c5_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        rw [op_free hn29 hn30 hn31 hn32 hn33]
        show v0 = (op (node (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088)))) p1001) (op v0 (op (node (node (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088)))) p1001) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088))))) (op (node (node (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088)))) p1001) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088))))) (node (node (node (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088)))) p1001) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088))))) (node (node (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088)))) p1001) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088))))))))))
        have hn34 : ¬ c1 (node (node (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088)))) p1001) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088))))) (node (node (node (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088)))) p1001) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088))))) (node (node (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088)))) p1001) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088)))))) := by
          intro h
          obtain ⟨p1113, p1114, p1115, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        have hn35 : ¬ c2 (node (node (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088)))) p1001) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088))))) (node (node (node (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088)))) p1001) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088))))) (node (node (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088)))) p1001) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088)))))) := by
          intro h
          obtain ⟨p1116, p1117, p1118, p1119, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        have hn36 : ¬ c3 (node (node (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088)))) p1001) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088))))) (node (node (node (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088)))) p1001) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088))))) (node (node (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088)))) p1001) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088)))))) := by
          intro h
          obtain ⟨p1120, p1121, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        have hn37 : ¬ c4 (node (node (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088)))) p1001) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088))))) (node (node (node (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088)))) p1001) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088))))) (node (node (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088)))) p1001) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088)))))) := by
          intro h
          obtain ⟨p1122, p1123, p1124, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        have hn38 : ¬ c5 (node (node (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088)))) p1001) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088))))) (node (node (node (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088)))) p1001) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088))))) (node (node (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088)))) p1001) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088)))))) := by
          intro h
          obtain ⟨p1125, p1126, p1127, ea, eb⟩ := c5_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        rw [op_free hn34 hn35 hn36 hn37 hn38]
        show v0 = (op (node (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088)))) p1001) (op v0 (op (node (node (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088)))) p1001) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088))))) (node (node (node (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088)))) p1001) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088))))) (node (node (node (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088)))) p1001) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088))))) (node (node (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088)))) p1001) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088))))))))))
        have hn39 : ¬ c1 (node (node (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088)))) p1001) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088))))) (node (node (node (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088)))) p1001) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088))))) (node (node (node (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088)))) p1001) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088))))) (node (node (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088)))) p1001) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088))))))) := by
          intro h
          obtain ⟨p1128, p1129, p1130, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        have hn40 : ¬ c2 (node (node (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088)))) p1001) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088))))) (node (node (node (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088)))) p1001) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088))))) (node (node (node (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088)))) p1001) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088))))) (node (node (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088)))) p1001) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088))))))) := by
          intro h
          obtain ⟨p1131, p1132, p1133, p1134, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        have hn41 : ¬ c3 (node (node (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088)))) p1001) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088))))) (node (node (node (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088)))) p1001) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088))))) (node (node (node (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088)))) p1001) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088))))) (node (node (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088)))) p1001) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088))))))) := by
          intro h
          obtain ⟨p1135, p1136, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        have hn42 : ¬ c4 (node (node (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088)))) p1001) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088))))) (node (node (node (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088)))) p1001) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088))))) (node (node (node (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088)))) p1001) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088))))) (node (node (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088)))) p1001) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088))))))) := by
          intro h
          obtain ⟨p1137, p1138, p1139, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        have hn43 : ¬ c5 (node (node (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088)))) p1001) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088))))) (node (node (node (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088)))) p1001) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088))))) (node (node (node (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088)))) p1001) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088))))) (node (node (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088)))) p1001) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088))))))) := by
          intro h
          obtain ⟨p1140, p1141, p1142, ea, eb⟩ := c5_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        rw [op_free hn39 hn40 hn41 hn42 hn43]
        show v0 = (op (node (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088)))) p1001) (op v0 (node (node (node (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088)))) p1001) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088))))) (node (node (node (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088)))) p1001) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088))))) (node (node (node (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088)))) p1001) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088))))) (node (node (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088)))) p1001) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088))))))))))
        have hn44 : ¬ c1 v0 (node (node (node (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088)))) p1001) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088))))) (node (node (node (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088)))) p1001) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088))))) (node (node (node (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088)))) p1001) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088))))) (node (node (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088)))) p1001) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088)))))))) := by
          intro h
          obtain ⟨p1143, p1144, p1145, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        have hn45 : ¬ c2 v0 (node (node (node (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088)))) p1001) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088))))) (node (node (node (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088)))) p1001) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088))))) (node (node (node (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088)))) p1001) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088))))) (node (node (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088)))) p1001) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088)))))))) := by
          intro h
          obtain ⟨p1146, p1147, p1148, p1149, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        have hn46 : ¬ c3 v0 (node (node (node (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088)))) p1001) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088))))) (node (node (node (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088)))) p1001) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088))))) (node (node (node (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088)))) p1001) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088))))) (node (node (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088)))) p1001) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088)))))))) := by
          intro h
          obtain ⟨p1150, p1151, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        have hn47 : ¬ c4 v0 (node (node (node (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088)))) p1001) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088))))) (node (node (node (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088)))) p1001) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088))))) (node (node (node (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088)))) p1001) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088))))) (node (node (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088)))) p1001) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088)))))))) := by
          intro h
          obtain ⟨p1152, p1153, p1154, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        have hn48 : ¬ c5 v0 (node (node (node (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088)))) p1001) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088))))) (node (node (node (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088)))) p1001) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088))))) (node (node (node (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088)))) p1001) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088))))) (node (node (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088)))) p1001) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088)))))))) := by
          intro h
          obtain ⟨p1155, p1156, p1157, ea, eb⟩ := c5_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        rw [op_free hn44 hn45 hn46 hn47 hn48]
        show v0 = (op (node (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088)))) p1001) (node v0 (node (node (node (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088)))) p1001) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088))))) (node (node (node (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088)))) p1001) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088))))) (node (node (node (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088)))) p1001) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088))))) (node (node (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088)))) p1001) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088))))))))))
        have hn49 : ¬ c1 (node (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088)))) p1001) (node v0 (node (node (node (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088)))) p1001) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088))))) (node (node (node (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088)))) p1001) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088))))) (node (node (node (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088)))) p1001) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088))))) (node (node (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088)))) p1001) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088))))))))) := by
          intro h
          obtain ⟨p1158, p1159, p1160, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        have hn50 : ¬ c2 (node (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088)))) p1001) (node v0 (node (node (node (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088)))) p1001) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088))))) (node (node (node (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088)))) p1001) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088))))) (node (node (node (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088)))) p1001) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088))))) (node (node (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088)))) p1001) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088))))))))) := by
          intro h
          obtain ⟨p1161, p1162, p1163, p1164, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        have hn51 : ¬ c3 (node (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088)))) p1001) (node v0 (node (node (node (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088)))) p1001) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088))))) (node (node (node (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088)))) p1001) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088))))) (node (node (node (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088)))) p1001) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088))))) (node (node (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088)))) p1001) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088))))))))) := by
          intro h
          obtain ⟨p1165, p1166, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        have hn52 : ¬ c4 (node (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088)))) p1001) (node v0 (node (node (node (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088)))) p1001) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088))))) (node (node (node (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088)))) p1001) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088))))) (node (node (node (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088)))) p1001) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088))))) (node (node (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088)))) p1001) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088))))))))) := by
          intro h
          obtain ⟨p1167, p1168, p1169, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        have hy53 : c5 (node (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088)))) p1001) (node v0 (node (node (node (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088)))) p1001) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088))))) (node (node (node (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088)))) p1001) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088))))) (node (node (node (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088)))) p1001) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088))))) (node (node (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088)))) p1001) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088))))))))) := c5_intro (node (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node (node p1088 p1089) p1088) (node (node p1088 p1089) p1088)))) p1001) v0 (node (node p1088 p1089) p1088)
        rw [op_c5 hn49 hn50 hn51 hn52 hy53]
        show v0 = v0
        rfl
      · by_cases hm54 : c3 p1002 (node (node p1000 p1001) p1000)
        · obtain ⟨p1173, p1174, ea54, eb54⟩ := c3_elim hm54
          have e54_0 : (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002))))))) = p1000 := by grind
          subst e54_0
          have e54_1 : p1002 = p1173 := by grind
          subst e54_1
          have e54_2 : (node (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002))))))) p1001) = p1174 := by grind
          subst e54_2
          rw [op_c3 hm2 hm28 hm54]
          show v0 = (op (node (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002))))))) p1001) (op v0 (op (node (node (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002))))))) p1001) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002)))))))) (op (node (node (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002))))))) p1001) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002)))))))) (op (node (node (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002))))))) p1001) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002)))))))) (node (node (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002))))))) p1001) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002)))))))))))))
          have hn55 : ¬ c1 (node (node (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002))))))) p1001) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002)))))))) (node (node (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002))))))) p1001) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002)))))))) := by
            intro h
            obtain ⟨p1184, p1185, p1186, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn56 : ¬ c2 (node (node (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002))))))) p1001) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002)))))))) (node (node (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002))))))) p1001) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002)))))))) := by
            intro h
            obtain ⟨p1187, p1188, p1189, p1190, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn57 : ¬ c3 (node (node (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002))))))) p1001) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002)))))))) (node (node (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002))))))) p1001) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002)))))))) := by
            intro h
            obtain ⟨p1191, p1192, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn58 : ¬ c4 (node (node (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002))))))) p1001) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002)))))))) (node (node (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002))))))) p1001) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002)))))))) := by
            intro h
            obtain ⟨p1193, p1194, p1195, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn59 : ¬ c5 (node (node (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002))))))) p1001) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002)))))))) (node (node (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002))))))) p1001) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002)))))))) := by
            intro h
            obtain ⟨p1196, p1197, p1198, ea, eb⟩ := c5_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          rw [op_free hn55 hn56 hn57 hn58 hn59]
          show v0 = (op (node (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002))))))) p1001) (op v0 (op (node (node (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002))))))) p1001) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002)))))))) (op (node (node (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002))))))) p1001) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002)))))))) (node (node (node (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002))))))) p1001) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002)))))))) (node (node (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002))))))) p1001) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002)))))))))))))
          have hn60 : ¬ c1 (node (node (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002))))))) p1001) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002)))))))) (node (node (node (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002))))))) p1001) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002)))))))) (node (node (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002))))))) p1001) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002))))))))) := by
            intro h
            obtain ⟨p1199, p1200, p1201, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn61 : ¬ c2 (node (node (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002))))))) p1001) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002)))))))) (node (node (node (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002))))))) p1001) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002)))))))) (node (node (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002))))))) p1001) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002))))))))) := by
            intro h
            obtain ⟨p1202, p1203, p1204, p1205, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn62 : ¬ c3 (node (node (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002))))))) p1001) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002)))))))) (node (node (node (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002))))))) p1001) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002)))))))) (node (node (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002))))))) p1001) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002))))))))) := by
            intro h
            obtain ⟨p1206, p1207, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn63 : ¬ c4 (node (node (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002))))))) p1001) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002)))))))) (node (node (node (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002))))))) p1001) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002)))))))) (node (node (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002))))))) p1001) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002))))))))) := by
            intro h
            obtain ⟨p1208, p1209, p1210, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn64 : ¬ c5 (node (node (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002))))))) p1001) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002)))))))) (node (node (node (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002))))))) p1001) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002)))))))) (node (node (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002))))))) p1001) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002))))))))) := by
            intro h
            obtain ⟨p1211, p1212, p1213, ea, eb⟩ := c5_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          rw [op_free hn60 hn61 hn62 hn63 hn64]
          show v0 = (op (node (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002))))))) p1001) (op v0 (op (node (node (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002))))))) p1001) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002)))))))) (node (node (node (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002))))))) p1001) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002)))))))) (node (node (node (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002))))))) p1001) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002)))))))) (node (node (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002))))))) p1001) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002)))))))))))))
          have hn65 : ¬ c1 (node (node (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002))))))) p1001) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002)))))))) (node (node (node (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002))))))) p1001) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002)))))))) (node (node (node (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002))))))) p1001) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002)))))))) (node (node (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002))))))) p1001) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002)))))))))) := by
            intro h
            obtain ⟨p1214, p1215, p1216, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn66 : ¬ c2 (node (node (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002))))))) p1001) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002)))))))) (node (node (node (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002))))))) p1001) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002)))))))) (node (node (node (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002))))))) p1001) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002)))))))) (node (node (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002))))))) p1001) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002)))))))))) := by
            intro h
            obtain ⟨p1217, p1218, p1219, p1220, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn67 : ¬ c3 (node (node (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002))))))) p1001) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002)))))))) (node (node (node (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002))))))) p1001) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002)))))))) (node (node (node (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002))))))) p1001) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002)))))))) (node (node (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002))))))) p1001) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002)))))))))) := by
            intro h
            obtain ⟨p1221, p1222, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn68 : ¬ c4 (node (node (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002))))))) p1001) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002)))))))) (node (node (node (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002))))))) p1001) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002)))))))) (node (node (node (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002))))))) p1001) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002)))))))) (node (node (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002))))))) p1001) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002)))))))))) := by
            intro h
            obtain ⟨p1223, p1224, p1225, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn69 : ¬ c5 (node (node (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002))))))) p1001) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002)))))))) (node (node (node (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002))))))) p1001) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002)))))))) (node (node (node (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002))))))) p1001) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002)))))))) (node (node (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002))))))) p1001) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002)))))))))) := by
            intro h
            obtain ⟨p1226, p1227, p1228, ea, eb⟩ := c5_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          rw [op_free hn65 hn66 hn67 hn68 hn69]
          show v0 = (op (node (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002))))))) p1001) (op v0 (node (node (node (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002))))))) p1001) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002)))))))) (node (node (node (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002))))))) p1001) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002)))))))) (node (node (node (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002))))))) p1001) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002)))))))) (node (node (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002))))))) p1001) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002)))))))))))))
          have hn70 : ¬ c1 v0 (node (node (node (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002))))))) p1001) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002)))))))) (node (node (node (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002))))))) p1001) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002)))))))) (node (node (node (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002))))))) p1001) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002)))))))) (node (node (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002))))))) p1001) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002))))))))))) := by
            intro h
            obtain ⟨p1229, p1230, p1231, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn71 : ¬ c2 v0 (node (node (node (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002))))))) p1001) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002)))))))) (node (node (node (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002))))))) p1001) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002)))))))) (node (node (node (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002))))))) p1001) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002)))))))) (node (node (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002))))))) p1001) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002))))))))))) := by
            intro h
            obtain ⟨p1232, p1233, p1234, p1235, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn72 : ¬ c3 v0 (node (node (node (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002))))))) p1001) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002)))))))) (node (node (node (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002))))))) p1001) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002)))))))) (node (node (node (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002))))))) p1001) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002)))))))) (node (node (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002))))))) p1001) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002))))))))))) := by
            intro h
            obtain ⟨p1236, p1237, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn73 : ¬ c4 v0 (node (node (node (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002))))))) p1001) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002)))))))) (node (node (node (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002))))))) p1001) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002)))))))) (node (node (node (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002))))))) p1001) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002)))))))) (node (node (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002))))))) p1001) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002))))))))))) := by
            intro h
            obtain ⟨p1238, p1239, p1240, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn74 : ¬ c5 v0 (node (node (node (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002))))))) p1001) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002)))))))) (node (node (node (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002))))))) p1001) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002)))))))) (node (node (node (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002))))))) p1001) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002)))))))) (node (node (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002))))))) p1001) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002))))))))))) := by
            intro h
            obtain ⟨p1241, p1242, p1243, ea, eb⟩ := c5_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          rw [op_free hn70 hn71 hn72 hn73 hn74]
          show v0 = (op (node (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002))))))) p1001) (node v0 (node (node (node (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002))))))) p1001) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002)))))))) (node (node (node (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002))))))) p1001) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002)))))))) (node (node (node (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002))))))) p1001) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002)))))))) (node (node (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002))))))) p1001) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002)))))))))))))
          have hn75 : ¬ c1 (node (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002))))))) p1001) (node v0 (node (node (node (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002))))))) p1001) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002)))))))) (node (node (node (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002))))))) p1001) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002)))))))) (node (node (node (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002))))))) p1001) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002)))))))) (node (node (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002))))))) p1001) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002)))))))))))) := by
            intro h
            obtain ⟨p1244, p1245, p1246, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn76 : ¬ c2 (node (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002))))))) p1001) (node v0 (node (node (node (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002))))))) p1001) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002)))))))) (node (node (node (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002))))))) p1001) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002)))))))) (node (node (node (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002))))))) p1001) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002)))))))) (node (node (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002))))))) p1001) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002)))))))))))) := by
            intro h
            obtain ⟨p1247, p1248, p1249, p1250, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn77 : ¬ c3 (node (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002))))))) p1001) (node v0 (node (node (node (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002))))))) p1001) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002)))))))) (node (node (node (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002))))))) p1001) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002)))))))) (node (node (node (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002))))))) p1001) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002)))))))) (node (node (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002))))))) p1001) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002)))))))))))) := by
            intro h
            obtain ⟨p1251, p1252, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn78 : ¬ c4 (node (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002))))))) p1001) (node v0 (node (node (node (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002))))))) p1001) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002)))))))) (node (node (node (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002))))))) p1001) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002)))))))) (node (node (node (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002))))))) p1001) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002)))))))) (node (node (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002))))))) p1001) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002)))))))))))) := by
            intro h
            obtain ⟨p1253, p1254, p1255, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hy79 : c5 (node (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002))))))) p1001) (node v0 (node (node (node (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002))))))) p1001) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002)))))))) (node (node (node (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002))))))) p1001) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002)))))))) (node (node (node (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002))))))) p1001) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002)))))))) (node (node (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002))))))) p1001) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002)))))))))))) := c5_intro (node (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node (node p1002 (node p1002 (node p1002 (node p1002 p1002)))) (node p1002 (node p1002 (node p1002 (node p1002 p1002))))))) p1001) v0 (node p1002 (node p1002 (node p1002 (node p1002 p1002))))
          rw [op_c5 hn75 hn76 hn77 hn78 hy79]
          show v0 = v0
          rfl
        · by_cases hm80 : c4 p1002 (node (node p1000 p1001) p1000)
          · obtain ⟨p1259, p1260, p1261, ea80, eb80⟩ := c4_elim hm80
            have e80_0 : (node p1260 (node p1260 (node p1260 p1260))) = p1000 := by grind
            subst e80_0
            have e80_1 : (node p1259 p1260) = p1002 := by grind
            subst e80_1
            have e80_2 : (node (node p1260 (node p1260 (node p1260 p1260))) p1001) = p1261 := by grind
            subst e80_2
            rw [op_c4 hm2 hm28 hm54 hm80]
            show v0 = (op (node (node p1260 (node p1260 (node p1260 p1260))) p1001) (op v0 (op (node (node (node p1260 (node p1260 (node p1260 p1260))) p1001) (node p1260 (node p1260 (node p1260 p1260)))) (op (node (node (node p1260 (node p1260 (node p1260 p1260))) p1001) (node p1260 (node p1260 (node p1260 p1260)))) (op (node (node (node p1260 (node p1260 (node p1260 p1260))) p1001) (node p1260 (node p1260 (node p1260 p1260)))) (node (node (node p1260 (node p1260 (node p1260 p1260))) p1001) (node p1260 (node p1260 (node p1260 p1260)))))))))
            have hn81 : ¬ c1 (node (node (node p1260 (node p1260 (node p1260 p1260))) p1001) (node p1260 (node p1260 (node p1260 p1260)))) (node (node (node p1260 (node p1260 (node p1260 p1260))) p1001) (node p1260 (node p1260 (node p1260 p1260)))) := by
              intro h
              obtain ⟨p1274, p1275, p1276, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn82 : ¬ c2 (node (node (node p1260 (node p1260 (node p1260 p1260))) p1001) (node p1260 (node p1260 (node p1260 p1260)))) (node (node (node p1260 (node p1260 (node p1260 p1260))) p1001) (node p1260 (node p1260 (node p1260 p1260)))) := by
              intro h
              obtain ⟨p1277, p1278, p1279, p1280, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn83 : ¬ c3 (node (node (node p1260 (node p1260 (node p1260 p1260))) p1001) (node p1260 (node p1260 (node p1260 p1260)))) (node (node (node p1260 (node p1260 (node p1260 p1260))) p1001) (node p1260 (node p1260 (node p1260 p1260)))) := by
              intro h
              obtain ⟨p1281, p1282, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn84 : ¬ c4 (node (node (node p1260 (node p1260 (node p1260 p1260))) p1001) (node p1260 (node p1260 (node p1260 p1260)))) (node (node (node p1260 (node p1260 (node p1260 p1260))) p1001) (node p1260 (node p1260 (node p1260 p1260)))) := by
              intro h
              obtain ⟨p1283, p1284, p1285, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn85 : ¬ c5 (node (node (node p1260 (node p1260 (node p1260 p1260))) p1001) (node p1260 (node p1260 (node p1260 p1260)))) (node (node (node p1260 (node p1260 (node p1260 p1260))) p1001) (node p1260 (node p1260 (node p1260 p1260)))) := by
              intro h
              obtain ⟨p1286, p1287, p1288, ea, eb⟩ := c5_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            rw [op_free hn81 hn82 hn83 hn84 hn85]
            show v0 = (op (node (node p1260 (node p1260 (node p1260 p1260))) p1001) (op v0 (op (node (node (node p1260 (node p1260 (node p1260 p1260))) p1001) (node p1260 (node p1260 (node p1260 p1260)))) (op (node (node (node p1260 (node p1260 (node p1260 p1260))) p1001) (node p1260 (node p1260 (node p1260 p1260)))) (node (node (node (node p1260 (node p1260 (node p1260 p1260))) p1001) (node p1260 (node p1260 (node p1260 p1260)))) (node (node (node p1260 (node p1260 (node p1260 p1260))) p1001) (node p1260 (node p1260 (node p1260 p1260)))))))))
            have hn86 : ¬ c1 (node (node (node p1260 (node p1260 (node p1260 p1260))) p1001) (node p1260 (node p1260 (node p1260 p1260)))) (node (node (node (node p1260 (node p1260 (node p1260 p1260))) p1001) (node p1260 (node p1260 (node p1260 p1260)))) (node (node (node p1260 (node p1260 (node p1260 p1260))) p1001) (node p1260 (node p1260 (node p1260 p1260))))) := by
              intro h
              obtain ⟨p1289, p1290, p1291, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn87 : ¬ c2 (node (node (node p1260 (node p1260 (node p1260 p1260))) p1001) (node p1260 (node p1260 (node p1260 p1260)))) (node (node (node (node p1260 (node p1260 (node p1260 p1260))) p1001) (node p1260 (node p1260 (node p1260 p1260)))) (node (node (node p1260 (node p1260 (node p1260 p1260))) p1001) (node p1260 (node p1260 (node p1260 p1260))))) := by
              intro h
              obtain ⟨p1292, p1293, p1294, p1295, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn88 : ¬ c3 (node (node (node p1260 (node p1260 (node p1260 p1260))) p1001) (node p1260 (node p1260 (node p1260 p1260)))) (node (node (node (node p1260 (node p1260 (node p1260 p1260))) p1001) (node p1260 (node p1260 (node p1260 p1260)))) (node (node (node p1260 (node p1260 (node p1260 p1260))) p1001) (node p1260 (node p1260 (node p1260 p1260))))) := by
              intro h
              obtain ⟨p1296, p1297, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn89 : ¬ c4 (node (node (node p1260 (node p1260 (node p1260 p1260))) p1001) (node p1260 (node p1260 (node p1260 p1260)))) (node (node (node (node p1260 (node p1260 (node p1260 p1260))) p1001) (node p1260 (node p1260 (node p1260 p1260)))) (node (node (node p1260 (node p1260 (node p1260 p1260))) p1001) (node p1260 (node p1260 (node p1260 p1260))))) := by
              intro h
              obtain ⟨p1298, p1299, p1300, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn90 : ¬ c5 (node (node (node p1260 (node p1260 (node p1260 p1260))) p1001) (node p1260 (node p1260 (node p1260 p1260)))) (node (node (node (node p1260 (node p1260 (node p1260 p1260))) p1001) (node p1260 (node p1260 (node p1260 p1260)))) (node (node (node p1260 (node p1260 (node p1260 p1260))) p1001) (node p1260 (node p1260 (node p1260 p1260))))) := by
              intro h
              obtain ⟨p1301, p1302, p1303, ea, eb⟩ := c5_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            rw [op_free hn86 hn87 hn88 hn89 hn90]
            show v0 = (op (node (node p1260 (node p1260 (node p1260 p1260))) p1001) (op v0 (op (node (node (node p1260 (node p1260 (node p1260 p1260))) p1001) (node p1260 (node p1260 (node p1260 p1260)))) (node (node (node (node p1260 (node p1260 (node p1260 p1260))) p1001) (node p1260 (node p1260 (node p1260 p1260)))) (node (node (node (node p1260 (node p1260 (node p1260 p1260))) p1001) (node p1260 (node p1260 (node p1260 p1260)))) (node (node (node p1260 (node p1260 (node p1260 p1260))) p1001) (node p1260 (node p1260 (node p1260 p1260)))))))))
            have hn91 : ¬ c1 (node (node (node p1260 (node p1260 (node p1260 p1260))) p1001) (node p1260 (node p1260 (node p1260 p1260)))) (node (node (node (node p1260 (node p1260 (node p1260 p1260))) p1001) (node p1260 (node p1260 (node p1260 p1260)))) (node (node (node (node p1260 (node p1260 (node p1260 p1260))) p1001) (node p1260 (node p1260 (node p1260 p1260)))) (node (node (node p1260 (node p1260 (node p1260 p1260))) p1001) (node p1260 (node p1260 (node p1260 p1260)))))) := by
              intro h
              obtain ⟨p1304, p1305, p1306, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn92 : ¬ c2 (node (node (node p1260 (node p1260 (node p1260 p1260))) p1001) (node p1260 (node p1260 (node p1260 p1260)))) (node (node (node (node p1260 (node p1260 (node p1260 p1260))) p1001) (node p1260 (node p1260 (node p1260 p1260)))) (node (node (node (node p1260 (node p1260 (node p1260 p1260))) p1001) (node p1260 (node p1260 (node p1260 p1260)))) (node (node (node p1260 (node p1260 (node p1260 p1260))) p1001) (node p1260 (node p1260 (node p1260 p1260)))))) := by
              intro h
              obtain ⟨p1307, p1308, p1309, p1310, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn93 : ¬ c3 (node (node (node p1260 (node p1260 (node p1260 p1260))) p1001) (node p1260 (node p1260 (node p1260 p1260)))) (node (node (node (node p1260 (node p1260 (node p1260 p1260))) p1001) (node p1260 (node p1260 (node p1260 p1260)))) (node (node (node (node p1260 (node p1260 (node p1260 p1260))) p1001) (node p1260 (node p1260 (node p1260 p1260)))) (node (node (node p1260 (node p1260 (node p1260 p1260))) p1001) (node p1260 (node p1260 (node p1260 p1260)))))) := by
              intro h
              obtain ⟨p1311, p1312, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn94 : ¬ c4 (node (node (node p1260 (node p1260 (node p1260 p1260))) p1001) (node p1260 (node p1260 (node p1260 p1260)))) (node (node (node (node p1260 (node p1260 (node p1260 p1260))) p1001) (node p1260 (node p1260 (node p1260 p1260)))) (node (node (node (node p1260 (node p1260 (node p1260 p1260))) p1001) (node p1260 (node p1260 (node p1260 p1260)))) (node (node (node p1260 (node p1260 (node p1260 p1260))) p1001) (node p1260 (node p1260 (node p1260 p1260)))))) := by
              intro h
              obtain ⟨p1313, p1314, p1315, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn95 : ¬ c5 (node (node (node p1260 (node p1260 (node p1260 p1260))) p1001) (node p1260 (node p1260 (node p1260 p1260)))) (node (node (node (node p1260 (node p1260 (node p1260 p1260))) p1001) (node p1260 (node p1260 (node p1260 p1260)))) (node (node (node (node p1260 (node p1260 (node p1260 p1260))) p1001) (node p1260 (node p1260 (node p1260 p1260)))) (node (node (node p1260 (node p1260 (node p1260 p1260))) p1001) (node p1260 (node p1260 (node p1260 p1260)))))) := by
              intro h
              obtain ⟨p1316, p1317, p1318, ea, eb⟩ := c5_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            rw [op_free hn91 hn92 hn93 hn94 hn95]
            show v0 = (op (node (node p1260 (node p1260 (node p1260 p1260))) p1001) (op v0 (node (node (node (node p1260 (node p1260 (node p1260 p1260))) p1001) (node p1260 (node p1260 (node p1260 p1260)))) (node (node (node (node p1260 (node p1260 (node p1260 p1260))) p1001) (node p1260 (node p1260 (node p1260 p1260)))) (node (node (node (node p1260 (node p1260 (node p1260 p1260))) p1001) (node p1260 (node p1260 (node p1260 p1260)))) (node (node (node p1260 (node p1260 (node p1260 p1260))) p1001) (node p1260 (node p1260 (node p1260 p1260)))))))))
            have hn96 : ¬ c1 v0 (node (node (node (node p1260 (node p1260 (node p1260 p1260))) p1001) (node p1260 (node p1260 (node p1260 p1260)))) (node (node (node (node p1260 (node p1260 (node p1260 p1260))) p1001) (node p1260 (node p1260 (node p1260 p1260)))) (node (node (node (node p1260 (node p1260 (node p1260 p1260))) p1001) (node p1260 (node p1260 (node p1260 p1260)))) (node (node (node p1260 (node p1260 (node p1260 p1260))) p1001) (node p1260 (node p1260 (node p1260 p1260))))))) := by
              intro h
              obtain ⟨p1319, p1320, p1321, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn97 : ¬ c2 v0 (node (node (node (node p1260 (node p1260 (node p1260 p1260))) p1001) (node p1260 (node p1260 (node p1260 p1260)))) (node (node (node (node p1260 (node p1260 (node p1260 p1260))) p1001) (node p1260 (node p1260 (node p1260 p1260)))) (node (node (node (node p1260 (node p1260 (node p1260 p1260))) p1001) (node p1260 (node p1260 (node p1260 p1260)))) (node (node (node p1260 (node p1260 (node p1260 p1260))) p1001) (node p1260 (node p1260 (node p1260 p1260))))))) := by
              intro h
              obtain ⟨p1322, p1323, p1324, p1325, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn98 : ¬ c3 v0 (node (node (node (node p1260 (node p1260 (node p1260 p1260))) p1001) (node p1260 (node p1260 (node p1260 p1260)))) (node (node (node (node p1260 (node p1260 (node p1260 p1260))) p1001) (node p1260 (node p1260 (node p1260 p1260)))) (node (node (node (node p1260 (node p1260 (node p1260 p1260))) p1001) (node p1260 (node p1260 (node p1260 p1260)))) (node (node (node p1260 (node p1260 (node p1260 p1260))) p1001) (node p1260 (node p1260 (node p1260 p1260))))))) := by
              intro h
              obtain ⟨p1326, p1327, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn99 : ¬ c4 v0 (node (node (node (node p1260 (node p1260 (node p1260 p1260))) p1001) (node p1260 (node p1260 (node p1260 p1260)))) (node (node (node (node p1260 (node p1260 (node p1260 p1260))) p1001) (node p1260 (node p1260 (node p1260 p1260)))) (node (node (node (node p1260 (node p1260 (node p1260 p1260))) p1001) (node p1260 (node p1260 (node p1260 p1260)))) (node (node (node p1260 (node p1260 (node p1260 p1260))) p1001) (node p1260 (node p1260 (node p1260 p1260))))))) := by
              intro h
              obtain ⟨p1328, p1329, p1330, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn100 : ¬ c5 v0 (node (node (node (node p1260 (node p1260 (node p1260 p1260))) p1001) (node p1260 (node p1260 (node p1260 p1260)))) (node (node (node (node p1260 (node p1260 (node p1260 p1260))) p1001) (node p1260 (node p1260 (node p1260 p1260)))) (node (node (node (node p1260 (node p1260 (node p1260 p1260))) p1001) (node p1260 (node p1260 (node p1260 p1260)))) (node (node (node p1260 (node p1260 (node p1260 p1260))) p1001) (node p1260 (node p1260 (node p1260 p1260))))))) := by
              intro h
              obtain ⟨p1331, p1332, p1333, ea, eb⟩ := c5_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            rw [op_free hn96 hn97 hn98 hn99 hn100]
            show v0 = (op (node (node p1260 (node p1260 (node p1260 p1260))) p1001) (node v0 (node (node (node (node p1260 (node p1260 (node p1260 p1260))) p1001) (node p1260 (node p1260 (node p1260 p1260)))) (node (node (node (node p1260 (node p1260 (node p1260 p1260))) p1001) (node p1260 (node p1260 (node p1260 p1260)))) (node (node (node (node p1260 (node p1260 (node p1260 p1260))) p1001) (node p1260 (node p1260 (node p1260 p1260)))) (node (node (node p1260 (node p1260 (node p1260 p1260))) p1001) (node p1260 (node p1260 (node p1260 p1260)))))))))
            have hn101 : ¬ c1 (node (node p1260 (node p1260 (node p1260 p1260))) p1001) (node v0 (node (node (node (node p1260 (node p1260 (node p1260 p1260))) p1001) (node p1260 (node p1260 (node p1260 p1260)))) (node (node (node (node p1260 (node p1260 (node p1260 p1260))) p1001) (node p1260 (node p1260 (node p1260 p1260)))) (node (node (node (node p1260 (node p1260 (node p1260 p1260))) p1001) (node p1260 (node p1260 (node p1260 p1260)))) (node (node (node p1260 (node p1260 (node p1260 p1260))) p1001) (node p1260 (node p1260 (node p1260 p1260)))))))) := by
              intro h
              obtain ⟨p1334, p1335, p1336, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn102 : ¬ c2 (node (node p1260 (node p1260 (node p1260 p1260))) p1001) (node v0 (node (node (node (node p1260 (node p1260 (node p1260 p1260))) p1001) (node p1260 (node p1260 (node p1260 p1260)))) (node (node (node (node p1260 (node p1260 (node p1260 p1260))) p1001) (node p1260 (node p1260 (node p1260 p1260)))) (node (node (node (node p1260 (node p1260 (node p1260 p1260))) p1001) (node p1260 (node p1260 (node p1260 p1260)))) (node (node (node p1260 (node p1260 (node p1260 p1260))) p1001) (node p1260 (node p1260 (node p1260 p1260)))))))) := by
              intro h
              obtain ⟨p1337, p1338, p1339, p1340, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn103 : ¬ c3 (node (node p1260 (node p1260 (node p1260 p1260))) p1001) (node v0 (node (node (node (node p1260 (node p1260 (node p1260 p1260))) p1001) (node p1260 (node p1260 (node p1260 p1260)))) (node (node (node (node p1260 (node p1260 (node p1260 p1260))) p1001) (node p1260 (node p1260 (node p1260 p1260)))) (node (node (node (node p1260 (node p1260 (node p1260 p1260))) p1001) (node p1260 (node p1260 (node p1260 p1260)))) (node (node (node p1260 (node p1260 (node p1260 p1260))) p1001) (node p1260 (node p1260 (node p1260 p1260)))))))) := by
              intro h
              obtain ⟨p1341, p1342, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn104 : ¬ c4 (node (node p1260 (node p1260 (node p1260 p1260))) p1001) (node v0 (node (node (node (node p1260 (node p1260 (node p1260 p1260))) p1001) (node p1260 (node p1260 (node p1260 p1260)))) (node (node (node (node p1260 (node p1260 (node p1260 p1260))) p1001) (node p1260 (node p1260 (node p1260 p1260)))) (node (node (node (node p1260 (node p1260 (node p1260 p1260))) p1001) (node p1260 (node p1260 (node p1260 p1260)))) (node (node (node p1260 (node p1260 (node p1260 p1260))) p1001) (node p1260 (node p1260 (node p1260 p1260)))))))) := by
              intro h
              obtain ⟨p1343, p1344, p1345, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hy105 : c5 (node (node p1260 (node p1260 (node p1260 p1260))) p1001) (node v0 (node (node (node (node p1260 (node p1260 (node p1260 p1260))) p1001) (node p1260 (node p1260 (node p1260 p1260)))) (node (node (node (node p1260 (node p1260 (node p1260 p1260))) p1001) (node p1260 (node p1260 (node p1260 p1260)))) (node (node (node (node p1260 (node p1260 (node p1260 p1260))) p1001) (node p1260 (node p1260 (node p1260 p1260)))) (node (node (node p1260 (node p1260 (node p1260 p1260))) p1001) (node p1260 (node p1260 (node p1260 p1260)))))))) := c5_intro (node (node p1260 (node p1260 (node p1260 p1260))) p1001) v0 p1260
            rw [op_c5 hn101 hn102 hn103 hn104 hy105]
            show v0 = v0
            rfl
          · by_cases hm106 : c5 p1002 (node (node p1000 p1001) p1000)
            · obtain ⟨p1349, p1350, p1351, ea106, eb106⟩ := c5_elim hm106
              have e106_0 : (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351))))))) = p1000 := by grind
              subst e106_0
              have e106_1 : p1002 = p1349 := by grind
              subst e106_1
              have e106_2 : (node (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351))))))) p1001) = p1350 := by grind
              subst e106_2
              rw [op_c5 hm2 hm28 hm54 hm80 hm106]
              show v0 = (op (node (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351))))))) p1001) (op v0 (op (node (node (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351))))))) p1001) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351)))))))) (op (node (node (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351))))))) p1001) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351)))))))) (op (node (node (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351))))))) p1001) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351)))))))) (node (node (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351))))))) p1001) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351)))))))))))))
              have hn107 : ¬ c1 (node (node (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351))))))) p1001) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351)))))))) (node (node (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351))))))) p1001) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351)))))))) := by
                intro h
                obtain ⟨p1367, p1368, p1369, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn108 : ¬ c2 (node (node (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351))))))) p1001) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351)))))))) (node (node (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351))))))) p1001) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351)))))))) := by
                intro h
                obtain ⟨p1370, p1371, p1372, p1373, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn109 : ¬ c3 (node (node (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351))))))) p1001) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351)))))))) (node (node (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351))))))) p1001) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351)))))))) := by
                intro h
                obtain ⟨p1374, p1375, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn110 : ¬ c4 (node (node (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351))))))) p1001) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351)))))))) (node (node (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351))))))) p1001) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351)))))))) := by
                intro h
                obtain ⟨p1376, p1377, p1378, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn111 : ¬ c5 (node (node (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351))))))) p1001) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351)))))))) (node (node (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351))))))) p1001) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351)))))))) := by
                intro h
                obtain ⟨p1379, p1380, p1381, ea, eb⟩ := c5_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              rw [op_free hn107 hn108 hn109 hn110 hn111]
              show v0 = (op (node (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351))))))) p1001) (op v0 (op (node (node (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351))))))) p1001) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351)))))))) (op (node (node (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351))))))) p1001) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351)))))))) (node (node (node (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351))))))) p1001) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351)))))))) (node (node (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351))))))) p1001) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351)))))))))))))
              have hn112 : ¬ c1 (node (node (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351))))))) p1001) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351)))))))) (node (node (node (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351))))))) p1001) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351)))))))) (node (node (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351))))))) p1001) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351))))))))) := by
                intro h
                obtain ⟨p1382, p1383, p1384, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn113 : ¬ c2 (node (node (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351))))))) p1001) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351)))))))) (node (node (node (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351))))))) p1001) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351)))))))) (node (node (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351))))))) p1001) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351))))))))) := by
                intro h
                obtain ⟨p1385, p1386, p1387, p1388, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn114 : ¬ c3 (node (node (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351))))))) p1001) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351)))))))) (node (node (node (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351))))))) p1001) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351)))))))) (node (node (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351))))))) p1001) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351))))))))) := by
                intro h
                obtain ⟨p1389, p1390, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn115 : ¬ c4 (node (node (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351))))))) p1001) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351)))))))) (node (node (node (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351))))))) p1001) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351)))))))) (node (node (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351))))))) p1001) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351))))))))) := by
                intro h
                obtain ⟨p1391, p1392, p1393, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn116 : ¬ c5 (node (node (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351))))))) p1001) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351)))))))) (node (node (node (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351))))))) p1001) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351)))))))) (node (node (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351))))))) p1001) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351))))))))) := by
                intro h
                obtain ⟨p1394, p1395, p1396, ea, eb⟩ := c5_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              rw [op_free hn112 hn113 hn114 hn115 hn116]
              show v0 = (op (node (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351))))))) p1001) (op v0 (op (node (node (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351))))))) p1001) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351)))))))) (node (node (node (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351))))))) p1001) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351)))))))) (node (node (node (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351))))))) p1001) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351)))))))) (node (node (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351))))))) p1001) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351)))))))))))))
              have hn117 : ¬ c1 (node (node (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351))))))) p1001) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351)))))))) (node (node (node (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351))))))) p1001) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351)))))))) (node (node (node (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351))))))) p1001) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351)))))))) (node (node (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351))))))) p1001) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351)))))))))) := by
                intro h
                obtain ⟨p1397, p1398, p1399, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn118 : ¬ c2 (node (node (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351))))))) p1001) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351)))))))) (node (node (node (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351))))))) p1001) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351)))))))) (node (node (node (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351))))))) p1001) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351)))))))) (node (node (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351))))))) p1001) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351)))))))))) := by
                intro h
                obtain ⟨p1400, p1401, p1402, p1403, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn119 : ¬ c3 (node (node (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351))))))) p1001) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351)))))))) (node (node (node (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351))))))) p1001) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351)))))))) (node (node (node (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351))))))) p1001) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351)))))))) (node (node (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351))))))) p1001) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351)))))))))) := by
                intro h
                obtain ⟨p1404, p1405, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn120 : ¬ c4 (node (node (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351))))))) p1001) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351)))))))) (node (node (node (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351))))))) p1001) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351)))))))) (node (node (node (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351))))))) p1001) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351)))))))) (node (node (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351))))))) p1001) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351)))))))))) := by
                intro h
                obtain ⟨p1406, p1407, p1408, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn121 : ¬ c5 (node (node (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351))))))) p1001) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351)))))))) (node (node (node (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351))))))) p1001) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351)))))))) (node (node (node (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351))))))) p1001) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351)))))))) (node (node (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351))))))) p1001) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351)))))))))) := by
                intro h
                obtain ⟨p1409, p1410, p1411, ea, eb⟩ := c5_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              rw [op_free hn117 hn118 hn119 hn120 hn121]
              show v0 = (op (node (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351))))))) p1001) (op v0 (node (node (node (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351))))))) p1001) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351)))))))) (node (node (node (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351))))))) p1001) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351)))))))) (node (node (node (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351))))))) p1001) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351)))))))) (node (node (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351))))))) p1001) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351)))))))))))))
              have hn122 : ¬ c1 v0 (node (node (node (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351))))))) p1001) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351)))))))) (node (node (node (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351))))))) p1001) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351)))))))) (node (node (node (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351))))))) p1001) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351)))))))) (node (node (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351))))))) p1001) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351))))))))))) := by
                intro h
                obtain ⟨p1412, p1413, p1414, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn123 : ¬ c2 v0 (node (node (node (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351))))))) p1001) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351)))))))) (node (node (node (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351))))))) p1001) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351)))))))) (node (node (node (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351))))))) p1001) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351)))))))) (node (node (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351))))))) p1001) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351))))))))))) := by
                intro h
                obtain ⟨p1415, p1416, p1417, p1418, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn124 : ¬ c3 v0 (node (node (node (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351))))))) p1001) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351)))))))) (node (node (node (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351))))))) p1001) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351)))))))) (node (node (node (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351))))))) p1001) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351)))))))) (node (node (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351))))))) p1001) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351))))))))))) := by
                intro h
                obtain ⟨p1419, p1420, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn125 : ¬ c4 v0 (node (node (node (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351))))))) p1001) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351)))))))) (node (node (node (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351))))))) p1001) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351)))))))) (node (node (node (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351))))))) p1001) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351)))))))) (node (node (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351))))))) p1001) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351))))))))))) := by
                intro h
                obtain ⟨p1421, p1422, p1423, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn126 : ¬ c5 v0 (node (node (node (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351))))))) p1001) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351)))))))) (node (node (node (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351))))))) p1001) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351)))))))) (node (node (node (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351))))))) p1001) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351)))))))) (node (node (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351))))))) p1001) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351))))))))))) := by
                intro h
                obtain ⟨p1424, p1425, p1426, ea, eb⟩ := c5_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              rw [op_free hn122 hn123 hn124 hn125 hn126]
              show v0 = (op (node (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351))))))) p1001) (node v0 (node (node (node (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351))))))) p1001) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351)))))))) (node (node (node (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351))))))) p1001) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351)))))))) (node (node (node (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351))))))) p1001) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351)))))))) (node (node (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351))))))) p1001) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351)))))))))))))
              have hn127 : ¬ c1 (node (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351))))))) p1001) (node v0 (node (node (node (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351))))))) p1001) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351)))))))) (node (node (node (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351))))))) p1001) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351)))))))) (node (node (node (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351))))))) p1001) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351)))))))) (node (node (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351))))))) p1001) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351)))))))))))) := by
                intro h
                obtain ⟨p1427, p1428, p1429, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn128 : ¬ c2 (node (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351))))))) p1001) (node v0 (node (node (node (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351))))))) p1001) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351)))))))) (node (node (node (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351))))))) p1001) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351)))))))) (node (node (node (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351))))))) p1001) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351)))))))) (node (node (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351))))))) p1001) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351)))))))))))) := by
                intro h
                obtain ⟨p1430, p1431, p1432, p1433, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn129 : ¬ c3 (node (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351))))))) p1001) (node v0 (node (node (node (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351))))))) p1001) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351)))))))) (node (node (node (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351))))))) p1001) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351)))))))) (node (node (node (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351))))))) p1001) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351)))))))) (node (node (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351))))))) p1001) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351)))))))))))) := by
                intro h
                obtain ⟨p1434, p1435, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn130 : ¬ c4 (node (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351))))))) p1001) (node v0 (node (node (node (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351))))))) p1001) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351)))))))) (node (node (node (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351))))))) p1001) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351)))))))) (node (node (node (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351))))))) p1001) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351)))))))) (node (node (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351))))))) p1001) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351)))))))))))) := by
                intro h
                obtain ⟨p1436, p1437, p1438, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hy131 : c5 (node (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351))))))) p1001) (node v0 (node (node (node (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351))))))) p1001) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351)))))))) (node (node (node (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351))))))) p1001) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351)))))))) (node (node (node (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351))))))) p1001) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351)))))))) (node (node (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351))))))) p1001) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351)))))))))))) := c5_intro (node (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node (node p1002 (node p1351 (node p1351 (node p1351 p1351)))) (node p1002 (node p1351 (node p1351 (node p1351 p1351))))))) p1001) v0 (node p1002 (node p1351 (node p1351 (node p1351 p1351))))
              rw [op_c5 hn127 hn128 hn129 hn130 hy131]
              show v0 = v0
              rfl
            · rw [op_free hm2 hm28 hm54 hm80 hm106]
              show v0 = (op (node p1002 (node (node p1000 p1001) p1000)) (op v0 (op (node (node p1000 p1001) p1000) (op (node (node p1000 p1001) p1000) (op (node (node p1000 p1001) p1000) (node (node p1000 p1001) p1000))))))
              have hn132 : ¬ c1 (node (node p1000 p1001) p1000) (node (node p1000 p1001) p1000) := by
                intro h
                obtain ⟨p1442, p1443, p1444, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn133 : ¬ c2 (node (node p1000 p1001) p1000) (node (node p1000 p1001) p1000) := by
                intro h
                obtain ⟨p1445, p1446, p1447, p1448, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn134 : ¬ c3 (node (node p1000 p1001) p1000) (node (node p1000 p1001) p1000) := by
                intro h
                obtain ⟨p1449, p1450, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn135 : ¬ c4 (node (node p1000 p1001) p1000) (node (node p1000 p1001) p1000) := by
                intro h
                obtain ⟨p1451, p1452, p1453, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn136 : ¬ c5 (node (node p1000 p1001) p1000) (node (node p1000 p1001) p1000) := by
                intro h
                obtain ⟨p1454, p1455, p1456, ea, eb⟩ := c5_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              rw [op_free hn132 hn133 hn134 hn135 hn136]
              show v0 = (op (node p1002 (node (node p1000 p1001) p1000)) (op v0 (op (node (node p1000 p1001) p1000) (op (node (node p1000 p1001) p1000) (node (node (node p1000 p1001) p1000) (node (node p1000 p1001) p1000))))))
              have hn137 : ¬ c1 (node (node p1000 p1001) p1000) (node (node (node p1000 p1001) p1000) (node (node p1000 p1001) p1000)) := by
                intro h
                obtain ⟨p1457, p1458, p1459, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn138 : ¬ c2 (node (node p1000 p1001) p1000) (node (node (node p1000 p1001) p1000) (node (node p1000 p1001) p1000)) := by
                intro h
                obtain ⟨p1460, p1461, p1462, p1463, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn139 : ¬ c3 (node (node p1000 p1001) p1000) (node (node (node p1000 p1001) p1000) (node (node p1000 p1001) p1000)) := by
                intro h
                obtain ⟨p1464, p1465, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn140 : ¬ c4 (node (node p1000 p1001) p1000) (node (node (node p1000 p1001) p1000) (node (node p1000 p1001) p1000)) := by
                intro h
                obtain ⟨p1466, p1467, p1468, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn141 : ¬ c5 (node (node p1000 p1001) p1000) (node (node (node p1000 p1001) p1000) (node (node p1000 p1001) p1000)) := by
                intro h
                obtain ⟨p1469, p1470, p1471, ea, eb⟩ := c5_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              rw [op_free hn137 hn138 hn139 hn140 hn141]
              show v0 = (op (node p1002 (node (node p1000 p1001) p1000)) (op v0 (op (node (node p1000 p1001) p1000) (node (node (node p1000 p1001) p1000) (node (node (node p1000 p1001) p1000) (node (node p1000 p1001) p1000))))))
              have hn142 : ¬ c1 (node (node p1000 p1001) p1000) (node (node (node p1000 p1001) p1000) (node (node (node p1000 p1001) p1000) (node (node p1000 p1001) p1000))) := by
                intro h
                obtain ⟨p1472, p1473, p1474, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn143 : ¬ c2 (node (node p1000 p1001) p1000) (node (node (node p1000 p1001) p1000) (node (node (node p1000 p1001) p1000) (node (node p1000 p1001) p1000))) := by
                intro h
                obtain ⟨p1475, p1476, p1477, p1478, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn144 : ¬ c3 (node (node p1000 p1001) p1000) (node (node (node p1000 p1001) p1000) (node (node (node p1000 p1001) p1000) (node (node p1000 p1001) p1000))) := by
                intro h
                obtain ⟨p1479, p1480, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn145 : ¬ c4 (node (node p1000 p1001) p1000) (node (node (node p1000 p1001) p1000) (node (node (node p1000 p1001) p1000) (node (node p1000 p1001) p1000))) := by
                intro h
                obtain ⟨p1481, p1482, p1483, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn146 : ¬ c5 (node (node p1000 p1001) p1000) (node (node (node p1000 p1001) p1000) (node (node (node p1000 p1001) p1000) (node (node p1000 p1001) p1000))) := by
                intro h
                obtain ⟨p1484, p1485, p1486, ea, eb⟩ := c5_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              rw [op_free hn142 hn143 hn144 hn145 hn146]
              show v0 = (op (node p1002 (node (node p1000 p1001) p1000)) (op v0 (node (node (node p1000 p1001) p1000) (node (node (node p1000 p1001) p1000) (node (node (node p1000 p1001) p1000) (node (node p1000 p1001) p1000))))))
              have hn147 : ¬ c1 v0 (node (node (node p1000 p1001) p1000) (node (node (node p1000 p1001) p1000) (node (node (node p1000 p1001) p1000) (node (node p1000 p1001) p1000)))) := by
                intro h
                obtain ⟨p1487, p1488, p1489, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn148 : ¬ c2 v0 (node (node (node p1000 p1001) p1000) (node (node (node p1000 p1001) p1000) (node (node (node p1000 p1001) p1000) (node (node p1000 p1001) p1000)))) := by
                intro h
                obtain ⟨p1490, p1491, p1492, p1493, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn149 : ¬ c3 v0 (node (node (node p1000 p1001) p1000) (node (node (node p1000 p1001) p1000) (node (node (node p1000 p1001) p1000) (node (node p1000 p1001) p1000)))) := by
                intro h
                obtain ⟨p1494, p1495, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn150 : ¬ c4 v0 (node (node (node p1000 p1001) p1000) (node (node (node p1000 p1001) p1000) (node (node (node p1000 p1001) p1000) (node (node p1000 p1001) p1000)))) := by
                intro h
                obtain ⟨p1496, p1497, p1498, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn151 : ¬ c5 v0 (node (node (node p1000 p1001) p1000) (node (node (node p1000 p1001) p1000) (node (node (node p1000 p1001) p1000) (node (node p1000 p1001) p1000)))) := by
                intro h
                obtain ⟨p1499, p1500, p1501, ea, eb⟩ := c5_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              rw [op_free hn147 hn148 hn149 hn150 hn151]
              show v0 = (op (node p1002 (node (node p1000 p1001) p1000)) (node v0 (node (node (node p1000 p1001) p1000) (node (node (node p1000 p1001) p1000) (node (node (node p1000 p1001) p1000) (node (node p1000 p1001) p1000))))))
              by_cases hm152 : c1 (node p1002 (node (node p1000 p1001) p1000)) (node v0 (node (node (node p1000 p1001) p1000) (node (node (node p1000 p1001) p1000) (node (node (node p1000 p1001) p1000) (node (node p1000 p1001) p1000)))))
              · obtain ⟨p1502, p1503, p1504, ea152, eb152⟩ := c1_elim hm152
                have e152_0 : (node (node (node p1000 p1001) p1000) p1503) = p1002 := by grind
                subst e152_0
                have e152_1 : (node (node p1000 p1001) p1000) = p1502 := by grind
                subst e152_1
                have e152_2 : v0 = p1504 := by grind
                subst e152_2
                rw [op_c1 hm152]
                show v0 = v0
                rfl
              · have hy153 : c2 (node p1002 (node (node p1000 p1001) p1000)) (node v0 (node (node (node p1000 p1001) p1000) (node (node (node p1000 p1001) p1000) (node (node (node p1000 p1001) p1000) (node (node p1000 p1001) p1000))))) := c2_intro p1002 p1000 p1001 v0
                rw [op_c2 hm152 hy153]
                show v0 = v0
                rfl
  · by_cases hm154 : c2 v1 v2
    · obtain ⟨p1527, p1528, p1529, p1530, ea154, eb154⟩ := c2_elim hm154
      have e154_0 : (node p1527 (node (node p1528 p1529) p1528)) = v1 := by grind
      subst e154_0
      have e154_1 : (node p1530 (node (node (node p1528 p1529) p1528) (node (node (node p1528 p1529) p1528) (node (node (node p1528 p1529) p1528) (node (node p1528 p1529) p1528))))) = v2 := by grind
      subst e154_1
      rw [op_c2 hm1 hm154]
      show v0 = (op (op p1530 (node p1527 (node (node p1528 p1529) p1528))) (op v0 (op (node p1527 (node (node p1528 p1529) p1528)) (op (node p1527 (node (node p1528 p1529) p1528)) (op (node p1527 (node (node p1528 p1529) p1528)) (node p1527 (node (node p1528 p1529) p1528)))))))
      have hn155 : ¬ c1 p1530 (node p1527 (node (node p1528 p1529) p1528)) := by
        intro h
        obtain ⟨p1538, p1539, p1540, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        grind [sz]
      have hn156 : ¬ c2 p1530 (node p1527 (node (node p1528 p1529) p1528)) := by
        intro h
        obtain ⟨p1541, p1542, p1543, p1544, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        grind [sz]
      have hn157 : ¬ c3 p1530 (node p1527 (node (node p1528 p1529) p1528)) := by
        intro h
        obtain ⟨p1545, p1546, ea, eb⟩ := c3_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        grind [sz]
      have hn158 : ¬ c4 p1530 (node p1527 (node (node p1528 p1529) p1528)) := by
        intro h
        obtain ⟨p1547, p1548, p1549, ea, eb⟩ := c4_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        grind [sz]
      have hn159 : ¬ c5 p1530 (node p1527 (node (node p1528 p1529) p1528)) := by
        intro h
        obtain ⟨p1550, p1551, p1552, ea, eb⟩ := c5_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        grind [sz]
      rw [op_free hn155 hn156 hn157 hn158 hn159]
      show v0 = (op (node p1530 (node p1527 (node (node p1528 p1529) p1528))) (op v0 (op (node p1527 (node (node p1528 p1529) p1528)) (op (node p1527 (node (node p1528 p1529) p1528)) (op (node p1527 (node (node p1528 p1529) p1528)) (node p1527 (node (node p1528 p1529) p1528)))))))
      have hn160 : ¬ c1 (node p1527 (node (node p1528 p1529) p1528)) (node p1527 (node (node p1528 p1529) p1528)) := by
        intro h
        obtain ⟨p1553, p1554, p1555, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        grind [sz]
      have hn161 : ¬ c2 (node p1527 (node (node p1528 p1529) p1528)) (node p1527 (node (node p1528 p1529) p1528)) := by
        intro h
        obtain ⟨p1556, p1557, p1558, p1559, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        grind [sz]
      have hn162 : ¬ c3 (node p1527 (node (node p1528 p1529) p1528)) (node p1527 (node (node p1528 p1529) p1528)) := by
        intro h
        obtain ⟨p1560, p1561, ea, eb⟩ := c3_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        grind [sz]
      have hn163 : ¬ c4 (node p1527 (node (node p1528 p1529) p1528)) (node p1527 (node (node p1528 p1529) p1528)) := by
        intro h
        obtain ⟨p1562, p1563, p1564, ea, eb⟩ := c4_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        grind [sz]
      have hn164 : ¬ c5 (node p1527 (node (node p1528 p1529) p1528)) (node p1527 (node (node p1528 p1529) p1528)) := by
        intro h
        obtain ⟨p1565, p1566, p1567, ea, eb⟩ := c5_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        grind [sz]
      rw [op_free hn160 hn161 hn162 hn163 hn164]
      show v0 = (op (node p1530 (node p1527 (node (node p1528 p1529) p1528))) (op v0 (op (node p1527 (node (node p1528 p1529) p1528)) (op (node p1527 (node (node p1528 p1529) p1528)) (node (node p1527 (node (node p1528 p1529) p1528)) (node p1527 (node (node p1528 p1529) p1528)))))))
      have hn165 : ¬ c1 (node p1527 (node (node p1528 p1529) p1528)) (node (node p1527 (node (node p1528 p1529) p1528)) (node p1527 (node (node p1528 p1529) p1528))) := by
        intro h
        obtain ⟨p1568, p1569, p1570, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        grind [sz]
      have hn166 : ¬ c2 (node p1527 (node (node p1528 p1529) p1528)) (node (node p1527 (node (node p1528 p1529) p1528)) (node p1527 (node (node p1528 p1529) p1528))) := by
        intro h
        obtain ⟨p1571, p1572, p1573, p1574, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        grind [sz]
      have hn167 : ¬ c3 (node p1527 (node (node p1528 p1529) p1528)) (node (node p1527 (node (node p1528 p1529) p1528)) (node p1527 (node (node p1528 p1529) p1528))) := by
        intro h
        obtain ⟨p1575, p1576, ea, eb⟩ := c3_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        grind [sz]
      have hn168 : ¬ c4 (node p1527 (node (node p1528 p1529) p1528)) (node (node p1527 (node (node p1528 p1529) p1528)) (node p1527 (node (node p1528 p1529) p1528))) := by
        intro h
        obtain ⟨p1577, p1578, p1579, ea, eb⟩ := c4_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        grind [sz]
      have hn169 : ¬ c5 (node p1527 (node (node p1528 p1529) p1528)) (node (node p1527 (node (node p1528 p1529) p1528)) (node p1527 (node (node p1528 p1529) p1528))) := by
        intro h
        obtain ⟨p1580, p1581, p1582, ea, eb⟩ := c5_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        grind [sz]
      rw [op_free hn165 hn166 hn167 hn168 hn169]
      show v0 = (op (node p1530 (node p1527 (node (node p1528 p1529) p1528))) (op v0 (op (node p1527 (node (node p1528 p1529) p1528)) (node (node p1527 (node (node p1528 p1529) p1528)) (node (node p1527 (node (node p1528 p1529) p1528)) (node p1527 (node (node p1528 p1529) p1528)))))))
      have hn170 : ¬ c1 (node p1527 (node (node p1528 p1529) p1528)) (node (node p1527 (node (node p1528 p1529) p1528)) (node (node p1527 (node (node p1528 p1529) p1528)) (node p1527 (node (node p1528 p1529) p1528)))) := by
        intro h
        obtain ⟨p1583, p1584, p1585, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        grind [sz]
      have hn171 : ¬ c2 (node p1527 (node (node p1528 p1529) p1528)) (node (node p1527 (node (node p1528 p1529) p1528)) (node (node p1527 (node (node p1528 p1529) p1528)) (node p1527 (node (node p1528 p1529) p1528)))) := by
        intro h
        obtain ⟨p1586, p1587, p1588, p1589, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        grind [sz]
      have hn172 : ¬ c3 (node p1527 (node (node p1528 p1529) p1528)) (node (node p1527 (node (node p1528 p1529) p1528)) (node (node p1527 (node (node p1528 p1529) p1528)) (node p1527 (node (node p1528 p1529) p1528)))) := by
        intro h
        obtain ⟨p1590, p1591, ea, eb⟩ := c3_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        grind [sz]
      have hn173 : ¬ c4 (node p1527 (node (node p1528 p1529) p1528)) (node (node p1527 (node (node p1528 p1529) p1528)) (node (node p1527 (node (node p1528 p1529) p1528)) (node p1527 (node (node p1528 p1529) p1528)))) := by
        intro h
        obtain ⟨p1592, p1593, p1594, ea, eb⟩ := c4_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        grind [sz]
      have hn174 : ¬ c5 (node p1527 (node (node p1528 p1529) p1528)) (node (node p1527 (node (node p1528 p1529) p1528)) (node (node p1527 (node (node p1528 p1529) p1528)) (node p1527 (node (node p1528 p1529) p1528)))) := by
        intro h
        obtain ⟨p1595, p1596, p1597, ea, eb⟩ := c5_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        grind [sz]
      rw [op_free hn170 hn171 hn172 hn173 hn174]
      show v0 = (op (node p1530 (node p1527 (node (node p1528 p1529) p1528))) (op v0 (node (node p1527 (node (node p1528 p1529) p1528)) (node (node p1527 (node (node p1528 p1529) p1528)) (node (node p1527 (node (node p1528 p1529) p1528)) (node p1527 (node (node p1528 p1529) p1528)))))))
      have hn175 : ¬ c1 v0 (node (node p1527 (node (node p1528 p1529) p1528)) (node (node p1527 (node (node p1528 p1529) p1528)) (node (node p1527 (node (node p1528 p1529) p1528)) (node p1527 (node (node p1528 p1529) p1528))))) := by
        intro h
        obtain ⟨p1598, p1599, p1600, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        grind [sz]
      have hn176 : ¬ c2 v0 (node (node p1527 (node (node p1528 p1529) p1528)) (node (node p1527 (node (node p1528 p1529) p1528)) (node (node p1527 (node (node p1528 p1529) p1528)) (node p1527 (node (node p1528 p1529) p1528))))) := by
        intro h
        obtain ⟨p1601, p1602, p1603, p1604, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        grind [sz]
      have hn177 : ¬ c3 v0 (node (node p1527 (node (node p1528 p1529) p1528)) (node (node p1527 (node (node p1528 p1529) p1528)) (node (node p1527 (node (node p1528 p1529) p1528)) (node p1527 (node (node p1528 p1529) p1528))))) := by
        intro h
        obtain ⟨p1605, p1606, ea, eb⟩ := c3_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        grind [sz]
      have hn178 : ¬ c4 v0 (node (node p1527 (node (node p1528 p1529) p1528)) (node (node p1527 (node (node p1528 p1529) p1528)) (node (node p1527 (node (node p1528 p1529) p1528)) (node p1527 (node (node p1528 p1529) p1528))))) := by
        intro h
        obtain ⟨p1607, p1608, p1609, ea, eb⟩ := c4_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        grind [sz]
      have hn179 : ¬ c5 v0 (node (node p1527 (node (node p1528 p1529) p1528)) (node (node p1527 (node (node p1528 p1529) p1528)) (node (node p1527 (node (node p1528 p1529) p1528)) (node p1527 (node (node p1528 p1529) p1528))))) := by
        intro h
        obtain ⟨p1610, p1611, p1612, ea, eb⟩ := c5_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        grind [sz]
      rw [op_free hn175 hn176 hn177 hn178 hn179]
      show v0 = (op (node p1530 (node p1527 (node (node p1528 p1529) p1528))) (node v0 (node (node p1527 (node (node p1528 p1529) p1528)) (node (node p1527 (node (node p1528 p1529) p1528)) (node (node p1527 (node (node p1528 p1529) p1528)) (node p1527 (node (node p1528 p1529) p1528)))))))
      by_cases hm180 : c1 (node p1530 (node p1527 (node (node p1528 p1529) p1528))) (node v0 (node (node p1527 (node (node p1528 p1529) p1528)) (node (node p1527 (node (node p1528 p1529) p1528)) (node (node p1527 (node (node p1528 p1529) p1528)) (node p1527 (node (node p1528 p1529) p1528))))))
      · obtain ⟨p1613, p1614, p1615, ea180, eb180⟩ := c1_elim hm180
        have e180_0 : (node (node p1527 (node (node p1528 p1529) p1528)) p1614) = p1530 := by grind
        subst e180_0
        have e180_1 : (node p1527 (node (node p1528 p1529) p1528)) = p1613 := by grind
        subst e180_1
        have e180_2 : v0 = p1615 := by grind
        subst e180_2
        rw [op_c1 hm180]
        show v0 = v0
        rfl
      · have hn181 : ¬ c2 (node p1530 (node p1527 (node (node p1528 p1529) p1528))) (node v0 (node (node p1527 (node (node p1528 p1529) p1528)) (node (node p1527 (node (node p1528 p1529) p1528)) (node (node p1527 (node (node p1528 p1529) p1528)) (node p1527 (node (node p1528 p1529) p1528)))))) := by
          intro h
          obtain ⟨p1622, p1623, p1624, p1625, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          have w := c1_intro (node (node p1528 p1529) p1528) p1624 p1530
          grind [sz]
        have hn182 : ¬ c3 (node p1530 (node p1527 (node (node p1528 p1529) p1528))) (node v0 (node (node p1527 (node (node p1528 p1529) p1528)) (node (node p1527 (node (node p1528 p1529) p1528)) (node (node p1527 (node (node p1528 p1529) p1528)) (node p1527 (node (node p1528 p1529) p1528)))))) := by
          intro h
          obtain ⟨p1629, p1630, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          grind [sz]
        have hy183 : c4 (node p1530 (node p1527 (node (node p1528 p1529) p1528))) (node v0 (node (node p1527 (node (node p1528 p1529) p1528)) (node (node p1527 (node (node p1528 p1529) p1528)) (node (node p1527 (node (node p1528 p1529) p1528)) (node p1527 (node (node p1528 p1529) p1528)))))) := c4_intro p1530 (node p1527 (node (node p1528 p1529) p1528)) v0
        rw [op_c4 hm180 hn181 hn182 hy183]
        show v0 = v0
        rfl
    · by_cases hm184 : c3 v1 v2
      · obtain ⟨p1634, p1635, ea184, eb184⟩ := c3_elim hm184
        have e184_0 : (node p1635 (node (node v1 (node v1 (node v1 (node v1 v1)))) (node (node v1 (node v1 (node v1 (node v1 v1)))) (node (node v1 (node v1 (node v1 (node v1 v1)))) (node v1 (node v1 (node v1 (node v1 v1)))))))) = v2 := by grind
        subst e184_0
        have e184_1 : v1 = p1634 := by grind
        subst e184_1
        rw [op_c3 hm1 hm154 hm184]
        show v0 = (op (op p1635 v1) (op v0 (op v1 (op v1 (op v1 v1)))))
        by_cases hm185 : c1 p1635 v1
        · obtain ⟨p1645, p1646, p1647, ea185, eb185⟩ := c1_elim hm185
          have e185_0 : (node p1647 (node p1645 (node p1645 (node p1645 p1645)))) = v1 := by grind
          subst e185_0
          have e185_1 : (node (node p1645 p1646) p1645) = p1635 := by grind
          subst e185_1
          rw [op_c1 hm185]
          show v0 = (op p1647 (op v0 (op (node p1647 (node p1645 (node p1645 (node p1645 p1645)))) (op (node p1647 (node p1645 (node p1645 (node p1645 p1645)))) (op (node p1647 (node p1645 (node p1645 (node p1645 p1645)))) (node p1647 (node p1645 (node p1645 (node p1645 p1645)))))))))
          have hn186 : ¬ c1 (node p1647 (node p1645 (node p1645 (node p1645 p1645)))) (node p1647 (node p1645 (node p1645 (node p1645 p1645)))) := by
            intro h
            obtain ⟨p1658, p1659, p1660, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn187 : ¬ c2 (node p1647 (node p1645 (node p1645 (node p1645 p1645)))) (node p1647 (node p1645 (node p1645 (node p1645 p1645)))) := by
            intro h
            obtain ⟨p1661, p1662, p1663, p1664, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn188 : ¬ c3 (node p1647 (node p1645 (node p1645 (node p1645 p1645)))) (node p1647 (node p1645 (node p1645 (node p1645 p1645)))) := by
            intro h
            obtain ⟨p1665, p1666, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn189 : ¬ c4 (node p1647 (node p1645 (node p1645 (node p1645 p1645)))) (node p1647 (node p1645 (node p1645 (node p1645 p1645)))) := by
            intro h
            obtain ⟨p1667, p1668, p1669, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn190 : ¬ c5 (node p1647 (node p1645 (node p1645 (node p1645 p1645)))) (node p1647 (node p1645 (node p1645 (node p1645 p1645)))) := by
            intro h
            obtain ⟨p1670, p1671, p1672, ea, eb⟩ := c5_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          rw [op_free hn186 hn187 hn188 hn189 hn190]
          show v0 = (op p1647 (op v0 (op (node p1647 (node p1645 (node p1645 (node p1645 p1645)))) (op (node p1647 (node p1645 (node p1645 (node p1645 p1645)))) (node (node p1647 (node p1645 (node p1645 (node p1645 p1645)))) (node p1647 (node p1645 (node p1645 (node p1645 p1645)))))))))
          have hn191 : ¬ c1 (node p1647 (node p1645 (node p1645 (node p1645 p1645)))) (node (node p1647 (node p1645 (node p1645 (node p1645 p1645)))) (node p1647 (node p1645 (node p1645 (node p1645 p1645))))) := by
            intro h
            obtain ⟨p1673, p1674, p1675, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn192 : ¬ c2 (node p1647 (node p1645 (node p1645 (node p1645 p1645)))) (node (node p1647 (node p1645 (node p1645 (node p1645 p1645)))) (node p1647 (node p1645 (node p1645 (node p1645 p1645))))) := by
            intro h
            obtain ⟨p1676, p1677, p1678, p1679, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn193 : ¬ c3 (node p1647 (node p1645 (node p1645 (node p1645 p1645)))) (node (node p1647 (node p1645 (node p1645 (node p1645 p1645)))) (node p1647 (node p1645 (node p1645 (node p1645 p1645))))) := by
            intro h
            obtain ⟨p1680, p1681, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn194 : ¬ c4 (node p1647 (node p1645 (node p1645 (node p1645 p1645)))) (node (node p1647 (node p1645 (node p1645 (node p1645 p1645)))) (node p1647 (node p1645 (node p1645 (node p1645 p1645))))) := by
            intro h
            obtain ⟨p1682, p1683, p1684, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn195 : ¬ c5 (node p1647 (node p1645 (node p1645 (node p1645 p1645)))) (node (node p1647 (node p1645 (node p1645 (node p1645 p1645)))) (node p1647 (node p1645 (node p1645 (node p1645 p1645))))) := by
            intro h
            obtain ⟨p1685, p1686, p1687, ea, eb⟩ := c5_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          rw [op_free hn191 hn192 hn193 hn194 hn195]
          show v0 = (op p1647 (op v0 (op (node p1647 (node p1645 (node p1645 (node p1645 p1645)))) (node (node p1647 (node p1645 (node p1645 (node p1645 p1645)))) (node (node p1647 (node p1645 (node p1645 (node p1645 p1645)))) (node p1647 (node p1645 (node p1645 (node p1645 p1645)))))))))
          have hn196 : ¬ c1 (node p1647 (node p1645 (node p1645 (node p1645 p1645)))) (node (node p1647 (node p1645 (node p1645 (node p1645 p1645)))) (node (node p1647 (node p1645 (node p1645 (node p1645 p1645)))) (node p1647 (node p1645 (node p1645 (node p1645 p1645)))))) := by
            intro h
            obtain ⟨p1688, p1689, p1690, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn197 : ¬ c2 (node p1647 (node p1645 (node p1645 (node p1645 p1645)))) (node (node p1647 (node p1645 (node p1645 (node p1645 p1645)))) (node (node p1647 (node p1645 (node p1645 (node p1645 p1645)))) (node p1647 (node p1645 (node p1645 (node p1645 p1645)))))) := by
            intro h
            obtain ⟨p1691, p1692, p1693, p1694, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn198 : ¬ c3 (node p1647 (node p1645 (node p1645 (node p1645 p1645)))) (node (node p1647 (node p1645 (node p1645 (node p1645 p1645)))) (node (node p1647 (node p1645 (node p1645 (node p1645 p1645)))) (node p1647 (node p1645 (node p1645 (node p1645 p1645)))))) := by
            intro h
            obtain ⟨p1695, p1696, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn199 : ¬ c4 (node p1647 (node p1645 (node p1645 (node p1645 p1645)))) (node (node p1647 (node p1645 (node p1645 (node p1645 p1645)))) (node (node p1647 (node p1645 (node p1645 (node p1645 p1645)))) (node p1647 (node p1645 (node p1645 (node p1645 p1645)))))) := by
            intro h
            obtain ⟨p1697, p1698, p1699, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn200 : ¬ c5 (node p1647 (node p1645 (node p1645 (node p1645 p1645)))) (node (node p1647 (node p1645 (node p1645 (node p1645 p1645)))) (node (node p1647 (node p1645 (node p1645 (node p1645 p1645)))) (node p1647 (node p1645 (node p1645 (node p1645 p1645)))))) := by
            intro h
            obtain ⟨p1700, p1701, p1702, ea, eb⟩ := c5_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          rw [op_free hn196 hn197 hn198 hn199 hn200]
          show v0 = (op p1647 (op v0 (node (node p1647 (node p1645 (node p1645 (node p1645 p1645)))) (node (node p1647 (node p1645 (node p1645 (node p1645 p1645)))) (node (node p1647 (node p1645 (node p1645 (node p1645 p1645)))) (node p1647 (node p1645 (node p1645 (node p1645 p1645)))))))))
          have hn201 : ¬ c1 v0 (node (node p1647 (node p1645 (node p1645 (node p1645 p1645)))) (node (node p1647 (node p1645 (node p1645 (node p1645 p1645)))) (node (node p1647 (node p1645 (node p1645 (node p1645 p1645)))) (node p1647 (node p1645 (node p1645 (node p1645 p1645))))))) := by
            intro h
            obtain ⟨p1703, p1704, p1705, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn202 : ¬ c2 v0 (node (node p1647 (node p1645 (node p1645 (node p1645 p1645)))) (node (node p1647 (node p1645 (node p1645 (node p1645 p1645)))) (node (node p1647 (node p1645 (node p1645 (node p1645 p1645)))) (node p1647 (node p1645 (node p1645 (node p1645 p1645))))))) := by
            intro h
            obtain ⟨p1706, p1707, p1708, p1709, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn203 : ¬ c3 v0 (node (node p1647 (node p1645 (node p1645 (node p1645 p1645)))) (node (node p1647 (node p1645 (node p1645 (node p1645 p1645)))) (node (node p1647 (node p1645 (node p1645 (node p1645 p1645)))) (node p1647 (node p1645 (node p1645 (node p1645 p1645))))))) := by
            intro h
            obtain ⟨p1710, p1711, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn204 : ¬ c4 v0 (node (node p1647 (node p1645 (node p1645 (node p1645 p1645)))) (node (node p1647 (node p1645 (node p1645 (node p1645 p1645)))) (node (node p1647 (node p1645 (node p1645 (node p1645 p1645)))) (node p1647 (node p1645 (node p1645 (node p1645 p1645))))))) := by
            intro h
            obtain ⟨p1712, p1713, p1714, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn205 : ¬ c5 v0 (node (node p1647 (node p1645 (node p1645 (node p1645 p1645)))) (node (node p1647 (node p1645 (node p1645 (node p1645 p1645)))) (node (node p1647 (node p1645 (node p1645 (node p1645 p1645)))) (node p1647 (node p1645 (node p1645 (node p1645 p1645))))))) := by
            intro h
            obtain ⟨p1715, p1716, p1717, ea, eb⟩ := c5_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          rw [op_free hn201 hn202 hn203 hn204 hn205]
          show v0 = (op p1647 (node v0 (node (node p1647 (node p1645 (node p1645 (node p1645 p1645)))) (node (node p1647 (node p1645 (node p1645 (node p1645 p1645)))) (node (node p1647 (node p1645 (node p1645 (node p1645 p1645)))) (node p1647 (node p1645 (node p1645 (node p1645 p1645)))))))))
          have hn206 : ¬ c1 p1647 (node v0 (node (node p1647 (node p1645 (node p1645 (node p1645 p1645)))) (node (node p1647 (node p1645 (node p1645 (node p1645 p1645)))) (node (node p1647 (node p1645 (node p1645 (node p1645 p1645)))) (node p1647 (node p1645 (node p1645 (node p1645 p1645)))))))) := by
            intro h
            obtain ⟨p1718, p1719, p1720, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          have hn207 : ¬ c2 p1647 (node v0 (node (node p1647 (node p1645 (node p1645 (node p1645 p1645)))) (node (node p1647 (node p1645 (node p1645 (node p1645 p1645)))) (node (node p1647 (node p1645 (node p1645 (node p1645 p1645)))) (node p1647 (node p1645 (node p1645 (node p1645 p1645)))))))) := by
            intro h
            obtain ⟨p1721, p1722, p1723, p1724, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            grind [sz]
          by_cases hm208 : c3 p1647 (node v0 (node (node p1647 (node p1645 (node p1645 (node p1645 p1645)))) (node (node p1647 (node p1645 (node p1645 (node p1645 p1645)))) (node (node p1647 (node p1645 (node p1645 (node p1645 p1645)))) (node p1647 (node p1645 (node p1645 (node p1645 p1645))))))))
          · obtain ⟨p1725, p1726, ea208, eb208⟩ := c3_elim hm208
            have e208_0 : p1647 = p1645 := by grind
            subst e208_0
            have e208_1 : p1647 = p1725 := by grind
            subst e208_1
            have e208_2 : v0 = p1726 := by grind
            subst e208_2
            rw [op_c3 hn206 hn207 hm208]
            show v0 = v0
            rfl
          · have hn209 : ¬ c4 p1647 (node v0 (node (node p1647 (node p1645 (node p1645 (node p1645 p1645)))) (node (node p1647 (node p1645 (node p1645 (node p1645 p1645)))) (node (node p1647 (node p1645 (node p1645 (node p1645 p1645)))) (node p1647 (node p1645 (node p1645 (node p1645 p1645)))))))) := by
              intro h
              obtain ⟨p1736, p1737, p1738, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hy210 : c5 p1647 (node v0 (node (node p1647 (node p1645 (node p1645 (node p1645 p1645)))) (node (node p1647 (node p1645 (node p1645 (node p1645 p1645)))) (node (node p1647 (node p1645 (node p1645 (node p1645 p1645)))) (node p1647 (node p1645 (node p1645 (node p1645 p1645)))))))) := c5_intro p1647 v0 p1645
            rw [op_c5 hn206 hn207 hm208 hn209 hy210]
            show v0 = v0
            rfl
        · by_cases hm211 : c2 p1635 v1
          · obtain ⟨p1742, p1743, p1744, p1745, ea211, eb211⟩ := c2_elim hm211
            have e211_0 : (node p1745 (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node p1743 p1744) p1743))))) = v1 := by grind
            subst e211_0
            have e211_1 : (node p1742 (node (node p1743 p1744) p1743)) = p1635 := by grind
            subst e211_1
            rw [op_c2 hm185 hm211]
            show v0 = (op p1745 (op v0 (op (node p1745 (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node p1743 p1744) p1743))))) (op (node p1745 (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node p1743 p1744) p1743))))) (op (node p1745 (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node p1743 p1744) p1743))))) (node p1745 (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node p1743 p1744) p1743))))))))))
            have hn212 : ¬ c1 (node p1745 (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node p1743 p1744) p1743))))) (node p1745 (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node p1743 p1744) p1743))))) := by
              intro h
              obtain ⟨p1760, p1761, p1762, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn213 : ¬ c2 (node p1745 (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node p1743 p1744) p1743))))) (node p1745 (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node p1743 p1744) p1743))))) := by
              intro h
              obtain ⟨p1763, p1764, p1765, p1766, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn214 : ¬ c3 (node p1745 (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node p1743 p1744) p1743))))) (node p1745 (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node p1743 p1744) p1743))))) := by
              intro h
              obtain ⟨p1767, p1768, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn215 : ¬ c4 (node p1745 (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node p1743 p1744) p1743))))) (node p1745 (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node p1743 p1744) p1743))))) := by
              intro h
              obtain ⟨p1769, p1770, p1771, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn216 : ¬ c5 (node p1745 (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node p1743 p1744) p1743))))) (node p1745 (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node p1743 p1744) p1743))))) := by
              intro h
              obtain ⟨p1772, p1773, p1774, ea, eb⟩ := c5_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            rw [op_free hn212 hn213 hn214 hn215 hn216]
            show v0 = (op p1745 (op v0 (op (node p1745 (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node p1743 p1744) p1743))))) (op (node p1745 (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node p1743 p1744) p1743))))) (node (node p1745 (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node p1743 p1744) p1743))))) (node p1745 (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node p1743 p1744) p1743))))))))))
            have hn217 : ¬ c1 (node p1745 (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node p1743 p1744) p1743))))) (node (node p1745 (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node p1743 p1744) p1743))))) (node p1745 (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node p1743 p1744) p1743)))))) := by
              intro h
              obtain ⟨p1775, p1776, p1777, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn218 : ¬ c2 (node p1745 (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node p1743 p1744) p1743))))) (node (node p1745 (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node p1743 p1744) p1743))))) (node p1745 (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node p1743 p1744) p1743)))))) := by
              intro h
              obtain ⟨p1778, p1779, p1780, p1781, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn219 : ¬ c3 (node p1745 (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node p1743 p1744) p1743))))) (node (node p1745 (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node p1743 p1744) p1743))))) (node p1745 (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node p1743 p1744) p1743)))))) := by
              intro h
              obtain ⟨p1782, p1783, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn220 : ¬ c4 (node p1745 (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node p1743 p1744) p1743))))) (node (node p1745 (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node p1743 p1744) p1743))))) (node p1745 (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node p1743 p1744) p1743)))))) := by
              intro h
              obtain ⟨p1784, p1785, p1786, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn221 : ¬ c5 (node p1745 (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node p1743 p1744) p1743))))) (node (node p1745 (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node p1743 p1744) p1743))))) (node p1745 (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node p1743 p1744) p1743)))))) := by
              intro h
              obtain ⟨p1787, p1788, p1789, ea, eb⟩ := c5_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            rw [op_free hn217 hn218 hn219 hn220 hn221]
            show v0 = (op p1745 (op v0 (op (node p1745 (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node p1743 p1744) p1743))))) (node (node p1745 (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node p1743 p1744) p1743))))) (node (node p1745 (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node p1743 p1744) p1743))))) (node p1745 (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node p1743 p1744) p1743))))))))))
            have hn222 : ¬ c1 (node p1745 (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node p1743 p1744) p1743))))) (node (node p1745 (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node p1743 p1744) p1743))))) (node (node p1745 (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node p1743 p1744) p1743))))) (node p1745 (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node p1743 p1744) p1743))))))) := by
              intro h
              obtain ⟨p1790, p1791, p1792, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn223 : ¬ c2 (node p1745 (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node p1743 p1744) p1743))))) (node (node p1745 (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node p1743 p1744) p1743))))) (node (node p1745 (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node p1743 p1744) p1743))))) (node p1745 (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node p1743 p1744) p1743))))))) := by
              intro h
              obtain ⟨p1793, p1794, p1795, p1796, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn224 : ¬ c3 (node p1745 (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node p1743 p1744) p1743))))) (node (node p1745 (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node p1743 p1744) p1743))))) (node (node p1745 (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node p1743 p1744) p1743))))) (node p1745 (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node p1743 p1744) p1743))))))) := by
              intro h
              obtain ⟨p1797, p1798, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn225 : ¬ c4 (node p1745 (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node p1743 p1744) p1743))))) (node (node p1745 (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node p1743 p1744) p1743))))) (node (node p1745 (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node p1743 p1744) p1743))))) (node p1745 (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node p1743 p1744) p1743))))))) := by
              intro h
              obtain ⟨p1799, p1800, p1801, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn226 : ¬ c5 (node p1745 (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node p1743 p1744) p1743))))) (node (node p1745 (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node p1743 p1744) p1743))))) (node (node p1745 (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node p1743 p1744) p1743))))) (node p1745 (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node p1743 p1744) p1743))))))) := by
              intro h
              obtain ⟨p1802, p1803, p1804, ea, eb⟩ := c5_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            rw [op_free hn222 hn223 hn224 hn225 hn226]
            show v0 = (op p1745 (op v0 (node (node p1745 (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node p1743 p1744) p1743))))) (node (node p1745 (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node p1743 p1744) p1743))))) (node (node p1745 (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node p1743 p1744) p1743))))) (node p1745 (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node p1743 p1744) p1743))))))))))
            have hn227 : ¬ c1 v0 (node (node p1745 (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node p1743 p1744) p1743))))) (node (node p1745 (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node p1743 p1744) p1743))))) (node (node p1745 (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node p1743 p1744) p1743))))) (node p1745 (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node p1743 p1744) p1743)))))))) := by
              intro h
              obtain ⟨p1805, p1806, p1807, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn228 : ¬ c2 v0 (node (node p1745 (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node p1743 p1744) p1743))))) (node (node p1745 (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node p1743 p1744) p1743))))) (node (node p1745 (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node p1743 p1744) p1743))))) (node p1745 (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node p1743 p1744) p1743)))))))) := by
              intro h
              obtain ⟨p1808, p1809, p1810, p1811, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn229 : ¬ c3 v0 (node (node p1745 (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node p1743 p1744) p1743))))) (node (node p1745 (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node p1743 p1744) p1743))))) (node (node p1745 (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node p1743 p1744) p1743))))) (node p1745 (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node p1743 p1744) p1743)))))))) := by
              intro h
              obtain ⟨p1812, p1813, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn230 : ¬ c4 v0 (node (node p1745 (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node p1743 p1744) p1743))))) (node (node p1745 (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node p1743 p1744) p1743))))) (node (node p1745 (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node p1743 p1744) p1743))))) (node p1745 (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node p1743 p1744) p1743)))))))) := by
              intro h
              obtain ⟨p1814, p1815, p1816, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn231 : ¬ c5 v0 (node (node p1745 (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node p1743 p1744) p1743))))) (node (node p1745 (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node p1743 p1744) p1743))))) (node (node p1745 (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node p1743 p1744) p1743))))) (node p1745 (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node p1743 p1744) p1743)))))))) := by
              intro h
              obtain ⟨p1817, p1818, p1819, ea, eb⟩ := c5_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            rw [op_free hn227 hn228 hn229 hn230 hn231]
            show v0 = (op p1745 (node v0 (node (node p1745 (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node p1743 p1744) p1743))))) (node (node p1745 (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node p1743 p1744) p1743))))) (node (node p1745 (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node p1743 p1744) p1743))))) (node p1745 (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node p1743 p1744) p1743))))))))))
            have hn232 : ¬ c1 p1745 (node v0 (node (node p1745 (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node p1743 p1744) p1743))))) (node (node p1745 (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node p1743 p1744) p1743))))) (node (node p1745 (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node p1743 p1744) p1743))))) (node p1745 (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node p1743 p1744) p1743))))))))) := by
              intro h
              obtain ⟨p1820, p1821, p1822, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn233 : ¬ c2 p1745 (node v0 (node (node p1745 (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node p1743 p1744) p1743))))) (node (node p1745 (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node p1743 p1744) p1743))))) (node (node p1745 (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node p1743 p1744) p1743))))) (node p1745 (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node p1743 p1744) p1743))))))))) := by
              intro h
              obtain ⟨p1823, p1824, p1825, p1826, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            by_cases hm234 : c3 p1745 (node v0 (node (node p1745 (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node p1743 p1744) p1743))))) (node (node p1745 (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node p1743 p1744) p1743))))) (node (node p1745 (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node p1743 p1744) p1743))))) (node p1745 (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node p1743 p1744) p1743)))))))))
            · obtain ⟨p1827, p1828, ea234, eb234⟩ := c3_elim hm234
              have e234_0 : (node (node p1743 p1744) p1743) = p1745 := by grind
              subst e234_0
              have e234_1 : (node (node p1743 p1744) p1743) = p1827 := by grind
              subst e234_1
              have e234_2 : v0 = p1828 := by grind
              subst e234_2
              rw [op_c3 hn232 hn233 hm234]
              show v0 = v0
              rfl
            · have hn235 : ¬ c4 p1745 (node v0 (node (node p1745 (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node p1743 p1744) p1743))))) (node (node p1745 (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node p1743 p1744) p1743))))) (node (node p1745 (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node p1743 p1744) p1743))))) (node p1745 (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node p1743 p1744) p1743))))))))) := by
                intro h
                obtain ⟨p1841, p1842, p1843, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hy236 : c5 p1745 (node v0 (node (node p1745 (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node p1743 p1744) p1743))))) (node (node p1745 (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node p1743 p1744) p1743))))) (node (node p1745 (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node p1743 p1744) p1743))))) (node p1745 (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node (node p1743 p1744) p1743) (node (node p1743 p1744) p1743))))))))) := c5_intro p1745 v0 (node (node p1743 p1744) p1743)
              rw [op_c5 hn232 hn233 hm234 hn235 hy236]
              show v0 = v0
              rfl
          · by_cases hm237 : c3 p1635 v1
            · obtain ⟨p1847, p1848, ea237, eb237⟩ := c3_elim hm237
              have e237_0 : (node p1848 (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node p1635 (node p1635 (node p1635 (node p1635 p1635)))))))) = v1 := by grind
              subst e237_0
              have e237_1 : p1635 = p1847 := by grind
              subst e237_1
              rw [op_c3 hm185 hm211 hm237]
              show v0 = (op p1848 (op v0 (op (node p1848 (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node p1635 (node p1635 (node p1635 (node p1635 p1635)))))))) (op (node p1848 (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node p1635 (node p1635 (node p1635 (node p1635 p1635)))))))) (op (node p1848 (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node p1635 (node p1635 (node p1635 (node p1635 p1635)))))))) (node p1848 (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node p1635 (node p1635 (node p1635 (node p1635 p1635)))))))))))))
              have hn238 : ¬ c1 (node p1848 (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node p1635 (node p1635 (node p1635 (node p1635 p1635)))))))) (node p1848 (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node p1635 (node p1635 (node p1635 (node p1635 p1635)))))))) := by
                intro h
                obtain ⟨p1865, p1866, p1867, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn239 : ¬ c2 (node p1848 (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node p1635 (node p1635 (node p1635 (node p1635 p1635)))))))) (node p1848 (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node p1635 (node p1635 (node p1635 (node p1635 p1635)))))))) := by
                intro h
                obtain ⟨p1868, p1869, p1870, p1871, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn240 : ¬ c3 (node p1848 (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node p1635 (node p1635 (node p1635 (node p1635 p1635)))))))) (node p1848 (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node p1635 (node p1635 (node p1635 (node p1635 p1635)))))))) := by
                intro h
                obtain ⟨p1872, p1873, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn241 : ¬ c4 (node p1848 (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node p1635 (node p1635 (node p1635 (node p1635 p1635)))))))) (node p1848 (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node p1635 (node p1635 (node p1635 (node p1635 p1635)))))))) := by
                intro h
                obtain ⟨p1874, p1875, p1876, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn242 : ¬ c5 (node p1848 (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node p1635 (node p1635 (node p1635 (node p1635 p1635)))))))) (node p1848 (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node p1635 (node p1635 (node p1635 (node p1635 p1635)))))))) := by
                intro h
                obtain ⟨p1877, p1878, p1879, ea, eb⟩ := c5_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              rw [op_free hn238 hn239 hn240 hn241 hn242]
              show v0 = (op p1848 (op v0 (op (node p1848 (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node p1635 (node p1635 (node p1635 (node p1635 p1635)))))))) (op (node p1848 (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node p1635 (node p1635 (node p1635 (node p1635 p1635)))))))) (node (node p1848 (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node p1635 (node p1635 (node p1635 (node p1635 p1635)))))))) (node p1848 (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node p1635 (node p1635 (node p1635 (node p1635 p1635)))))))))))))
              have hn243 : ¬ c1 (node p1848 (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node p1635 (node p1635 (node p1635 (node p1635 p1635)))))))) (node (node p1848 (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node p1635 (node p1635 (node p1635 (node p1635 p1635)))))))) (node p1848 (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node p1635 (node p1635 (node p1635 (node p1635 p1635))))))))) := by
                intro h
                obtain ⟨p1880, p1881, p1882, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn244 : ¬ c2 (node p1848 (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node p1635 (node p1635 (node p1635 (node p1635 p1635)))))))) (node (node p1848 (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node p1635 (node p1635 (node p1635 (node p1635 p1635)))))))) (node p1848 (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node p1635 (node p1635 (node p1635 (node p1635 p1635))))))))) := by
                intro h
                obtain ⟨p1883, p1884, p1885, p1886, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn245 : ¬ c3 (node p1848 (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node p1635 (node p1635 (node p1635 (node p1635 p1635)))))))) (node (node p1848 (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node p1635 (node p1635 (node p1635 (node p1635 p1635)))))))) (node p1848 (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node p1635 (node p1635 (node p1635 (node p1635 p1635))))))))) := by
                intro h
                obtain ⟨p1887, p1888, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn246 : ¬ c4 (node p1848 (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node p1635 (node p1635 (node p1635 (node p1635 p1635)))))))) (node (node p1848 (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node p1635 (node p1635 (node p1635 (node p1635 p1635)))))))) (node p1848 (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node p1635 (node p1635 (node p1635 (node p1635 p1635))))))))) := by
                intro h
                obtain ⟨p1889, p1890, p1891, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn247 : ¬ c5 (node p1848 (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node p1635 (node p1635 (node p1635 (node p1635 p1635)))))))) (node (node p1848 (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node p1635 (node p1635 (node p1635 (node p1635 p1635)))))))) (node p1848 (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node p1635 (node p1635 (node p1635 (node p1635 p1635))))))))) := by
                intro h
                obtain ⟨p1892, p1893, p1894, ea, eb⟩ := c5_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              rw [op_free hn243 hn244 hn245 hn246 hn247]
              show v0 = (op p1848 (op v0 (op (node p1848 (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node p1635 (node p1635 (node p1635 (node p1635 p1635)))))))) (node (node p1848 (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node p1635 (node p1635 (node p1635 (node p1635 p1635)))))))) (node (node p1848 (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node p1635 (node p1635 (node p1635 (node p1635 p1635)))))))) (node p1848 (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node p1635 (node p1635 (node p1635 (node p1635 p1635)))))))))))))
              have hn248 : ¬ c1 (node p1848 (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node p1635 (node p1635 (node p1635 (node p1635 p1635)))))))) (node (node p1848 (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node p1635 (node p1635 (node p1635 (node p1635 p1635)))))))) (node (node p1848 (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node p1635 (node p1635 (node p1635 (node p1635 p1635)))))))) (node p1848 (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node p1635 (node p1635 (node p1635 (node p1635 p1635)))))))))) := by
                intro h
                obtain ⟨p1895, p1896, p1897, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn249 : ¬ c2 (node p1848 (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node p1635 (node p1635 (node p1635 (node p1635 p1635)))))))) (node (node p1848 (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node p1635 (node p1635 (node p1635 (node p1635 p1635)))))))) (node (node p1848 (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node p1635 (node p1635 (node p1635 (node p1635 p1635)))))))) (node p1848 (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node p1635 (node p1635 (node p1635 (node p1635 p1635)))))))))) := by
                intro h
                obtain ⟨p1898, p1899, p1900, p1901, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn250 : ¬ c3 (node p1848 (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node p1635 (node p1635 (node p1635 (node p1635 p1635)))))))) (node (node p1848 (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node p1635 (node p1635 (node p1635 (node p1635 p1635)))))))) (node (node p1848 (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node p1635 (node p1635 (node p1635 (node p1635 p1635)))))))) (node p1848 (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node p1635 (node p1635 (node p1635 (node p1635 p1635)))))))))) := by
                intro h
                obtain ⟨p1902, p1903, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn251 : ¬ c4 (node p1848 (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node p1635 (node p1635 (node p1635 (node p1635 p1635)))))))) (node (node p1848 (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node p1635 (node p1635 (node p1635 (node p1635 p1635)))))))) (node (node p1848 (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node p1635 (node p1635 (node p1635 (node p1635 p1635)))))))) (node p1848 (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node p1635 (node p1635 (node p1635 (node p1635 p1635)))))))))) := by
                intro h
                obtain ⟨p1904, p1905, p1906, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn252 : ¬ c5 (node p1848 (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node p1635 (node p1635 (node p1635 (node p1635 p1635)))))))) (node (node p1848 (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node p1635 (node p1635 (node p1635 (node p1635 p1635)))))))) (node (node p1848 (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node p1635 (node p1635 (node p1635 (node p1635 p1635)))))))) (node p1848 (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node p1635 (node p1635 (node p1635 (node p1635 p1635)))))))))) := by
                intro h
                obtain ⟨p1907, p1908, p1909, ea, eb⟩ := c5_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              rw [op_free hn248 hn249 hn250 hn251 hn252]
              show v0 = (op p1848 (op v0 (node (node p1848 (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node p1635 (node p1635 (node p1635 (node p1635 p1635)))))))) (node (node p1848 (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node p1635 (node p1635 (node p1635 (node p1635 p1635)))))))) (node (node p1848 (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node p1635 (node p1635 (node p1635 (node p1635 p1635)))))))) (node p1848 (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node p1635 (node p1635 (node p1635 (node p1635 p1635)))))))))))))
              have hn253 : ¬ c1 v0 (node (node p1848 (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node p1635 (node p1635 (node p1635 (node p1635 p1635)))))))) (node (node p1848 (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node p1635 (node p1635 (node p1635 (node p1635 p1635)))))))) (node (node p1848 (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node p1635 (node p1635 (node p1635 (node p1635 p1635)))))))) (node p1848 (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node p1635 (node p1635 (node p1635 (node p1635 p1635))))))))))) := by
                intro h
                obtain ⟨p1910, p1911, p1912, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn254 : ¬ c2 v0 (node (node p1848 (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node p1635 (node p1635 (node p1635 (node p1635 p1635)))))))) (node (node p1848 (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node p1635 (node p1635 (node p1635 (node p1635 p1635)))))))) (node (node p1848 (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node p1635 (node p1635 (node p1635 (node p1635 p1635)))))))) (node p1848 (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node p1635 (node p1635 (node p1635 (node p1635 p1635))))))))))) := by
                intro h
                obtain ⟨p1913, p1914, p1915, p1916, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn255 : ¬ c3 v0 (node (node p1848 (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node p1635 (node p1635 (node p1635 (node p1635 p1635)))))))) (node (node p1848 (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node p1635 (node p1635 (node p1635 (node p1635 p1635)))))))) (node (node p1848 (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node p1635 (node p1635 (node p1635 (node p1635 p1635)))))))) (node p1848 (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node p1635 (node p1635 (node p1635 (node p1635 p1635))))))))))) := by
                intro h
                obtain ⟨p1917, p1918, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn256 : ¬ c4 v0 (node (node p1848 (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node p1635 (node p1635 (node p1635 (node p1635 p1635)))))))) (node (node p1848 (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node p1635 (node p1635 (node p1635 (node p1635 p1635)))))))) (node (node p1848 (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node p1635 (node p1635 (node p1635 (node p1635 p1635)))))))) (node p1848 (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node p1635 (node p1635 (node p1635 (node p1635 p1635))))))))))) := by
                intro h
                obtain ⟨p1919, p1920, p1921, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn257 : ¬ c5 v0 (node (node p1848 (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node p1635 (node p1635 (node p1635 (node p1635 p1635)))))))) (node (node p1848 (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node p1635 (node p1635 (node p1635 (node p1635 p1635)))))))) (node (node p1848 (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node p1635 (node p1635 (node p1635 (node p1635 p1635)))))))) (node p1848 (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node p1635 (node p1635 (node p1635 (node p1635 p1635))))))))))) := by
                intro h
                obtain ⟨p1922, p1923, p1924, ea, eb⟩ := c5_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              rw [op_free hn253 hn254 hn255 hn256 hn257]
              show v0 = (op p1848 (node v0 (node (node p1848 (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node p1635 (node p1635 (node p1635 (node p1635 p1635)))))))) (node (node p1848 (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node p1635 (node p1635 (node p1635 (node p1635 p1635)))))))) (node (node p1848 (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node p1635 (node p1635 (node p1635 (node p1635 p1635)))))))) (node p1848 (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node p1635 (node p1635 (node p1635 (node p1635 p1635)))))))))))))
              have hn258 : ¬ c1 p1848 (node v0 (node (node p1848 (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node p1635 (node p1635 (node p1635 (node p1635 p1635)))))))) (node (node p1848 (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node p1635 (node p1635 (node p1635 (node p1635 p1635)))))))) (node (node p1848 (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node p1635 (node p1635 (node p1635 (node p1635 p1635)))))))) (node p1848 (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node p1635 (node p1635 (node p1635 (node p1635 p1635)))))))))))) := by
                intro h
                obtain ⟨p1925, p1926, p1927, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn259 : ¬ c2 p1848 (node v0 (node (node p1848 (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node p1635 (node p1635 (node p1635 (node p1635 p1635)))))))) (node (node p1848 (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node p1635 (node p1635 (node p1635 (node p1635 p1635)))))))) (node (node p1848 (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node p1635 (node p1635 (node p1635 (node p1635 p1635)))))))) (node p1848 (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node p1635 (node p1635 (node p1635 (node p1635 p1635)))))))))))) := by
                intro h
                obtain ⟨p1928, p1929, p1930, p1931, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              by_cases hm260 : c3 p1848 (node v0 (node (node p1848 (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node p1635 (node p1635 (node p1635 (node p1635 p1635)))))))) (node (node p1848 (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node p1635 (node p1635 (node p1635 (node p1635 p1635)))))))) (node (node p1848 (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node p1635 (node p1635 (node p1635 (node p1635 p1635)))))))) (node p1848 (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node p1635 (node p1635 (node p1635 (node p1635 p1635))))))))))))
              · obtain ⟨p1932, p1933, ea260, eb260⟩ := c3_elim hm260
                have e260_0 : (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) = p1848 := by grind
                subst e260_0
                have e260_1 : (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) = p1932 := by grind
                subst e260_1
                have e260_2 : v0 = p1933 := by grind
                subst e260_2
                rw [op_c3 hn258 hn259 hm260]
                show v0 = v0
                rfl
              · have hn261 : ¬ c4 p1848 (node v0 (node (node p1848 (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node p1635 (node p1635 (node p1635 (node p1635 p1635)))))))) (node (node p1848 (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node p1635 (node p1635 (node p1635 (node p1635 p1635)))))))) (node (node p1848 (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node p1635 (node p1635 (node p1635 (node p1635 p1635)))))))) (node p1848 (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node p1635 (node p1635 (node p1635 (node p1635 p1635)))))))))))) := by
                  intro h
                  obtain ⟨p1950, p1951, p1952, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hy262 : c5 p1848 (node v0 (node (node p1848 (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node p1635 (node p1635 (node p1635 (node p1635 p1635)))))))) (node (node p1848 (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node p1635 (node p1635 (node p1635 (node p1635 p1635)))))))) (node (node p1848 (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node p1635 (node p1635 (node p1635 (node p1635 p1635)))))))) (node p1848 (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node (node p1635 (node p1635 (node p1635 (node p1635 p1635)))) (node p1635 (node p1635 (node p1635 (node p1635 p1635)))))))))))) := c5_intro p1848 v0 (node p1635 (node p1635 (node p1635 (node p1635 p1635))))
                rw [op_c5 hn258 hn259 hm260 hn261 hy262]
                show v0 = v0
                rfl
            · by_cases hm263 : c4 p1635 v1
              · obtain ⟨p1956, p1957, p1958, ea263, eb263⟩ := c4_elim hm263
                have e263_0 : (node p1958 (node p1957 (node p1957 (node p1957 p1957)))) = v1 := by grind
                subst e263_0
                have e263_1 : (node p1956 p1957) = p1635 := by grind
                subst e263_1
                rw [op_c4 hm185 hm211 hm237 hm263]
                show v0 = (op p1958 (op v0 (op (node p1958 (node p1957 (node p1957 (node p1957 p1957)))) (op (node p1958 (node p1957 (node p1957 (node p1957 p1957)))) (op (node p1958 (node p1957 (node p1957 (node p1957 p1957)))) (node p1958 (node p1957 (node p1957 (node p1957 p1957)))))))))
                have hn264 : ¬ c1 (node p1958 (node p1957 (node p1957 (node p1957 p1957)))) (node p1958 (node p1957 (node p1957 (node p1957 p1957)))) := by
                  intro h
                  obtain ⟨p1978, p1979, p1980, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn265 : ¬ c2 (node p1958 (node p1957 (node p1957 (node p1957 p1957)))) (node p1958 (node p1957 (node p1957 (node p1957 p1957)))) := by
                  intro h
                  obtain ⟨p1981, p1982, p1983, p1984, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn266 : ¬ c3 (node p1958 (node p1957 (node p1957 (node p1957 p1957)))) (node p1958 (node p1957 (node p1957 (node p1957 p1957)))) := by
                  intro h
                  obtain ⟨p1985, p1986, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn267 : ¬ c4 (node p1958 (node p1957 (node p1957 (node p1957 p1957)))) (node p1958 (node p1957 (node p1957 (node p1957 p1957)))) := by
                  intro h
                  obtain ⟨p1987, p1988, p1989, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn268 : ¬ c5 (node p1958 (node p1957 (node p1957 (node p1957 p1957)))) (node p1958 (node p1957 (node p1957 (node p1957 p1957)))) := by
                  intro h
                  obtain ⟨p1990, p1991, p1992, ea, eb⟩ := c5_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                rw [op_free hn264 hn265 hn266 hn267 hn268]
                show v0 = (op p1958 (op v0 (op (node p1958 (node p1957 (node p1957 (node p1957 p1957)))) (op (node p1958 (node p1957 (node p1957 (node p1957 p1957)))) (node (node p1958 (node p1957 (node p1957 (node p1957 p1957)))) (node p1958 (node p1957 (node p1957 (node p1957 p1957)))))))))
                have hn269 : ¬ c1 (node p1958 (node p1957 (node p1957 (node p1957 p1957)))) (node (node p1958 (node p1957 (node p1957 (node p1957 p1957)))) (node p1958 (node p1957 (node p1957 (node p1957 p1957))))) := by
                  intro h
                  obtain ⟨p1993, p1994, p1995, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn270 : ¬ c2 (node p1958 (node p1957 (node p1957 (node p1957 p1957)))) (node (node p1958 (node p1957 (node p1957 (node p1957 p1957)))) (node p1958 (node p1957 (node p1957 (node p1957 p1957))))) := by
                  intro h
                  obtain ⟨p1996, p1997, p1998, p1999, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn271 : ¬ c3 (node p1958 (node p1957 (node p1957 (node p1957 p1957)))) (node (node p1958 (node p1957 (node p1957 (node p1957 p1957)))) (node p1958 (node p1957 (node p1957 (node p1957 p1957))))) := by
                  intro h
                  obtain ⟨p2000, p2001, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn272 : ¬ c4 (node p1958 (node p1957 (node p1957 (node p1957 p1957)))) (node (node p1958 (node p1957 (node p1957 (node p1957 p1957)))) (node p1958 (node p1957 (node p1957 (node p1957 p1957))))) := by
                  intro h
                  obtain ⟨p2002, p2003, p2004, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn273 : ¬ c5 (node p1958 (node p1957 (node p1957 (node p1957 p1957)))) (node (node p1958 (node p1957 (node p1957 (node p1957 p1957)))) (node p1958 (node p1957 (node p1957 (node p1957 p1957))))) := by
                  intro h
                  obtain ⟨p2005, p2006, p2007, ea, eb⟩ := c5_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                rw [op_free hn269 hn270 hn271 hn272 hn273]
                show v0 = (op p1958 (op v0 (op (node p1958 (node p1957 (node p1957 (node p1957 p1957)))) (node (node p1958 (node p1957 (node p1957 (node p1957 p1957)))) (node (node p1958 (node p1957 (node p1957 (node p1957 p1957)))) (node p1958 (node p1957 (node p1957 (node p1957 p1957)))))))))
                have hn274 : ¬ c1 (node p1958 (node p1957 (node p1957 (node p1957 p1957)))) (node (node p1958 (node p1957 (node p1957 (node p1957 p1957)))) (node (node p1958 (node p1957 (node p1957 (node p1957 p1957)))) (node p1958 (node p1957 (node p1957 (node p1957 p1957)))))) := by
                  intro h
                  obtain ⟨p2008, p2009, p2010, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn275 : ¬ c2 (node p1958 (node p1957 (node p1957 (node p1957 p1957)))) (node (node p1958 (node p1957 (node p1957 (node p1957 p1957)))) (node (node p1958 (node p1957 (node p1957 (node p1957 p1957)))) (node p1958 (node p1957 (node p1957 (node p1957 p1957)))))) := by
                  intro h
                  obtain ⟨p2011, p2012, p2013, p2014, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn276 : ¬ c3 (node p1958 (node p1957 (node p1957 (node p1957 p1957)))) (node (node p1958 (node p1957 (node p1957 (node p1957 p1957)))) (node (node p1958 (node p1957 (node p1957 (node p1957 p1957)))) (node p1958 (node p1957 (node p1957 (node p1957 p1957)))))) := by
                  intro h
                  obtain ⟨p2015, p2016, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn277 : ¬ c4 (node p1958 (node p1957 (node p1957 (node p1957 p1957)))) (node (node p1958 (node p1957 (node p1957 (node p1957 p1957)))) (node (node p1958 (node p1957 (node p1957 (node p1957 p1957)))) (node p1958 (node p1957 (node p1957 (node p1957 p1957)))))) := by
                  intro h
                  obtain ⟨p2017, p2018, p2019, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn278 : ¬ c5 (node p1958 (node p1957 (node p1957 (node p1957 p1957)))) (node (node p1958 (node p1957 (node p1957 (node p1957 p1957)))) (node (node p1958 (node p1957 (node p1957 (node p1957 p1957)))) (node p1958 (node p1957 (node p1957 (node p1957 p1957)))))) := by
                  intro h
                  obtain ⟨p2020, p2021, p2022, ea, eb⟩ := c5_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                rw [op_free hn274 hn275 hn276 hn277 hn278]
                show v0 = (op p1958 (op v0 (node (node p1958 (node p1957 (node p1957 (node p1957 p1957)))) (node (node p1958 (node p1957 (node p1957 (node p1957 p1957)))) (node (node p1958 (node p1957 (node p1957 (node p1957 p1957)))) (node p1958 (node p1957 (node p1957 (node p1957 p1957)))))))))
                have hn279 : ¬ c1 v0 (node (node p1958 (node p1957 (node p1957 (node p1957 p1957)))) (node (node p1958 (node p1957 (node p1957 (node p1957 p1957)))) (node (node p1958 (node p1957 (node p1957 (node p1957 p1957)))) (node p1958 (node p1957 (node p1957 (node p1957 p1957))))))) := by
                  intro h
                  obtain ⟨p2023, p2024, p2025, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn280 : ¬ c2 v0 (node (node p1958 (node p1957 (node p1957 (node p1957 p1957)))) (node (node p1958 (node p1957 (node p1957 (node p1957 p1957)))) (node (node p1958 (node p1957 (node p1957 (node p1957 p1957)))) (node p1958 (node p1957 (node p1957 (node p1957 p1957))))))) := by
                  intro h
                  obtain ⟨p2026, p2027, p2028, p2029, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn281 : ¬ c3 v0 (node (node p1958 (node p1957 (node p1957 (node p1957 p1957)))) (node (node p1958 (node p1957 (node p1957 (node p1957 p1957)))) (node (node p1958 (node p1957 (node p1957 (node p1957 p1957)))) (node p1958 (node p1957 (node p1957 (node p1957 p1957))))))) := by
                  intro h
                  obtain ⟨p2030, p2031, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn282 : ¬ c4 v0 (node (node p1958 (node p1957 (node p1957 (node p1957 p1957)))) (node (node p1958 (node p1957 (node p1957 (node p1957 p1957)))) (node (node p1958 (node p1957 (node p1957 (node p1957 p1957)))) (node p1958 (node p1957 (node p1957 (node p1957 p1957))))))) := by
                  intro h
                  obtain ⟨p2032, p2033, p2034, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn283 : ¬ c5 v0 (node (node p1958 (node p1957 (node p1957 (node p1957 p1957)))) (node (node p1958 (node p1957 (node p1957 (node p1957 p1957)))) (node (node p1958 (node p1957 (node p1957 (node p1957 p1957)))) (node p1958 (node p1957 (node p1957 (node p1957 p1957))))))) := by
                  intro h
                  obtain ⟨p2035, p2036, p2037, ea, eb⟩ := c5_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                rw [op_free hn279 hn280 hn281 hn282 hn283]
                show v0 = (op p1958 (node v0 (node (node p1958 (node p1957 (node p1957 (node p1957 p1957)))) (node (node p1958 (node p1957 (node p1957 (node p1957 p1957)))) (node (node p1958 (node p1957 (node p1957 (node p1957 p1957)))) (node p1958 (node p1957 (node p1957 (node p1957 p1957)))))))))
                have hn284 : ¬ c1 p1958 (node v0 (node (node p1958 (node p1957 (node p1957 (node p1957 p1957)))) (node (node p1958 (node p1957 (node p1957 (node p1957 p1957)))) (node (node p1958 (node p1957 (node p1957 (node p1957 p1957)))) (node p1958 (node p1957 (node p1957 (node p1957 p1957)))))))) := by
                  intro h
                  obtain ⟨p2038, p2039, p2040, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn285 : ¬ c2 p1958 (node v0 (node (node p1958 (node p1957 (node p1957 (node p1957 p1957)))) (node (node p1958 (node p1957 (node p1957 (node p1957 p1957)))) (node (node p1958 (node p1957 (node p1957 (node p1957 p1957)))) (node p1958 (node p1957 (node p1957 (node p1957 p1957)))))))) := by
                  intro h
                  obtain ⟨p2041, p2042, p2043, p2044, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                by_cases hm286 : c3 p1958 (node v0 (node (node p1958 (node p1957 (node p1957 (node p1957 p1957)))) (node (node p1958 (node p1957 (node p1957 (node p1957 p1957)))) (node (node p1958 (node p1957 (node p1957 (node p1957 p1957)))) (node p1958 (node p1957 (node p1957 (node p1957 p1957))))))))
                · obtain ⟨p2045, p2046, ea286, eb286⟩ := c3_elim hm286
                  have e286_0 : p1958 = p1957 := by grind
                  subst e286_0
                  have e286_1 : p1958 = p2045 := by grind
                  subst e286_1
                  have e286_2 : v0 = p2046 := by grind
                  subst e286_2
                  rw [op_c3 hn284 hn285 hm286]
                  show v0 = v0
                  rfl
                · have hn287 : ¬ c4 p1958 (node v0 (node (node p1958 (node p1957 (node p1957 (node p1957 p1957)))) (node (node p1958 (node p1957 (node p1957 (node p1957 p1957)))) (node (node p1958 (node p1957 (node p1957 (node p1957 p1957)))) (node p1958 (node p1957 (node p1957 (node p1957 p1957)))))))) := by
                    intro h
                    obtain ⟨p2065, p2066, p2067, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hy288 : c5 p1958 (node v0 (node (node p1958 (node p1957 (node p1957 (node p1957 p1957)))) (node (node p1958 (node p1957 (node p1957 (node p1957 p1957)))) (node (node p1958 (node p1957 (node p1957 (node p1957 p1957)))) (node p1958 (node p1957 (node p1957 (node p1957 p1957)))))))) := c5_intro p1958 v0 p1957
                  rw [op_c5 hn284 hn285 hm286 hn287 hy288]
                  show v0 = v0
                  rfl
              · by_cases hm289 : c5 p1635 v1
                · obtain ⟨p2071, p2072, p2073, ea289, eb289⟩ := c5_elim hm289
                  have e289_0 : (node p2072 (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node p1635 (node p2073 (node p2073 (node p2073 p2073)))))))) = v1 := by grind
                  subst e289_0
                  have e289_1 : p1635 = p2071 := by grind
                  subst e289_1
                  rw [op_c5 hm185 hm211 hm237 hm263 hm289]
                  show v0 = (op p2072 (op v0 (op (node p2072 (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node p1635 (node p2073 (node p2073 (node p2073 p2073)))))))) (op (node p2072 (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node p1635 (node p2073 (node p2073 (node p2073 p2073)))))))) (op (node p2072 (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node p1635 (node p2073 (node p2073 (node p2073 p2073)))))))) (node p2072 (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node p1635 (node p2073 (node p2073 (node p2073 p2073)))))))))))))
                  have hn290 : ¬ c1 (node p2072 (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node p1635 (node p2073 (node p2073 (node p2073 p2073)))))))) (node p2072 (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node p1635 (node p2073 (node p2073 (node p2073 p2073)))))))) := by
                    intro h
                    obtain ⟨p2096, p2097, p2098, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn291 : ¬ c2 (node p2072 (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node p1635 (node p2073 (node p2073 (node p2073 p2073)))))))) (node p2072 (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node p1635 (node p2073 (node p2073 (node p2073 p2073)))))))) := by
                    intro h
                    obtain ⟨p2099, p2100, p2101, p2102, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn292 : ¬ c3 (node p2072 (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node p1635 (node p2073 (node p2073 (node p2073 p2073)))))))) (node p2072 (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node p1635 (node p2073 (node p2073 (node p2073 p2073)))))))) := by
                    intro h
                    obtain ⟨p2103, p2104, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn293 : ¬ c4 (node p2072 (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node p1635 (node p2073 (node p2073 (node p2073 p2073)))))))) (node p2072 (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node p1635 (node p2073 (node p2073 (node p2073 p2073)))))))) := by
                    intro h
                    obtain ⟨p2105, p2106, p2107, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn294 : ¬ c5 (node p2072 (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node p1635 (node p2073 (node p2073 (node p2073 p2073)))))))) (node p2072 (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node p1635 (node p2073 (node p2073 (node p2073 p2073)))))))) := by
                    intro h
                    obtain ⟨p2108, p2109, p2110, ea, eb⟩ := c5_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  rw [op_free hn290 hn291 hn292 hn293 hn294]
                  show v0 = (op p2072 (op v0 (op (node p2072 (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node p1635 (node p2073 (node p2073 (node p2073 p2073)))))))) (op (node p2072 (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node p1635 (node p2073 (node p2073 (node p2073 p2073)))))))) (node (node p2072 (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node p1635 (node p2073 (node p2073 (node p2073 p2073)))))))) (node p2072 (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node p1635 (node p2073 (node p2073 (node p2073 p2073)))))))))))))
                  have hn295 : ¬ c1 (node p2072 (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node p1635 (node p2073 (node p2073 (node p2073 p2073)))))))) (node (node p2072 (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node p1635 (node p2073 (node p2073 (node p2073 p2073)))))))) (node p2072 (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node p1635 (node p2073 (node p2073 (node p2073 p2073))))))))) := by
                    intro h
                    obtain ⟨p2111, p2112, p2113, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn296 : ¬ c2 (node p2072 (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node p1635 (node p2073 (node p2073 (node p2073 p2073)))))))) (node (node p2072 (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node p1635 (node p2073 (node p2073 (node p2073 p2073)))))))) (node p2072 (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node p1635 (node p2073 (node p2073 (node p2073 p2073))))))))) := by
                    intro h
                    obtain ⟨p2114, p2115, p2116, p2117, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn297 : ¬ c3 (node p2072 (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node p1635 (node p2073 (node p2073 (node p2073 p2073)))))))) (node (node p2072 (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node p1635 (node p2073 (node p2073 (node p2073 p2073)))))))) (node p2072 (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node p1635 (node p2073 (node p2073 (node p2073 p2073))))))))) := by
                    intro h
                    obtain ⟨p2118, p2119, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn298 : ¬ c4 (node p2072 (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node p1635 (node p2073 (node p2073 (node p2073 p2073)))))))) (node (node p2072 (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node p1635 (node p2073 (node p2073 (node p2073 p2073)))))))) (node p2072 (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node p1635 (node p2073 (node p2073 (node p2073 p2073))))))))) := by
                    intro h
                    obtain ⟨p2120, p2121, p2122, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn299 : ¬ c5 (node p2072 (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node p1635 (node p2073 (node p2073 (node p2073 p2073)))))))) (node (node p2072 (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node p1635 (node p2073 (node p2073 (node p2073 p2073)))))))) (node p2072 (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node p1635 (node p2073 (node p2073 (node p2073 p2073))))))))) := by
                    intro h
                    obtain ⟨p2123, p2124, p2125, ea, eb⟩ := c5_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  rw [op_free hn295 hn296 hn297 hn298 hn299]
                  show v0 = (op p2072 (op v0 (op (node p2072 (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node p1635 (node p2073 (node p2073 (node p2073 p2073)))))))) (node (node p2072 (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node p1635 (node p2073 (node p2073 (node p2073 p2073)))))))) (node (node p2072 (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node p1635 (node p2073 (node p2073 (node p2073 p2073)))))))) (node p2072 (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node p1635 (node p2073 (node p2073 (node p2073 p2073)))))))))))))
                  have hn300 : ¬ c1 (node p2072 (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node p1635 (node p2073 (node p2073 (node p2073 p2073)))))))) (node (node p2072 (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node p1635 (node p2073 (node p2073 (node p2073 p2073)))))))) (node (node p2072 (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node p1635 (node p2073 (node p2073 (node p2073 p2073)))))))) (node p2072 (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node p1635 (node p2073 (node p2073 (node p2073 p2073)))))))))) := by
                    intro h
                    obtain ⟨p2126, p2127, p2128, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn301 : ¬ c2 (node p2072 (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node p1635 (node p2073 (node p2073 (node p2073 p2073)))))))) (node (node p2072 (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node p1635 (node p2073 (node p2073 (node p2073 p2073)))))))) (node (node p2072 (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node p1635 (node p2073 (node p2073 (node p2073 p2073)))))))) (node p2072 (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node p1635 (node p2073 (node p2073 (node p2073 p2073)))))))))) := by
                    intro h
                    obtain ⟨p2129, p2130, p2131, p2132, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn302 : ¬ c3 (node p2072 (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node p1635 (node p2073 (node p2073 (node p2073 p2073)))))))) (node (node p2072 (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node p1635 (node p2073 (node p2073 (node p2073 p2073)))))))) (node (node p2072 (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node p1635 (node p2073 (node p2073 (node p2073 p2073)))))))) (node p2072 (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node p1635 (node p2073 (node p2073 (node p2073 p2073)))))))))) := by
                    intro h
                    obtain ⟨p2133, p2134, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn303 : ¬ c4 (node p2072 (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node p1635 (node p2073 (node p2073 (node p2073 p2073)))))))) (node (node p2072 (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node p1635 (node p2073 (node p2073 (node p2073 p2073)))))))) (node (node p2072 (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node p1635 (node p2073 (node p2073 (node p2073 p2073)))))))) (node p2072 (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node p1635 (node p2073 (node p2073 (node p2073 p2073)))))))))) := by
                    intro h
                    obtain ⟨p2135, p2136, p2137, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn304 : ¬ c5 (node p2072 (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node p1635 (node p2073 (node p2073 (node p2073 p2073)))))))) (node (node p2072 (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node p1635 (node p2073 (node p2073 (node p2073 p2073)))))))) (node (node p2072 (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node p1635 (node p2073 (node p2073 (node p2073 p2073)))))))) (node p2072 (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node p1635 (node p2073 (node p2073 (node p2073 p2073)))))))))) := by
                    intro h
                    obtain ⟨p2138, p2139, p2140, ea, eb⟩ := c5_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  rw [op_free hn300 hn301 hn302 hn303 hn304]
                  show v0 = (op p2072 (op v0 (node (node p2072 (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node p1635 (node p2073 (node p2073 (node p2073 p2073)))))))) (node (node p2072 (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node p1635 (node p2073 (node p2073 (node p2073 p2073)))))))) (node (node p2072 (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node p1635 (node p2073 (node p2073 (node p2073 p2073)))))))) (node p2072 (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node p1635 (node p2073 (node p2073 (node p2073 p2073)))))))))))))
                  have hn305 : ¬ c1 v0 (node (node p2072 (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node p1635 (node p2073 (node p2073 (node p2073 p2073)))))))) (node (node p2072 (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node p1635 (node p2073 (node p2073 (node p2073 p2073)))))))) (node (node p2072 (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node p1635 (node p2073 (node p2073 (node p2073 p2073)))))))) (node p2072 (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node p1635 (node p2073 (node p2073 (node p2073 p2073))))))))))) := by
                    intro h
                    obtain ⟨p2141, p2142, p2143, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn306 : ¬ c2 v0 (node (node p2072 (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node p1635 (node p2073 (node p2073 (node p2073 p2073)))))))) (node (node p2072 (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node p1635 (node p2073 (node p2073 (node p2073 p2073)))))))) (node (node p2072 (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node p1635 (node p2073 (node p2073 (node p2073 p2073)))))))) (node p2072 (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node p1635 (node p2073 (node p2073 (node p2073 p2073))))))))))) := by
                    intro h
                    obtain ⟨p2144, p2145, p2146, p2147, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn307 : ¬ c3 v0 (node (node p2072 (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node p1635 (node p2073 (node p2073 (node p2073 p2073)))))))) (node (node p2072 (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node p1635 (node p2073 (node p2073 (node p2073 p2073)))))))) (node (node p2072 (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node p1635 (node p2073 (node p2073 (node p2073 p2073)))))))) (node p2072 (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node p1635 (node p2073 (node p2073 (node p2073 p2073))))))))))) := by
                    intro h
                    obtain ⟨p2148, p2149, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn308 : ¬ c4 v0 (node (node p2072 (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node p1635 (node p2073 (node p2073 (node p2073 p2073)))))))) (node (node p2072 (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node p1635 (node p2073 (node p2073 (node p2073 p2073)))))))) (node (node p2072 (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node p1635 (node p2073 (node p2073 (node p2073 p2073)))))))) (node p2072 (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node p1635 (node p2073 (node p2073 (node p2073 p2073))))))))))) := by
                    intro h
                    obtain ⟨p2150, p2151, p2152, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn309 : ¬ c5 v0 (node (node p2072 (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node p1635 (node p2073 (node p2073 (node p2073 p2073)))))))) (node (node p2072 (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node p1635 (node p2073 (node p2073 (node p2073 p2073)))))))) (node (node p2072 (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node p1635 (node p2073 (node p2073 (node p2073 p2073)))))))) (node p2072 (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node p1635 (node p2073 (node p2073 (node p2073 p2073))))))))))) := by
                    intro h
                    obtain ⟨p2153, p2154, p2155, ea, eb⟩ := c5_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  rw [op_free hn305 hn306 hn307 hn308 hn309]
                  show v0 = (op p2072 (node v0 (node (node p2072 (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node p1635 (node p2073 (node p2073 (node p2073 p2073)))))))) (node (node p2072 (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node p1635 (node p2073 (node p2073 (node p2073 p2073)))))))) (node (node p2072 (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node p1635 (node p2073 (node p2073 (node p2073 p2073)))))))) (node p2072 (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node p1635 (node p2073 (node p2073 (node p2073 p2073)))))))))))))
                  have hn310 : ¬ c1 p2072 (node v0 (node (node p2072 (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node p1635 (node p2073 (node p2073 (node p2073 p2073)))))))) (node (node p2072 (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node p1635 (node p2073 (node p2073 (node p2073 p2073)))))))) (node (node p2072 (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node p1635 (node p2073 (node p2073 (node p2073 p2073)))))))) (node p2072 (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node p1635 (node p2073 (node p2073 (node p2073 p2073)))))))))))) := by
                    intro h
                    obtain ⟨p2156, p2157, p2158, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn311 : ¬ c2 p2072 (node v0 (node (node p2072 (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node p1635 (node p2073 (node p2073 (node p2073 p2073)))))))) (node (node p2072 (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node p1635 (node p2073 (node p2073 (node p2073 p2073)))))))) (node (node p2072 (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node p1635 (node p2073 (node p2073 (node p2073 p2073)))))))) (node p2072 (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node p1635 (node p2073 (node p2073 (node p2073 p2073)))))))))))) := by
                    intro h
                    obtain ⟨p2159, p2160, p2161, p2162, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  by_cases hm312 : c3 p2072 (node v0 (node (node p2072 (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node p1635 (node p2073 (node p2073 (node p2073 p2073)))))))) (node (node p2072 (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node p1635 (node p2073 (node p2073 (node p2073 p2073)))))))) (node (node p2072 (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node p1635 (node p2073 (node p2073 (node p2073 p2073)))))))) (node p2072 (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node p1635 (node p2073 (node p2073 (node p2073 p2073))))))))))))
                  · obtain ⟨p2163, p2164, ea312, eb312⟩ := c3_elim hm312
                    have e312_0 : (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) = p2072 := by grind
                    subst e312_0
                    have e312_1 : (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) = p2163 := by grind
                    subst e312_1
                    have e312_2 : v0 = p2164 := by grind
                    subst e312_2
                    rw [op_c3 hn310 hn311 hm312]
                    show v0 = v0
                    rfl
                  · have hn313 : ¬ c4 p2072 (node v0 (node (node p2072 (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node p1635 (node p2073 (node p2073 (node p2073 p2073)))))))) (node (node p2072 (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node p1635 (node p2073 (node p2073 (node p2073 p2073)))))))) (node (node p2072 (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node p1635 (node p2073 (node p2073 (node p2073 p2073)))))))) (node p2072 (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node p1635 (node p2073 (node p2073 (node p2073 p2073)))))))))))) := by
                      intro h
                      obtain ⟨p2186, p2187, p2188, ea, eb⟩ := c4_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      grind [sz]
                    have hy314 : c5 p2072 (node v0 (node (node p2072 (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node p1635 (node p2073 (node p2073 (node p2073 p2073)))))))) (node (node p2072 (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node p1635 (node p2073 (node p2073 (node p2073 p2073)))))))) (node (node p2072 (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node p1635 (node p2073 (node p2073 (node p2073 p2073)))))))) (node p2072 (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node (node p1635 (node p2073 (node p2073 (node p2073 p2073)))) (node p1635 (node p2073 (node p2073 (node p2073 p2073)))))))))))) := c5_intro p2072 v0 (node p1635 (node p2073 (node p2073 (node p2073 p2073))))
                    rw [op_c5 hn310 hn311 hm312 hn313 hy314]
                    show v0 = v0
                    rfl
                · rw [op_free hm185 hm211 hm237 hm263 hm289]
                  show v0 = (op (node p1635 v1) (op v0 (op v1 (op v1 (op v1 v1)))))
                  have hn315 : ¬ c1 v1 v1 := by
                    intro h
                    obtain ⟨p2192, p2193, p2194, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn316 : ¬ c2 v1 v1 := by
                    intro h
                    obtain ⟨p2195, p2196, p2197, p2198, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn317 : ¬ c3 v1 v1 := by
                    intro h
                    obtain ⟨p2199, p2200, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn318 : ¬ c4 v1 v1 := by
                    intro h
                    obtain ⟨p2201, p2202, p2203, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn319 : ¬ c5 v1 v1 := by
                    intro h
                    obtain ⟨p2204, p2205, p2206, ea, eb⟩ := c5_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  rw [op_free hn315 hn316 hn317 hn318 hn319]
                  show v0 = (op (node p1635 v1) (op v0 (op v1 (op v1 (node v1 v1)))))
                  have hn320 : ¬ c1 v1 (node v1 v1) := by
                    intro h
                    obtain ⟨p2207, p2208, p2209, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn321 : ¬ c2 v1 (node v1 v1) := by
                    intro h
                    obtain ⟨p2210, p2211, p2212, p2213, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn322 : ¬ c3 v1 (node v1 v1) := by
                    intro h
                    obtain ⟨p2214, p2215, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn323 : ¬ c4 v1 (node v1 v1) := by
                    intro h
                    obtain ⟨p2216, p2217, p2218, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn324 : ¬ c5 v1 (node v1 v1) := by
                    intro h
                    obtain ⟨p2219, p2220, p2221, ea, eb⟩ := c5_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  rw [op_free hn320 hn321 hn322 hn323 hn324]
                  show v0 = (op (node p1635 v1) (op v0 (op v1 (node v1 (node v1 v1)))))
                  have hn325 : ¬ c1 v1 (node v1 (node v1 v1)) := by
                    intro h
                    obtain ⟨p2222, p2223, p2224, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn326 : ¬ c2 v1 (node v1 (node v1 v1)) := by
                    intro h
                    obtain ⟨p2225, p2226, p2227, p2228, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn327 : ¬ c3 v1 (node v1 (node v1 v1)) := by
                    intro h
                    obtain ⟨p2229, p2230, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn328 : ¬ c4 v1 (node v1 (node v1 v1)) := by
                    intro h
                    obtain ⟨p2231, p2232, p2233, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn329 : ¬ c5 v1 (node v1 (node v1 v1)) := by
                    intro h
                    obtain ⟨p2234, p2235, p2236, ea, eb⟩ := c5_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  rw [op_free hn325 hn326 hn327 hn328 hn329]
                  show v0 = (op (node p1635 v1) (op v0 (node v1 (node v1 (node v1 v1)))))
                  have hn330 : ¬ c1 v0 (node v1 (node v1 (node v1 v1))) := by
                    intro h
                    obtain ⟨p2237, p2238, p2239, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn331 : ¬ c2 v0 (node v1 (node v1 (node v1 v1))) := by
                    intro h
                    obtain ⟨p2240, p2241, p2242, p2243, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn332 : ¬ c3 v0 (node v1 (node v1 (node v1 v1))) := by
                    intro h
                    obtain ⟨p2244, p2245, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn333 : ¬ c4 v0 (node v1 (node v1 (node v1 v1))) := by
                    intro h
                    obtain ⟨p2246, p2247, p2248, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn334 : ¬ c5 v0 (node v1 (node v1 (node v1 v1))) := by
                    intro h
                    obtain ⟨p2249, p2250, p2251, ea, eb⟩ := c5_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  rw [op_free hn330 hn331 hn332 hn333 hn334]
                  show v0 = (op (node p1635 v1) (node v0 (node v1 (node v1 (node v1 v1)))))
                  by_cases hm335 : c1 (node p1635 v1) (node v0 (node v1 (node v1 (node v1 v1))))
                  · obtain ⟨p2252, p2253, p2254, ea335, eb335⟩ := c1_elim hm335
                    have e335_0 : (node v1 p2253) = p1635 := by grind
                    subst e335_0
                    have e335_1 : v1 = p2252 := by grind
                    subst e335_1
                    have e335_2 : v0 = p2254 := by grind
                    subst e335_2
                    rw [op_c1 hm335]
                    show v0 = v0
                    rfl
                  · by_cases hm336 : c2 (node p1635 v1) (node v0 (node v1 (node v1 (node v1 v1))))
                    · obtain ⟨p2280, p2281, p2282, p2283, ea336, eb336⟩ := c2_elim hm336
                      have e336_0 : (node (node p2281 p2282) p2281) = v1 := by grind
                      subst e336_0
                      have e336_1 : p1635 = p2280 := by grind
                      subst e336_1
                      have e336_2 : v0 = p2283 := by grind
                      subst e336_2
                      rw [op_c2 hm335 hm336]
                      show v0 = v0
                      rfl
                    · have hn337 : ¬ c3 (node p1635 v1) (node v0 (node v1 (node v1 (node v1 v1)))) := by
                        intro h
                        obtain ⟨p2313, p2314, ea, eb⟩ := c3_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        grind [sz]
                      have hy338 : c4 (node p1635 v1) (node v0 (node v1 (node v1 (node v1 v1)))) := c4_intro p1635 v1 v0
                      rw [op_c4 hm335 hm336 hn337 hy338]
                      show v0 = v0
                      rfl
      · by_cases hm339 : c4 v1 v2
        · obtain ⟨p2318, p2319, p2320, ea339, eb339⟩ := c4_elim hm339
          have e339_0 : (node p2318 p2319) = v1 := by grind
          subst e339_0
          have e339_1 : (node p2320 (node p2319 (node p2319 (node p2319 p2319)))) = v2 := by grind
          subst e339_1
          rw [op_c4 hm1 hm154 hm184 hm339]
          show v0 = (op (op p2320 (node p2318 p2319)) (op v0 (op (node p2318 p2319) (op (node p2318 p2319) (op (node p2318 p2319) (node p2318 p2319))))))
          by_cases hm340 : c1 p2320 (node p2318 p2319)
          · obtain ⟨p2333, p2334, p2335, ea340, eb340⟩ := c1_elim hm340
            have e340_0 : (node p2333 (node p2333 (node p2333 p2333))) = p2319 := by grind
            subst e340_0
            have e340_1 : (node (node p2333 p2334) p2333) = p2320 := by grind
            subst e340_1
            have e340_2 : p2318 = p2335 := by grind
            subst e340_2
            rw [op_c1 hm340]
            show v0 = (op p2318 (op v0 (op (node p2318 (node p2333 (node p2333 (node p2333 p2333)))) (op (node p2318 (node p2333 (node p2333 (node p2333 p2333)))) (op (node p2318 (node p2333 (node p2333 (node p2333 p2333)))) (node p2318 (node p2333 (node p2333 (node p2333 p2333)))))))))
            have hn341 : ¬ c1 (node p2318 (node p2333 (node p2333 (node p2333 p2333)))) (node p2318 (node p2333 (node p2333 (node p2333 p2333)))) := by
              intro h
              obtain ⟨p2348, p2349, p2350, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn342 : ¬ c2 (node p2318 (node p2333 (node p2333 (node p2333 p2333)))) (node p2318 (node p2333 (node p2333 (node p2333 p2333)))) := by
              intro h
              obtain ⟨p2351, p2352, p2353, p2354, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn343 : ¬ c3 (node p2318 (node p2333 (node p2333 (node p2333 p2333)))) (node p2318 (node p2333 (node p2333 (node p2333 p2333)))) := by
              intro h
              obtain ⟨p2355, p2356, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn344 : ¬ c4 (node p2318 (node p2333 (node p2333 (node p2333 p2333)))) (node p2318 (node p2333 (node p2333 (node p2333 p2333)))) := by
              intro h
              obtain ⟨p2357, p2358, p2359, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn345 : ¬ c5 (node p2318 (node p2333 (node p2333 (node p2333 p2333)))) (node p2318 (node p2333 (node p2333 (node p2333 p2333)))) := by
              intro h
              obtain ⟨p2360, p2361, p2362, ea, eb⟩ := c5_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            rw [op_free hn341 hn342 hn343 hn344 hn345]
            show v0 = (op p2318 (op v0 (op (node p2318 (node p2333 (node p2333 (node p2333 p2333)))) (op (node p2318 (node p2333 (node p2333 (node p2333 p2333)))) (node (node p2318 (node p2333 (node p2333 (node p2333 p2333)))) (node p2318 (node p2333 (node p2333 (node p2333 p2333)))))))))
            have hn346 : ¬ c1 (node p2318 (node p2333 (node p2333 (node p2333 p2333)))) (node (node p2318 (node p2333 (node p2333 (node p2333 p2333)))) (node p2318 (node p2333 (node p2333 (node p2333 p2333))))) := by
              intro h
              obtain ⟨p2363, p2364, p2365, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn347 : ¬ c2 (node p2318 (node p2333 (node p2333 (node p2333 p2333)))) (node (node p2318 (node p2333 (node p2333 (node p2333 p2333)))) (node p2318 (node p2333 (node p2333 (node p2333 p2333))))) := by
              intro h
              obtain ⟨p2366, p2367, p2368, p2369, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn348 : ¬ c3 (node p2318 (node p2333 (node p2333 (node p2333 p2333)))) (node (node p2318 (node p2333 (node p2333 (node p2333 p2333)))) (node p2318 (node p2333 (node p2333 (node p2333 p2333))))) := by
              intro h
              obtain ⟨p2370, p2371, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn349 : ¬ c4 (node p2318 (node p2333 (node p2333 (node p2333 p2333)))) (node (node p2318 (node p2333 (node p2333 (node p2333 p2333)))) (node p2318 (node p2333 (node p2333 (node p2333 p2333))))) := by
              intro h
              obtain ⟨p2372, p2373, p2374, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn350 : ¬ c5 (node p2318 (node p2333 (node p2333 (node p2333 p2333)))) (node (node p2318 (node p2333 (node p2333 (node p2333 p2333)))) (node p2318 (node p2333 (node p2333 (node p2333 p2333))))) := by
              intro h
              obtain ⟨p2375, p2376, p2377, ea, eb⟩ := c5_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            rw [op_free hn346 hn347 hn348 hn349 hn350]
            show v0 = (op p2318 (op v0 (op (node p2318 (node p2333 (node p2333 (node p2333 p2333)))) (node (node p2318 (node p2333 (node p2333 (node p2333 p2333)))) (node (node p2318 (node p2333 (node p2333 (node p2333 p2333)))) (node p2318 (node p2333 (node p2333 (node p2333 p2333)))))))))
            have hn351 : ¬ c1 (node p2318 (node p2333 (node p2333 (node p2333 p2333)))) (node (node p2318 (node p2333 (node p2333 (node p2333 p2333)))) (node (node p2318 (node p2333 (node p2333 (node p2333 p2333)))) (node p2318 (node p2333 (node p2333 (node p2333 p2333)))))) := by
              intro h
              obtain ⟨p2378, p2379, p2380, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn352 : ¬ c2 (node p2318 (node p2333 (node p2333 (node p2333 p2333)))) (node (node p2318 (node p2333 (node p2333 (node p2333 p2333)))) (node (node p2318 (node p2333 (node p2333 (node p2333 p2333)))) (node p2318 (node p2333 (node p2333 (node p2333 p2333)))))) := by
              intro h
              obtain ⟨p2381, p2382, p2383, p2384, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn353 : ¬ c3 (node p2318 (node p2333 (node p2333 (node p2333 p2333)))) (node (node p2318 (node p2333 (node p2333 (node p2333 p2333)))) (node (node p2318 (node p2333 (node p2333 (node p2333 p2333)))) (node p2318 (node p2333 (node p2333 (node p2333 p2333)))))) := by
              intro h
              obtain ⟨p2385, p2386, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn354 : ¬ c4 (node p2318 (node p2333 (node p2333 (node p2333 p2333)))) (node (node p2318 (node p2333 (node p2333 (node p2333 p2333)))) (node (node p2318 (node p2333 (node p2333 (node p2333 p2333)))) (node p2318 (node p2333 (node p2333 (node p2333 p2333)))))) := by
              intro h
              obtain ⟨p2387, p2388, p2389, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn355 : ¬ c5 (node p2318 (node p2333 (node p2333 (node p2333 p2333)))) (node (node p2318 (node p2333 (node p2333 (node p2333 p2333)))) (node (node p2318 (node p2333 (node p2333 (node p2333 p2333)))) (node p2318 (node p2333 (node p2333 (node p2333 p2333)))))) := by
              intro h
              obtain ⟨p2390, p2391, p2392, ea, eb⟩ := c5_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            rw [op_free hn351 hn352 hn353 hn354 hn355]
            show v0 = (op p2318 (op v0 (node (node p2318 (node p2333 (node p2333 (node p2333 p2333)))) (node (node p2318 (node p2333 (node p2333 (node p2333 p2333)))) (node (node p2318 (node p2333 (node p2333 (node p2333 p2333)))) (node p2318 (node p2333 (node p2333 (node p2333 p2333)))))))))
            have hn356 : ¬ c1 v0 (node (node p2318 (node p2333 (node p2333 (node p2333 p2333)))) (node (node p2318 (node p2333 (node p2333 (node p2333 p2333)))) (node (node p2318 (node p2333 (node p2333 (node p2333 p2333)))) (node p2318 (node p2333 (node p2333 (node p2333 p2333))))))) := by
              intro h
              obtain ⟨p2393, p2394, p2395, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn357 : ¬ c2 v0 (node (node p2318 (node p2333 (node p2333 (node p2333 p2333)))) (node (node p2318 (node p2333 (node p2333 (node p2333 p2333)))) (node (node p2318 (node p2333 (node p2333 (node p2333 p2333)))) (node p2318 (node p2333 (node p2333 (node p2333 p2333))))))) := by
              intro h
              obtain ⟨p2396, p2397, p2398, p2399, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn358 : ¬ c3 v0 (node (node p2318 (node p2333 (node p2333 (node p2333 p2333)))) (node (node p2318 (node p2333 (node p2333 (node p2333 p2333)))) (node (node p2318 (node p2333 (node p2333 (node p2333 p2333)))) (node p2318 (node p2333 (node p2333 (node p2333 p2333))))))) := by
              intro h
              obtain ⟨p2400, p2401, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn359 : ¬ c4 v0 (node (node p2318 (node p2333 (node p2333 (node p2333 p2333)))) (node (node p2318 (node p2333 (node p2333 (node p2333 p2333)))) (node (node p2318 (node p2333 (node p2333 (node p2333 p2333)))) (node p2318 (node p2333 (node p2333 (node p2333 p2333))))))) := by
              intro h
              obtain ⟨p2402, p2403, p2404, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn360 : ¬ c5 v0 (node (node p2318 (node p2333 (node p2333 (node p2333 p2333)))) (node (node p2318 (node p2333 (node p2333 (node p2333 p2333)))) (node (node p2318 (node p2333 (node p2333 (node p2333 p2333)))) (node p2318 (node p2333 (node p2333 (node p2333 p2333))))))) := by
              intro h
              obtain ⟨p2405, p2406, p2407, ea, eb⟩ := c5_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            rw [op_free hn356 hn357 hn358 hn359 hn360]
            show v0 = (op p2318 (node v0 (node (node p2318 (node p2333 (node p2333 (node p2333 p2333)))) (node (node p2318 (node p2333 (node p2333 (node p2333 p2333)))) (node (node p2318 (node p2333 (node p2333 (node p2333 p2333)))) (node p2318 (node p2333 (node p2333 (node p2333 p2333)))))))))
            have hn361 : ¬ c1 p2318 (node v0 (node (node p2318 (node p2333 (node p2333 (node p2333 p2333)))) (node (node p2318 (node p2333 (node p2333 (node p2333 p2333)))) (node (node p2318 (node p2333 (node p2333 (node p2333 p2333)))) (node p2318 (node p2333 (node p2333 (node p2333 p2333)))))))) := by
              intro h
              obtain ⟨p2408, p2409, p2410, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            have hn362 : ¬ c2 p2318 (node v0 (node (node p2318 (node p2333 (node p2333 (node p2333 p2333)))) (node (node p2318 (node p2333 (node p2333 (node p2333 p2333)))) (node (node p2318 (node p2333 (node p2333 (node p2333 p2333)))) (node p2318 (node p2333 (node p2333 (node p2333 p2333)))))))) := by
              intro h
              obtain ⟨p2411, p2412, p2413, p2414, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              grind [sz]
            by_cases hm363 : c3 p2318 (node v0 (node (node p2318 (node p2333 (node p2333 (node p2333 p2333)))) (node (node p2318 (node p2333 (node p2333 (node p2333 p2333)))) (node (node p2318 (node p2333 (node p2333 (node p2333 p2333)))) (node p2318 (node p2333 (node p2333 (node p2333 p2333))))))))
            · obtain ⟨p2415, p2416, ea363, eb363⟩ := c3_elim hm363
              have e363_0 : p2318 = p2333 := by grind
              subst e363_0
              have e363_1 : p2318 = p2415 := by grind
              subst e363_1
              have e363_2 : v0 = p2416 := by grind
              subst e363_2
              rw [op_c3 hn361 hn362 hm363]
              show v0 = v0
              rfl
            · have hn364 : ¬ c4 p2318 (node v0 (node (node p2318 (node p2333 (node p2333 (node p2333 p2333)))) (node (node p2318 (node p2333 (node p2333 (node p2333 p2333)))) (node (node p2318 (node p2333 (node p2333 (node p2333 p2333)))) (node p2318 (node p2333 (node p2333 (node p2333 p2333)))))))) := by
                intro h
                obtain ⟨p2428, p2429, p2430, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hy365 : c5 p2318 (node v0 (node (node p2318 (node p2333 (node p2333 (node p2333 p2333)))) (node (node p2318 (node p2333 (node p2333 (node p2333 p2333)))) (node (node p2318 (node p2333 (node p2333 (node p2333 p2333)))) (node p2318 (node p2333 (node p2333 (node p2333 p2333)))))))) := c5_intro p2318 v0 p2333
              rw [op_c5 hn361 hn362 hm363 hn364 hy365]
              show v0 = v0
              rfl
          · by_cases hm366 : c2 p2320 (node p2318 p2319)
            · obtain ⟨p2434, p2435, p2436, p2437, ea366, eb366⟩ := c2_elim hm366
              have e366_0 : (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node p2435 p2436) p2435)))) = p2319 := by grind
              subst e366_0
              have e366_1 : (node p2434 (node (node p2435 p2436) p2435)) = p2320 := by grind
              subst e366_1
              have e366_2 : p2318 = p2437 := by grind
              subst e366_2
              rw [op_c2 hm340 hm366]
              show v0 = (op p2318 (op v0 (op (node p2318 (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node p2435 p2436) p2435))))) (op (node p2318 (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node p2435 p2436) p2435))))) (op (node p2318 (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node p2435 p2436) p2435))))) (node p2318 (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node p2435 p2436) p2435))))))))))
              have hn367 : ¬ c1 (node p2318 (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node p2435 p2436) p2435))))) (node p2318 (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node p2435 p2436) p2435))))) := by
                intro h
                obtain ⟨p2454, p2455, p2456, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn368 : ¬ c2 (node p2318 (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node p2435 p2436) p2435))))) (node p2318 (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node p2435 p2436) p2435))))) := by
                intro h
                obtain ⟨p2457, p2458, p2459, p2460, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn369 : ¬ c3 (node p2318 (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node p2435 p2436) p2435))))) (node p2318 (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node p2435 p2436) p2435))))) := by
                intro h
                obtain ⟨p2461, p2462, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn370 : ¬ c4 (node p2318 (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node p2435 p2436) p2435))))) (node p2318 (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node p2435 p2436) p2435))))) := by
                intro h
                obtain ⟨p2463, p2464, p2465, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn371 : ¬ c5 (node p2318 (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node p2435 p2436) p2435))))) (node p2318 (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node p2435 p2436) p2435))))) := by
                intro h
                obtain ⟨p2466, p2467, p2468, ea, eb⟩ := c5_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              rw [op_free hn367 hn368 hn369 hn370 hn371]
              show v0 = (op p2318 (op v0 (op (node p2318 (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node p2435 p2436) p2435))))) (op (node p2318 (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node p2435 p2436) p2435))))) (node (node p2318 (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node p2435 p2436) p2435))))) (node p2318 (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node p2435 p2436) p2435))))))))))
              have hn372 : ¬ c1 (node p2318 (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node p2435 p2436) p2435))))) (node (node p2318 (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node p2435 p2436) p2435))))) (node p2318 (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node p2435 p2436) p2435)))))) := by
                intro h
                obtain ⟨p2469, p2470, p2471, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn373 : ¬ c2 (node p2318 (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node p2435 p2436) p2435))))) (node (node p2318 (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node p2435 p2436) p2435))))) (node p2318 (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node p2435 p2436) p2435)))))) := by
                intro h
                obtain ⟨p2472, p2473, p2474, p2475, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn374 : ¬ c3 (node p2318 (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node p2435 p2436) p2435))))) (node (node p2318 (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node p2435 p2436) p2435))))) (node p2318 (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node p2435 p2436) p2435)))))) := by
                intro h
                obtain ⟨p2476, p2477, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn375 : ¬ c4 (node p2318 (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node p2435 p2436) p2435))))) (node (node p2318 (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node p2435 p2436) p2435))))) (node p2318 (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node p2435 p2436) p2435)))))) := by
                intro h
                obtain ⟨p2478, p2479, p2480, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn376 : ¬ c5 (node p2318 (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node p2435 p2436) p2435))))) (node (node p2318 (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node p2435 p2436) p2435))))) (node p2318 (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node p2435 p2436) p2435)))))) := by
                intro h
                obtain ⟨p2481, p2482, p2483, ea, eb⟩ := c5_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              rw [op_free hn372 hn373 hn374 hn375 hn376]
              show v0 = (op p2318 (op v0 (op (node p2318 (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node p2435 p2436) p2435))))) (node (node p2318 (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node p2435 p2436) p2435))))) (node (node p2318 (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node p2435 p2436) p2435))))) (node p2318 (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node p2435 p2436) p2435))))))))))
              have hn377 : ¬ c1 (node p2318 (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node p2435 p2436) p2435))))) (node (node p2318 (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node p2435 p2436) p2435))))) (node (node p2318 (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node p2435 p2436) p2435))))) (node p2318 (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node p2435 p2436) p2435))))))) := by
                intro h
                obtain ⟨p2484, p2485, p2486, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn378 : ¬ c2 (node p2318 (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node p2435 p2436) p2435))))) (node (node p2318 (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node p2435 p2436) p2435))))) (node (node p2318 (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node p2435 p2436) p2435))))) (node p2318 (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node p2435 p2436) p2435))))))) := by
                intro h
                obtain ⟨p2487, p2488, p2489, p2490, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn379 : ¬ c3 (node p2318 (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node p2435 p2436) p2435))))) (node (node p2318 (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node p2435 p2436) p2435))))) (node (node p2318 (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node p2435 p2436) p2435))))) (node p2318 (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node p2435 p2436) p2435))))))) := by
                intro h
                obtain ⟨p2491, p2492, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn380 : ¬ c4 (node p2318 (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node p2435 p2436) p2435))))) (node (node p2318 (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node p2435 p2436) p2435))))) (node (node p2318 (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node p2435 p2436) p2435))))) (node p2318 (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node p2435 p2436) p2435))))))) := by
                intro h
                obtain ⟨p2493, p2494, p2495, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn381 : ¬ c5 (node p2318 (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node p2435 p2436) p2435))))) (node (node p2318 (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node p2435 p2436) p2435))))) (node (node p2318 (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node p2435 p2436) p2435))))) (node p2318 (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node p2435 p2436) p2435))))))) := by
                intro h
                obtain ⟨p2496, p2497, p2498, ea, eb⟩ := c5_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              rw [op_free hn377 hn378 hn379 hn380 hn381]
              show v0 = (op p2318 (op v0 (node (node p2318 (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node p2435 p2436) p2435))))) (node (node p2318 (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node p2435 p2436) p2435))))) (node (node p2318 (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node p2435 p2436) p2435))))) (node p2318 (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node p2435 p2436) p2435))))))))))
              have hn382 : ¬ c1 v0 (node (node p2318 (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node p2435 p2436) p2435))))) (node (node p2318 (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node p2435 p2436) p2435))))) (node (node p2318 (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node p2435 p2436) p2435))))) (node p2318 (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node p2435 p2436) p2435)))))))) := by
                intro h
                obtain ⟨p2499, p2500, p2501, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn383 : ¬ c2 v0 (node (node p2318 (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node p2435 p2436) p2435))))) (node (node p2318 (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node p2435 p2436) p2435))))) (node (node p2318 (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node p2435 p2436) p2435))))) (node p2318 (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node p2435 p2436) p2435)))))))) := by
                intro h
                obtain ⟨p2502, p2503, p2504, p2505, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn384 : ¬ c3 v0 (node (node p2318 (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node p2435 p2436) p2435))))) (node (node p2318 (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node p2435 p2436) p2435))))) (node (node p2318 (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node p2435 p2436) p2435))))) (node p2318 (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node p2435 p2436) p2435)))))))) := by
                intro h
                obtain ⟨p2506, p2507, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn385 : ¬ c4 v0 (node (node p2318 (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node p2435 p2436) p2435))))) (node (node p2318 (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node p2435 p2436) p2435))))) (node (node p2318 (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node p2435 p2436) p2435))))) (node p2318 (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node p2435 p2436) p2435)))))))) := by
                intro h
                obtain ⟨p2508, p2509, p2510, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn386 : ¬ c5 v0 (node (node p2318 (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node p2435 p2436) p2435))))) (node (node p2318 (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node p2435 p2436) p2435))))) (node (node p2318 (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node p2435 p2436) p2435))))) (node p2318 (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node p2435 p2436) p2435)))))))) := by
                intro h
                obtain ⟨p2511, p2512, p2513, ea, eb⟩ := c5_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              rw [op_free hn382 hn383 hn384 hn385 hn386]
              show v0 = (op p2318 (node v0 (node (node p2318 (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node p2435 p2436) p2435))))) (node (node p2318 (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node p2435 p2436) p2435))))) (node (node p2318 (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node p2435 p2436) p2435))))) (node p2318 (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node p2435 p2436) p2435))))))))))
              have hn387 : ¬ c1 p2318 (node v0 (node (node p2318 (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node p2435 p2436) p2435))))) (node (node p2318 (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node p2435 p2436) p2435))))) (node (node p2318 (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node p2435 p2436) p2435))))) (node p2318 (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node p2435 p2436) p2435))))))))) := by
                intro h
                obtain ⟨p2514, p2515, p2516, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn388 : ¬ c2 p2318 (node v0 (node (node p2318 (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node p2435 p2436) p2435))))) (node (node p2318 (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node p2435 p2436) p2435))))) (node (node p2318 (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node p2435 p2436) p2435))))) (node p2318 (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node p2435 p2436) p2435))))))))) := by
                intro h
                obtain ⟨p2517, p2518, p2519, p2520, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              by_cases hm389 : c3 p2318 (node v0 (node (node p2318 (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node p2435 p2436) p2435))))) (node (node p2318 (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node p2435 p2436) p2435))))) (node (node p2318 (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node p2435 p2436) p2435))))) (node p2318 (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node p2435 p2436) p2435)))))))))
              · obtain ⟨p2521, p2522, ea389, eb389⟩ := c3_elim hm389
                have e389_0 : (node (node p2435 p2436) p2435) = p2318 := by grind
                subst e389_0
                have e389_1 : (node (node p2435 p2436) p2435) = p2521 := by grind
                subst e389_1
                have e389_2 : v0 = p2522 := by grind
                subst e389_2
                rw [op_c3 hn387 hn388 hm389]
                show v0 = v0
                rfl
              · have hn390 : ¬ c4 p2318 (node v0 (node (node p2318 (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node p2435 p2436) p2435))))) (node (node p2318 (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node p2435 p2436) p2435))))) (node (node p2318 (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node p2435 p2436) p2435))))) (node p2318 (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node p2435 p2436) p2435))))))))) := by
                  intro h
                  obtain ⟨p2537, p2538, p2539, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hy391 : c5 p2318 (node v0 (node (node p2318 (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node p2435 p2436) p2435))))) (node (node p2318 (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node p2435 p2436) p2435))))) (node (node p2318 (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node p2435 p2436) p2435))))) (node p2318 (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node (node p2435 p2436) p2435) (node (node p2435 p2436) p2435))))))))) := c5_intro p2318 v0 (node (node p2435 p2436) p2435)
                rw [op_c5 hn387 hn388 hm389 hn390 hy391]
                show v0 = v0
                rfl
            · by_cases hm392 : c3 p2320 (node p2318 p2319)
              · obtain ⟨p2543, p2544, ea392, eb392⟩ := c3_elim hm392
                have e392_0 : (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node p2320 (node p2320 (node p2320 (node p2320 p2320))))))) = p2319 := by grind
                subst e392_0
                have e392_1 : p2320 = p2543 := by grind
                subst e392_1
                have e392_2 : p2318 = p2544 := by grind
                subst e392_2
                rw [op_c3 hm340 hm366 hm392]
                show v0 = (op p2318 (op v0 (op (node p2318 (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node p2320 (node p2320 (node p2320 (node p2320 p2320)))))))) (op (node p2318 (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node p2320 (node p2320 (node p2320 (node p2320 p2320)))))))) (op (node p2318 (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node p2320 (node p2320 (node p2320 (node p2320 p2320)))))))) (node p2318 (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node p2320 (node p2320 (node p2320 (node p2320 p2320)))))))))))))
                have hn393 : ¬ c1 (node p2318 (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node p2320 (node p2320 (node p2320 (node p2320 p2320)))))))) (node p2318 (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node p2320 (node p2320 (node p2320 (node p2320 p2320)))))))) := by
                  intro h
                  obtain ⟨p2563, p2564, p2565, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn394 : ¬ c2 (node p2318 (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node p2320 (node p2320 (node p2320 (node p2320 p2320)))))))) (node p2318 (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node p2320 (node p2320 (node p2320 (node p2320 p2320)))))))) := by
                  intro h
                  obtain ⟨p2566, p2567, p2568, p2569, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn395 : ¬ c3 (node p2318 (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node p2320 (node p2320 (node p2320 (node p2320 p2320)))))))) (node p2318 (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node p2320 (node p2320 (node p2320 (node p2320 p2320)))))))) := by
                  intro h
                  obtain ⟨p2570, p2571, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn396 : ¬ c4 (node p2318 (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node p2320 (node p2320 (node p2320 (node p2320 p2320)))))))) (node p2318 (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node p2320 (node p2320 (node p2320 (node p2320 p2320)))))))) := by
                  intro h
                  obtain ⟨p2572, p2573, p2574, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn397 : ¬ c5 (node p2318 (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node p2320 (node p2320 (node p2320 (node p2320 p2320)))))))) (node p2318 (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node p2320 (node p2320 (node p2320 (node p2320 p2320)))))))) := by
                  intro h
                  obtain ⟨p2575, p2576, p2577, ea, eb⟩ := c5_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                rw [op_free hn393 hn394 hn395 hn396 hn397]
                show v0 = (op p2318 (op v0 (op (node p2318 (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node p2320 (node p2320 (node p2320 (node p2320 p2320)))))))) (op (node p2318 (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node p2320 (node p2320 (node p2320 (node p2320 p2320)))))))) (node (node p2318 (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node p2320 (node p2320 (node p2320 (node p2320 p2320)))))))) (node p2318 (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node p2320 (node p2320 (node p2320 (node p2320 p2320)))))))))))))
                have hn398 : ¬ c1 (node p2318 (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node p2320 (node p2320 (node p2320 (node p2320 p2320)))))))) (node (node p2318 (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node p2320 (node p2320 (node p2320 (node p2320 p2320)))))))) (node p2318 (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node p2320 (node p2320 (node p2320 (node p2320 p2320))))))))) := by
                  intro h
                  obtain ⟨p2578, p2579, p2580, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn399 : ¬ c2 (node p2318 (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node p2320 (node p2320 (node p2320 (node p2320 p2320)))))))) (node (node p2318 (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node p2320 (node p2320 (node p2320 (node p2320 p2320)))))))) (node p2318 (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node p2320 (node p2320 (node p2320 (node p2320 p2320))))))))) := by
                  intro h
                  obtain ⟨p2581, p2582, p2583, p2584, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn400 : ¬ c3 (node p2318 (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node p2320 (node p2320 (node p2320 (node p2320 p2320)))))))) (node (node p2318 (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node p2320 (node p2320 (node p2320 (node p2320 p2320)))))))) (node p2318 (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node p2320 (node p2320 (node p2320 (node p2320 p2320))))))))) := by
                  intro h
                  obtain ⟨p2585, p2586, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn401 : ¬ c4 (node p2318 (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node p2320 (node p2320 (node p2320 (node p2320 p2320)))))))) (node (node p2318 (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node p2320 (node p2320 (node p2320 (node p2320 p2320)))))))) (node p2318 (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node p2320 (node p2320 (node p2320 (node p2320 p2320))))))))) := by
                  intro h
                  obtain ⟨p2587, p2588, p2589, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn402 : ¬ c5 (node p2318 (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node p2320 (node p2320 (node p2320 (node p2320 p2320)))))))) (node (node p2318 (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node p2320 (node p2320 (node p2320 (node p2320 p2320)))))))) (node p2318 (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node p2320 (node p2320 (node p2320 (node p2320 p2320))))))))) := by
                  intro h
                  obtain ⟨p2590, p2591, p2592, ea, eb⟩ := c5_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                rw [op_free hn398 hn399 hn400 hn401 hn402]
                show v0 = (op p2318 (op v0 (op (node p2318 (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node p2320 (node p2320 (node p2320 (node p2320 p2320)))))))) (node (node p2318 (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node p2320 (node p2320 (node p2320 (node p2320 p2320)))))))) (node (node p2318 (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node p2320 (node p2320 (node p2320 (node p2320 p2320)))))))) (node p2318 (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node p2320 (node p2320 (node p2320 (node p2320 p2320)))))))))))))
                have hn403 : ¬ c1 (node p2318 (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node p2320 (node p2320 (node p2320 (node p2320 p2320)))))))) (node (node p2318 (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node p2320 (node p2320 (node p2320 (node p2320 p2320)))))))) (node (node p2318 (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node p2320 (node p2320 (node p2320 (node p2320 p2320)))))))) (node p2318 (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node p2320 (node p2320 (node p2320 (node p2320 p2320)))))))))) := by
                  intro h
                  obtain ⟨p2593, p2594, p2595, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn404 : ¬ c2 (node p2318 (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node p2320 (node p2320 (node p2320 (node p2320 p2320)))))))) (node (node p2318 (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node p2320 (node p2320 (node p2320 (node p2320 p2320)))))))) (node (node p2318 (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node p2320 (node p2320 (node p2320 (node p2320 p2320)))))))) (node p2318 (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node p2320 (node p2320 (node p2320 (node p2320 p2320)))))))))) := by
                  intro h
                  obtain ⟨p2596, p2597, p2598, p2599, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn405 : ¬ c3 (node p2318 (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node p2320 (node p2320 (node p2320 (node p2320 p2320)))))))) (node (node p2318 (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node p2320 (node p2320 (node p2320 (node p2320 p2320)))))))) (node (node p2318 (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node p2320 (node p2320 (node p2320 (node p2320 p2320)))))))) (node p2318 (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node p2320 (node p2320 (node p2320 (node p2320 p2320)))))))))) := by
                  intro h
                  obtain ⟨p2600, p2601, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn406 : ¬ c4 (node p2318 (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node p2320 (node p2320 (node p2320 (node p2320 p2320)))))))) (node (node p2318 (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node p2320 (node p2320 (node p2320 (node p2320 p2320)))))))) (node (node p2318 (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node p2320 (node p2320 (node p2320 (node p2320 p2320)))))))) (node p2318 (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node p2320 (node p2320 (node p2320 (node p2320 p2320)))))))))) := by
                  intro h
                  obtain ⟨p2602, p2603, p2604, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn407 : ¬ c5 (node p2318 (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node p2320 (node p2320 (node p2320 (node p2320 p2320)))))))) (node (node p2318 (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node p2320 (node p2320 (node p2320 (node p2320 p2320)))))))) (node (node p2318 (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node p2320 (node p2320 (node p2320 (node p2320 p2320)))))))) (node p2318 (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node p2320 (node p2320 (node p2320 (node p2320 p2320)))))))))) := by
                  intro h
                  obtain ⟨p2605, p2606, p2607, ea, eb⟩ := c5_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                rw [op_free hn403 hn404 hn405 hn406 hn407]
                show v0 = (op p2318 (op v0 (node (node p2318 (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node p2320 (node p2320 (node p2320 (node p2320 p2320)))))))) (node (node p2318 (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node p2320 (node p2320 (node p2320 (node p2320 p2320)))))))) (node (node p2318 (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node p2320 (node p2320 (node p2320 (node p2320 p2320)))))))) (node p2318 (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node p2320 (node p2320 (node p2320 (node p2320 p2320)))))))))))))
                have hn408 : ¬ c1 v0 (node (node p2318 (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node p2320 (node p2320 (node p2320 (node p2320 p2320)))))))) (node (node p2318 (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node p2320 (node p2320 (node p2320 (node p2320 p2320)))))))) (node (node p2318 (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node p2320 (node p2320 (node p2320 (node p2320 p2320)))))))) (node p2318 (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node p2320 (node p2320 (node p2320 (node p2320 p2320))))))))))) := by
                  intro h
                  obtain ⟨p2608, p2609, p2610, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn409 : ¬ c2 v0 (node (node p2318 (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node p2320 (node p2320 (node p2320 (node p2320 p2320)))))))) (node (node p2318 (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node p2320 (node p2320 (node p2320 (node p2320 p2320)))))))) (node (node p2318 (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node p2320 (node p2320 (node p2320 (node p2320 p2320)))))))) (node p2318 (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node p2320 (node p2320 (node p2320 (node p2320 p2320))))))))))) := by
                  intro h
                  obtain ⟨p2611, p2612, p2613, p2614, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn410 : ¬ c3 v0 (node (node p2318 (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node p2320 (node p2320 (node p2320 (node p2320 p2320)))))))) (node (node p2318 (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node p2320 (node p2320 (node p2320 (node p2320 p2320)))))))) (node (node p2318 (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node p2320 (node p2320 (node p2320 (node p2320 p2320)))))))) (node p2318 (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node p2320 (node p2320 (node p2320 (node p2320 p2320))))))))))) := by
                  intro h
                  obtain ⟨p2615, p2616, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn411 : ¬ c4 v0 (node (node p2318 (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node p2320 (node p2320 (node p2320 (node p2320 p2320)))))))) (node (node p2318 (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node p2320 (node p2320 (node p2320 (node p2320 p2320)))))))) (node (node p2318 (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node p2320 (node p2320 (node p2320 (node p2320 p2320)))))))) (node p2318 (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node p2320 (node p2320 (node p2320 (node p2320 p2320))))))))))) := by
                  intro h
                  obtain ⟨p2617, p2618, p2619, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn412 : ¬ c5 v0 (node (node p2318 (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node p2320 (node p2320 (node p2320 (node p2320 p2320)))))))) (node (node p2318 (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node p2320 (node p2320 (node p2320 (node p2320 p2320)))))))) (node (node p2318 (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node p2320 (node p2320 (node p2320 (node p2320 p2320)))))))) (node p2318 (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node p2320 (node p2320 (node p2320 (node p2320 p2320))))))))))) := by
                  intro h
                  obtain ⟨p2620, p2621, p2622, ea, eb⟩ := c5_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                rw [op_free hn408 hn409 hn410 hn411 hn412]
                show v0 = (op p2318 (node v0 (node (node p2318 (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node p2320 (node p2320 (node p2320 (node p2320 p2320)))))))) (node (node p2318 (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node p2320 (node p2320 (node p2320 (node p2320 p2320)))))))) (node (node p2318 (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node p2320 (node p2320 (node p2320 (node p2320 p2320)))))))) (node p2318 (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node p2320 (node p2320 (node p2320 (node p2320 p2320)))))))))))))
                have hn413 : ¬ c1 p2318 (node v0 (node (node p2318 (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node p2320 (node p2320 (node p2320 (node p2320 p2320)))))))) (node (node p2318 (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node p2320 (node p2320 (node p2320 (node p2320 p2320)))))))) (node (node p2318 (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node p2320 (node p2320 (node p2320 (node p2320 p2320)))))))) (node p2318 (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node p2320 (node p2320 (node p2320 (node p2320 p2320)))))))))))) := by
                  intro h
                  obtain ⟨p2623, p2624, p2625, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn414 : ¬ c2 p2318 (node v0 (node (node p2318 (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node p2320 (node p2320 (node p2320 (node p2320 p2320)))))))) (node (node p2318 (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node p2320 (node p2320 (node p2320 (node p2320 p2320)))))))) (node (node p2318 (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node p2320 (node p2320 (node p2320 (node p2320 p2320)))))))) (node p2318 (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node p2320 (node p2320 (node p2320 (node p2320 p2320)))))))))))) := by
                  intro h
                  obtain ⟨p2626, p2627, p2628, p2629, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                by_cases hm415 : c3 p2318 (node v0 (node (node p2318 (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node p2320 (node p2320 (node p2320 (node p2320 p2320)))))))) (node (node p2318 (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node p2320 (node p2320 (node p2320 (node p2320 p2320)))))))) (node (node p2318 (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node p2320 (node p2320 (node p2320 (node p2320 p2320)))))))) (node p2318 (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node p2320 (node p2320 (node p2320 (node p2320 p2320))))))))))))
                · obtain ⟨p2630, p2631, ea415, eb415⟩ := c3_elim hm415
                  have e415_0 : (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) = p2318 := by grind
                  subst e415_0
                  have e415_1 : (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) = p2630 := by grind
                  subst e415_1
                  have e415_2 : v0 = p2631 := by grind
                  subst e415_2
                  rw [op_c3 hn413 hn414 hm415]
                  show v0 = v0
                  rfl
                · have hn416 : ¬ c4 p2318 (node v0 (node (node p2318 (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node p2320 (node p2320 (node p2320 (node p2320 p2320)))))))) (node (node p2318 (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node p2320 (node p2320 (node p2320 (node p2320 p2320)))))))) (node (node p2318 (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node p2320 (node p2320 (node p2320 (node p2320 p2320)))))))) (node p2318 (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node p2320 (node p2320 (node p2320 (node p2320 p2320)))))))))))) := by
                    intro h
                    obtain ⟨p2650, p2651, p2652, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hy417 : c5 p2318 (node v0 (node (node p2318 (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node p2320 (node p2320 (node p2320 (node p2320 p2320)))))))) (node (node p2318 (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node p2320 (node p2320 (node p2320 (node p2320 p2320)))))))) (node (node p2318 (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node p2320 (node p2320 (node p2320 (node p2320 p2320)))))))) (node p2318 (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node (node p2320 (node p2320 (node p2320 (node p2320 p2320)))) (node p2320 (node p2320 (node p2320 (node p2320 p2320)))))))))))) := c5_intro p2318 v0 (node p2320 (node p2320 (node p2320 (node p2320 p2320))))
                  rw [op_c5 hn413 hn414 hm415 hn416 hy417]
                  show v0 = v0
                  rfl
              · by_cases hm418 : c4 p2320 (node p2318 p2319)
                · obtain ⟨p2656, p2657, p2658, ea418, eb418⟩ := c4_elim hm418
                  have e418_0 : (node p2657 (node p2657 (node p2657 p2657))) = p2319 := by grind
                  subst e418_0
                  have e418_1 : (node p2656 p2657) = p2320 := by grind
                  subst e418_1
                  have e418_2 : p2318 = p2658 := by grind
                  subst e418_2
                  rw [op_c4 hm340 hm366 hm392 hm418]
                  show v0 = (op p2318 (op v0 (op (node p2318 (node p2657 (node p2657 (node p2657 p2657)))) (op (node p2318 (node p2657 (node p2657 (node p2657 p2657)))) (op (node p2318 (node p2657 (node p2657 (node p2657 p2657)))) (node p2318 (node p2657 (node p2657 (node p2657 p2657)))))))))
                  have hn419 : ¬ c1 (node p2318 (node p2657 (node p2657 (node p2657 p2657)))) (node p2318 (node p2657 (node p2657 (node p2657 p2657)))) := by
                    intro h
                    obtain ⟨p2680, p2681, p2682, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn420 : ¬ c2 (node p2318 (node p2657 (node p2657 (node p2657 p2657)))) (node p2318 (node p2657 (node p2657 (node p2657 p2657)))) := by
                    intro h
                    obtain ⟨p2683, p2684, p2685, p2686, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn421 : ¬ c3 (node p2318 (node p2657 (node p2657 (node p2657 p2657)))) (node p2318 (node p2657 (node p2657 (node p2657 p2657)))) := by
                    intro h
                    obtain ⟨p2687, p2688, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn422 : ¬ c4 (node p2318 (node p2657 (node p2657 (node p2657 p2657)))) (node p2318 (node p2657 (node p2657 (node p2657 p2657)))) := by
                    intro h
                    obtain ⟨p2689, p2690, p2691, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn423 : ¬ c5 (node p2318 (node p2657 (node p2657 (node p2657 p2657)))) (node p2318 (node p2657 (node p2657 (node p2657 p2657)))) := by
                    intro h
                    obtain ⟨p2692, p2693, p2694, ea, eb⟩ := c5_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  rw [op_free hn419 hn420 hn421 hn422 hn423]
                  show v0 = (op p2318 (op v0 (op (node p2318 (node p2657 (node p2657 (node p2657 p2657)))) (op (node p2318 (node p2657 (node p2657 (node p2657 p2657)))) (node (node p2318 (node p2657 (node p2657 (node p2657 p2657)))) (node p2318 (node p2657 (node p2657 (node p2657 p2657)))))))))
                  have hn424 : ¬ c1 (node p2318 (node p2657 (node p2657 (node p2657 p2657)))) (node (node p2318 (node p2657 (node p2657 (node p2657 p2657)))) (node p2318 (node p2657 (node p2657 (node p2657 p2657))))) := by
                    intro h
                    obtain ⟨p2695, p2696, p2697, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn425 : ¬ c2 (node p2318 (node p2657 (node p2657 (node p2657 p2657)))) (node (node p2318 (node p2657 (node p2657 (node p2657 p2657)))) (node p2318 (node p2657 (node p2657 (node p2657 p2657))))) := by
                    intro h
                    obtain ⟨p2698, p2699, p2700, p2701, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn426 : ¬ c3 (node p2318 (node p2657 (node p2657 (node p2657 p2657)))) (node (node p2318 (node p2657 (node p2657 (node p2657 p2657)))) (node p2318 (node p2657 (node p2657 (node p2657 p2657))))) := by
                    intro h
                    obtain ⟨p2702, p2703, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn427 : ¬ c4 (node p2318 (node p2657 (node p2657 (node p2657 p2657)))) (node (node p2318 (node p2657 (node p2657 (node p2657 p2657)))) (node p2318 (node p2657 (node p2657 (node p2657 p2657))))) := by
                    intro h
                    obtain ⟨p2704, p2705, p2706, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn428 : ¬ c5 (node p2318 (node p2657 (node p2657 (node p2657 p2657)))) (node (node p2318 (node p2657 (node p2657 (node p2657 p2657)))) (node p2318 (node p2657 (node p2657 (node p2657 p2657))))) := by
                    intro h
                    obtain ⟨p2707, p2708, p2709, ea, eb⟩ := c5_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  rw [op_free hn424 hn425 hn426 hn427 hn428]
                  show v0 = (op p2318 (op v0 (op (node p2318 (node p2657 (node p2657 (node p2657 p2657)))) (node (node p2318 (node p2657 (node p2657 (node p2657 p2657)))) (node (node p2318 (node p2657 (node p2657 (node p2657 p2657)))) (node p2318 (node p2657 (node p2657 (node p2657 p2657)))))))))
                  have hn429 : ¬ c1 (node p2318 (node p2657 (node p2657 (node p2657 p2657)))) (node (node p2318 (node p2657 (node p2657 (node p2657 p2657)))) (node (node p2318 (node p2657 (node p2657 (node p2657 p2657)))) (node p2318 (node p2657 (node p2657 (node p2657 p2657)))))) := by
                    intro h
                    obtain ⟨p2710, p2711, p2712, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn430 : ¬ c2 (node p2318 (node p2657 (node p2657 (node p2657 p2657)))) (node (node p2318 (node p2657 (node p2657 (node p2657 p2657)))) (node (node p2318 (node p2657 (node p2657 (node p2657 p2657)))) (node p2318 (node p2657 (node p2657 (node p2657 p2657)))))) := by
                    intro h
                    obtain ⟨p2713, p2714, p2715, p2716, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn431 : ¬ c3 (node p2318 (node p2657 (node p2657 (node p2657 p2657)))) (node (node p2318 (node p2657 (node p2657 (node p2657 p2657)))) (node (node p2318 (node p2657 (node p2657 (node p2657 p2657)))) (node p2318 (node p2657 (node p2657 (node p2657 p2657)))))) := by
                    intro h
                    obtain ⟨p2717, p2718, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn432 : ¬ c4 (node p2318 (node p2657 (node p2657 (node p2657 p2657)))) (node (node p2318 (node p2657 (node p2657 (node p2657 p2657)))) (node (node p2318 (node p2657 (node p2657 (node p2657 p2657)))) (node p2318 (node p2657 (node p2657 (node p2657 p2657)))))) := by
                    intro h
                    obtain ⟨p2719, p2720, p2721, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn433 : ¬ c5 (node p2318 (node p2657 (node p2657 (node p2657 p2657)))) (node (node p2318 (node p2657 (node p2657 (node p2657 p2657)))) (node (node p2318 (node p2657 (node p2657 (node p2657 p2657)))) (node p2318 (node p2657 (node p2657 (node p2657 p2657)))))) := by
                    intro h
                    obtain ⟨p2722, p2723, p2724, ea, eb⟩ := c5_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  rw [op_free hn429 hn430 hn431 hn432 hn433]
                  show v0 = (op p2318 (op v0 (node (node p2318 (node p2657 (node p2657 (node p2657 p2657)))) (node (node p2318 (node p2657 (node p2657 (node p2657 p2657)))) (node (node p2318 (node p2657 (node p2657 (node p2657 p2657)))) (node p2318 (node p2657 (node p2657 (node p2657 p2657)))))))))
                  have hn434 : ¬ c1 v0 (node (node p2318 (node p2657 (node p2657 (node p2657 p2657)))) (node (node p2318 (node p2657 (node p2657 (node p2657 p2657)))) (node (node p2318 (node p2657 (node p2657 (node p2657 p2657)))) (node p2318 (node p2657 (node p2657 (node p2657 p2657))))))) := by
                    intro h
                    obtain ⟨p2725, p2726, p2727, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn435 : ¬ c2 v0 (node (node p2318 (node p2657 (node p2657 (node p2657 p2657)))) (node (node p2318 (node p2657 (node p2657 (node p2657 p2657)))) (node (node p2318 (node p2657 (node p2657 (node p2657 p2657)))) (node p2318 (node p2657 (node p2657 (node p2657 p2657))))))) := by
                    intro h
                    obtain ⟨p2728, p2729, p2730, p2731, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn436 : ¬ c3 v0 (node (node p2318 (node p2657 (node p2657 (node p2657 p2657)))) (node (node p2318 (node p2657 (node p2657 (node p2657 p2657)))) (node (node p2318 (node p2657 (node p2657 (node p2657 p2657)))) (node p2318 (node p2657 (node p2657 (node p2657 p2657))))))) := by
                    intro h
                    obtain ⟨p2732, p2733, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn437 : ¬ c4 v0 (node (node p2318 (node p2657 (node p2657 (node p2657 p2657)))) (node (node p2318 (node p2657 (node p2657 (node p2657 p2657)))) (node (node p2318 (node p2657 (node p2657 (node p2657 p2657)))) (node p2318 (node p2657 (node p2657 (node p2657 p2657))))))) := by
                    intro h
                    obtain ⟨p2734, p2735, p2736, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn438 : ¬ c5 v0 (node (node p2318 (node p2657 (node p2657 (node p2657 p2657)))) (node (node p2318 (node p2657 (node p2657 (node p2657 p2657)))) (node (node p2318 (node p2657 (node p2657 (node p2657 p2657)))) (node p2318 (node p2657 (node p2657 (node p2657 p2657))))))) := by
                    intro h
                    obtain ⟨p2737, p2738, p2739, ea, eb⟩ := c5_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  rw [op_free hn434 hn435 hn436 hn437 hn438]
                  show v0 = (op p2318 (node v0 (node (node p2318 (node p2657 (node p2657 (node p2657 p2657)))) (node (node p2318 (node p2657 (node p2657 (node p2657 p2657)))) (node (node p2318 (node p2657 (node p2657 (node p2657 p2657)))) (node p2318 (node p2657 (node p2657 (node p2657 p2657)))))))))
                  have hn439 : ¬ c1 p2318 (node v0 (node (node p2318 (node p2657 (node p2657 (node p2657 p2657)))) (node (node p2318 (node p2657 (node p2657 (node p2657 p2657)))) (node (node p2318 (node p2657 (node p2657 (node p2657 p2657)))) (node p2318 (node p2657 (node p2657 (node p2657 p2657)))))))) := by
                    intro h
                    obtain ⟨p2740, p2741, p2742, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn440 : ¬ c2 p2318 (node v0 (node (node p2318 (node p2657 (node p2657 (node p2657 p2657)))) (node (node p2318 (node p2657 (node p2657 (node p2657 p2657)))) (node (node p2318 (node p2657 (node p2657 (node p2657 p2657)))) (node p2318 (node p2657 (node p2657 (node p2657 p2657)))))))) := by
                    intro h
                    obtain ⟨p2743, p2744, p2745, p2746, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  by_cases hm441 : c3 p2318 (node v0 (node (node p2318 (node p2657 (node p2657 (node p2657 p2657)))) (node (node p2318 (node p2657 (node p2657 (node p2657 p2657)))) (node (node p2318 (node p2657 (node p2657 (node p2657 p2657)))) (node p2318 (node p2657 (node p2657 (node p2657 p2657))))))))
                  · obtain ⟨p2747, p2748, ea441, eb441⟩ := c3_elim hm441
                    have e441_0 : p2318 = p2657 := by grind
                    subst e441_0
                    have e441_1 : p2318 = p2747 := by grind
                    subst e441_1
                    have e441_2 : v0 = p2748 := by grind
                    subst e441_2
                    rw [op_c3 hn439 hn440 hm441]
                    show v0 = v0
                    rfl
                  · have hn442 : ¬ c4 p2318 (node v0 (node (node p2318 (node p2657 (node p2657 (node p2657 p2657)))) (node (node p2318 (node p2657 (node p2657 (node p2657 p2657)))) (node (node p2318 (node p2657 (node p2657 (node p2657 p2657)))) (node p2318 (node p2657 (node p2657 (node p2657 p2657)))))))) := by
                      intro h
                      obtain ⟨p2769, p2770, p2771, ea, eb⟩ := c4_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      grind [sz]
                    have hy443 : c5 p2318 (node v0 (node (node p2318 (node p2657 (node p2657 (node p2657 p2657)))) (node (node p2318 (node p2657 (node p2657 (node p2657 p2657)))) (node (node p2318 (node p2657 (node p2657 (node p2657 p2657)))) (node p2318 (node p2657 (node p2657 (node p2657 p2657)))))))) := c5_intro p2318 v0 p2657
                    rw [op_c5 hn439 hn440 hm441 hn442 hy443]
                    show v0 = v0
                    rfl
                · by_cases hm444 : c5 p2320 (node p2318 p2319)
                  · obtain ⟨p2775, p2776, p2777, ea444, eb444⟩ := c5_elim hm444
                    have e444_0 : (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node p2320 (node p2777 (node p2777 (node p2777 p2777))))))) = p2319 := by grind
                    subst e444_0
                    have e444_1 : p2320 = p2775 := by grind
                    subst e444_1
                    have e444_2 : p2318 = p2776 := by grind
                    subst e444_2
                    rw [op_c5 hm340 hm366 hm392 hm418 hm444]
                    show v0 = (op p2318 (op v0 (op (node p2318 (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node p2320 (node p2777 (node p2777 (node p2777 p2777)))))))) (op (node p2318 (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node p2320 (node p2777 (node p2777 (node p2777 p2777)))))))) (op (node p2318 (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node p2320 (node p2777 (node p2777 (node p2777 p2777)))))))) (node p2318 (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node p2320 (node p2777 (node p2777 (node p2777 p2777)))))))))))))
                    have hn445 : ¬ c1 (node p2318 (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node p2320 (node p2777 (node p2777 (node p2777 p2777)))))))) (node p2318 (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node p2320 (node p2777 (node p2777 (node p2777 p2777)))))))) := by
                      intro h
                      obtain ⟨p2802, p2803, p2804, ea, eb⟩ := c1_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      grind [sz]
                    have hn446 : ¬ c2 (node p2318 (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node p2320 (node p2777 (node p2777 (node p2777 p2777)))))))) (node p2318 (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node p2320 (node p2777 (node p2777 (node p2777 p2777)))))))) := by
                      intro h
                      obtain ⟨p2805, p2806, p2807, p2808, ea, eb⟩ := c2_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      grind [sz]
                    have hn447 : ¬ c3 (node p2318 (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node p2320 (node p2777 (node p2777 (node p2777 p2777)))))))) (node p2318 (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node p2320 (node p2777 (node p2777 (node p2777 p2777)))))))) := by
                      intro h
                      obtain ⟨p2809, p2810, ea, eb⟩ := c3_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      grind [sz]
                    have hn448 : ¬ c4 (node p2318 (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node p2320 (node p2777 (node p2777 (node p2777 p2777)))))))) (node p2318 (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node p2320 (node p2777 (node p2777 (node p2777 p2777)))))))) := by
                      intro h
                      obtain ⟨p2811, p2812, p2813, ea, eb⟩ := c4_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      grind [sz]
                    have hn449 : ¬ c5 (node p2318 (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node p2320 (node p2777 (node p2777 (node p2777 p2777)))))))) (node p2318 (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node p2320 (node p2777 (node p2777 (node p2777 p2777)))))))) := by
                      intro h
                      obtain ⟨p2814, p2815, p2816, ea, eb⟩ := c5_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      grind [sz]
                    rw [op_free hn445 hn446 hn447 hn448 hn449]
                    show v0 = (op p2318 (op v0 (op (node p2318 (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node p2320 (node p2777 (node p2777 (node p2777 p2777)))))))) (op (node p2318 (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node p2320 (node p2777 (node p2777 (node p2777 p2777)))))))) (node (node p2318 (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node p2320 (node p2777 (node p2777 (node p2777 p2777)))))))) (node p2318 (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node p2320 (node p2777 (node p2777 (node p2777 p2777)))))))))))))
                    have hn450 : ¬ c1 (node p2318 (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node p2320 (node p2777 (node p2777 (node p2777 p2777)))))))) (node (node p2318 (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node p2320 (node p2777 (node p2777 (node p2777 p2777)))))))) (node p2318 (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node p2320 (node p2777 (node p2777 (node p2777 p2777))))))))) := by
                      intro h
                      obtain ⟨p2817, p2818, p2819, ea, eb⟩ := c1_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      grind [sz]
                    have hn451 : ¬ c2 (node p2318 (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node p2320 (node p2777 (node p2777 (node p2777 p2777)))))))) (node (node p2318 (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node p2320 (node p2777 (node p2777 (node p2777 p2777)))))))) (node p2318 (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node p2320 (node p2777 (node p2777 (node p2777 p2777))))))))) := by
                      intro h
                      obtain ⟨p2820, p2821, p2822, p2823, ea, eb⟩ := c2_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      grind [sz]
                    have hn452 : ¬ c3 (node p2318 (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node p2320 (node p2777 (node p2777 (node p2777 p2777)))))))) (node (node p2318 (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node p2320 (node p2777 (node p2777 (node p2777 p2777)))))))) (node p2318 (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node p2320 (node p2777 (node p2777 (node p2777 p2777))))))))) := by
                      intro h
                      obtain ⟨p2824, p2825, ea, eb⟩ := c3_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      grind [sz]
                    have hn453 : ¬ c4 (node p2318 (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node p2320 (node p2777 (node p2777 (node p2777 p2777)))))))) (node (node p2318 (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node p2320 (node p2777 (node p2777 (node p2777 p2777)))))))) (node p2318 (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node p2320 (node p2777 (node p2777 (node p2777 p2777))))))))) := by
                      intro h
                      obtain ⟨p2826, p2827, p2828, ea, eb⟩ := c4_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      grind [sz]
                    have hn454 : ¬ c5 (node p2318 (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node p2320 (node p2777 (node p2777 (node p2777 p2777)))))))) (node (node p2318 (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node p2320 (node p2777 (node p2777 (node p2777 p2777)))))))) (node p2318 (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node p2320 (node p2777 (node p2777 (node p2777 p2777))))))))) := by
                      intro h
                      obtain ⟨p2829, p2830, p2831, ea, eb⟩ := c5_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      grind [sz]
                    rw [op_free hn450 hn451 hn452 hn453 hn454]
                    show v0 = (op p2318 (op v0 (op (node p2318 (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node p2320 (node p2777 (node p2777 (node p2777 p2777)))))))) (node (node p2318 (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node p2320 (node p2777 (node p2777 (node p2777 p2777)))))))) (node (node p2318 (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node p2320 (node p2777 (node p2777 (node p2777 p2777)))))))) (node p2318 (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node p2320 (node p2777 (node p2777 (node p2777 p2777)))))))))))))
                    have hn455 : ¬ c1 (node p2318 (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node p2320 (node p2777 (node p2777 (node p2777 p2777)))))))) (node (node p2318 (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node p2320 (node p2777 (node p2777 (node p2777 p2777)))))))) (node (node p2318 (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node p2320 (node p2777 (node p2777 (node p2777 p2777)))))))) (node p2318 (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node p2320 (node p2777 (node p2777 (node p2777 p2777)))))))))) := by
                      intro h
                      obtain ⟨p2832, p2833, p2834, ea, eb⟩ := c1_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      grind [sz]
                    have hn456 : ¬ c2 (node p2318 (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node p2320 (node p2777 (node p2777 (node p2777 p2777)))))))) (node (node p2318 (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node p2320 (node p2777 (node p2777 (node p2777 p2777)))))))) (node (node p2318 (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node p2320 (node p2777 (node p2777 (node p2777 p2777)))))))) (node p2318 (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node p2320 (node p2777 (node p2777 (node p2777 p2777)))))))))) := by
                      intro h
                      obtain ⟨p2835, p2836, p2837, p2838, ea, eb⟩ := c2_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      grind [sz]
                    have hn457 : ¬ c3 (node p2318 (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node p2320 (node p2777 (node p2777 (node p2777 p2777)))))))) (node (node p2318 (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node p2320 (node p2777 (node p2777 (node p2777 p2777)))))))) (node (node p2318 (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node p2320 (node p2777 (node p2777 (node p2777 p2777)))))))) (node p2318 (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node p2320 (node p2777 (node p2777 (node p2777 p2777)))))))))) := by
                      intro h
                      obtain ⟨p2839, p2840, ea, eb⟩ := c3_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      grind [sz]
                    have hn458 : ¬ c4 (node p2318 (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node p2320 (node p2777 (node p2777 (node p2777 p2777)))))))) (node (node p2318 (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node p2320 (node p2777 (node p2777 (node p2777 p2777)))))))) (node (node p2318 (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node p2320 (node p2777 (node p2777 (node p2777 p2777)))))))) (node p2318 (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node p2320 (node p2777 (node p2777 (node p2777 p2777)))))))))) := by
                      intro h
                      obtain ⟨p2841, p2842, p2843, ea, eb⟩ := c4_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      grind [sz]
                    have hn459 : ¬ c5 (node p2318 (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node p2320 (node p2777 (node p2777 (node p2777 p2777)))))))) (node (node p2318 (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node p2320 (node p2777 (node p2777 (node p2777 p2777)))))))) (node (node p2318 (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node p2320 (node p2777 (node p2777 (node p2777 p2777)))))))) (node p2318 (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node p2320 (node p2777 (node p2777 (node p2777 p2777)))))))))) := by
                      intro h
                      obtain ⟨p2844, p2845, p2846, ea, eb⟩ := c5_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      grind [sz]
                    rw [op_free hn455 hn456 hn457 hn458 hn459]
                    show v0 = (op p2318 (op v0 (node (node p2318 (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node p2320 (node p2777 (node p2777 (node p2777 p2777)))))))) (node (node p2318 (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node p2320 (node p2777 (node p2777 (node p2777 p2777)))))))) (node (node p2318 (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node p2320 (node p2777 (node p2777 (node p2777 p2777)))))))) (node p2318 (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node p2320 (node p2777 (node p2777 (node p2777 p2777)))))))))))))
                    have hn460 : ¬ c1 v0 (node (node p2318 (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node p2320 (node p2777 (node p2777 (node p2777 p2777)))))))) (node (node p2318 (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node p2320 (node p2777 (node p2777 (node p2777 p2777)))))))) (node (node p2318 (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node p2320 (node p2777 (node p2777 (node p2777 p2777)))))))) (node p2318 (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node p2320 (node p2777 (node p2777 (node p2777 p2777))))))))))) := by
                      intro h
                      obtain ⟨p2847, p2848, p2849, ea, eb⟩ := c1_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      grind [sz]
                    have hn461 : ¬ c2 v0 (node (node p2318 (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node p2320 (node p2777 (node p2777 (node p2777 p2777)))))))) (node (node p2318 (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node p2320 (node p2777 (node p2777 (node p2777 p2777)))))))) (node (node p2318 (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node p2320 (node p2777 (node p2777 (node p2777 p2777)))))))) (node p2318 (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node p2320 (node p2777 (node p2777 (node p2777 p2777))))))))))) := by
                      intro h
                      obtain ⟨p2850, p2851, p2852, p2853, ea, eb⟩ := c2_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      grind [sz]
                    have hn462 : ¬ c3 v0 (node (node p2318 (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node p2320 (node p2777 (node p2777 (node p2777 p2777)))))))) (node (node p2318 (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node p2320 (node p2777 (node p2777 (node p2777 p2777)))))))) (node (node p2318 (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node p2320 (node p2777 (node p2777 (node p2777 p2777)))))))) (node p2318 (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node p2320 (node p2777 (node p2777 (node p2777 p2777))))))))))) := by
                      intro h
                      obtain ⟨p2854, p2855, ea, eb⟩ := c3_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      grind [sz]
                    have hn463 : ¬ c4 v0 (node (node p2318 (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node p2320 (node p2777 (node p2777 (node p2777 p2777)))))))) (node (node p2318 (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node p2320 (node p2777 (node p2777 (node p2777 p2777)))))))) (node (node p2318 (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node p2320 (node p2777 (node p2777 (node p2777 p2777)))))))) (node p2318 (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node p2320 (node p2777 (node p2777 (node p2777 p2777))))))))))) := by
                      intro h
                      obtain ⟨p2856, p2857, p2858, ea, eb⟩ := c4_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      grind [sz]
                    have hn464 : ¬ c5 v0 (node (node p2318 (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node p2320 (node p2777 (node p2777 (node p2777 p2777)))))))) (node (node p2318 (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node p2320 (node p2777 (node p2777 (node p2777 p2777)))))))) (node (node p2318 (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node p2320 (node p2777 (node p2777 (node p2777 p2777)))))))) (node p2318 (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node p2320 (node p2777 (node p2777 (node p2777 p2777))))))))))) := by
                      intro h
                      obtain ⟨p2859, p2860, p2861, ea, eb⟩ := c5_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      grind [sz]
                    rw [op_free hn460 hn461 hn462 hn463 hn464]
                    show v0 = (op p2318 (node v0 (node (node p2318 (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node p2320 (node p2777 (node p2777 (node p2777 p2777)))))))) (node (node p2318 (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node p2320 (node p2777 (node p2777 (node p2777 p2777)))))))) (node (node p2318 (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node p2320 (node p2777 (node p2777 (node p2777 p2777)))))))) (node p2318 (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node p2320 (node p2777 (node p2777 (node p2777 p2777)))))))))))))
                    have hn465 : ¬ c1 p2318 (node v0 (node (node p2318 (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node p2320 (node p2777 (node p2777 (node p2777 p2777)))))))) (node (node p2318 (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node p2320 (node p2777 (node p2777 (node p2777 p2777)))))))) (node (node p2318 (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node p2320 (node p2777 (node p2777 (node p2777 p2777)))))))) (node p2318 (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node p2320 (node p2777 (node p2777 (node p2777 p2777)))))))))))) := by
                      intro h
                      obtain ⟨p2862, p2863, p2864, ea, eb⟩ := c1_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      grind [sz]
                    have hn466 : ¬ c2 p2318 (node v0 (node (node p2318 (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node p2320 (node p2777 (node p2777 (node p2777 p2777)))))))) (node (node p2318 (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node p2320 (node p2777 (node p2777 (node p2777 p2777)))))))) (node (node p2318 (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node p2320 (node p2777 (node p2777 (node p2777 p2777)))))))) (node p2318 (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node p2320 (node p2777 (node p2777 (node p2777 p2777)))))))))))) := by
                      intro h
                      obtain ⟨p2865, p2866, p2867, p2868, ea, eb⟩ := c2_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      grind [sz]
                    by_cases hm467 : c3 p2318 (node v0 (node (node p2318 (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node p2320 (node p2777 (node p2777 (node p2777 p2777)))))))) (node (node p2318 (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node p2320 (node p2777 (node p2777 (node p2777 p2777)))))))) (node (node p2318 (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node p2320 (node p2777 (node p2777 (node p2777 p2777)))))))) (node p2318 (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node p2320 (node p2777 (node p2777 (node p2777 p2777))))))))))))
                    · obtain ⟨p2869, p2870, ea467, eb467⟩ := c3_elim hm467
                      have e467_0 : (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) = p2318 := by grind
                      subst e467_0
                      have e467_1 : (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) = p2869 := by grind
                      subst e467_1
                      have e467_2 : v0 = p2870 := by grind
                      subst e467_2
                      rw [op_c3 hn465 hn466 hm467]
                      show v0 = v0
                      rfl
                    · have hn468 : ¬ c4 p2318 (node v0 (node (node p2318 (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node p2320 (node p2777 (node p2777 (node p2777 p2777)))))))) (node (node p2318 (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node p2320 (node p2777 (node p2777 (node p2777 p2777)))))))) (node (node p2318 (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node p2320 (node p2777 (node p2777 (node p2777 p2777)))))))) (node p2318 (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node p2320 (node p2777 (node p2777 (node p2777 p2777)))))))))))) := by
                        intro h
                        obtain ⟨p2894, p2895, p2896, ea, eb⟩ := c4_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        grind [sz]
                      have hy469 : c5 p2318 (node v0 (node (node p2318 (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node p2320 (node p2777 (node p2777 (node p2777 p2777)))))))) (node (node p2318 (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node p2320 (node p2777 (node p2777 (node p2777 p2777)))))))) (node (node p2318 (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node p2320 (node p2777 (node p2777 (node p2777 p2777)))))))) (node p2318 (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node (node p2320 (node p2777 (node p2777 (node p2777 p2777)))) (node p2320 (node p2777 (node p2777 (node p2777 p2777)))))))))))) := c5_intro p2318 v0 (node p2320 (node p2777 (node p2777 (node p2777 p2777))))
                      rw [op_c5 hn465 hn466 hm467 hn468 hy469]
                      show v0 = v0
                      rfl
                  · rw [op_free hm340 hm366 hm392 hm418 hm444]
                    show v0 = (op (node p2320 (node p2318 p2319)) (op v0 (op (node p2318 p2319) (op (node p2318 p2319) (op (node p2318 p2319) (node p2318 p2319))))))
                    have hn470 : ¬ c1 (node p2318 p2319) (node p2318 p2319) := by
                      intro h
                      obtain ⟨p2900, p2901, p2902, ea, eb⟩ := c1_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      grind [sz]
                    have hn471 : ¬ c2 (node p2318 p2319) (node p2318 p2319) := by
                      intro h
                      obtain ⟨p2903, p2904, p2905, p2906, ea, eb⟩ := c2_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      grind [sz]
                    have hn472 : ¬ c3 (node p2318 p2319) (node p2318 p2319) := by
                      intro h
                      obtain ⟨p2907, p2908, ea, eb⟩ := c3_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      grind [sz]
                    have hn473 : ¬ c4 (node p2318 p2319) (node p2318 p2319) := by
                      intro h
                      obtain ⟨p2909, p2910, p2911, ea, eb⟩ := c4_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      grind [sz]
                    have hn474 : ¬ c5 (node p2318 p2319) (node p2318 p2319) := by
                      intro h
                      obtain ⟨p2912, p2913, p2914, ea, eb⟩ := c5_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      grind [sz]
                    rw [op_free hn470 hn471 hn472 hn473 hn474]
                    show v0 = (op (node p2320 (node p2318 p2319)) (op v0 (op (node p2318 p2319) (op (node p2318 p2319) (node (node p2318 p2319) (node p2318 p2319))))))
                    have hn475 : ¬ c1 (node p2318 p2319) (node (node p2318 p2319) (node p2318 p2319)) := by
                      intro h
                      obtain ⟨p2915, p2916, p2917, ea, eb⟩ := c1_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      grind [sz]
                    have hn476 : ¬ c2 (node p2318 p2319) (node (node p2318 p2319) (node p2318 p2319)) := by
                      intro h
                      obtain ⟨p2918, p2919, p2920, p2921, ea, eb⟩ := c2_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      grind [sz]
                    have hn477 : ¬ c3 (node p2318 p2319) (node (node p2318 p2319) (node p2318 p2319)) := by
                      intro h
                      obtain ⟨p2922, p2923, ea, eb⟩ := c3_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      grind [sz]
                    have hn478 : ¬ c4 (node p2318 p2319) (node (node p2318 p2319) (node p2318 p2319)) := by
                      intro h
                      obtain ⟨p2924, p2925, p2926, ea, eb⟩ := c4_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      grind [sz]
                    have hn479 : ¬ c5 (node p2318 p2319) (node (node p2318 p2319) (node p2318 p2319)) := by
                      intro h
                      obtain ⟨p2927, p2928, p2929, ea, eb⟩ := c5_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      grind [sz]
                    rw [op_free hn475 hn476 hn477 hn478 hn479]
                    show v0 = (op (node p2320 (node p2318 p2319)) (op v0 (op (node p2318 p2319) (node (node p2318 p2319) (node (node p2318 p2319) (node p2318 p2319))))))
                    have hn480 : ¬ c1 (node p2318 p2319) (node (node p2318 p2319) (node (node p2318 p2319) (node p2318 p2319))) := by
                      intro h
                      obtain ⟨p2930, p2931, p2932, ea, eb⟩ := c1_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      grind [sz]
                    have hn481 : ¬ c2 (node p2318 p2319) (node (node p2318 p2319) (node (node p2318 p2319) (node p2318 p2319))) := by
                      intro h
                      obtain ⟨p2933, p2934, p2935, p2936, ea, eb⟩ := c2_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      grind [sz]
                    have hn482 : ¬ c3 (node p2318 p2319) (node (node p2318 p2319) (node (node p2318 p2319) (node p2318 p2319))) := by
                      intro h
                      obtain ⟨p2937, p2938, ea, eb⟩ := c3_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      grind [sz]
                    have hn483 : ¬ c4 (node p2318 p2319) (node (node p2318 p2319) (node (node p2318 p2319) (node p2318 p2319))) := by
                      intro h
                      obtain ⟨p2939, p2940, p2941, ea, eb⟩ := c4_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      grind [sz]
                    have hn484 : ¬ c5 (node p2318 p2319) (node (node p2318 p2319) (node (node p2318 p2319) (node p2318 p2319))) := by
                      intro h
                      obtain ⟨p2942, p2943, p2944, ea, eb⟩ := c5_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      grind [sz]
                    rw [op_free hn480 hn481 hn482 hn483 hn484]
                    show v0 = (op (node p2320 (node p2318 p2319)) (op v0 (node (node p2318 p2319) (node (node p2318 p2319) (node (node p2318 p2319) (node p2318 p2319))))))
                    have hn485 : ¬ c1 v0 (node (node p2318 p2319) (node (node p2318 p2319) (node (node p2318 p2319) (node p2318 p2319)))) := by
                      intro h
                      obtain ⟨p2945, p2946, p2947, ea, eb⟩ := c1_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      grind [sz]
                    have hn486 : ¬ c2 v0 (node (node p2318 p2319) (node (node p2318 p2319) (node (node p2318 p2319) (node p2318 p2319)))) := by
                      intro h
                      obtain ⟨p2948, p2949, p2950, p2951, ea, eb⟩ := c2_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      grind [sz]
                    have hn487 : ¬ c3 v0 (node (node p2318 p2319) (node (node p2318 p2319) (node (node p2318 p2319) (node p2318 p2319)))) := by
                      intro h
                      obtain ⟨p2952, p2953, ea, eb⟩ := c3_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      grind [sz]
                    have hn488 : ¬ c4 v0 (node (node p2318 p2319) (node (node p2318 p2319) (node (node p2318 p2319) (node p2318 p2319)))) := by
                      intro h
                      obtain ⟨p2954, p2955, p2956, ea, eb⟩ := c4_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      grind [sz]
                    have hn489 : ¬ c5 v0 (node (node p2318 p2319) (node (node p2318 p2319) (node (node p2318 p2319) (node p2318 p2319)))) := by
                      intro h
                      obtain ⟨p2957, p2958, p2959, ea, eb⟩ := c5_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      grind [sz]
                    rw [op_free hn485 hn486 hn487 hn488 hn489]
                    show v0 = (op (node p2320 (node p2318 p2319)) (node v0 (node (node p2318 p2319) (node (node p2318 p2319) (node (node p2318 p2319) (node p2318 p2319))))))
                    by_cases hm490 : c1 (node p2320 (node p2318 p2319)) (node v0 (node (node p2318 p2319) (node (node p2318 p2319) (node (node p2318 p2319) (node p2318 p2319)))))
                    · obtain ⟨p2960, p2961, p2962, ea490, eb490⟩ := c1_elim hm490
                      have e490_0 : (node (node p2318 p2319) p2961) = p2320 := by grind
                      subst e490_0
                      have e490_1 : (node p2318 p2319) = p2960 := by grind
                      subst e490_1
                      have e490_2 : v0 = p2962 := by grind
                      subst e490_2
                      rw [op_c1 hm490]
                      show v0 = v0
                      rfl
                    · have hn491 : ¬ c2 (node p2320 (node p2318 p2319)) (node v0 (node (node p2318 p2319) (node (node p2318 p2319) (node (node p2318 p2319) (node p2318 p2319))))) := by
                        intro h
                        obtain ⟨p2990, p2991, p2992, p2993, ea, eb⟩ := c2_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        have w := c1_intro p2319 p2992 p2320
                        grind [sz]
                      have hn492 : ¬ c3 (node p2320 (node p2318 p2319)) (node v0 (node (node p2318 p2319) (node (node p2318 p2319) (node (node p2318 p2319) (node p2318 p2319))))) := by
                        intro h
                        obtain ⟨p2997, p2998, ea, eb⟩ := c3_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        grind [sz]
                      have hy493 : c4 (node p2320 (node p2318 p2319)) (node v0 (node (node p2318 p2319) (node (node p2318 p2319) (node (node p2318 p2319) (node p2318 p2319))))) := c4_intro p2320 (node p2318 p2319) v0
                      rw [op_c4 hm490 hn491 hn492 hy493]
                      show v0 = v0
                      rfl
        · by_cases hm494 : c5 v1 v2
          · obtain ⟨p3002, p3003, p3004, ea494, eb494⟩ := c5_elim hm494
            have e494_0 : (node p3003 (node (node v1 (node p3004 (node p3004 (node p3004 p3004)))) (node (node v1 (node p3004 (node p3004 (node p3004 p3004)))) (node (node v1 (node p3004 (node p3004 (node p3004 p3004)))) (node v1 (node p3004 (node p3004 (node p3004 p3004)))))))) = v2 := by grind
            subst e494_0
            have e494_1 : v1 = p3002 := by grind
            subst e494_1
            rw [op_c5 hm1 hm154 hm184 hm339 hm494]
            show v0 = (op (op p3003 v1) (op v0 (op v1 (op v1 (op v1 v1)))))
            by_cases hm495 : c1 p3003 v1
            · obtain ⟨p3020, p3021, p3022, ea495, eb495⟩ := c1_elim hm495
              have e495_0 : (node p3022 (node p3020 (node p3020 (node p3020 p3020)))) = v1 := by grind
              subst e495_0
              have e495_1 : (node (node p3020 p3021) p3020) = p3003 := by grind
              subst e495_1
              rw [op_c1 hm495]
              show v0 = (op p3022 (op v0 (op (node p3022 (node p3020 (node p3020 (node p3020 p3020)))) (op (node p3022 (node p3020 (node p3020 (node p3020 p3020)))) (op (node p3022 (node p3020 (node p3020 (node p3020 p3020)))) (node p3022 (node p3020 (node p3020 (node p3020 p3020)))))))))
              have hn496 : ¬ c1 (node p3022 (node p3020 (node p3020 (node p3020 p3020)))) (node p3022 (node p3020 (node p3020 (node p3020 p3020)))) := by
                intro h
                obtain ⟨p3038, p3039, p3040, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn497 : ¬ c2 (node p3022 (node p3020 (node p3020 (node p3020 p3020)))) (node p3022 (node p3020 (node p3020 (node p3020 p3020)))) := by
                intro h
                obtain ⟨p3041, p3042, p3043, p3044, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn498 : ¬ c3 (node p3022 (node p3020 (node p3020 (node p3020 p3020)))) (node p3022 (node p3020 (node p3020 (node p3020 p3020)))) := by
                intro h
                obtain ⟨p3045, p3046, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn499 : ¬ c4 (node p3022 (node p3020 (node p3020 (node p3020 p3020)))) (node p3022 (node p3020 (node p3020 (node p3020 p3020)))) := by
                intro h
                obtain ⟨p3047, p3048, p3049, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn500 : ¬ c5 (node p3022 (node p3020 (node p3020 (node p3020 p3020)))) (node p3022 (node p3020 (node p3020 (node p3020 p3020)))) := by
                intro h
                obtain ⟨p3050, p3051, p3052, ea, eb⟩ := c5_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              rw [op_free hn496 hn497 hn498 hn499 hn500]
              show v0 = (op p3022 (op v0 (op (node p3022 (node p3020 (node p3020 (node p3020 p3020)))) (op (node p3022 (node p3020 (node p3020 (node p3020 p3020)))) (node (node p3022 (node p3020 (node p3020 (node p3020 p3020)))) (node p3022 (node p3020 (node p3020 (node p3020 p3020)))))))))
              have hn501 : ¬ c1 (node p3022 (node p3020 (node p3020 (node p3020 p3020)))) (node (node p3022 (node p3020 (node p3020 (node p3020 p3020)))) (node p3022 (node p3020 (node p3020 (node p3020 p3020))))) := by
                intro h
                obtain ⟨p3053, p3054, p3055, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn502 : ¬ c2 (node p3022 (node p3020 (node p3020 (node p3020 p3020)))) (node (node p3022 (node p3020 (node p3020 (node p3020 p3020)))) (node p3022 (node p3020 (node p3020 (node p3020 p3020))))) := by
                intro h
                obtain ⟨p3056, p3057, p3058, p3059, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn503 : ¬ c3 (node p3022 (node p3020 (node p3020 (node p3020 p3020)))) (node (node p3022 (node p3020 (node p3020 (node p3020 p3020)))) (node p3022 (node p3020 (node p3020 (node p3020 p3020))))) := by
                intro h
                obtain ⟨p3060, p3061, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn504 : ¬ c4 (node p3022 (node p3020 (node p3020 (node p3020 p3020)))) (node (node p3022 (node p3020 (node p3020 (node p3020 p3020)))) (node p3022 (node p3020 (node p3020 (node p3020 p3020))))) := by
                intro h
                obtain ⟨p3062, p3063, p3064, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn505 : ¬ c5 (node p3022 (node p3020 (node p3020 (node p3020 p3020)))) (node (node p3022 (node p3020 (node p3020 (node p3020 p3020)))) (node p3022 (node p3020 (node p3020 (node p3020 p3020))))) := by
                intro h
                obtain ⟨p3065, p3066, p3067, ea, eb⟩ := c5_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              rw [op_free hn501 hn502 hn503 hn504 hn505]
              show v0 = (op p3022 (op v0 (op (node p3022 (node p3020 (node p3020 (node p3020 p3020)))) (node (node p3022 (node p3020 (node p3020 (node p3020 p3020)))) (node (node p3022 (node p3020 (node p3020 (node p3020 p3020)))) (node p3022 (node p3020 (node p3020 (node p3020 p3020)))))))))
              have hn506 : ¬ c1 (node p3022 (node p3020 (node p3020 (node p3020 p3020)))) (node (node p3022 (node p3020 (node p3020 (node p3020 p3020)))) (node (node p3022 (node p3020 (node p3020 (node p3020 p3020)))) (node p3022 (node p3020 (node p3020 (node p3020 p3020)))))) := by
                intro h
                obtain ⟨p3068, p3069, p3070, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn507 : ¬ c2 (node p3022 (node p3020 (node p3020 (node p3020 p3020)))) (node (node p3022 (node p3020 (node p3020 (node p3020 p3020)))) (node (node p3022 (node p3020 (node p3020 (node p3020 p3020)))) (node p3022 (node p3020 (node p3020 (node p3020 p3020)))))) := by
                intro h
                obtain ⟨p3071, p3072, p3073, p3074, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn508 : ¬ c3 (node p3022 (node p3020 (node p3020 (node p3020 p3020)))) (node (node p3022 (node p3020 (node p3020 (node p3020 p3020)))) (node (node p3022 (node p3020 (node p3020 (node p3020 p3020)))) (node p3022 (node p3020 (node p3020 (node p3020 p3020)))))) := by
                intro h
                obtain ⟨p3075, p3076, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn509 : ¬ c4 (node p3022 (node p3020 (node p3020 (node p3020 p3020)))) (node (node p3022 (node p3020 (node p3020 (node p3020 p3020)))) (node (node p3022 (node p3020 (node p3020 (node p3020 p3020)))) (node p3022 (node p3020 (node p3020 (node p3020 p3020)))))) := by
                intro h
                obtain ⟨p3077, p3078, p3079, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn510 : ¬ c5 (node p3022 (node p3020 (node p3020 (node p3020 p3020)))) (node (node p3022 (node p3020 (node p3020 (node p3020 p3020)))) (node (node p3022 (node p3020 (node p3020 (node p3020 p3020)))) (node p3022 (node p3020 (node p3020 (node p3020 p3020)))))) := by
                intro h
                obtain ⟨p3080, p3081, p3082, ea, eb⟩ := c5_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              rw [op_free hn506 hn507 hn508 hn509 hn510]
              show v0 = (op p3022 (op v0 (node (node p3022 (node p3020 (node p3020 (node p3020 p3020)))) (node (node p3022 (node p3020 (node p3020 (node p3020 p3020)))) (node (node p3022 (node p3020 (node p3020 (node p3020 p3020)))) (node p3022 (node p3020 (node p3020 (node p3020 p3020)))))))))
              have hn511 : ¬ c1 v0 (node (node p3022 (node p3020 (node p3020 (node p3020 p3020)))) (node (node p3022 (node p3020 (node p3020 (node p3020 p3020)))) (node (node p3022 (node p3020 (node p3020 (node p3020 p3020)))) (node p3022 (node p3020 (node p3020 (node p3020 p3020))))))) := by
                intro h
                obtain ⟨p3083, p3084, p3085, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn512 : ¬ c2 v0 (node (node p3022 (node p3020 (node p3020 (node p3020 p3020)))) (node (node p3022 (node p3020 (node p3020 (node p3020 p3020)))) (node (node p3022 (node p3020 (node p3020 (node p3020 p3020)))) (node p3022 (node p3020 (node p3020 (node p3020 p3020))))))) := by
                intro h
                obtain ⟨p3086, p3087, p3088, p3089, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn513 : ¬ c3 v0 (node (node p3022 (node p3020 (node p3020 (node p3020 p3020)))) (node (node p3022 (node p3020 (node p3020 (node p3020 p3020)))) (node (node p3022 (node p3020 (node p3020 (node p3020 p3020)))) (node p3022 (node p3020 (node p3020 (node p3020 p3020))))))) := by
                intro h
                obtain ⟨p3090, p3091, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn514 : ¬ c4 v0 (node (node p3022 (node p3020 (node p3020 (node p3020 p3020)))) (node (node p3022 (node p3020 (node p3020 (node p3020 p3020)))) (node (node p3022 (node p3020 (node p3020 (node p3020 p3020)))) (node p3022 (node p3020 (node p3020 (node p3020 p3020))))))) := by
                intro h
                obtain ⟨p3092, p3093, p3094, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn515 : ¬ c5 v0 (node (node p3022 (node p3020 (node p3020 (node p3020 p3020)))) (node (node p3022 (node p3020 (node p3020 (node p3020 p3020)))) (node (node p3022 (node p3020 (node p3020 (node p3020 p3020)))) (node p3022 (node p3020 (node p3020 (node p3020 p3020))))))) := by
                intro h
                obtain ⟨p3095, p3096, p3097, ea, eb⟩ := c5_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              rw [op_free hn511 hn512 hn513 hn514 hn515]
              show v0 = (op p3022 (node v0 (node (node p3022 (node p3020 (node p3020 (node p3020 p3020)))) (node (node p3022 (node p3020 (node p3020 (node p3020 p3020)))) (node (node p3022 (node p3020 (node p3020 (node p3020 p3020)))) (node p3022 (node p3020 (node p3020 (node p3020 p3020)))))))))
              have hn516 : ¬ c1 p3022 (node v0 (node (node p3022 (node p3020 (node p3020 (node p3020 p3020)))) (node (node p3022 (node p3020 (node p3020 (node p3020 p3020)))) (node (node p3022 (node p3020 (node p3020 (node p3020 p3020)))) (node p3022 (node p3020 (node p3020 (node p3020 p3020)))))))) := by
                intro h
                obtain ⟨p3098, p3099, p3100, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn517 : ¬ c2 p3022 (node v0 (node (node p3022 (node p3020 (node p3020 (node p3020 p3020)))) (node (node p3022 (node p3020 (node p3020 (node p3020 p3020)))) (node (node p3022 (node p3020 (node p3020 (node p3020 p3020)))) (node p3022 (node p3020 (node p3020 (node p3020 p3020)))))))) := by
                intro h
                obtain ⟨p3101, p3102, p3103, p3104, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              by_cases hm518 : c3 p3022 (node v0 (node (node p3022 (node p3020 (node p3020 (node p3020 p3020)))) (node (node p3022 (node p3020 (node p3020 (node p3020 p3020)))) (node (node p3022 (node p3020 (node p3020 (node p3020 p3020)))) (node p3022 (node p3020 (node p3020 (node p3020 p3020))))))))
              · obtain ⟨p3105, p3106, ea518, eb518⟩ := c3_elim hm518
                have e518_0 : p3022 = p3020 := by grind
                subst e518_0
                have e518_1 : p3022 = p3105 := by grind
                subst e518_1
                have e518_2 : v0 = p3106 := by grind
                subst e518_2
                rw [op_c3 hn516 hn517 hm518]
                show v0 = v0
                rfl
              · have hn519 : ¬ c4 p3022 (node v0 (node (node p3022 (node p3020 (node p3020 (node p3020 p3020)))) (node (node p3022 (node p3020 (node p3020 (node p3020 p3020)))) (node (node p3022 (node p3020 (node p3020 (node p3020 p3020)))) (node p3022 (node p3020 (node p3020 (node p3020 p3020)))))))) := by
                  intro h
                  obtain ⟨p3121, p3122, p3123, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hy520 : c5 p3022 (node v0 (node (node p3022 (node p3020 (node p3020 (node p3020 p3020)))) (node (node p3022 (node p3020 (node p3020 (node p3020 p3020)))) (node (node p3022 (node p3020 (node p3020 (node p3020 p3020)))) (node p3022 (node p3020 (node p3020 (node p3020 p3020)))))))) := c5_intro p3022 v0 p3020
                rw [op_c5 hn516 hn517 hm518 hn519 hy520]
                show v0 = v0
                rfl
            · by_cases hm521 : c2 p3003 v1
              · obtain ⟨p3127, p3128, p3129, p3130, ea521, eb521⟩ := c2_elim hm521
                have e521_0 : (node p3130 (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node p3128 p3129) p3128))))) = v1 := by grind
                subst e521_0
                have e521_1 : (node p3127 (node (node p3128 p3129) p3128)) = p3003 := by grind
                subst e521_1
                rw [op_c2 hm495 hm521]
                show v0 = (op p3130 (op v0 (op (node p3130 (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node p3128 p3129) p3128))))) (op (node p3130 (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node p3128 p3129) p3128))))) (op (node p3130 (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node p3128 p3129) p3128))))) (node p3130 (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node p3128 p3129) p3128))))))))))
                have hn522 : ¬ c1 (node p3130 (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node p3128 p3129) p3128))))) (node p3130 (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node p3128 p3129) p3128))))) := by
                  intro h
                  obtain ⟨p3150, p3151, p3152, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn523 : ¬ c2 (node p3130 (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node p3128 p3129) p3128))))) (node p3130 (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node p3128 p3129) p3128))))) := by
                  intro h
                  obtain ⟨p3153, p3154, p3155, p3156, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn524 : ¬ c3 (node p3130 (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node p3128 p3129) p3128))))) (node p3130 (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node p3128 p3129) p3128))))) := by
                  intro h
                  obtain ⟨p3157, p3158, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn525 : ¬ c4 (node p3130 (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node p3128 p3129) p3128))))) (node p3130 (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node p3128 p3129) p3128))))) := by
                  intro h
                  obtain ⟨p3159, p3160, p3161, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn526 : ¬ c5 (node p3130 (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node p3128 p3129) p3128))))) (node p3130 (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node p3128 p3129) p3128))))) := by
                  intro h
                  obtain ⟨p3162, p3163, p3164, ea, eb⟩ := c5_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                rw [op_free hn522 hn523 hn524 hn525 hn526]
                show v0 = (op p3130 (op v0 (op (node p3130 (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node p3128 p3129) p3128))))) (op (node p3130 (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node p3128 p3129) p3128))))) (node (node p3130 (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node p3128 p3129) p3128))))) (node p3130 (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node p3128 p3129) p3128))))))))))
                have hn527 : ¬ c1 (node p3130 (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node p3128 p3129) p3128))))) (node (node p3130 (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node p3128 p3129) p3128))))) (node p3130 (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node p3128 p3129) p3128)))))) := by
                  intro h
                  obtain ⟨p3165, p3166, p3167, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn528 : ¬ c2 (node p3130 (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node p3128 p3129) p3128))))) (node (node p3130 (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node p3128 p3129) p3128))))) (node p3130 (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node p3128 p3129) p3128)))))) := by
                  intro h
                  obtain ⟨p3168, p3169, p3170, p3171, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn529 : ¬ c3 (node p3130 (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node p3128 p3129) p3128))))) (node (node p3130 (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node p3128 p3129) p3128))))) (node p3130 (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node p3128 p3129) p3128)))))) := by
                  intro h
                  obtain ⟨p3172, p3173, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn530 : ¬ c4 (node p3130 (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node p3128 p3129) p3128))))) (node (node p3130 (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node p3128 p3129) p3128))))) (node p3130 (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node p3128 p3129) p3128)))))) := by
                  intro h
                  obtain ⟨p3174, p3175, p3176, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn531 : ¬ c5 (node p3130 (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node p3128 p3129) p3128))))) (node (node p3130 (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node p3128 p3129) p3128))))) (node p3130 (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node p3128 p3129) p3128)))))) := by
                  intro h
                  obtain ⟨p3177, p3178, p3179, ea, eb⟩ := c5_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                rw [op_free hn527 hn528 hn529 hn530 hn531]
                show v0 = (op p3130 (op v0 (op (node p3130 (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node p3128 p3129) p3128))))) (node (node p3130 (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node p3128 p3129) p3128))))) (node (node p3130 (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node p3128 p3129) p3128))))) (node p3130 (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node p3128 p3129) p3128))))))))))
                have hn532 : ¬ c1 (node p3130 (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node p3128 p3129) p3128))))) (node (node p3130 (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node p3128 p3129) p3128))))) (node (node p3130 (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node p3128 p3129) p3128))))) (node p3130 (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node p3128 p3129) p3128))))))) := by
                  intro h
                  obtain ⟨p3180, p3181, p3182, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn533 : ¬ c2 (node p3130 (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node p3128 p3129) p3128))))) (node (node p3130 (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node p3128 p3129) p3128))))) (node (node p3130 (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node p3128 p3129) p3128))))) (node p3130 (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node p3128 p3129) p3128))))))) := by
                  intro h
                  obtain ⟨p3183, p3184, p3185, p3186, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn534 : ¬ c3 (node p3130 (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node p3128 p3129) p3128))))) (node (node p3130 (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node p3128 p3129) p3128))))) (node (node p3130 (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node p3128 p3129) p3128))))) (node p3130 (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node p3128 p3129) p3128))))))) := by
                  intro h
                  obtain ⟨p3187, p3188, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn535 : ¬ c4 (node p3130 (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node p3128 p3129) p3128))))) (node (node p3130 (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node p3128 p3129) p3128))))) (node (node p3130 (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node p3128 p3129) p3128))))) (node p3130 (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node p3128 p3129) p3128))))))) := by
                  intro h
                  obtain ⟨p3189, p3190, p3191, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn536 : ¬ c5 (node p3130 (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node p3128 p3129) p3128))))) (node (node p3130 (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node p3128 p3129) p3128))))) (node (node p3130 (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node p3128 p3129) p3128))))) (node p3130 (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node p3128 p3129) p3128))))))) := by
                  intro h
                  obtain ⟨p3192, p3193, p3194, ea, eb⟩ := c5_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                rw [op_free hn532 hn533 hn534 hn535 hn536]
                show v0 = (op p3130 (op v0 (node (node p3130 (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node p3128 p3129) p3128))))) (node (node p3130 (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node p3128 p3129) p3128))))) (node (node p3130 (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node p3128 p3129) p3128))))) (node p3130 (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node p3128 p3129) p3128))))))))))
                have hn537 : ¬ c1 v0 (node (node p3130 (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node p3128 p3129) p3128))))) (node (node p3130 (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node p3128 p3129) p3128))))) (node (node p3130 (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node p3128 p3129) p3128))))) (node p3130 (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node p3128 p3129) p3128)))))))) := by
                  intro h
                  obtain ⟨p3195, p3196, p3197, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn538 : ¬ c2 v0 (node (node p3130 (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node p3128 p3129) p3128))))) (node (node p3130 (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node p3128 p3129) p3128))))) (node (node p3130 (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node p3128 p3129) p3128))))) (node p3130 (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node p3128 p3129) p3128)))))))) := by
                  intro h
                  obtain ⟨p3198, p3199, p3200, p3201, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn539 : ¬ c3 v0 (node (node p3130 (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node p3128 p3129) p3128))))) (node (node p3130 (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node p3128 p3129) p3128))))) (node (node p3130 (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node p3128 p3129) p3128))))) (node p3130 (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node p3128 p3129) p3128)))))))) := by
                  intro h
                  obtain ⟨p3202, p3203, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn540 : ¬ c4 v0 (node (node p3130 (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node p3128 p3129) p3128))))) (node (node p3130 (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node p3128 p3129) p3128))))) (node (node p3130 (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node p3128 p3129) p3128))))) (node p3130 (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node p3128 p3129) p3128)))))))) := by
                  intro h
                  obtain ⟨p3204, p3205, p3206, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn541 : ¬ c5 v0 (node (node p3130 (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node p3128 p3129) p3128))))) (node (node p3130 (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node p3128 p3129) p3128))))) (node (node p3130 (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node p3128 p3129) p3128))))) (node p3130 (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node p3128 p3129) p3128)))))))) := by
                  intro h
                  obtain ⟨p3207, p3208, p3209, ea, eb⟩ := c5_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                rw [op_free hn537 hn538 hn539 hn540 hn541]
                show v0 = (op p3130 (node v0 (node (node p3130 (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node p3128 p3129) p3128))))) (node (node p3130 (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node p3128 p3129) p3128))))) (node (node p3130 (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node p3128 p3129) p3128))))) (node p3130 (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node p3128 p3129) p3128))))))))))
                have hn542 : ¬ c1 p3130 (node v0 (node (node p3130 (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node p3128 p3129) p3128))))) (node (node p3130 (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node p3128 p3129) p3128))))) (node (node p3130 (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node p3128 p3129) p3128))))) (node p3130 (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node p3128 p3129) p3128))))))))) := by
                  intro h
                  obtain ⟨p3210, p3211, p3212, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn543 : ¬ c2 p3130 (node v0 (node (node p3130 (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node p3128 p3129) p3128))))) (node (node p3130 (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node p3128 p3129) p3128))))) (node (node p3130 (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node p3128 p3129) p3128))))) (node p3130 (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node p3128 p3129) p3128))))))))) := by
                  intro h
                  obtain ⟨p3213, p3214, p3215, p3216, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                by_cases hm544 : c3 p3130 (node v0 (node (node p3130 (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node p3128 p3129) p3128))))) (node (node p3130 (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node p3128 p3129) p3128))))) (node (node p3130 (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node p3128 p3129) p3128))))) (node p3130 (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node p3128 p3129) p3128)))))))))
                · obtain ⟨p3217, p3218, ea544, eb544⟩ := c3_elim hm544
                  have e544_0 : (node (node p3128 p3129) p3128) = p3130 := by grind
                  subst e544_0
                  have e544_1 : (node (node p3128 p3129) p3128) = p3217 := by grind
                  subst e544_1
                  have e544_2 : v0 = p3218 := by grind
                  subst e544_2
                  rw [op_c3 hn542 hn543 hm544]
                  show v0 = v0
                  rfl
                · have hn545 : ¬ c4 p3130 (node v0 (node (node p3130 (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node p3128 p3129) p3128))))) (node (node p3130 (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node p3128 p3129) p3128))))) (node (node p3130 (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node p3128 p3129) p3128))))) (node p3130 (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node p3128 p3129) p3128))))))))) := by
                    intro h
                    obtain ⟨p3236, p3237, p3238, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hy546 : c5 p3130 (node v0 (node (node p3130 (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node p3128 p3129) p3128))))) (node (node p3130 (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node p3128 p3129) p3128))))) (node (node p3130 (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node p3128 p3129) p3128))))) (node p3130 (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node (node p3128 p3129) p3128) (node (node p3128 p3129) p3128))))))))) := c5_intro p3130 v0 (node (node p3128 p3129) p3128)
                  rw [op_c5 hn542 hn543 hm544 hn545 hy546]
                  show v0 = v0
                  rfl
              · by_cases hm547 : c3 p3003 v1
                · obtain ⟨p3242, p3243, ea547, eb547⟩ := c3_elim hm547
                  have e547_0 : (node p3243 (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node p3003 (node p3003 (node p3003 (node p3003 p3003)))))))) = v1 := by grind
                  subst e547_0
                  have e547_1 : p3003 = p3242 := by grind
                  subst e547_1
                  rw [op_c3 hm495 hm521 hm547]
                  show v0 = (op p3243 (op v0 (op (node p3243 (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node p3003 (node p3003 (node p3003 (node p3003 p3003)))))))) (op (node p3243 (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node p3003 (node p3003 (node p3003 (node p3003 p3003)))))))) (op (node p3243 (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node p3003 (node p3003 (node p3003 (node p3003 p3003)))))))) (node p3243 (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node p3003 (node p3003 (node p3003 (node p3003 p3003)))))))))))))
                  have hn548 : ¬ c1 (node p3243 (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node p3003 (node p3003 (node p3003 (node p3003 p3003)))))))) (node p3243 (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node p3003 (node p3003 (node p3003 (node p3003 p3003)))))))) := by
                    intro h
                    obtain ⟨p3265, p3266, p3267, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn549 : ¬ c2 (node p3243 (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node p3003 (node p3003 (node p3003 (node p3003 p3003)))))))) (node p3243 (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node p3003 (node p3003 (node p3003 (node p3003 p3003)))))))) := by
                    intro h
                    obtain ⟨p3268, p3269, p3270, p3271, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn550 : ¬ c3 (node p3243 (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node p3003 (node p3003 (node p3003 (node p3003 p3003)))))))) (node p3243 (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node p3003 (node p3003 (node p3003 (node p3003 p3003)))))))) := by
                    intro h
                    obtain ⟨p3272, p3273, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn551 : ¬ c4 (node p3243 (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node p3003 (node p3003 (node p3003 (node p3003 p3003)))))))) (node p3243 (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node p3003 (node p3003 (node p3003 (node p3003 p3003)))))))) := by
                    intro h
                    obtain ⟨p3274, p3275, p3276, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn552 : ¬ c5 (node p3243 (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node p3003 (node p3003 (node p3003 (node p3003 p3003)))))))) (node p3243 (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node p3003 (node p3003 (node p3003 (node p3003 p3003)))))))) := by
                    intro h
                    obtain ⟨p3277, p3278, p3279, ea, eb⟩ := c5_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  rw [op_free hn548 hn549 hn550 hn551 hn552]
                  show v0 = (op p3243 (op v0 (op (node p3243 (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node p3003 (node p3003 (node p3003 (node p3003 p3003)))))))) (op (node p3243 (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node p3003 (node p3003 (node p3003 (node p3003 p3003)))))))) (node (node p3243 (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node p3003 (node p3003 (node p3003 (node p3003 p3003)))))))) (node p3243 (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node p3003 (node p3003 (node p3003 (node p3003 p3003)))))))))))))
                  have hn553 : ¬ c1 (node p3243 (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node p3003 (node p3003 (node p3003 (node p3003 p3003)))))))) (node (node p3243 (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node p3003 (node p3003 (node p3003 (node p3003 p3003)))))))) (node p3243 (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node p3003 (node p3003 (node p3003 (node p3003 p3003))))))))) := by
                    intro h
                    obtain ⟨p3280, p3281, p3282, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn554 : ¬ c2 (node p3243 (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node p3003 (node p3003 (node p3003 (node p3003 p3003)))))))) (node (node p3243 (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node p3003 (node p3003 (node p3003 (node p3003 p3003)))))))) (node p3243 (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node p3003 (node p3003 (node p3003 (node p3003 p3003))))))))) := by
                    intro h
                    obtain ⟨p3283, p3284, p3285, p3286, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn555 : ¬ c3 (node p3243 (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node p3003 (node p3003 (node p3003 (node p3003 p3003)))))))) (node (node p3243 (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node p3003 (node p3003 (node p3003 (node p3003 p3003)))))))) (node p3243 (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node p3003 (node p3003 (node p3003 (node p3003 p3003))))))))) := by
                    intro h
                    obtain ⟨p3287, p3288, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn556 : ¬ c4 (node p3243 (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node p3003 (node p3003 (node p3003 (node p3003 p3003)))))))) (node (node p3243 (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node p3003 (node p3003 (node p3003 (node p3003 p3003)))))))) (node p3243 (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node p3003 (node p3003 (node p3003 (node p3003 p3003))))))))) := by
                    intro h
                    obtain ⟨p3289, p3290, p3291, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn557 : ¬ c5 (node p3243 (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node p3003 (node p3003 (node p3003 (node p3003 p3003)))))))) (node (node p3243 (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node p3003 (node p3003 (node p3003 (node p3003 p3003)))))))) (node p3243 (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node p3003 (node p3003 (node p3003 (node p3003 p3003))))))))) := by
                    intro h
                    obtain ⟨p3292, p3293, p3294, ea, eb⟩ := c5_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  rw [op_free hn553 hn554 hn555 hn556 hn557]
                  show v0 = (op p3243 (op v0 (op (node p3243 (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node p3003 (node p3003 (node p3003 (node p3003 p3003)))))))) (node (node p3243 (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node p3003 (node p3003 (node p3003 (node p3003 p3003)))))))) (node (node p3243 (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node p3003 (node p3003 (node p3003 (node p3003 p3003)))))))) (node p3243 (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node p3003 (node p3003 (node p3003 (node p3003 p3003)))))))))))))
                  have hn558 : ¬ c1 (node p3243 (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node p3003 (node p3003 (node p3003 (node p3003 p3003)))))))) (node (node p3243 (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node p3003 (node p3003 (node p3003 (node p3003 p3003)))))))) (node (node p3243 (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node p3003 (node p3003 (node p3003 (node p3003 p3003)))))))) (node p3243 (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node p3003 (node p3003 (node p3003 (node p3003 p3003)))))))))) := by
                    intro h
                    obtain ⟨p3295, p3296, p3297, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn559 : ¬ c2 (node p3243 (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node p3003 (node p3003 (node p3003 (node p3003 p3003)))))))) (node (node p3243 (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node p3003 (node p3003 (node p3003 (node p3003 p3003)))))))) (node (node p3243 (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node p3003 (node p3003 (node p3003 (node p3003 p3003)))))))) (node p3243 (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node p3003 (node p3003 (node p3003 (node p3003 p3003)))))))))) := by
                    intro h
                    obtain ⟨p3298, p3299, p3300, p3301, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn560 : ¬ c3 (node p3243 (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node p3003 (node p3003 (node p3003 (node p3003 p3003)))))))) (node (node p3243 (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node p3003 (node p3003 (node p3003 (node p3003 p3003)))))))) (node (node p3243 (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node p3003 (node p3003 (node p3003 (node p3003 p3003)))))))) (node p3243 (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node p3003 (node p3003 (node p3003 (node p3003 p3003)))))))))) := by
                    intro h
                    obtain ⟨p3302, p3303, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn561 : ¬ c4 (node p3243 (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node p3003 (node p3003 (node p3003 (node p3003 p3003)))))))) (node (node p3243 (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node p3003 (node p3003 (node p3003 (node p3003 p3003)))))))) (node (node p3243 (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node p3003 (node p3003 (node p3003 (node p3003 p3003)))))))) (node p3243 (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node p3003 (node p3003 (node p3003 (node p3003 p3003)))))))))) := by
                    intro h
                    obtain ⟨p3304, p3305, p3306, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn562 : ¬ c5 (node p3243 (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node p3003 (node p3003 (node p3003 (node p3003 p3003)))))))) (node (node p3243 (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node p3003 (node p3003 (node p3003 (node p3003 p3003)))))))) (node (node p3243 (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node p3003 (node p3003 (node p3003 (node p3003 p3003)))))))) (node p3243 (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node p3003 (node p3003 (node p3003 (node p3003 p3003)))))))))) := by
                    intro h
                    obtain ⟨p3307, p3308, p3309, ea, eb⟩ := c5_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  rw [op_free hn558 hn559 hn560 hn561 hn562]
                  show v0 = (op p3243 (op v0 (node (node p3243 (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node p3003 (node p3003 (node p3003 (node p3003 p3003)))))))) (node (node p3243 (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node p3003 (node p3003 (node p3003 (node p3003 p3003)))))))) (node (node p3243 (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node p3003 (node p3003 (node p3003 (node p3003 p3003)))))))) (node p3243 (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node p3003 (node p3003 (node p3003 (node p3003 p3003)))))))))))))
                  have hn563 : ¬ c1 v0 (node (node p3243 (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node p3003 (node p3003 (node p3003 (node p3003 p3003)))))))) (node (node p3243 (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node p3003 (node p3003 (node p3003 (node p3003 p3003)))))))) (node (node p3243 (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node p3003 (node p3003 (node p3003 (node p3003 p3003)))))))) (node p3243 (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node p3003 (node p3003 (node p3003 (node p3003 p3003))))))))))) := by
                    intro h
                    obtain ⟨p3310, p3311, p3312, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn564 : ¬ c2 v0 (node (node p3243 (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node p3003 (node p3003 (node p3003 (node p3003 p3003)))))))) (node (node p3243 (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node p3003 (node p3003 (node p3003 (node p3003 p3003)))))))) (node (node p3243 (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node p3003 (node p3003 (node p3003 (node p3003 p3003)))))))) (node p3243 (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node p3003 (node p3003 (node p3003 (node p3003 p3003))))))))))) := by
                    intro h
                    obtain ⟨p3313, p3314, p3315, p3316, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn565 : ¬ c3 v0 (node (node p3243 (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node p3003 (node p3003 (node p3003 (node p3003 p3003)))))))) (node (node p3243 (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node p3003 (node p3003 (node p3003 (node p3003 p3003)))))))) (node (node p3243 (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node p3003 (node p3003 (node p3003 (node p3003 p3003)))))))) (node p3243 (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node p3003 (node p3003 (node p3003 (node p3003 p3003))))))))))) := by
                    intro h
                    obtain ⟨p3317, p3318, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn566 : ¬ c4 v0 (node (node p3243 (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node p3003 (node p3003 (node p3003 (node p3003 p3003)))))))) (node (node p3243 (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node p3003 (node p3003 (node p3003 (node p3003 p3003)))))))) (node (node p3243 (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node p3003 (node p3003 (node p3003 (node p3003 p3003)))))))) (node p3243 (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node p3003 (node p3003 (node p3003 (node p3003 p3003))))))))))) := by
                    intro h
                    obtain ⟨p3319, p3320, p3321, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn567 : ¬ c5 v0 (node (node p3243 (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node p3003 (node p3003 (node p3003 (node p3003 p3003)))))))) (node (node p3243 (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node p3003 (node p3003 (node p3003 (node p3003 p3003)))))))) (node (node p3243 (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node p3003 (node p3003 (node p3003 (node p3003 p3003)))))))) (node p3243 (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node p3003 (node p3003 (node p3003 (node p3003 p3003))))))))))) := by
                    intro h
                    obtain ⟨p3322, p3323, p3324, ea, eb⟩ := c5_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  rw [op_free hn563 hn564 hn565 hn566 hn567]
                  show v0 = (op p3243 (node v0 (node (node p3243 (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node p3003 (node p3003 (node p3003 (node p3003 p3003)))))))) (node (node p3243 (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node p3003 (node p3003 (node p3003 (node p3003 p3003)))))))) (node (node p3243 (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node p3003 (node p3003 (node p3003 (node p3003 p3003)))))))) (node p3243 (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node p3003 (node p3003 (node p3003 (node p3003 p3003)))))))))))))
                  have hn568 : ¬ c1 p3243 (node v0 (node (node p3243 (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node p3003 (node p3003 (node p3003 (node p3003 p3003)))))))) (node (node p3243 (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node p3003 (node p3003 (node p3003 (node p3003 p3003)))))))) (node (node p3243 (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node p3003 (node p3003 (node p3003 (node p3003 p3003)))))))) (node p3243 (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node p3003 (node p3003 (node p3003 (node p3003 p3003)))))))))))) := by
                    intro h
                    obtain ⟨p3325, p3326, p3327, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn569 : ¬ c2 p3243 (node v0 (node (node p3243 (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node p3003 (node p3003 (node p3003 (node p3003 p3003)))))))) (node (node p3243 (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node p3003 (node p3003 (node p3003 (node p3003 p3003)))))))) (node (node p3243 (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node p3003 (node p3003 (node p3003 (node p3003 p3003)))))))) (node p3243 (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node p3003 (node p3003 (node p3003 (node p3003 p3003)))))))))))) := by
                    intro h
                    obtain ⟨p3328, p3329, p3330, p3331, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  by_cases hm570 : c3 p3243 (node v0 (node (node p3243 (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node p3003 (node p3003 (node p3003 (node p3003 p3003)))))))) (node (node p3243 (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node p3003 (node p3003 (node p3003 (node p3003 p3003)))))))) (node (node p3243 (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node p3003 (node p3003 (node p3003 (node p3003 p3003)))))))) (node p3243 (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node p3003 (node p3003 (node p3003 (node p3003 p3003))))))))))))
                  · obtain ⟨p3332, p3333, ea570, eb570⟩ := c3_elim hm570
                    have e570_0 : (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) = p3243 := by grind
                    subst e570_0
                    have e570_1 : (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) = p3332 := by grind
                    subst e570_1
                    have e570_2 : v0 = p3333 := by grind
                    subst e570_2
                    rw [op_c3 hn568 hn569 hm570]
                    show v0 = v0
                    rfl
                  · have hn571 : ¬ c4 p3243 (node v0 (node (node p3243 (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node p3003 (node p3003 (node p3003 (node p3003 p3003)))))))) (node (node p3243 (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node p3003 (node p3003 (node p3003 (node p3003 p3003)))))))) (node (node p3243 (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node p3003 (node p3003 (node p3003 (node p3003 p3003)))))))) (node p3243 (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node p3003 (node p3003 (node p3003 (node p3003 p3003)))))))))))) := by
                      intro h
                      obtain ⟨p3355, p3356, p3357, ea, eb⟩ := c4_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      grind [sz]
                    have hy572 : c5 p3243 (node v0 (node (node p3243 (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node p3003 (node p3003 (node p3003 (node p3003 p3003)))))))) (node (node p3243 (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node p3003 (node p3003 (node p3003 (node p3003 p3003)))))))) (node (node p3243 (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node p3003 (node p3003 (node p3003 (node p3003 p3003)))))))) (node p3243 (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node (node p3003 (node p3003 (node p3003 (node p3003 p3003)))) (node p3003 (node p3003 (node p3003 (node p3003 p3003)))))))))))) := c5_intro p3243 v0 (node p3003 (node p3003 (node p3003 (node p3003 p3003))))
                    rw [op_c5 hn568 hn569 hm570 hn571 hy572]
                    show v0 = v0
                    rfl
                · by_cases hm573 : c4 p3003 v1
                  · obtain ⟨p3361, p3362, p3363, ea573, eb573⟩ := c4_elim hm573
                    have e573_0 : (node p3363 (node p3362 (node p3362 (node p3362 p3362)))) = v1 := by grind
                    subst e573_0
                    have e573_1 : (node p3361 p3362) = p3003 := by grind
                    subst e573_1
                    rw [op_c4 hm495 hm521 hm547 hm573]
                    show v0 = (op p3363 (op v0 (op (node p3363 (node p3362 (node p3362 (node p3362 p3362)))) (op (node p3363 (node p3362 (node p3362 (node p3362 p3362)))) (op (node p3363 (node p3362 (node p3362 (node p3362 p3362)))) (node p3363 (node p3362 (node p3362 (node p3362 p3362)))))))))
                    have hn574 : ¬ c1 (node p3363 (node p3362 (node p3362 (node p3362 p3362)))) (node p3363 (node p3362 (node p3362 (node p3362 p3362)))) := by
                      intro h
                      obtain ⟨p3388, p3389, p3390, ea, eb⟩ := c1_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      grind [sz]
                    have hn575 : ¬ c2 (node p3363 (node p3362 (node p3362 (node p3362 p3362)))) (node p3363 (node p3362 (node p3362 (node p3362 p3362)))) := by
                      intro h
                      obtain ⟨p3391, p3392, p3393, p3394, ea, eb⟩ := c2_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      grind [sz]
                    have hn576 : ¬ c3 (node p3363 (node p3362 (node p3362 (node p3362 p3362)))) (node p3363 (node p3362 (node p3362 (node p3362 p3362)))) := by
                      intro h
                      obtain ⟨p3395, p3396, ea, eb⟩ := c3_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      grind [sz]
                    have hn577 : ¬ c4 (node p3363 (node p3362 (node p3362 (node p3362 p3362)))) (node p3363 (node p3362 (node p3362 (node p3362 p3362)))) := by
                      intro h
                      obtain ⟨p3397, p3398, p3399, ea, eb⟩ := c4_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      grind [sz]
                    have hn578 : ¬ c5 (node p3363 (node p3362 (node p3362 (node p3362 p3362)))) (node p3363 (node p3362 (node p3362 (node p3362 p3362)))) := by
                      intro h
                      obtain ⟨p3400, p3401, p3402, ea, eb⟩ := c5_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      grind [sz]
                    rw [op_free hn574 hn575 hn576 hn577 hn578]
                    show v0 = (op p3363 (op v0 (op (node p3363 (node p3362 (node p3362 (node p3362 p3362)))) (op (node p3363 (node p3362 (node p3362 (node p3362 p3362)))) (node (node p3363 (node p3362 (node p3362 (node p3362 p3362)))) (node p3363 (node p3362 (node p3362 (node p3362 p3362)))))))))
                    have hn579 : ¬ c1 (node p3363 (node p3362 (node p3362 (node p3362 p3362)))) (node (node p3363 (node p3362 (node p3362 (node p3362 p3362)))) (node p3363 (node p3362 (node p3362 (node p3362 p3362))))) := by
                      intro h
                      obtain ⟨p3403, p3404, p3405, ea, eb⟩ := c1_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      grind [sz]
                    have hn580 : ¬ c2 (node p3363 (node p3362 (node p3362 (node p3362 p3362)))) (node (node p3363 (node p3362 (node p3362 (node p3362 p3362)))) (node p3363 (node p3362 (node p3362 (node p3362 p3362))))) := by
                      intro h
                      obtain ⟨p3406, p3407, p3408, p3409, ea, eb⟩ := c2_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      grind [sz]
                    have hn581 : ¬ c3 (node p3363 (node p3362 (node p3362 (node p3362 p3362)))) (node (node p3363 (node p3362 (node p3362 (node p3362 p3362)))) (node p3363 (node p3362 (node p3362 (node p3362 p3362))))) := by
                      intro h
                      obtain ⟨p3410, p3411, ea, eb⟩ := c3_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      grind [sz]
                    have hn582 : ¬ c4 (node p3363 (node p3362 (node p3362 (node p3362 p3362)))) (node (node p3363 (node p3362 (node p3362 (node p3362 p3362)))) (node p3363 (node p3362 (node p3362 (node p3362 p3362))))) := by
                      intro h
                      obtain ⟨p3412, p3413, p3414, ea, eb⟩ := c4_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      grind [sz]
                    have hn583 : ¬ c5 (node p3363 (node p3362 (node p3362 (node p3362 p3362)))) (node (node p3363 (node p3362 (node p3362 (node p3362 p3362)))) (node p3363 (node p3362 (node p3362 (node p3362 p3362))))) := by
                      intro h
                      obtain ⟨p3415, p3416, p3417, ea, eb⟩ := c5_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      grind [sz]
                    rw [op_free hn579 hn580 hn581 hn582 hn583]
                    show v0 = (op p3363 (op v0 (op (node p3363 (node p3362 (node p3362 (node p3362 p3362)))) (node (node p3363 (node p3362 (node p3362 (node p3362 p3362)))) (node (node p3363 (node p3362 (node p3362 (node p3362 p3362)))) (node p3363 (node p3362 (node p3362 (node p3362 p3362)))))))))
                    have hn584 : ¬ c1 (node p3363 (node p3362 (node p3362 (node p3362 p3362)))) (node (node p3363 (node p3362 (node p3362 (node p3362 p3362)))) (node (node p3363 (node p3362 (node p3362 (node p3362 p3362)))) (node p3363 (node p3362 (node p3362 (node p3362 p3362)))))) := by
                      intro h
                      obtain ⟨p3418, p3419, p3420, ea, eb⟩ := c1_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      grind [sz]
                    have hn585 : ¬ c2 (node p3363 (node p3362 (node p3362 (node p3362 p3362)))) (node (node p3363 (node p3362 (node p3362 (node p3362 p3362)))) (node (node p3363 (node p3362 (node p3362 (node p3362 p3362)))) (node p3363 (node p3362 (node p3362 (node p3362 p3362)))))) := by
                      intro h
                      obtain ⟨p3421, p3422, p3423, p3424, ea, eb⟩ := c2_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      grind [sz]
                    have hn586 : ¬ c3 (node p3363 (node p3362 (node p3362 (node p3362 p3362)))) (node (node p3363 (node p3362 (node p3362 (node p3362 p3362)))) (node (node p3363 (node p3362 (node p3362 (node p3362 p3362)))) (node p3363 (node p3362 (node p3362 (node p3362 p3362)))))) := by
                      intro h
                      obtain ⟨p3425, p3426, ea, eb⟩ := c3_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      grind [sz]
                    have hn587 : ¬ c4 (node p3363 (node p3362 (node p3362 (node p3362 p3362)))) (node (node p3363 (node p3362 (node p3362 (node p3362 p3362)))) (node (node p3363 (node p3362 (node p3362 (node p3362 p3362)))) (node p3363 (node p3362 (node p3362 (node p3362 p3362)))))) := by
                      intro h
                      obtain ⟨p3427, p3428, p3429, ea, eb⟩ := c4_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      grind [sz]
                    have hn588 : ¬ c5 (node p3363 (node p3362 (node p3362 (node p3362 p3362)))) (node (node p3363 (node p3362 (node p3362 (node p3362 p3362)))) (node (node p3363 (node p3362 (node p3362 (node p3362 p3362)))) (node p3363 (node p3362 (node p3362 (node p3362 p3362)))))) := by
                      intro h
                      obtain ⟨p3430, p3431, p3432, ea, eb⟩ := c5_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      grind [sz]
                    rw [op_free hn584 hn585 hn586 hn587 hn588]
                    show v0 = (op p3363 (op v0 (node (node p3363 (node p3362 (node p3362 (node p3362 p3362)))) (node (node p3363 (node p3362 (node p3362 (node p3362 p3362)))) (node (node p3363 (node p3362 (node p3362 (node p3362 p3362)))) (node p3363 (node p3362 (node p3362 (node p3362 p3362)))))))))
                    have hn589 : ¬ c1 v0 (node (node p3363 (node p3362 (node p3362 (node p3362 p3362)))) (node (node p3363 (node p3362 (node p3362 (node p3362 p3362)))) (node (node p3363 (node p3362 (node p3362 (node p3362 p3362)))) (node p3363 (node p3362 (node p3362 (node p3362 p3362))))))) := by
                      intro h
                      obtain ⟨p3433, p3434, p3435, ea, eb⟩ := c1_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      grind [sz]
                    have hn590 : ¬ c2 v0 (node (node p3363 (node p3362 (node p3362 (node p3362 p3362)))) (node (node p3363 (node p3362 (node p3362 (node p3362 p3362)))) (node (node p3363 (node p3362 (node p3362 (node p3362 p3362)))) (node p3363 (node p3362 (node p3362 (node p3362 p3362))))))) := by
                      intro h
                      obtain ⟨p3436, p3437, p3438, p3439, ea, eb⟩ := c2_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      grind [sz]
                    have hn591 : ¬ c3 v0 (node (node p3363 (node p3362 (node p3362 (node p3362 p3362)))) (node (node p3363 (node p3362 (node p3362 (node p3362 p3362)))) (node (node p3363 (node p3362 (node p3362 (node p3362 p3362)))) (node p3363 (node p3362 (node p3362 (node p3362 p3362))))))) := by
                      intro h
                      obtain ⟨p3440, p3441, ea, eb⟩ := c3_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      grind [sz]
                    have hn592 : ¬ c4 v0 (node (node p3363 (node p3362 (node p3362 (node p3362 p3362)))) (node (node p3363 (node p3362 (node p3362 (node p3362 p3362)))) (node (node p3363 (node p3362 (node p3362 (node p3362 p3362)))) (node p3363 (node p3362 (node p3362 (node p3362 p3362))))))) := by
                      intro h
                      obtain ⟨p3442, p3443, p3444, ea, eb⟩ := c4_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      grind [sz]
                    have hn593 : ¬ c5 v0 (node (node p3363 (node p3362 (node p3362 (node p3362 p3362)))) (node (node p3363 (node p3362 (node p3362 (node p3362 p3362)))) (node (node p3363 (node p3362 (node p3362 (node p3362 p3362)))) (node p3363 (node p3362 (node p3362 (node p3362 p3362))))))) := by
                      intro h
                      obtain ⟨p3445, p3446, p3447, ea, eb⟩ := c5_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      grind [sz]
                    rw [op_free hn589 hn590 hn591 hn592 hn593]
                    show v0 = (op p3363 (node v0 (node (node p3363 (node p3362 (node p3362 (node p3362 p3362)))) (node (node p3363 (node p3362 (node p3362 (node p3362 p3362)))) (node (node p3363 (node p3362 (node p3362 (node p3362 p3362)))) (node p3363 (node p3362 (node p3362 (node p3362 p3362)))))))))
                    have hn594 : ¬ c1 p3363 (node v0 (node (node p3363 (node p3362 (node p3362 (node p3362 p3362)))) (node (node p3363 (node p3362 (node p3362 (node p3362 p3362)))) (node (node p3363 (node p3362 (node p3362 (node p3362 p3362)))) (node p3363 (node p3362 (node p3362 (node p3362 p3362)))))))) := by
                      intro h
                      obtain ⟨p3448, p3449, p3450, ea, eb⟩ := c1_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      grind [sz]
                    have hn595 : ¬ c2 p3363 (node v0 (node (node p3363 (node p3362 (node p3362 (node p3362 p3362)))) (node (node p3363 (node p3362 (node p3362 (node p3362 p3362)))) (node (node p3363 (node p3362 (node p3362 (node p3362 p3362)))) (node p3363 (node p3362 (node p3362 (node p3362 p3362)))))))) := by
                      intro h
                      obtain ⟨p3451, p3452, p3453, p3454, ea, eb⟩ := c2_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      grind [sz]
                    by_cases hm596 : c3 p3363 (node v0 (node (node p3363 (node p3362 (node p3362 (node p3362 p3362)))) (node (node p3363 (node p3362 (node p3362 (node p3362 p3362)))) (node (node p3363 (node p3362 (node p3362 (node p3362 p3362)))) (node p3363 (node p3362 (node p3362 (node p3362 p3362))))))))
                    · obtain ⟨p3455, p3456, ea596, eb596⟩ := c3_elim hm596
                      have e596_0 : p3363 = p3362 := by grind
                      subst e596_0
                      have e596_1 : p3363 = p3455 := by grind
                      subst e596_1
                      have e596_2 : v0 = p3456 := by grind
                      subst e596_2
                      rw [op_c3 hn594 hn595 hm596]
                      show v0 = v0
                      rfl
                    · have hn597 : ¬ c4 p3363 (node v0 (node (node p3363 (node p3362 (node p3362 (node p3362 p3362)))) (node (node p3363 (node p3362 (node p3362 (node p3362 p3362)))) (node (node p3363 (node p3362 (node p3362 (node p3362 p3362)))) (node p3363 (node p3362 (node p3362 (node p3362 p3362)))))))) := by
                        intro h
                        obtain ⟨p3480, p3481, p3482, ea, eb⟩ := c4_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        grind [sz]
                      have hy598 : c5 p3363 (node v0 (node (node p3363 (node p3362 (node p3362 (node p3362 p3362)))) (node (node p3363 (node p3362 (node p3362 (node p3362 p3362)))) (node (node p3363 (node p3362 (node p3362 (node p3362 p3362)))) (node p3363 (node p3362 (node p3362 (node p3362 p3362)))))))) := c5_intro p3363 v0 p3362
                      rw [op_c5 hn594 hn595 hm596 hn597 hy598]
                      show v0 = v0
                      rfl
                  · by_cases hm599 : c5 p3003 v1
                    · obtain ⟨p3486, p3487, p3488, ea599, eb599⟩ := c5_elim hm599
                      have e599_0 : (node p3487 (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node p3003 (node p3488 (node p3488 (node p3488 p3488)))))))) = v1 := by grind
                      subst e599_0
                      have e599_1 : p3003 = p3486 := by grind
                      subst e599_1
                      rw [op_c5 hm495 hm521 hm547 hm573 hm599]
                      show v0 = (op p3487 (op v0 (op (node p3487 (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node p3003 (node p3488 (node p3488 (node p3488 p3488)))))))) (op (node p3487 (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node p3003 (node p3488 (node p3488 (node p3488 p3488)))))))) (op (node p3487 (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node p3003 (node p3488 (node p3488 (node p3488 p3488)))))))) (node p3487 (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node p3003 (node p3488 (node p3488 (node p3488 p3488)))))))))))))
                      have hn600 : ¬ c1 (node p3487 (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node p3003 (node p3488 (node p3488 (node p3488 p3488)))))))) (node p3487 (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node p3003 (node p3488 (node p3488 (node p3488 p3488)))))))) := by
                        intro h
                        obtain ⟨p3516, p3517, p3518, ea, eb⟩ := c1_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        grind [sz]
                      have hn601 : ¬ c2 (node p3487 (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node p3003 (node p3488 (node p3488 (node p3488 p3488)))))))) (node p3487 (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node p3003 (node p3488 (node p3488 (node p3488 p3488)))))))) := by
                        intro h
                        obtain ⟨p3519, p3520, p3521, p3522, ea, eb⟩ := c2_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        grind [sz]
                      have hn602 : ¬ c3 (node p3487 (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node p3003 (node p3488 (node p3488 (node p3488 p3488)))))))) (node p3487 (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node p3003 (node p3488 (node p3488 (node p3488 p3488)))))))) := by
                        intro h
                        obtain ⟨p3523, p3524, ea, eb⟩ := c3_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        grind [sz]
                      have hn603 : ¬ c4 (node p3487 (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node p3003 (node p3488 (node p3488 (node p3488 p3488)))))))) (node p3487 (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node p3003 (node p3488 (node p3488 (node p3488 p3488)))))))) := by
                        intro h
                        obtain ⟨p3525, p3526, p3527, ea, eb⟩ := c4_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        grind [sz]
                      have hn604 : ¬ c5 (node p3487 (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node p3003 (node p3488 (node p3488 (node p3488 p3488)))))))) (node p3487 (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node p3003 (node p3488 (node p3488 (node p3488 p3488)))))))) := by
                        intro h
                        obtain ⟨p3528, p3529, p3530, ea, eb⟩ := c5_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        grind [sz]
                      rw [op_free hn600 hn601 hn602 hn603 hn604]
                      show v0 = (op p3487 (op v0 (op (node p3487 (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node p3003 (node p3488 (node p3488 (node p3488 p3488)))))))) (op (node p3487 (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node p3003 (node p3488 (node p3488 (node p3488 p3488)))))))) (node (node p3487 (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node p3003 (node p3488 (node p3488 (node p3488 p3488)))))))) (node p3487 (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node p3003 (node p3488 (node p3488 (node p3488 p3488)))))))))))))
                      have hn605 : ¬ c1 (node p3487 (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node p3003 (node p3488 (node p3488 (node p3488 p3488)))))))) (node (node p3487 (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node p3003 (node p3488 (node p3488 (node p3488 p3488)))))))) (node p3487 (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node p3003 (node p3488 (node p3488 (node p3488 p3488))))))))) := by
                        intro h
                        obtain ⟨p3531, p3532, p3533, ea, eb⟩ := c1_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        grind [sz]
                      have hn606 : ¬ c2 (node p3487 (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node p3003 (node p3488 (node p3488 (node p3488 p3488)))))))) (node (node p3487 (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node p3003 (node p3488 (node p3488 (node p3488 p3488)))))))) (node p3487 (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node p3003 (node p3488 (node p3488 (node p3488 p3488))))))))) := by
                        intro h
                        obtain ⟨p3534, p3535, p3536, p3537, ea, eb⟩ := c2_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        grind [sz]
                      have hn607 : ¬ c3 (node p3487 (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node p3003 (node p3488 (node p3488 (node p3488 p3488)))))))) (node (node p3487 (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node p3003 (node p3488 (node p3488 (node p3488 p3488)))))))) (node p3487 (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node p3003 (node p3488 (node p3488 (node p3488 p3488))))))))) := by
                        intro h
                        obtain ⟨p3538, p3539, ea, eb⟩ := c3_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        grind [sz]
                      have hn608 : ¬ c4 (node p3487 (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node p3003 (node p3488 (node p3488 (node p3488 p3488)))))))) (node (node p3487 (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node p3003 (node p3488 (node p3488 (node p3488 p3488)))))))) (node p3487 (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node p3003 (node p3488 (node p3488 (node p3488 p3488))))))))) := by
                        intro h
                        obtain ⟨p3540, p3541, p3542, ea, eb⟩ := c4_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        grind [sz]
                      have hn609 : ¬ c5 (node p3487 (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node p3003 (node p3488 (node p3488 (node p3488 p3488)))))))) (node (node p3487 (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node p3003 (node p3488 (node p3488 (node p3488 p3488)))))))) (node p3487 (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node p3003 (node p3488 (node p3488 (node p3488 p3488))))))))) := by
                        intro h
                        obtain ⟨p3543, p3544, p3545, ea, eb⟩ := c5_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        grind [sz]
                      rw [op_free hn605 hn606 hn607 hn608 hn609]
                      show v0 = (op p3487 (op v0 (op (node p3487 (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node p3003 (node p3488 (node p3488 (node p3488 p3488)))))))) (node (node p3487 (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node p3003 (node p3488 (node p3488 (node p3488 p3488)))))))) (node (node p3487 (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node p3003 (node p3488 (node p3488 (node p3488 p3488)))))))) (node p3487 (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node p3003 (node p3488 (node p3488 (node p3488 p3488)))))))))))))
                      have hn610 : ¬ c1 (node p3487 (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node p3003 (node p3488 (node p3488 (node p3488 p3488)))))))) (node (node p3487 (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node p3003 (node p3488 (node p3488 (node p3488 p3488)))))))) (node (node p3487 (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node p3003 (node p3488 (node p3488 (node p3488 p3488)))))))) (node p3487 (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node p3003 (node p3488 (node p3488 (node p3488 p3488)))))))))) := by
                        intro h
                        obtain ⟨p3546, p3547, p3548, ea, eb⟩ := c1_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        grind [sz]
                      have hn611 : ¬ c2 (node p3487 (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node p3003 (node p3488 (node p3488 (node p3488 p3488)))))))) (node (node p3487 (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node p3003 (node p3488 (node p3488 (node p3488 p3488)))))))) (node (node p3487 (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node p3003 (node p3488 (node p3488 (node p3488 p3488)))))))) (node p3487 (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node p3003 (node p3488 (node p3488 (node p3488 p3488)))))))))) := by
                        intro h
                        obtain ⟨p3549, p3550, p3551, p3552, ea, eb⟩ := c2_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        grind [sz]
                      have hn612 : ¬ c3 (node p3487 (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node p3003 (node p3488 (node p3488 (node p3488 p3488)))))))) (node (node p3487 (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node p3003 (node p3488 (node p3488 (node p3488 p3488)))))))) (node (node p3487 (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node p3003 (node p3488 (node p3488 (node p3488 p3488)))))))) (node p3487 (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node p3003 (node p3488 (node p3488 (node p3488 p3488)))))))))) := by
                        intro h
                        obtain ⟨p3553, p3554, ea, eb⟩ := c3_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        grind [sz]
                      have hn613 : ¬ c4 (node p3487 (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node p3003 (node p3488 (node p3488 (node p3488 p3488)))))))) (node (node p3487 (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node p3003 (node p3488 (node p3488 (node p3488 p3488)))))))) (node (node p3487 (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node p3003 (node p3488 (node p3488 (node p3488 p3488)))))))) (node p3487 (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node p3003 (node p3488 (node p3488 (node p3488 p3488)))))))))) := by
                        intro h
                        obtain ⟨p3555, p3556, p3557, ea, eb⟩ := c4_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        grind [sz]
                      have hn614 : ¬ c5 (node p3487 (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node p3003 (node p3488 (node p3488 (node p3488 p3488)))))))) (node (node p3487 (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node p3003 (node p3488 (node p3488 (node p3488 p3488)))))))) (node (node p3487 (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node p3003 (node p3488 (node p3488 (node p3488 p3488)))))))) (node p3487 (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node p3003 (node p3488 (node p3488 (node p3488 p3488)))))))))) := by
                        intro h
                        obtain ⟨p3558, p3559, p3560, ea, eb⟩ := c5_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        grind [sz]
                      rw [op_free hn610 hn611 hn612 hn613 hn614]
                      show v0 = (op p3487 (op v0 (node (node p3487 (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node p3003 (node p3488 (node p3488 (node p3488 p3488)))))))) (node (node p3487 (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node p3003 (node p3488 (node p3488 (node p3488 p3488)))))))) (node (node p3487 (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node p3003 (node p3488 (node p3488 (node p3488 p3488)))))))) (node p3487 (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node p3003 (node p3488 (node p3488 (node p3488 p3488)))))))))))))
                      have hn615 : ¬ c1 v0 (node (node p3487 (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node p3003 (node p3488 (node p3488 (node p3488 p3488)))))))) (node (node p3487 (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node p3003 (node p3488 (node p3488 (node p3488 p3488)))))))) (node (node p3487 (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node p3003 (node p3488 (node p3488 (node p3488 p3488)))))))) (node p3487 (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node p3003 (node p3488 (node p3488 (node p3488 p3488))))))))))) := by
                        intro h
                        obtain ⟨p3561, p3562, p3563, ea, eb⟩ := c1_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        grind [sz]
                      have hn616 : ¬ c2 v0 (node (node p3487 (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node p3003 (node p3488 (node p3488 (node p3488 p3488)))))))) (node (node p3487 (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node p3003 (node p3488 (node p3488 (node p3488 p3488)))))))) (node (node p3487 (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node p3003 (node p3488 (node p3488 (node p3488 p3488)))))))) (node p3487 (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node p3003 (node p3488 (node p3488 (node p3488 p3488))))))))))) := by
                        intro h
                        obtain ⟨p3564, p3565, p3566, p3567, ea, eb⟩ := c2_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        grind [sz]
                      have hn617 : ¬ c3 v0 (node (node p3487 (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node p3003 (node p3488 (node p3488 (node p3488 p3488)))))))) (node (node p3487 (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node p3003 (node p3488 (node p3488 (node p3488 p3488)))))))) (node (node p3487 (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node p3003 (node p3488 (node p3488 (node p3488 p3488)))))))) (node p3487 (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node p3003 (node p3488 (node p3488 (node p3488 p3488))))))))))) := by
                        intro h
                        obtain ⟨p3568, p3569, ea, eb⟩ := c3_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        grind [sz]
                      have hn618 : ¬ c4 v0 (node (node p3487 (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node p3003 (node p3488 (node p3488 (node p3488 p3488)))))))) (node (node p3487 (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node p3003 (node p3488 (node p3488 (node p3488 p3488)))))))) (node (node p3487 (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node p3003 (node p3488 (node p3488 (node p3488 p3488)))))))) (node p3487 (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node p3003 (node p3488 (node p3488 (node p3488 p3488))))))))))) := by
                        intro h
                        obtain ⟨p3570, p3571, p3572, ea, eb⟩ := c4_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        grind [sz]
                      have hn619 : ¬ c5 v0 (node (node p3487 (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node p3003 (node p3488 (node p3488 (node p3488 p3488)))))))) (node (node p3487 (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node p3003 (node p3488 (node p3488 (node p3488 p3488)))))))) (node (node p3487 (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node p3003 (node p3488 (node p3488 (node p3488 p3488)))))))) (node p3487 (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node p3003 (node p3488 (node p3488 (node p3488 p3488))))))))))) := by
                        intro h
                        obtain ⟨p3573, p3574, p3575, ea, eb⟩ := c5_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        grind [sz]
                      rw [op_free hn615 hn616 hn617 hn618 hn619]
                      show v0 = (op p3487 (node v0 (node (node p3487 (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node p3003 (node p3488 (node p3488 (node p3488 p3488)))))))) (node (node p3487 (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node p3003 (node p3488 (node p3488 (node p3488 p3488)))))))) (node (node p3487 (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node p3003 (node p3488 (node p3488 (node p3488 p3488)))))))) (node p3487 (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node p3003 (node p3488 (node p3488 (node p3488 p3488)))))))))))))
                      have hn620 : ¬ c1 p3487 (node v0 (node (node p3487 (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node p3003 (node p3488 (node p3488 (node p3488 p3488)))))))) (node (node p3487 (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node p3003 (node p3488 (node p3488 (node p3488 p3488)))))))) (node (node p3487 (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node p3003 (node p3488 (node p3488 (node p3488 p3488)))))))) (node p3487 (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node p3003 (node p3488 (node p3488 (node p3488 p3488)))))))))))) := by
                        intro h
                        obtain ⟨p3576, p3577, p3578, ea, eb⟩ := c1_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        grind [sz]
                      have hn621 : ¬ c2 p3487 (node v0 (node (node p3487 (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node p3003 (node p3488 (node p3488 (node p3488 p3488)))))))) (node (node p3487 (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node p3003 (node p3488 (node p3488 (node p3488 p3488)))))))) (node (node p3487 (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node p3003 (node p3488 (node p3488 (node p3488 p3488)))))))) (node p3487 (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node p3003 (node p3488 (node p3488 (node p3488 p3488)))))))))))) := by
                        intro h
                        obtain ⟨p3579, p3580, p3581, p3582, ea, eb⟩ := c2_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        grind [sz]
                      by_cases hm622 : c3 p3487 (node v0 (node (node p3487 (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node p3003 (node p3488 (node p3488 (node p3488 p3488)))))))) (node (node p3487 (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node p3003 (node p3488 (node p3488 (node p3488 p3488)))))))) (node (node p3487 (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node p3003 (node p3488 (node p3488 (node p3488 p3488)))))))) (node p3487 (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node p3003 (node p3488 (node p3488 (node p3488 p3488))))))))))))
                      · obtain ⟨p3583, p3584, ea622, eb622⟩ := c3_elim hm622
                        have e622_0 : (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) = p3487 := by grind
                        subst e622_0
                        have e622_1 : (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) = p3583 := by grind
                        subst e622_1
                        have e622_2 : v0 = p3584 := by grind
                        subst e622_2
                        rw [op_c3 hn620 hn621 hm622]
                        show v0 = v0
                        rfl
                      · have hn623 : ¬ c4 p3487 (node v0 (node (node p3487 (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node p3003 (node p3488 (node p3488 (node p3488 p3488)))))))) (node (node p3487 (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node p3003 (node p3488 (node p3488 (node p3488 p3488)))))))) (node (node p3487 (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node p3003 (node p3488 (node p3488 (node p3488 p3488)))))))) (node p3487 (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node p3003 (node p3488 (node p3488 (node p3488 p3488)))))))))))) := by
                          intro h
                          obtain ⟨p3611, p3612, p3613, ea, eb⟩ := c4_elim h
                          have s1 := congrArg sz ea
                          have s2 := congrArg sz eb
                          grind [sz]
                        have hy624 : c5 p3487 (node v0 (node (node p3487 (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node p3003 (node p3488 (node p3488 (node p3488 p3488)))))))) (node (node p3487 (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node p3003 (node p3488 (node p3488 (node p3488 p3488)))))))) (node (node p3487 (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node p3003 (node p3488 (node p3488 (node p3488 p3488)))))))) (node p3487 (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node (node p3003 (node p3488 (node p3488 (node p3488 p3488)))) (node p3003 (node p3488 (node p3488 (node p3488 p3488)))))))))))) := c5_intro p3487 v0 (node p3003 (node p3488 (node p3488 (node p3488 p3488))))
                        rw [op_c5 hn620 hn621 hm622 hn623 hy624]
                        show v0 = v0
                        rfl
                    · rw [op_free hm495 hm521 hm547 hm573 hm599]
                      show v0 = (op (node p3003 v1) (op v0 (op v1 (op v1 (op v1 v1)))))
                      have hn625 : ¬ c1 v1 v1 := by
                        intro h
                        obtain ⟨p3617, p3618, p3619, ea, eb⟩ := c1_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        grind [sz]
                      have hn626 : ¬ c2 v1 v1 := by
                        intro h
                        obtain ⟨p3620, p3621, p3622, p3623, ea, eb⟩ := c2_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        grind [sz]
                      have hn627 : ¬ c3 v1 v1 := by
                        intro h
                        obtain ⟨p3624, p3625, ea, eb⟩ := c3_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        grind [sz]
                      have hn628 : ¬ c4 v1 v1 := by
                        intro h
                        obtain ⟨p3626, p3627, p3628, ea, eb⟩ := c4_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        grind [sz]
                      have hn629 : ¬ c5 v1 v1 := by
                        intro h
                        obtain ⟨p3629, p3630, p3631, ea, eb⟩ := c5_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        grind [sz]
                      rw [op_free hn625 hn626 hn627 hn628 hn629]
                      show v0 = (op (node p3003 v1) (op v0 (op v1 (op v1 (node v1 v1)))))
                      have hn630 : ¬ c1 v1 (node v1 v1) := by
                        intro h
                        obtain ⟨p3632, p3633, p3634, ea, eb⟩ := c1_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        grind [sz]
                      have hn631 : ¬ c2 v1 (node v1 v1) := by
                        intro h
                        obtain ⟨p3635, p3636, p3637, p3638, ea, eb⟩ := c2_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        grind [sz]
                      have hn632 : ¬ c3 v1 (node v1 v1) := by
                        intro h
                        obtain ⟨p3639, p3640, ea, eb⟩ := c3_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        grind [sz]
                      have hn633 : ¬ c4 v1 (node v1 v1) := by
                        intro h
                        obtain ⟨p3641, p3642, p3643, ea, eb⟩ := c4_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        grind [sz]
                      have hn634 : ¬ c5 v1 (node v1 v1) := by
                        intro h
                        obtain ⟨p3644, p3645, p3646, ea, eb⟩ := c5_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        grind [sz]
                      rw [op_free hn630 hn631 hn632 hn633 hn634]
                      show v0 = (op (node p3003 v1) (op v0 (op v1 (node v1 (node v1 v1)))))
                      have hn635 : ¬ c1 v1 (node v1 (node v1 v1)) := by
                        intro h
                        obtain ⟨p3647, p3648, p3649, ea, eb⟩ := c1_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        grind [sz]
                      have hn636 : ¬ c2 v1 (node v1 (node v1 v1)) := by
                        intro h
                        obtain ⟨p3650, p3651, p3652, p3653, ea, eb⟩ := c2_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        grind [sz]
                      have hn637 : ¬ c3 v1 (node v1 (node v1 v1)) := by
                        intro h
                        obtain ⟨p3654, p3655, ea, eb⟩ := c3_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        grind [sz]
                      have hn638 : ¬ c4 v1 (node v1 (node v1 v1)) := by
                        intro h
                        obtain ⟨p3656, p3657, p3658, ea, eb⟩ := c4_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        grind [sz]
                      have hn639 : ¬ c5 v1 (node v1 (node v1 v1)) := by
                        intro h
                        obtain ⟨p3659, p3660, p3661, ea, eb⟩ := c5_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        grind [sz]
                      rw [op_free hn635 hn636 hn637 hn638 hn639]
                      show v0 = (op (node p3003 v1) (op v0 (node v1 (node v1 (node v1 v1)))))
                      have hn640 : ¬ c1 v0 (node v1 (node v1 (node v1 v1))) := by
                        intro h
                        obtain ⟨p3662, p3663, p3664, ea, eb⟩ := c1_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        grind [sz]
                      have hn641 : ¬ c2 v0 (node v1 (node v1 (node v1 v1))) := by
                        intro h
                        obtain ⟨p3665, p3666, p3667, p3668, ea, eb⟩ := c2_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        grind [sz]
                      have hn642 : ¬ c3 v0 (node v1 (node v1 (node v1 v1))) := by
                        intro h
                        obtain ⟨p3669, p3670, ea, eb⟩ := c3_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        grind [sz]
                      have hn643 : ¬ c4 v0 (node v1 (node v1 (node v1 v1))) := by
                        intro h
                        obtain ⟨p3671, p3672, p3673, ea, eb⟩ := c4_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        grind [sz]
                      have hn644 : ¬ c5 v0 (node v1 (node v1 (node v1 v1))) := by
                        intro h
                        obtain ⟨p3674, p3675, p3676, ea, eb⟩ := c5_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        grind [sz]
                      rw [op_free hn640 hn641 hn642 hn643 hn644]
                      show v0 = (op (node p3003 v1) (node v0 (node v1 (node v1 (node v1 v1)))))
                      by_cases hm645 : c1 (node p3003 v1) (node v0 (node v1 (node v1 (node v1 v1))))
                      · obtain ⟨p3677, p3678, p3679, ea645, eb645⟩ := c1_elim hm645
                        have e645_0 : (node v1 p3678) = p3003 := by grind
                        subst e645_0
                        have e645_1 : v1 = p3677 := by grind
                        subst e645_1
                        have e645_2 : v0 = p3679 := by grind
                        subst e645_2
                        rw [op_c1 hm645]
                        show v0 = v0
                        rfl
                      · by_cases hm646 : c2 (node p3003 v1) (node v0 (node v1 (node v1 (node v1 v1))))
                        · obtain ⟨p3710, p3711, p3712, p3713, ea646, eb646⟩ := c2_elim hm646
                          have e646_0 : (node (node p3711 p3712) p3711) = v1 := by grind
                          subst e646_0
                          have e646_1 : p3003 = p3710 := by grind
                          subst e646_1
                          have e646_2 : v0 = p3713 := by grind
                          subst e646_2
                          rw [op_c2 hm645 hm646]
                          show v0 = v0
                          rfl
                        · have hn647 : ¬ c3 (node p3003 v1) (node v0 (node v1 (node v1 (node v1 v1)))) := by
                            intro h
                            obtain ⟨p3748, p3749, ea, eb⟩ := c3_elim h
                            have s1 := congrArg sz ea
                            have s2 := congrArg sz eb
                            grind [sz]
                          have hy648 : c4 (node p3003 v1) (node v0 (node v1 (node v1 (node v1 v1)))) := c4_intro p3003 v1 v0
                          rw [op_c4 hm645 hm646 hn647 hy648]
                          show v0 = v0
                          rfl
          · rw [op_free hm1 hm154 hm184 hm339 hm494]
            show v0 = (op (op (node v1 v2) v1) (op v0 (op v1 (op v1 (op v1 v1)))))
            by_cases hm649 : c1 (node v1 v2) v1
            · obtain ⟨p3753, p3754, p3755, ea649, eb649⟩ := c1_elim hm649
              have e649_0 : (node p3755 (node p3755 (node p3755 (node p3755 p3755)))) = v1 := by grind
              subst e649_0
              have e649_1 : p3755 = v2 := by grind
              subst e649_1
              have e649_2 : p3755 = p3753 := by grind
              subst e649_2
              have e649_3 : (node p3755 (node p3755 (node p3755 p3755))) = p3754 := by grind
              subst e649_3
              rw [op_c1 hm649]
              show v0 = (op p3755 (op v0 (op (node p3755 (node p3755 (node p3755 (node p3755 p3755)))) (op (node p3755 (node p3755 (node p3755 (node p3755 p3755)))) (op (node p3755 (node p3755 (node p3755 (node p3755 p3755)))) (node p3755 (node p3755 (node p3755 (node p3755 p3755)))))))))
              have hn650 : ¬ c1 (node p3755 (node p3755 (node p3755 (node p3755 p3755)))) (node p3755 (node p3755 (node p3755 (node p3755 p3755)))) := by
                intro h
                obtain ⟨p3774, p3775, p3776, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn651 : ¬ c2 (node p3755 (node p3755 (node p3755 (node p3755 p3755)))) (node p3755 (node p3755 (node p3755 (node p3755 p3755)))) := by
                intro h
                obtain ⟨p3777, p3778, p3779, p3780, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn652 : ¬ c3 (node p3755 (node p3755 (node p3755 (node p3755 p3755)))) (node p3755 (node p3755 (node p3755 (node p3755 p3755)))) := by
                intro h
                obtain ⟨p3781, p3782, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn653 : ¬ c4 (node p3755 (node p3755 (node p3755 (node p3755 p3755)))) (node p3755 (node p3755 (node p3755 (node p3755 p3755)))) := by
                intro h
                obtain ⟨p3783, p3784, p3785, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn654 : ¬ c5 (node p3755 (node p3755 (node p3755 (node p3755 p3755)))) (node p3755 (node p3755 (node p3755 (node p3755 p3755)))) := by
                intro h
                obtain ⟨p3786, p3787, p3788, ea, eb⟩ := c5_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              rw [op_free hn650 hn651 hn652 hn653 hn654]
              show v0 = (op p3755 (op v0 (op (node p3755 (node p3755 (node p3755 (node p3755 p3755)))) (op (node p3755 (node p3755 (node p3755 (node p3755 p3755)))) (node (node p3755 (node p3755 (node p3755 (node p3755 p3755)))) (node p3755 (node p3755 (node p3755 (node p3755 p3755)))))))))
              have hn655 : ¬ c1 (node p3755 (node p3755 (node p3755 (node p3755 p3755)))) (node (node p3755 (node p3755 (node p3755 (node p3755 p3755)))) (node p3755 (node p3755 (node p3755 (node p3755 p3755))))) := by
                intro h
                obtain ⟨p3789, p3790, p3791, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn656 : ¬ c2 (node p3755 (node p3755 (node p3755 (node p3755 p3755)))) (node (node p3755 (node p3755 (node p3755 (node p3755 p3755)))) (node p3755 (node p3755 (node p3755 (node p3755 p3755))))) := by
                intro h
                obtain ⟨p3792, p3793, p3794, p3795, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn657 : ¬ c3 (node p3755 (node p3755 (node p3755 (node p3755 p3755)))) (node (node p3755 (node p3755 (node p3755 (node p3755 p3755)))) (node p3755 (node p3755 (node p3755 (node p3755 p3755))))) := by
                intro h
                obtain ⟨p3796, p3797, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn658 : ¬ c4 (node p3755 (node p3755 (node p3755 (node p3755 p3755)))) (node (node p3755 (node p3755 (node p3755 (node p3755 p3755)))) (node p3755 (node p3755 (node p3755 (node p3755 p3755))))) := by
                intro h
                obtain ⟨p3798, p3799, p3800, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn659 : ¬ c5 (node p3755 (node p3755 (node p3755 (node p3755 p3755)))) (node (node p3755 (node p3755 (node p3755 (node p3755 p3755)))) (node p3755 (node p3755 (node p3755 (node p3755 p3755))))) := by
                intro h
                obtain ⟨p3801, p3802, p3803, ea, eb⟩ := c5_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              rw [op_free hn655 hn656 hn657 hn658 hn659]
              show v0 = (op p3755 (op v0 (op (node p3755 (node p3755 (node p3755 (node p3755 p3755)))) (node (node p3755 (node p3755 (node p3755 (node p3755 p3755)))) (node (node p3755 (node p3755 (node p3755 (node p3755 p3755)))) (node p3755 (node p3755 (node p3755 (node p3755 p3755)))))))))
              have hn660 : ¬ c1 (node p3755 (node p3755 (node p3755 (node p3755 p3755)))) (node (node p3755 (node p3755 (node p3755 (node p3755 p3755)))) (node (node p3755 (node p3755 (node p3755 (node p3755 p3755)))) (node p3755 (node p3755 (node p3755 (node p3755 p3755)))))) := by
                intro h
                obtain ⟨p3804, p3805, p3806, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn661 : ¬ c2 (node p3755 (node p3755 (node p3755 (node p3755 p3755)))) (node (node p3755 (node p3755 (node p3755 (node p3755 p3755)))) (node (node p3755 (node p3755 (node p3755 (node p3755 p3755)))) (node p3755 (node p3755 (node p3755 (node p3755 p3755)))))) := by
                intro h
                obtain ⟨p3807, p3808, p3809, p3810, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn662 : ¬ c3 (node p3755 (node p3755 (node p3755 (node p3755 p3755)))) (node (node p3755 (node p3755 (node p3755 (node p3755 p3755)))) (node (node p3755 (node p3755 (node p3755 (node p3755 p3755)))) (node p3755 (node p3755 (node p3755 (node p3755 p3755)))))) := by
                intro h
                obtain ⟨p3811, p3812, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn663 : ¬ c4 (node p3755 (node p3755 (node p3755 (node p3755 p3755)))) (node (node p3755 (node p3755 (node p3755 (node p3755 p3755)))) (node (node p3755 (node p3755 (node p3755 (node p3755 p3755)))) (node p3755 (node p3755 (node p3755 (node p3755 p3755)))))) := by
                intro h
                obtain ⟨p3813, p3814, p3815, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn664 : ¬ c5 (node p3755 (node p3755 (node p3755 (node p3755 p3755)))) (node (node p3755 (node p3755 (node p3755 (node p3755 p3755)))) (node (node p3755 (node p3755 (node p3755 (node p3755 p3755)))) (node p3755 (node p3755 (node p3755 (node p3755 p3755)))))) := by
                intro h
                obtain ⟨p3816, p3817, p3818, ea, eb⟩ := c5_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              rw [op_free hn660 hn661 hn662 hn663 hn664]
              show v0 = (op p3755 (op v0 (node (node p3755 (node p3755 (node p3755 (node p3755 p3755)))) (node (node p3755 (node p3755 (node p3755 (node p3755 p3755)))) (node (node p3755 (node p3755 (node p3755 (node p3755 p3755)))) (node p3755 (node p3755 (node p3755 (node p3755 p3755)))))))))
              have hn665 : ¬ c1 v0 (node (node p3755 (node p3755 (node p3755 (node p3755 p3755)))) (node (node p3755 (node p3755 (node p3755 (node p3755 p3755)))) (node (node p3755 (node p3755 (node p3755 (node p3755 p3755)))) (node p3755 (node p3755 (node p3755 (node p3755 p3755))))))) := by
                intro h
                obtain ⟨p3819, p3820, p3821, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn666 : ¬ c2 v0 (node (node p3755 (node p3755 (node p3755 (node p3755 p3755)))) (node (node p3755 (node p3755 (node p3755 (node p3755 p3755)))) (node (node p3755 (node p3755 (node p3755 (node p3755 p3755)))) (node p3755 (node p3755 (node p3755 (node p3755 p3755))))))) := by
                intro h
                obtain ⟨p3822, p3823, p3824, p3825, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn667 : ¬ c3 v0 (node (node p3755 (node p3755 (node p3755 (node p3755 p3755)))) (node (node p3755 (node p3755 (node p3755 (node p3755 p3755)))) (node (node p3755 (node p3755 (node p3755 (node p3755 p3755)))) (node p3755 (node p3755 (node p3755 (node p3755 p3755))))))) := by
                intro h
                obtain ⟨p3826, p3827, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn668 : ¬ c4 v0 (node (node p3755 (node p3755 (node p3755 (node p3755 p3755)))) (node (node p3755 (node p3755 (node p3755 (node p3755 p3755)))) (node (node p3755 (node p3755 (node p3755 (node p3755 p3755)))) (node p3755 (node p3755 (node p3755 (node p3755 p3755))))))) := by
                intro h
                obtain ⟨p3828, p3829, p3830, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn669 : ¬ c5 v0 (node (node p3755 (node p3755 (node p3755 (node p3755 p3755)))) (node (node p3755 (node p3755 (node p3755 (node p3755 p3755)))) (node (node p3755 (node p3755 (node p3755 (node p3755 p3755)))) (node p3755 (node p3755 (node p3755 (node p3755 p3755))))))) := by
                intro h
                obtain ⟨p3831, p3832, p3833, ea, eb⟩ := c5_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              rw [op_free hn665 hn666 hn667 hn668 hn669]
              show v0 = (op p3755 (node v0 (node (node p3755 (node p3755 (node p3755 (node p3755 p3755)))) (node (node p3755 (node p3755 (node p3755 (node p3755 p3755)))) (node (node p3755 (node p3755 (node p3755 (node p3755 p3755)))) (node p3755 (node p3755 (node p3755 (node p3755 p3755)))))))))
              have hn670 : ¬ c1 p3755 (node v0 (node (node p3755 (node p3755 (node p3755 (node p3755 p3755)))) (node (node p3755 (node p3755 (node p3755 (node p3755 p3755)))) (node (node p3755 (node p3755 (node p3755 (node p3755 p3755)))) (node p3755 (node p3755 (node p3755 (node p3755 p3755)))))))) := by
                intro h
                obtain ⟨p3834, p3835, p3836, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hn671 : ¬ c2 p3755 (node v0 (node (node p3755 (node p3755 (node p3755 (node p3755 p3755)))) (node (node p3755 (node p3755 (node p3755 (node p3755 p3755)))) (node (node p3755 (node p3755 (node p3755 (node p3755 p3755)))) (node p3755 (node p3755 (node p3755 (node p3755 p3755)))))))) := by
                intro h
                obtain ⟨p3837, p3838, p3839, p3840, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                grind [sz]
              have hy672 : c3 p3755 (node v0 (node (node p3755 (node p3755 (node p3755 (node p3755 p3755)))) (node (node p3755 (node p3755 (node p3755 (node p3755 p3755)))) (node (node p3755 (node p3755 (node p3755 (node p3755 p3755)))) (node p3755 (node p3755 (node p3755 (node p3755 p3755)))))))) := c3_intro p3755 v0
              rw [op_c3 hn670 hn671 hy672]
              show v0 = v0
              rfl
            · by_cases hm673 : c2 (node v1 v2) v1
              · obtain ⟨p3843, p3844, p3845, p3846, ea673, eb673⟩ := c2_elim hm673
                have e673_0 : (node p3846 (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node p3844 p3845) p3844))))) = v1 := by grind
                subst e673_0
                have e673_1 : (node (node p3844 p3845) p3844) = v2 := by grind
                subst e673_1
                have e673_2 : (node p3846 (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node p3844 p3845) p3844))))) = p3843 := by grind
                subst e673_2
                rw [op_c2 hm649 hm673]
                show v0 = (op p3846 (op v0 (op (node p3846 (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node p3844 p3845) p3844))))) (op (node p3846 (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node p3844 p3845) p3844))))) (op (node p3846 (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node p3844 p3845) p3844))))) (node p3846 (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node p3844 p3845) p3844))))))))))
                have hn674 : ¬ c1 (node p3846 (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node p3844 p3845) p3844))))) (node p3846 (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node p3844 p3845) p3844))))) := by
                  intro h
                  obtain ⟨p3869, p3870, p3871, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn675 : ¬ c2 (node p3846 (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node p3844 p3845) p3844))))) (node p3846 (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node p3844 p3845) p3844))))) := by
                  intro h
                  obtain ⟨p3872, p3873, p3874, p3875, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn676 : ¬ c3 (node p3846 (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node p3844 p3845) p3844))))) (node p3846 (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node p3844 p3845) p3844))))) := by
                  intro h
                  obtain ⟨p3876, p3877, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn677 : ¬ c4 (node p3846 (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node p3844 p3845) p3844))))) (node p3846 (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node p3844 p3845) p3844))))) := by
                  intro h
                  obtain ⟨p3878, p3879, p3880, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn678 : ¬ c5 (node p3846 (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node p3844 p3845) p3844))))) (node p3846 (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node p3844 p3845) p3844))))) := by
                  intro h
                  obtain ⟨p3881, p3882, p3883, ea, eb⟩ := c5_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                rw [op_free hn674 hn675 hn676 hn677 hn678]
                show v0 = (op p3846 (op v0 (op (node p3846 (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node p3844 p3845) p3844))))) (op (node p3846 (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node p3844 p3845) p3844))))) (node (node p3846 (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node p3844 p3845) p3844))))) (node p3846 (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node p3844 p3845) p3844))))))))))
                have hn679 : ¬ c1 (node p3846 (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node p3844 p3845) p3844))))) (node (node p3846 (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node p3844 p3845) p3844))))) (node p3846 (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node p3844 p3845) p3844)))))) := by
                  intro h
                  obtain ⟨p3884, p3885, p3886, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn680 : ¬ c2 (node p3846 (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node p3844 p3845) p3844))))) (node (node p3846 (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node p3844 p3845) p3844))))) (node p3846 (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node p3844 p3845) p3844)))))) := by
                  intro h
                  obtain ⟨p3887, p3888, p3889, p3890, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn681 : ¬ c3 (node p3846 (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node p3844 p3845) p3844))))) (node (node p3846 (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node p3844 p3845) p3844))))) (node p3846 (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node p3844 p3845) p3844)))))) := by
                  intro h
                  obtain ⟨p3891, p3892, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn682 : ¬ c4 (node p3846 (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node p3844 p3845) p3844))))) (node (node p3846 (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node p3844 p3845) p3844))))) (node p3846 (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node p3844 p3845) p3844)))))) := by
                  intro h
                  obtain ⟨p3893, p3894, p3895, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn683 : ¬ c5 (node p3846 (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node p3844 p3845) p3844))))) (node (node p3846 (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node p3844 p3845) p3844))))) (node p3846 (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node p3844 p3845) p3844)))))) := by
                  intro h
                  obtain ⟨p3896, p3897, p3898, ea, eb⟩ := c5_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                rw [op_free hn679 hn680 hn681 hn682 hn683]
                show v0 = (op p3846 (op v0 (op (node p3846 (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node p3844 p3845) p3844))))) (node (node p3846 (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node p3844 p3845) p3844))))) (node (node p3846 (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node p3844 p3845) p3844))))) (node p3846 (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node p3844 p3845) p3844))))))))))
                have hn684 : ¬ c1 (node p3846 (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node p3844 p3845) p3844))))) (node (node p3846 (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node p3844 p3845) p3844))))) (node (node p3846 (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node p3844 p3845) p3844))))) (node p3846 (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node p3844 p3845) p3844))))))) := by
                  intro h
                  obtain ⟨p3899, p3900, p3901, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn685 : ¬ c2 (node p3846 (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node p3844 p3845) p3844))))) (node (node p3846 (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node p3844 p3845) p3844))))) (node (node p3846 (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node p3844 p3845) p3844))))) (node p3846 (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node p3844 p3845) p3844))))))) := by
                  intro h
                  obtain ⟨p3902, p3903, p3904, p3905, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn686 : ¬ c3 (node p3846 (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node p3844 p3845) p3844))))) (node (node p3846 (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node p3844 p3845) p3844))))) (node (node p3846 (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node p3844 p3845) p3844))))) (node p3846 (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node p3844 p3845) p3844))))))) := by
                  intro h
                  obtain ⟨p3906, p3907, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn687 : ¬ c4 (node p3846 (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node p3844 p3845) p3844))))) (node (node p3846 (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node p3844 p3845) p3844))))) (node (node p3846 (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node p3844 p3845) p3844))))) (node p3846 (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node p3844 p3845) p3844))))))) := by
                  intro h
                  obtain ⟨p3908, p3909, p3910, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn688 : ¬ c5 (node p3846 (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node p3844 p3845) p3844))))) (node (node p3846 (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node p3844 p3845) p3844))))) (node (node p3846 (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node p3844 p3845) p3844))))) (node p3846 (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node p3844 p3845) p3844))))))) := by
                  intro h
                  obtain ⟨p3911, p3912, p3913, ea, eb⟩ := c5_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                rw [op_free hn684 hn685 hn686 hn687 hn688]
                show v0 = (op p3846 (op v0 (node (node p3846 (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node p3844 p3845) p3844))))) (node (node p3846 (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node p3844 p3845) p3844))))) (node (node p3846 (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node p3844 p3845) p3844))))) (node p3846 (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node p3844 p3845) p3844))))))))))
                have hn689 : ¬ c1 v0 (node (node p3846 (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node p3844 p3845) p3844))))) (node (node p3846 (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node p3844 p3845) p3844))))) (node (node p3846 (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node p3844 p3845) p3844))))) (node p3846 (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node p3844 p3845) p3844)))))))) := by
                  intro h
                  obtain ⟨p3914, p3915, p3916, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn690 : ¬ c2 v0 (node (node p3846 (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node p3844 p3845) p3844))))) (node (node p3846 (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node p3844 p3845) p3844))))) (node (node p3846 (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node p3844 p3845) p3844))))) (node p3846 (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node p3844 p3845) p3844)))))))) := by
                  intro h
                  obtain ⟨p3917, p3918, p3919, p3920, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn691 : ¬ c3 v0 (node (node p3846 (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node p3844 p3845) p3844))))) (node (node p3846 (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node p3844 p3845) p3844))))) (node (node p3846 (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node p3844 p3845) p3844))))) (node p3846 (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node p3844 p3845) p3844)))))))) := by
                  intro h
                  obtain ⟨p3921, p3922, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn692 : ¬ c4 v0 (node (node p3846 (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node p3844 p3845) p3844))))) (node (node p3846 (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node p3844 p3845) p3844))))) (node (node p3846 (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node p3844 p3845) p3844))))) (node p3846 (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node p3844 p3845) p3844)))))))) := by
                  intro h
                  obtain ⟨p3923, p3924, p3925, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn693 : ¬ c5 v0 (node (node p3846 (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node p3844 p3845) p3844))))) (node (node p3846 (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node p3844 p3845) p3844))))) (node (node p3846 (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node p3844 p3845) p3844))))) (node p3846 (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node p3844 p3845) p3844)))))))) := by
                  intro h
                  obtain ⟨p3926, p3927, p3928, ea, eb⟩ := c5_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                rw [op_free hn689 hn690 hn691 hn692 hn693]
                show v0 = (op p3846 (node v0 (node (node p3846 (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node p3844 p3845) p3844))))) (node (node p3846 (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node p3844 p3845) p3844))))) (node (node p3846 (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node p3844 p3845) p3844))))) (node p3846 (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node p3844 p3845) p3844))))))))))
                have hn694 : ¬ c1 p3846 (node v0 (node (node p3846 (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node p3844 p3845) p3844))))) (node (node p3846 (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node p3844 p3845) p3844))))) (node (node p3846 (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node p3844 p3845) p3844))))) (node p3846 (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node p3844 p3845) p3844))))))))) := by
                  intro h
                  obtain ⟨p3929, p3930, p3931, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn695 : ¬ c2 p3846 (node v0 (node (node p3846 (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node p3844 p3845) p3844))))) (node (node p3846 (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node p3844 p3845) p3844))))) (node (node p3846 (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node p3844 p3845) p3844))))) (node p3846 (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node p3844 p3845) p3844))))))))) := by
                  intro h
                  obtain ⟨p3932, p3933, p3934, p3935, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hn696 : ¬ c3 p3846 (node v0 (node (node p3846 (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node p3844 p3845) p3844))))) (node (node p3846 (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node p3844 p3845) p3844))))) (node (node p3846 (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node p3844 p3845) p3844))))) (node p3846 (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node p3844 p3845) p3844))))))))) := by
                  intro h
                  obtain ⟨p3936, p3937, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  have w := c1_intro (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node p3844 p3845) p3844)))) (node (node p3844 p3845) p3844)
                  grind [sz]
                have hn697 : ¬ c4 p3846 (node v0 (node (node p3846 (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node p3844 p3845) p3844))))) (node (node p3846 (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node p3844 p3845) p3844))))) (node (node p3846 (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node p3844 p3845) p3844))))) (node p3846 (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node p3844 p3845) p3844))))))))) := by
                  intro h
                  obtain ⟨p3956, p3957, p3958, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                have hy698 : c5 p3846 (node v0 (node (node p3846 (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node p3844 p3845) p3844))))) (node (node p3846 (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node p3844 p3845) p3844))))) (node (node p3846 (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node p3844 p3845) p3844))))) (node p3846 (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node (node p3844 p3845) p3844) (node (node p3844 p3845) p3844))))))))) := c5_intro p3846 v0 (node (node p3844 p3845) p3844)
                rw [op_c5 hn694 hn695 hn696 hn697 hy698]
                show v0 = v0
                rfl
              · have hn699 : ¬ c3 (node v1 v2) v1 := by
                  intro h
                  obtain ⟨p3962, p3963, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  grind [sz]
                by_cases hm700 : c4 (node v1 v2) v1
                · obtain ⟨p3964, p3965, p3966, ea700, eb700⟩ := c4_elim hm700
                  have e700_0 : (node p3966 (node v2 (node v2 (node v2 v2)))) = v1 := by grind
                  subst e700_0
                  have e700_1 : (node p3966 (node v2 (node v2 (node v2 v2)))) = p3964 := by grind
                  subst e700_1
                  have e700_2 : v2 = p3965 := by grind
                  subst e700_2
                  rw [op_c4 hm649 hm673 hn699 hm700]
                  show v0 = (op p3966 (op v0 (op (node p3966 (node v2 (node v2 (node v2 v2)))) (op (node p3966 (node v2 (node v2 (node v2 v2)))) (op (node p3966 (node v2 (node v2 (node v2 v2)))) (node p3966 (node v2 (node v2 (node v2 v2)))))))))
                  have hn701 : ¬ c1 (node p3966 (node v2 (node v2 (node v2 v2)))) (node p3966 (node v2 (node v2 (node v2 v2)))) := by
                    intro h
                    obtain ⟨p3992, p3993, p3994, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn702 : ¬ c2 (node p3966 (node v2 (node v2 (node v2 v2)))) (node p3966 (node v2 (node v2 (node v2 v2)))) := by
                    intro h
                    obtain ⟨p3995, p3996, p3997, p3998, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn703 : ¬ c3 (node p3966 (node v2 (node v2 (node v2 v2)))) (node p3966 (node v2 (node v2 (node v2 v2)))) := by
                    intro h
                    obtain ⟨p3999, p4000, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn704 : ¬ c4 (node p3966 (node v2 (node v2 (node v2 v2)))) (node p3966 (node v2 (node v2 (node v2 v2)))) := by
                    intro h
                    obtain ⟨p4001, p4002, p4003, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn705 : ¬ c5 (node p3966 (node v2 (node v2 (node v2 v2)))) (node p3966 (node v2 (node v2 (node v2 v2)))) := by
                    intro h
                    obtain ⟨p4004, p4005, p4006, ea, eb⟩ := c5_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  rw [op_free hn701 hn702 hn703 hn704 hn705]
                  show v0 = (op p3966 (op v0 (op (node p3966 (node v2 (node v2 (node v2 v2)))) (op (node p3966 (node v2 (node v2 (node v2 v2)))) (node (node p3966 (node v2 (node v2 (node v2 v2)))) (node p3966 (node v2 (node v2 (node v2 v2)))))))))
                  have hn706 : ¬ c1 (node p3966 (node v2 (node v2 (node v2 v2)))) (node (node p3966 (node v2 (node v2 (node v2 v2)))) (node p3966 (node v2 (node v2 (node v2 v2))))) := by
                    intro h
                    obtain ⟨p4007, p4008, p4009, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn707 : ¬ c2 (node p3966 (node v2 (node v2 (node v2 v2)))) (node (node p3966 (node v2 (node v2 (node v2 v2)))) (node p3966 (node v2 (node v2 (node v2 v2))))) := by
                    intro h
                    obtain ⟨p4010, p4011, p4012, p4013, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn708 : ¬ c3 (node p3966 (node v2 (node v2 (node v2 v2)))) (node (node p3966 (node v2 (node v2 (node v2 v2)))) (node p3966 (node v2 (node v2 (node v2 v2))))) := by
                    intro h
                    obtain ⟨p4014, p4015, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn709 : ¬ c4 (node p3966 (node v2 (node v2 (node v2 v2)))) (node (node p3966 (node v2 (node v2 (node v2 v2)))) (node p3966 (node v2 (node v2 (node v2 v2))))) := by
                    intro h
                    obtain ⟨p4016, p4017, p4018, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn710 : ¬ c5 (node p3966 (node v2 (node v2 (node v2 v2)))) (node (node p3966 (node v2 (node v2 (node v2 v2)))) (node p3966 (node v2 (node v2 (node v2 v2))))) := by
                    intro h
                    obtain ⟨p4019, p4020, p4021, ea, eb⟩ := c5_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  rw [op_free hn706 hn707 hn708 hn709 hn710]
                  show v0 = (op p3966 (op v0 (op (node p3966 (node v2 (node v2 (node v2 v2)))) (node (node p3966 (node v2 (node v2 (node v2 v2)))) (node (node p3966 (node v2 (node v2 (node v2 v2)))) (node p3966 (node v2 (node v2 (node v2 v2)))))))))
                  have hn711 : ¬ c1 (node p3966 (node v2 (node v2 (node v2 v2)))) (node (node p3966 (node v2 (node v2 (node v2 v2)))) (node (node p3966 (node v2 (node v2 (node v2 v2)))) (node p3966 (node v2 (node v2 (node v2 v2)))))) := by
                    intro h
                    obtain ⟨p4022, p4023, p4024, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn712 : ¬ c2 (node p3966 (node v2 (node v2 (node v2 v2)))) (node (node p3966 (node v2 (node v2 (node v2 v2)))) (node (node p3966 (node v2 (node v2 (node v2 v2)))) (node p3966 (node v2 (node v2 (node v2 v2)))))) := by
                    intro h
                    obtain ⟨p4025, p4026, p4027, p4028, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn713 : ¬ c3 (node p3966 (node v2 (node v2 (node v2 v2)))) (node (node p3966 (node v2 (node v2 (node v2 v2)))) (node (node p3966 (node v2 (node v2 (node v2 v2)))) (node p3966 (node v2 (node v2 (node v2 v2)))))) := by
                    intro h
                    obtain ⟨p4029, p4030, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn714 : ¬ c4 (node p3966 (node v2 (node v2 (node v2 v2)))) (node (node p3966 (node v2 (node v2 (node v2 v2)))) (node (node p3966 (node v2 (node v2 (node v2 v2)))) (node p3966 (node v2 (node v2 (node v2 v2)))))) := by
                    intro h
                    obtain ⟨p4031, p4032, p4033, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn715 : ¬ c5 (node p3966 (node v2 (node v2 (node v2 v2)))) (node (node p3966 (node v2 (node v2 (node v2 v2)))) (node (node p3966 (node v2 (node v2 (node v2 v2)))) (node p3966 (node v2 (node v2 (node v2 v2)))))) := by
                    intro h
                    obtain ⟨p4034, p4035, p4036, ea, eb⟩ := c5_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  rw [op_free hn711 hn712 hn713 hn714 hn715]
                  show v0 = (op p3966 (op v0 (node (node p3966 (node v2 (node v2 (node v2 v2)))) (node (node p3966 (node v2 (node v2 (node v2 v2)))) (node (node p3966 (node v2 (node v2 (node v2 v2)))) (node p3966 (node v2 (node v2 (node v2 v2)))))))))
                  have hn716 : ¬ c1 v0 (node (node p3966 (node v2 (node v2 (node v2 v2)))) (node (node p3966 (node v2 (node v2 (node v2 v2)))) (node (node p3966 (node v2 (node v2 (node v2 v2)))) (node p3966 (node v2 (node v2 (node v2 v2))))))) := by
                    intro h
                    obtain ⟨p4037, p4038, p4039, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn717 : ¬ c2 v0 (node (node p3966 (node v2 (node v2 (node v2 v2)))) (node (node p3966 (node v2 (node v2 (node v2 v2)))) (node (node p3966 (node v2 (node v2 (node v2 v2)))) (node p3966 (node v2 (node v2 (node v2 v2))))))) := by
                    intro h
                    obtain ⟨p4040, p4041, p4042, p4043, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn718 : ¬ c3 v0 (node (node p3966 (node v2 (node v2 (node v2 v2)))) (node (node p3966 (node v2 (node v2 (node v2 v2)))) (node (node p3966 (node v2 (node v2 (node v2 v2)))) (node p3966 (node v2 (node v2 (node v2 v2))))))) := by
                    intro h
                    obtain ⟨p4044, p4045, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn719 : ¬ c4 v0 (node (node p3966 (node v2 (node v2 (node v2 v2)))) (node (node p3966 (node v2 (node v2 (node v2 v2)))) (node (node p3966 (node v2 (node v2 (node v2 v2)))) (node p3966 (node v2 (node v2 (node v2 v2))))))) := by
                    intro h
                    obtain ⟨p4046, p4047, p4048, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn720 : ¬ c5 v0 (node (node p3966 (node v2 (node v2 (node v2 v2)))) (node (node p3966 (node v2 (node v2 (node v2 v2)))) (node (node p3966 (node v2 (node v2 (node v2 v2)))) (node p3966 (node v2 (node v2 (node v2 v2))))))) := by
                    intro h
                    obtain ⟨p4049, p4050, p4051, ea, eb⟩ := c5_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  rw [op_free hn716 hn717 hn718 hn719 hn720]
                  show v0 = (op p3966 (node v0 (node (node p3966 (node v2 (node v2 (node v2 v2)))) (node (node p3966 (node v2 (node v2 (node v2 v2)))) (node (node p3966 (node v2 (node v2 (node v2 v2)))) (node p3966 (node v2 (node v2 (node v2 v2)))))))))
                  have hn721 : ¬ c1 p3966 (node v0 (node (node p3966 (node v2 (node v2 (node v2 v2)))) (node (node p3966 (node v2 (node v2 (node v2 v2)))) (node (node p3966 (node v2 (node v2 (node v2 v2)))) (node p3966 (node v2 (node v2 (node v2 v2)))))))) := by
                    intro h
                    obtain ⟨p4052, p4053, p4054, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn722 : ¬ c2 p3966 (node v0 (node (node p3966 (node v2 (node v2 (node v2 v2)))) (node (node p3966 (node v2 (node v2 (node v2 v2)))) (node (node p3966 (node v2 (node v2 (node v2 v2)))) (node p3966 (node v2 (node v2 (node v2 v2)))))))) := by
                    intro h
                    obtain ⟨p4055, p4056, p4057, p4058, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn723 : ¬ c3 p3966 (node v0 (node (node p3966 (node v2 (node v2 (node v2 v2)))) (node (node p3966 (node v2 (node v2 (node v2 v2)))) (node (node p3966 (node v2 (node v2 (node v2 v2)))) (node p3966 (node v2 (node v2 (node v2 v2)))))))) := by
                    intro h
                    obtain ⟨p4059, p4060, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    have w := c1_intro p3966 (node p3966 (node p3966 (node p3966 p3966))) p3966
                    grind [sz]
                  have hn724 : ¬ c4 p3966 (node v0 (node (node p3966 (node v2 (node v2 (node v2 v2)))) (node (node p3966 (node v2 (node v2 (node v2 v2)))) (node (node p3966 (node v2 (node v2 (node v2 v2)))) (node p3966 (node v2 (node v2 (node v2 v2)))))))) := by
                    intro h
                    obtain ⟨p4079, p4080, p4081, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hy725 : c5 p3966 (node v0 (node (node p3966 (node v2 (node v2 (node v2 v2)))) (node (node p3966 (node v2 (node v2 (node v2 v2)))) (node (node p3966 (node v2 (node v2 (node v2 v2)))) (node p3966 (node v2 (node v2 (node v2 v2)))))))) := c5_intro p3966 v0 v2
                  rw [op_c5 hn721 hn722 hn723 hn724 hy725]
                  show v0 = v0
                  rfl
                · have hn726 : ¬ c5 (node v1 v2) v1 := by
                    intro h
                    obtain ⟨p4085, p4086, p4087, ea, eb⟩ := c5_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  rw [op_free hm649 hm673 hn699 hm700 hn726]
                  show v0 = (op (node (node v1 v2) v1) (op v0 (op v1 (op v1 (op v1 v1)))))
                  have hn727 : ¬ c1 v1 v1 := by
                    intro h
                    obtain ⟨p4088, p4089, p4090, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn728 : ¬ c2 v1 v1 := by
                    intro h
                    obtain ⟨p4091, p4092, p4093, p4094, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn729 : ¬ c3 v1 v1 := by
                    intro h
                    obtain ⟨p4095, p4096, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn730 : ¬ c4 v1 v1 := by
                    intro h
                    obtain ⟨p4097, p4098, p4099, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn731 : ¬ c5 v1 v1 := by
                    intro h
                    obtain ⟨p4100, p4101, p4102, ea, eb⟩ := c5_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  rw [op_free hn727 hn728 hn729 hn730 hn731]
                  show v0 = (op (node (node v1 v2) v1) (op v0 (op v1 (op v1 (node v1 v1)))))
                  have hn732 : ¬ c1 v1 (node v1 v1) := by
                    intro h
                    obtain ⟨p4103, p4104, p4105, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn733 : ¬ c2 v1 (node v1 v1) := by
                    intro h
                    obtain ⟨p4106, p4107, p4108, p4109, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn734 : ¬ c3 v1 (node v1 v1) := by
                    intro h
                    obtain ⟨p4110, p4111, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn735 : ¬ c4 v1 (node v1 v1) := by
                    intro h
                    obtain ⟨p4112, p4113, p4114, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn736 : ¬ c5 v1 (node v1 v1) := by
                    intro h
                    obtain ⟨p4115, p4116, p4117, ea, eb⟩ := c5_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  rw [op_free hn732 hn733 hn734 hn735 hn736]
                  show v0 = (op (node (node v1 v2) v1) (op v0 (op v1 (node v1 (node v1 v1)))))
                  have hn737 : ¬ c1 v1 (node v1 (node v1 v1)) := by
                    intro h
                    obtain ⟨p4118, p4119, p4120, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn738 : ¬ c2 v1 (node v1 (node v1 v1)) := by
                    intro h
                    obtain ⟨p4121, p4122, p4123, p4124, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn739 : ¬ c3 v1 (node v1 (node v1 v1)) := by
                    intro h
                    obtain ⟨p4125, p4126, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn740 : ¬ c4 v1 (node v1 (node v1 v1)) := by
                    intro h
                    obtain ⟨p4127, p4128, p4129, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn741 : ¬ c5 v1 (node v1 (node v1 v1)) := by
                    intro h
                    obtain ⟨p4130, p4131, p4132, ea, eb⟩ := c5_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  rw [op_free hn737 hn738 hn739 hn740 hn741]
                  show v0 = (op (node (node v1 v2) v1) (op v0 (node v1 (node v1 (node v1 v1)))))
                  have hn742 : ¬ c1 v0 (node v1 (node v1 (node v1 v1))) := by
                    intro h
                    obtain ⟨p4133, p4134, p4135, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn743 : ¬ c2 v0 (node v1 (node v1 (node v1 v1))) := by
                    intro h
                    obtain ⟨p4136, p4137, p4138, p4139, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn744 : ¬ c3 v0 (node v1 (node v1 (node v1 v1))) := by
                    intro h
                    obtain ⟨p4140, p4141, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn745 : ¬ c4 v0 (node v1 (node v1 (node v1 v1))) := by
                    intro h
                    obtain ⟨p4142, p4143, p4144, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  have hn746 : ¬ c5 v0 (node v1 (node v1 (node v1 v1))) := by
                    intro h
                    obtain ⟨p4145, p4146, p4147, ea, eb⟩ := c5_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    grind [sz]
                  rw [op_free hn742 hn743 hn744 hn745 hn746]
                  show v0 = (op (node (node v1 v2) v1) (node v0 (node v1 (node v1 (node v1 v1)))))
                  have hy747 : c1 (node (node v1 v2) v1) (node v0 (node v1 (node v1 (node v1 v1)))) := c1_intro v1 v2 v0
                  rw [op_c1 hy747]
                  show v0 = v0
                  rfl

end MDLab.TermModel.A8cc7b4ef44

#print axioms MDLab.TermModel.A8cc7b4ef44.law
