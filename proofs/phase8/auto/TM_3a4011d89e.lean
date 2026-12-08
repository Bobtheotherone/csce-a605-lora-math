/-!
# A term model for  x = (((y*y)*x)*(x*y))*(x*z)  (9 rules)

Written by p8/leanmodel9.py from the exact completion (p8/kb9.py) of the law.  Carrier: all binary trees;
product: the first rule whose left side the pair matches, else the node.  Core Lean 4, no imports.
-/

namespace MDLab.TermModel.A3a4011d89e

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

/-- rule 1:  (node (node (node X0 X0) X1) (node X1 X0)) * (node X1 X2)  ->  X1 -/
def c1 (a b : Tr) : Prop := a = (node (node (node (l (l (l a))) (l (l (l a)))) (r (l a))) (node (r (l a)) (l (l (l a))))) ∧ b = (node (r (l a)) (r b))

instance (a b : Tr) : Decidable (c1 a b) := by unfold c1; exact inferInstance

theorem c1_elim {a b : Tr} (h : c1 a b) : ∃ X0 X1 X2, a = (node (node (node X0 X0) X1) (node X1 X0)) ∧ b = (node X1 X2) :=
  ⟨(l (l (l a))), (r (l a)), (r b), h.1, h.2⟩

theorem c1_intro (X0 X1 X2 : Tr) : c1 (node (node (node X0 X0) X1) (node X1 X0)) (node X1 X2) := by
  simp [c1, l, r]

/-- rule 2:  (node (node (node X0 X0) (node (node (node X1 X1) X2) X3)) X2) * (node (node (node (node X1 X1) X2) X3) X4)  ->  (node (node (node X1 X1) X2) X3) -/
def c2 (a b : Tr) : Prop := a = (node (node (node (l (l (l a))) (l (l (l a)))) (node (node (node (l (l (l (r (l a))))) (l (l (l (r (l a)))))) (r (l (r (l a))))) (r (r (l a))))) (r (l (r (l a))))) ∧ b = (node (node (node (node (l (l (l (r (l a))))) (l (l (l (r (l a)))))) (r (l (r (l a))))) (r (r (l a)))) (r b))

instance (a b : Tr) : Decidable (c2 a b) := by unfold c2; exact inferInstance

theorem c2_elim {a b : Tr} (h : c2 a b) : ∃ X0 X1 X2 X3 X4, a = (node (node (node X0 X0) (node (node (node X1 X1) X2) X3)) X2) ∧ b = (node (node (node (node X1 X1) X2) X3) X4) :=
  ⟨(l (l (l a))), (l (l (l (r (l a))))), (r (l (r (l a)))), (r (r (l a))), (r b), h.1, h.2⟩

theorem c2_intro (X0 X1 X2 X3 X4 : Tr) : c2 (node (node (node X0 X0) (node (node (node X1 X1) X2) X3)) X2) (node (node (node (node X1 X1) X2) X3) X4) := by
  simp [c2, l, r]

/-- rule 3:  (node (node (node X0 X0) (node (node (node X1 X1) X2) (node X2 X1))) X2) * X2  ->  (node (node (node X1 X1) X2) (node X2 X1)) -/
def c3 (a b : Tr) : Prop := a = (node (node (node (l (l (l a))) (l (l (l a)))) (node (node (node (l (l (l (r (l a))))) (l (l (l (r (l a)))))) (r (l (r (l a))))) (node (r (l (r (l a)))) (l (l (l (r (l a)))))))) (r (l (r (l a))))) ∧ b = (r (l (r (l a))))

instance (a b : Tr) : Decidable (c3 a b) := by unfold c3; exact inferInstance

theorem c3_elim {a b : Tr} (h : c3 a b) : ∃ X0 X1 X2, a = (node (node (node X0 X0) (node (node (node X1 X1) X2) (node X2 X1))) X2) ∧ b = X2 :=
  ⟨(l (l (l a))), (l (l (l (r (l a))))), (r (l (r (l a)))), h.1, h.2⟩

theorem c3_intro (X0 X1 X2 : Tr) : c3 (node (node (node X0 X0) (node (node (node X1 X1) X2) (node X2 X1))) X2) X2 := by
  simp [c3, l, r]

/-- rule 4:  (node (node (node X0 X0) (node (node (node X1 X1) X2) (node X2 X1))) (node (node (node (node X1 X1) X2) (node X2 X1)) X0)) * X2  ->  (node (node (node X1 X1) X2) (node X2 X1)) -/
def c4 (a b : Tr) : Prop := a = (node (node (node (l (l (l a))) (l (l (l a)))) (node (node (node (l (l (l (r (l a))))) (l (l (l (r (l a)))))) (r (l (r (l a))))) (node (r (l (r (l a)))) (l (l (l (r (l a)))))))) (node (node (node (node (l (l (l (r (l a))))) (l (l (l (r (l a)))))) (r (l (r (l a))))) (node (r (l (r (l a)))) (l (l (l (r (l a))))))) (l (l (l a))))) ∧ b = (r (l (r (l a))))

instance (a b : Tr) : Decidable (c4 a b) := by unfold c4; exact inferInstance

theorem c4_elim {a b : Tr} (h : c4 a b) : ∃ X0 X1 X2, a = (node (node (node X0 X0) (node (node (node X1 X1) X2) (node X2 X1))) (node (node (node (node X1 X1) X2) (node X2 X1)) X0)) ∧ b = X2 :=
  ⟨(l (l (l a))), (l (l (l (r (l a))))), (r (l (r (l a)))), h.1, h.2⟩

theorem c4_intro (X0 X1 X2 : Tr) : c4 (node (node (node X0 X0) (node (node (node X1 X1) X2) (node X2 X1))) (node (node (node (node X1 X1) X2) (node X2 X1)) X0)) X2 := by
  simp [c4, l, r]

/-- rule 5:  (node (node (node X0 X0) (node (node (node X1 X1) (node (node (node X2 X2) X3) X4)) X3)) (node (node (node X2 X2) X3) X4)) * (node (node (node X2 X2) X3) X4)  ->  (node (node (node X1 X1) (node (node (node X2 X2) X3) X4)) X3) -/
def c5 (a b : Tr) : Prop := a = (node (node (node (l (l (l a))) (l (l (l a)))) (node (node (node (l (l (l (r (l a))))) (l (l (l (r (l a)))))) (node (node (node (l (l (l (r (l (r (l a))))))) (l (l (l (r (l (r (l a)))))))) (r (l (r (l (r (l a))))))) (r (r (l (r (l a))))))) (r (l (r (l (r (l a)))))))) (node (node (node (l (l (l (r (l (r (l a))))))) (l (l (l (r (l (r (l a)))))))) (r (l (r (l (r (l a))))))) (r (r (l (r (l a))))))) ∧ b = (node (node (node (l (l (l (r (l (r (l a))))))) (l (l (l (r (l (r (l a)))))))) (r (l (r (l (r (l a))))))) (r (r (l (r (l a))))))

instance (a b : Tr) : Decidable (c5 a b) := by unfold c5; exact inferInstance

theorem c5_elim {a b : Tr} (h : c5 a b) : ∃ X0 X1 X2 X3 X4, a = (node (node (node X0 X0) (node (node (node X1 X1) (node (node (node X2 X2) X3) X4)) X3)) (node (node (node X2 X2) X3) X4)) ∧ b = (node (node (node X2 X2) X3) X4) :=
  ⟨(l (l (l a))), (l (l (l (r (l a))))), (l (l (l (r (l (r (l a))))))), (r (l (r (l (r (l a)))))), (r (r (l (r (l a))))), h.1, h.2⟩

theorem c5_intro (X0 X1 X2 X3 X4 : Tr) : c5 (node (node (node X0 X0) (node (node (node X1 X1) (node (node (node X2 X2) X3) X4)) X3)) (node (node (node X2 X2) X3) X4)) (node (node (node X2 X2) X3) X4) := by
  simp [c5, l, r]

/-- rule 6:  (node (node (node X0 X0) (node X1 X1)) (node (node X1 X1) X1)) * (node (node X1 X1) X2)  ->  (node X1 X1) -/
def c6 (a b : Tr) : Prop := a = (node (node (node (l (l (l a))) (l (l (l a)))) (node (l (r (l a))) (l (r (l a))))) (node (node (l (r (l a))) (l (r (l a)))) (l (r (l a))))) ∧ b = (node (node (l (r (l a))) (l (r (l a)))) (r b))

instance (a b : Tr) : Decidable (c6 a b) := by unfold c6; exact inferInstance

theorem c6_elim {a b : Tr} (h : c6 a b) : ∃ X0 X1 X2, a = (node (node (node X0 X0) (node X1 X1)) (node (node X1 X1) X1)) ∧ b = (node (node X1 X1) X2) :=
  ⟨(l (l (l a))), (l (r (l a))), (r b), h.1, h.2⟩

theorem c6_intro (X0 X1 X2 : Tr) : c6 (node (node (node X0 X0) (node X1 X1)) (node (node X1 X1) X1)) (node (node X1 X1) X2) := by
  simp [c6, l, r]

/-- rule 7:  (node (node (node X0 X0) (node (node (node X1 X1) (node X2 X2)) (node (node X2 X2) X2))) (node X2 X2)) * (node X2 X2)  ->  (node (node (node X1 X1) (node X2 X2)) (node (node X2 X2) X2)) -/
def c7 (a b : Tr) : Prop := a = (node (node (node (l (l (l a))) (l (l (l a)))) (node (node (node (l (l (l (r (l a))))) (l (l (l (r (l a)))))) (node (l (r (l (r (l a))))) (l (r (l (r (l a))))))) (node (node (l (r (l (r (l a))))) (l (r (l (r (l a)))))) (l (r (l (r (l a)))))))) (node (l (r (l (r (l a))))) (l (r (l (r (l a))))))) ∧ b = (node (l (r (l (r (l a))))) (l (r (l (r (l a))))))

instance (a b : Tr) : Decidable (c7 a b) := by unfold c7; exact inferInstance

theorem c7_elim {a b : Tr} (h : c7 a b) : ∃ X0 X1 X2, a = (node (node (node X0 X0) (node (node (node X1 X1) (node X2 X2)) (node (node X2 X2) X2))) (node X2 X2)) ∧ b = (node X2 X2) :=
  ⟨(l (l (l a))), (l (l (l (r (l a))))), (l (r (l (r (l a))))), h.1, h.2⟩

theorem c7_intro (X0 X1 X2 : Tr) : c7 (node (node (node X0 X0) (node (node (node X1 X1) (node X2 X2)) (node (node X2 X2) X2))) (node X2 X2)) (node X2 X2) := by
  simp [c7, l, r]

/-- rule 8:  (node (node (node X0 X0) (node (node (node X1 X1) (node X2 X2)) (node (node X2 X2) X2))) (node (node (node (node X1 X1) (node X2 X2)) (node (node X2 X2) X2)) X0)) * (node X2 X2)  ->  (node (node (node X1 X1) (node X2 X2)) (node (node X2 X2) X2)) -/
def c8 (a b : Tr) : Prop := a = (node (node (node (l (l (l a))) (l (l (l a)))) (node (node (node (l (l (l (r (l a))))) (l (l (l (r (l a)))))) (node (l (r (l (r (l a))))) (l (r (l (r (l a))))))) (node (node (l (r (l (r (l a))))) (l (r (l (r (l a)))))) (l (r (l (r (l a)))))))) (node (node (node (node (l (l (l (r (l a))))) (l (l (l (r (l a)))))) (node (l (r (l (r (l a))))) (l (r (l (r (l a))))))) (node (node (l (r (l (r (l a))))) (l (r (l (r (l a)))))) (l (r (l (r (l a))))))) (l (l (l a))))) ∧ b = (node (l (r (l (r (l a))))) (l (r (l (r (l a))))))

instance (a b : Tr) : Decidable (c8 a b) := by unfold c8; exact inferInstance

theorem c8_elim {a b : Tr} (h : c8 a b) : ∃ X0 X1 X2, a = (node (node (node X0 X0) (node (node (node X1 X1) (node X2 X2)) (node (node X2 X2) X2))) (node (node (node (node X1 X1) (node X2 X2)) (node (node X2 X2) X2)) X0)) ∧ b = (node X2 X2) :=
  ⟨(l (l (l a))), (l (l (l (r (l a))))), (l (r (l (r (l a))))), h.1, h.2⟩

theorem c8_intro (X0 X1 X2 : Tr) : c8 (node (node (node X0 X0) (node (node (node X1 X1) (node X2 X2)) (node (node X2 X2) X2))) (node (node (node (node X1 X1) (node X2 X2)) (node (node X2 X2) X2)) X0)) (node X2 X2) := by
  simp [c8, l, r]

/-- rule 9:  (node (node (node X0 X0) (node (node (node X1 X1) (node (node (node X2 X2) X3) X4)) X3)) (node (node (node (node X1 X1) (node (node (node X2 X2) X3) X4)) X3) X0)) * (node (node (node X2 X2) X3) X4)  ->  (node (node (node X1 X1) (node (node (node X2 X2) X3) X4)) X3) -/
def c9 (a b : Tr) : Prop := a = (node (node (node (l (l (l a))) (l (l (l a)))) (node (node (node (l (l (l (r (l a))))) (l (l (l (r (l a)))))) (node (node (node (l (l (l (r (l (r (l a))))))) (l (l (l (r (l (r (l a)))))))) (r (l (r (l (r (l a))))))) (r (r (l (r (l a))))))) (r (l (r (l (r (l a)))))))) (node (node (node (node (l (l (l (r (l a))))) (l (l (l (r (l a)))))) (node (node (node (l (l (l (r (l (r (l a))))))) (l (l (l (r (l (r (l a)))))))) (r (l (r (l (r (l a))))))) (r (r (l (r (l a))))))) (r (l (r (l (r (l a))))))) (l (l (l a))))) ∧ b = (node (node (node (l (l (l (r (l (r (l a))))))) (l (l (l (r (l (r (l a)))))))) (r (l (r (l (r (l a))))))) (r (r (l (r (l a))))))

instance (a b : Tr) : Decidable (c9 a b) := by unfold c9; exact inferInstance

theorem c9_elim {a b : Tr} (h : c9 a b) : ∃ X0 X1 X2 X3 X4, a = (node (node (node X0 X0) (node (node (node X1 X1) (node (node (node X2 X2) X3) X4)) X3)) (node (node (node (node X1 X1) (node (node (node X2 X2) X3) X4)) X3) X0)) ∧ b = (node (node (node X2 X2) X3) X4) :=
  ⟨(l (l (l a))), (l (l (l (r (l a))))), (l (l (l (r (l (r (l a))))))), (r (l (r (l (r (l a)))))), (r (r (l (r (l a))))), h.1, h.2⟩

theorem c9_intro (X0 X1 X2 X3 X4 : Tr) : c9 (node (node (node X0 X0) (node (node (node X1 X1) (node (node (node X2 X2) X3) X4)) X3)) (node (node (node (node X1 X1) (node (node (node X2 X2) X3) X4)) X3) X0)) (node (node (node X2 X2) X3) X4) := by
  simp [c9, l, r]

def op (a b : Tr) : Tr := if c1 a b then (r (l a)) else if c2 a b then (node (node (node (l (l (l (r (l a))))) (l (l (l (r (l a)))))) (r (l (r (l a))))) (r (r (l a)))) else if c3 a b then (node (node (node (l (l (l (r (l a))))) (l (l (l (r (l a)))))) (r (l (r (l a))))) (node (r (l (r (l a)))) (l (l (l (r (l a))))))) else if c4 a b then (node (node (node (l (l (l (r (l a))))) (l (l (l (r (l a)))))) (r (l (r (l a))))) (node (r (l (r (l a)))) (l (l (l (r (l a))))))) else if c5 a b then (node (node (node (l (l (l (r (l a))))) (l (l (l (r (l a)))))) (node (node (node (l (l (l (r (l (r (l a))))))) (l (l (l (r (l (r (l a)))))))) (r (l (r (l (r (l a))))))) (r (r (l (r (l a))))))) (r (l (r (l (r (l a))))))) else if c6 a b then (node (l (r (l a))) (l (r (l a)))) else if c7 a b then (node (node (node (l (l (l (r (l a))))) (l (l (l (r (l a)))))) (node (l (r (l (r (l a))))) (l (r (l (r (l a))))))) (node (node (l (r (l (r (l a))))) (l (r (l (r (l a)))))) (l (r (l (r (l a))))))) else if c8 a b then (node (node (node (l (l (l (r (l a))))) (l (l (l (r (l a)))))) (node (l (r (l (r (l a))))) (l (r (l (r (l a))))))) (node (node (l (r (l (r (l a))))) (l (r (l (r (l a)))))) (l (r (l (r (l a))))))) else if c9 a b then (node (node (node (l (l (l (r (l a))))) (l (l (l (r (l a)))))) (node (node (node (l (l (l (r (l (r (l a))))))) (l (l (l (r (l (r (l a)))))))) (r (l (r (l (r (l a))))))) (r (r (l (r (l a))))))) (r (l (r (l (r (l a))))))) else node a b

theorem op_free {a b : Tr} (h1 : ¬ c1 a b) (h2 : ¬ c2 a b) (h3 : ¬ c3 a b) (h4 : ¬ c4 a b) (h5 : ¬ c5 a b) (h6 : ¬ c6 a b) (h7 : ¬ c7 a b) (h8 : ¬ c8 a b) (h9 : ¬ c9 a b) : op a b = node a b := by
  simp [op, h1, h2, h3, h4, h5, h6, h7, h8, h9]

theorem op_c1 {a b : Tr} (h1 : c1 a b) : op a b = (r (l a)) := by
  simp [op, h1]

theorem op_c2 {a b : Tr} (h1 : ¬ c1 a b) (h2 : c2 a b) : op a b = (node (node (node (l (l (l (r (l a))))) (l (l (l (r (l a)))))) (r (l (r (l a))))) (r (r (l a)))) := by
  simp [op, h1, h2]

theorem op_c3 {a b : Tr} (h1 : ¬ c1 a b) (h2 : ¬ c2 a b) (h3 : c3 a b) : op a b = (node (node (node (l (l (l (r (l a))))) (l (l (l (r (l a)))))) (r (l (r (l a))))) (node (r (l (r (l a)))) (l (l (l (r (l a))))))) := by
  simp [op, h1, h2, h3]

theorem op_c4 {a b : Tr} (h1 : ¬ c1 a b) (h2 : ¬ c2 a b) (h3 : ¬ c3 a b) (h4 : c4 a b) : op a b = (node (node (node (l (l (l (r (l a))))) (l (l (l (r (l a)))))) (r (l (r (l a))))) (node (r (l (r (l a)))) (l (l (l (r (l a))))))) := by
  simp [op, h1, h2, h3, h4]

theorem op_c5 {a b : Tr} (h1 : ¬ c1 a b) (h2 : ¬ c2 a b) (h3 : ¬ c3 a b) (h4 : ¬ c4 a b) (h5 : c5 a b) : op a b = (node (node (node (l (l (l (r (l a))))) (l (l (l (r (l a)))))) (node (node (node (l (l (l (r (l (r (l a))))))) (l (l (l (r (l (r (l a)))))))) (r (l (r (l (r (l a))))))) (r (r (l (r (l a))))))) (r (l (r (l (r (l a))))))) := by
  simp [op, h1, h2, h3, h4, h5]

theorem op_c6 {a b : Tr} (h1 : ¬ c1 a b) (h2 : ¬ c2 a b) (h3 : ¬ c3 a b) (h4 : ¬ c4 a b) (h5 : ¬ c5 a b) (h6 : c6 a b) : op a b = (node (l (r (l a))) (l (r (l a)))) := by
  simp [op, h1, h2, h3, h4, h5, h6]

theorem op_c7 {a b : Tr} (h1 : ¬ c1 a b) (h2 : ¬ c2 a b) (h3 : ¬ c3 a b) (h4 : ¬ c4 a b) (h5 : ¬ c5 a b) (h6 : ¬ c6 a b) (h7 : c7 a b) : op a b = (node (node (node (l (l (l (r (l a))))) (l (l (l (r (l a)))))) (node (l (r (l (r (l a))))) (l (r (l (r (l a))))))) (node (node (l (r (l (r (l a))))) (l (r (l (r (l a)))))) (l (r (l (r (l a))))))) := by
  simp [op, h1, h2, h3, h4, h5, h6, h7]

theorem op_c8 {a b : Tr} (h1 : ¬ c1 a b) (h2 : ¬ c2 a b) (h3 : ¬ c3 a b) (h4 : ¬ c4 a b) (h5 : ¬ c5 a b) (h6 : ¬ c6 a b) (h7 : ¬ c7 a b) (h8 : c8 a b) : op a b = (node (node (node (l (l (l (r (l a))))) (l (l (l (r (l a)))))) (node (l (r (l (r (l a))))) (l (r (l (r (l a))))))) (node (node (l (r (l (r (l a))))) (l (r (l (r (l a)))))) (l (r (l (r (l a))))))) := by
  simp [op, h1, h2, h3, h4, h5, h6, h7, h8]

theorem op_c9 {a b : Tr} (h1 : ¬ c1 a b) (h2 : ¬ c2 a b) (h3 : ¬ c3 a b) (h4 : ¬ c4 a b) (h5 : ¬ c5 a b) (h6 : ¬ c6 a b) (h7 : ¬ c7 a b) (h8 : ¬ c8 a b) (h9 : c9 a b) : op a b = (node (node (node (l (l (l (r (l a))))) (l (l (l (r (l a)))))) (node (node (node (l (l (l (r (l (r (l a))))))) (l (l (l (r (l (r (l a)))))))) (r (l (r (l (r (l a))))))) (r (r (l (r (l a))))))) (r (l (r (l (r (l a))))))) := by
  simp [op, h1, h2, h3, h4, h5, h6, h7, h8, h9]

theorem law (v0 v1 v2 : Tr) : v0 = (op (op (op (op v1 v1) v0) (op v0 v1)) (op v0 v2)) := by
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
    obtain ⟨p1003, p1004, p1005, p1006, p1007, ea, eb⟩ := c2_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  have hn3 : ¬ c3 v1 v1 := by
    intro h
    obtain ⟨p1008, p1009, p1010, ea, eb⟩ := c3_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  have hn4 : ¬ c4 v1 v1 := by
    intro h
    obtain ⟨p1011, p1012, p1013, ea, eb⟩ := c4_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  have hn5 : ¬ c5 v1 v1 := by
    intro h
    obtain ⟨p1014, p1015, p1016, p1017, p1018, ea, eb⟩ := c5_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  have hn6 : ¬ c6 v1 v1 := by
    intro h
    obtain ⟨p1019, p1020, p1021, ea, eb⟩ := c6_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  have hn7 : ¬ c7 v1 v1 := by
    intro h
    obtain ⟨p1022, p1023, p1024, ea, eb⟩ := c7_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  have hn8 : ¬ c8 v1 v1 := by
    intro h
    obtain ⟨p1025, p1026, p1027, ea, eb⟩ := c8_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  have hn9 : ¬ c9 v1 v1 := by
    intro h
    obtain ⟨p1028, p1029, p1030, p1031, p1032, ea, eb⟩ := c9_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  rw [op_free hn1 hn2 hn3 hn4 hn5 hn6 hn7 hn8 hn9]
  show v0 = (op (op (op (node v1 v1) v0) (op v0 v1)) (op v0 v2))
  have hn10 : ¬ c1 (node v1 v1) v0 := by
    intro h
    obtain ⟨p1033, p1034, p1035, ea, eb⟩ := c1_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  have hn11 : ¬ c2 (node v1 v1) v0 := by
    intro h
    obtain ⟨p1036, p1037, p1038, p1039, p1040, ea, eb⟩ := c2_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  have hn12 : ¬ c3 (node v1 v1) v0 := by
    intro h
    obtain ⟨p1041, p1042, p1043, ea, eb⟩ := c3_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  have hn13 : ¬ c4 (node v1 v1) v0 := by
    intro h
    obtain ⟨p1044, p1045, p1046, ea, eb⟩ := c4_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  have hn14 : ¬ c5 (node v1 v1) v0 := by
    intro h
    obtain ⟨p1047, p1048, p1049, p1050, p1051, ea, eb⟩ := c5_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  have hn15 : ¬ c6 (node v1 v1) v0 := by
    intro h
    obtain ⟨p1052, p1053, p1054, ea, eb⟩ := c6_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  have hn16 : ¬ c7 (node v1 v1) v0 := by
    intro h
    obtain ⟨p1055, p1056, p1057, ea, eb⟩ := c7_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  have hn17 : ¬ c8 (node v1 v1) v0 := by
    intro h
    obtain ⟨p1058, p1059, p1060, ea, eb⟩ := c8_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  have hn18 : ¬ c9 (node v1 v1) v0 := by
    intro h
    obtain ⟨p1061, p1062, p1063, p1064, p1065, ea, eb⟩ := c9_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  rw [op_free hn10 hn11 hn12 hn13 hn14 hn15 hn16 hn17 hn18]
  show v0 = (op (op (node (node v1 v1) v0) (op v0 v1)) (op v0 v2))
  by_cases hm19 : c1 v0 v1
  · obtain ⟨p1066, p1067, p1068, ea19, eb19⟩ := c1_elim hm19
    have e19_0 : (node (node (node p1066 p1066) p1067) (node p1067 p1066)) = v0 := by grind
    subst e19_0
    have e19_1 : (node p1067 p1068) = v1 := by grind
    subst e19_1
    rw [op_c1 hm19]
    show (node (node (node p1066 p1066) p1067) (node p1067 p1066)) = (op (op (node (node (node p1067 p1068) (node p1067 p1068)) (node (node (node p1066 p1066) p1067) (node p1067 p1066))) p1067) (op (node (node (node p1066 p1066) p1067) (node p1067 p1066)) v2))
    have hn20 : ¬ c1 (node (node (node p1067 p1068) (node p1067 p1068)) (node (node (node p1066 p1066) p1067) (node p1067 p1066))) p1067 := by
      intro h
      obtain ⟨p1072, p1073, p1074, ea, eb⟩ := c1_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    have hn21 : ¬ c2 (node (node (node p1067 p1068) (node p1067 p1068)) (node (node (node p1066 p1066) p1067) (node p1067 p1066))) p1067 := by
      intro h
      obtain ⟨p1075, p1076, p1077, p1078, p1079, ea, eb⟩ := c2_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    have hn22 : ¬ c3 (node (node (node p1067 p1068) (node p1067 p1068)) (node (node (node p1066 p1066) p1067) (node p1067 p1066))) p1067 := by
      intro h
      obtain ⟨p1080, p1081, p1082, ea, eb⟩ := c3_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    have hn23 : ¬ c4 (node (node (node p1067 p1068) (node p1067 p1068)) (node (node (node p1066 p1066) p1067) (node p1067 p1066))) p1067 := by
      intro h
      obtain ⟨p1083, p1084, p1085, ea, eb⟩ := c4_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    have hn24 : ¬ c5 (node (node (node p1067 p1068) (node p1067 p1068)) (node (node (node p1066 p1066) p1067) (node p1067 p1066))) p1067 := by
      intro h
      obtain ⟨p1086, p1087, p1088, p1089, p1090, ea, eb⟩ := c5_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    have hn25 : ¬ c6 (node (node (node p1067 p1068) (node p1067 p1068)) (node (node (node p1066 p1066) p1067) (node p1067 p1066))) p1067 := by
      intro h
      obtain ⟨p1091, p1092, p1093, ea, eb⟩ := c6_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    have hn26 : ¬ c7 (node (node (node p1067 p1068) (node p1067 p1068)) (node (node (node p1066 p1066) p1067) (node p1067 p1066))) p1067 := by
      intro h
      obtain ⟨p1094, p1095, p1096, ea, eb⟩ := c7_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    have hn27 : ¬ c8 (node (node (node p1067 p1068) (node p1067 p1068)) (node (node (node p1066 p1066) p1067) (node p1067 p1066))) p1067 := by
      intro h
      obtain ⟨p1097, p1098, p1099, ea, eb⟩ := c8_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    have hn28 : ¬ c9 (node (node (node p1067 p1068) (node p1067 p1068)) (node (node (node p1066 p1066) p1067) (node p1067 p1066))) p1067 := by
      intro h
      obtain ⟨p1100, p1101, p1102, p1103, p1104, ea, eb⟩ := c9_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    rw [op_free hn20 hn21 hn22 hn23 hn24 hn25 hn26 hn27 hn28]
    show (node (node (node p1066 p1066) p1067) (node p1067 p1066)) = (op (node (node (node (node p1067 p1068) (node p1067 p1068)) (node (node (node p1066 p1066) p1067) (node p1067 p1066))) p1067) (op (node (node (node p1066 p1066) p1067) (node p1067 p1066)) v2))
    by_cases hm29 : c1 (node (node (node p1066 p1066) p1067) (node p1067 p1066)) v2
    · obtain ⟨p1105, p1106, p1107, ea29, eb29⟩ := c1_elim hm29
      have e29_0 : (node p1067 p1107) = v2 := by grind
      subst e29_0
      have e29_1 : p1066 = p1105 := by grind
      subst e29_1
      have e29_2 : p1067 = p1106 := by grind
      subst e29_2
      rw [op_c1 hm29]
      show (node (node (node p1066 p1066) p1067) (node p1067 p1066)) = (op (node (node (node (node p1067 p1068) (node p1067 p1068)) (node (node (node p1066 p1066) p1067) (node p1067 p1066))) p1067) p1067)
      have hn30 : ¬ c1 (node (node (node (node p1067 p1068) (node p1067 p1068)) (node (node (node p1066 p1066) p1067) (node p1067 p1066))) p1067) p1067 := by
        intro h
        obtain ⟨p1111, p1112, p1113, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn31 : ¬ c2 (node (node (node (node p1067 p1068) (node p1067 p1068)) (node (node (node p1066 p1066) p1067) (node p1067 p1066))) p1067) p1067 := by
        intro h
        obtain ⟨p1114, p1115, p1116, p1117, p1118, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hy32 : c3 (node (node (node (node p1067 p1068) (node p1067 p1068)) (node (node (node p1066 p1066) p1067) (node p1067 p1066))) p1067) p1067 := c3_intro (node p1067 p1068) p1066 p1067
      rw [op_c3 hn30 hn31 hy32]
      show (node (node (node p1066 p1066) p1067) (node p1067 p1066)) = (node (node (node p1066 p1066) p1067) (node p1067 p1066))
      rfl
    · have hn33 : ¬ c2 (node (node (node p1066 p1066) p1067) (node p1067 p1066)) v2 := by
        intro h
        obtain ⟨p1122, p1123, p1124, p1125, p1126, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn34 : ¬ c3 (node (node (node p1066 p1066) p1067) (node p1067 p1066)) v2 := by
        intro h
        obtain ⟨p1127, p1128, p1129, ea, eb⟩ := c3_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      by_cases hm35 : c4 (node (node (node p1066 p1066) p1067) (node p1067 p1066)) v2
      · obtain ⟨p1130, p1131, p1132, ea35, eb35⟩ := c4_elim hm35
        have e35_0 : (node (node (node p1131 p1131) v2) (node v2 p1131)) = p1067 := by grind
        subst e35_0
        have e35_1 : p1066 = p1130 := by grind
        subst e35_1
        have e35_2 : v2 = p1132 := by grind
        subst e35_2
        rw [op_c4 hm29 hn33 hn34 hm35]
        show (node (node (node p1066 p1066) (node (node (node p1131 p1131) v2) (node v2 p1131))) (node (node (node (node p1131 p1131) v2) (node v2 p1131)) p1066)) = (op (node (node (node (node (node (node (node p1131 p1131) v2) (node v2 p1131)) p1068) (node (node (node (node p1131 p1131) v2) (node v2 p1131)) p1068)) (node (node (node p1066 p1066) (node (node (node p1131 p1131) v2) (node v2 p1131))) (node (node (node (node p1131 p1131) v2) (node v2 p1131)) p1066))) (node (node (node p1131 p1131) v2) (node v2 p1131))) (node (node (node p1131 p1131) v2) (node v2 p1131)))
        have hn36 : ¬ c1 (node (node (node (node (node (node (node p1131 p1131) v2) (node v2 p1131)) p1068) (node (node (node (node p1131 p1131) v2) (node v2 p1131)) p1068)) (node (node (node p1066 p1066) (node (node (node p1131 p1131) v2) (node v2 p1131))) (node (node (node (node p1131 p1131) v2) (node v2 p1131)) p1066))) (node (node (node p1131 p1131) v2) (node v2 p1131))) (node (node (node p1131 p1131) v2) (node v2 p1131)) := by
          intro h
          obtain ⟨p1139, p1140, p1141, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn37 : ¬ c2 (node (node (node (node (node (node (node p1131 p1131) v2) (node v2 p1131)) p1068) (node (node (node (node p1131 p1131) v2) (node v2 p1131)) p1068)) (node (node (node p1066 p1066) (node (node (node p1131 p1131) v2) (node v2 p1131))) (node (node (node (node p1131 p1131) v2) (node v2 p1131)) p1066))) (node (node (node p1131 p1131) v2) (node v2 p1131))) (node (node (node p1131 p1131) v2) (node v2 p1131)) := by
          intro h
          obtain ⟨p1142, p1143, p1144, p1145, p1146, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hy38 : c3 (node (node (node (node (node (node (node p1131 p1131) v2) (node v2 p1131)) p1068) (node (node (node (node p1131 p1131) v2) (node v2 p1131)) p1068)) (node (node (node p1066 p1066) (node (node (node p1131 p1131) v2) (node v2 p1131))) (node (node (node (node p1131 p1131) v2) (node v2 p1131)) p1066))) (node (node (node p1131 p1131) v2) (node v2 p1131))) (node (node (node p1131 p1131) v2) (node v2 p1131)) := c3_intro (node (node (node (node p1131 p1131) v2) (node v2 p1131)) p1068) p1066 (node (node (node p1131 p1131) v2) (node v2 p1131))
        rw [op_c3 hn36 hn37 hy38]
        show (node (node (node p1066 p1066) (node (node (node p1131 p1131) v2) (node v2 p1131))) (node (node (node (node p1131 p1131) v2) (node v2 p1131)) p1066)) = (node (node (node p1066 p1066) (node (node (node p1131 p1131) v2) (node v2 p1131))) (node (node (node (node p1131 p1131) v2) (node v2 p1131)) p1066))
        rfl
      · have hn39 : ¬ c5 (node (node (node p1066 p1066) p1067) (node p1067 p1066)) v2 := by
          intro h
          obtain ⟨p1150, p1151, p1152, p1153, p1154, ea, eb⟩ := c5_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn40 : ¬ c6 (node (node (node p1066 p1066) p1067) (node p1067 p1066)) v2 := by
          intro h
          obtain ⟨p1155, p1156, p1157, ea, eb⟩ := c6_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          have w := c1_intro p1066 (node p1066 p1066) p1157
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn41 : ¬ c7 (node (node (node p1066 p1066) p1067) (node p1067 p1066)) v2 := by
          intro h
          obtain ⟨p1161, p1162, p1163, ea, eb⟩ := c7_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        by_cases hm42 : c8 (node (node (node p1066 p1066) p1067) (node p1067 p1066)) v2
        · obtain ⟨p1164, p1165, p1166, ea42, eb42⟩ := c8_elim hm42
          have e42_0 : (node p1166 p1166) = v2 := by grind
          subst e42_0
          have e42_1 : (node (node (node p1165 p1165) (node p1166 p1166)) (node (node p1166 p1166) p1166)) = p1067 := by grind
          subst e42_1
          have e42_2 : p1066 = p1164 := by grind
          subst e42_2
          rw [op_c8 hm29 hn33 hn34 hm35 hn39 hn40 hn41 hm42]
          show (node (node (node p1066 p1066) (node (node (node p1165 p1165) (node p1166 p1166)) (node (node p1166 p1166) p1166))) (node (node (node (node p1165 p1165) (node p1166 p1166)) (node (node p1166 p1166) p1166)) p1066)) = (op (node (node (node (node (node (node (node p1165 p1165) (node p1166 p1166)) (node (node p1166 p1166) p1166)) p1068) (node (node (node (node p1165 p1165) (node p1166 p1166)) (node (node p1166 p1166) p1166)) p1068)) (node (node (node p1066 p1066) (node (node (node p1165 p1165) (node p1166 p1166)) (node (node p1166 p1166) p1166))) (node (node (node (node p1165 p1165) (node p1166 p1166)) (node (node p1166 p1166) p1166)) p1066))) (node (node (node p1165 p1165) (node p1166 p1166)) (node (node p1166 p1166) p1166))) (node (node (node p1165 p1165) (node p1166 p1166)) (node (node p1166 p1166) p1166)))
          have hn43 : ¬ c1 (node (node (node (node (node (node (node p1165 p1165) (node p1166 p1166)) (node (node p1166 p1166) p1166)) p1068) (node (node (node (node p1165 p1165) (node p1166 p1166)) (node (node p1166 p1166) p1166)) p1068)) (node (node (node p1066 p1066) (node (node (node p1165 p1165) (node p1166 p1166)) (node (node p1166 p1166) p1166))) (node (node (node (node p1165 p1165) (node p1166 p1166)) (node (node p1166 p1166) p1166)) p1066))) (node (node (node p1165 p1165) (node p1166 p1166)) (node (node p1166 p1166) p1166))) (node (node (node p1165 p1165) (node p1166 p1166)) (node (node p1166 p1166) p1166)) := by
            intro h
            obtain ⟨p1176, p1177, p1178, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn44 : ¬ c2 (node (node (node (node (node (node (node p1165 p1165) (node p1166 p1166)) (node (node p1166 p1166) p1166)) p1068) (node (node (node (node p1165 p1165) (node p1166 p1166)) (node (node p1166 p1166) p1166)) p1068)) (node (node (node p1066 p1066) (node (node (node p1165 p1165) (node p1166 p1166)) (node (node p1166 p1166) p1166))) (node (node (node (node p1165 p1165) (node p1166 p1166)) (node (node p1166 p1166) p1166)) p1066))) (node (node (node p1165 p1165) (node p1166 p1166)) (node (node p1166 p1166) p1166))) (node (node (node p1165 p1165) (node p1166 p1166)) (node (node p1166 p1166) p1166)) := by
            intro h
            obtain ⟨p1179, p1180, p1181, p1182, p1183, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hy45 : c3 (node (node (node (node (node (node (node p1165 p1165) (node p1166 p1166)) (node (node p1166 p1166) p1166)) p1068) (node (node (node (node p1165 p1165) (node p1166 p1166)) (node (node p1166 p1166) p1166)) p1068)) (node (node (node p1066 p1066) (node (node (node p1165 p1165) (node p1166 p1166)) (node (node p1166 p1166) p1166))) (node (node (node (node p1165 p1165) (node p1166 p1166)) (node (node p1166 p1166) p1166)) p1066))) (node (node (node p1165 p1165) (node p1166 p1166)) (node (node p1166 p1166) p1166))) (node (node (node p1165 p1165) (node p1166 p1166)) (node (node p1166 p1166) p1166)) := c3_intro (node (node (node (node p1165 p1165) (node p1166 p1166)) (node (node p1166 p1166) p1166)) p1068) p1066 (node (node (node p1165 p1165) (node p1166 p1166)) (node (node p1166 p1166) p1166))
          rw [op_c3 hn43 hn44 hy45]
          show (node (node (node p1066 p1066) (node (node (node p1165 p1165) (node p1166 p1166)) (node (node p1166 p1166) p1166))) (node (node (node (node p1165 p1165) (node p1166 p1166)) (node (node p1166 p1166) p1166)) p1066)) = (node (node (node p1066 p1066) (node (node (node p1165 p1165) (node p1166 p1166)) (node (node p1166 p1166) p1166))) (node (node (node (node p1165 p1165) (node p1166 p1166)) (node (node p1166 p1166) p1166)) p1066))
          rfl
        · by_cases hm46 : c9 (node (node (node p1066 p1066) p1067) (node p1067 p1066)) v2
          · obtain ⟨p1187, p1188, p1189, p1190, p1191, ea46, eb46⟩ := c9_elim hm46
            have e46_0 : (node (node (node p1189 p1189) p1190) p1191) = v2 := by grind
            subst e46_0
            have e46_1 : (node (node (node p1188 p1188) (node (node (node p1189 p1189) p1190) p1191)) p1190) = p1067 := by grind
            subst e46_1
            have e46_2 : p1066 = p1187 := by grind
            subst e46_2
            rw [op_c9 hm29 hn33 hn34 hm35 hn39 hn40 hn41 hm42 hm46]
            show (node (node (node p1066 p1066) (node (node (node p1188 p1188) (node (node (node p1189 p1189) p1190) p1191)) p1190)) (node (node (node (node p1188 p1188) (node (node (node p1189 p1189) p1190) p1191)) p1190) p1066)) = (op (node (node (node (node (node (node (node p1188 p1188) (node (node (node p1189 p1189) p1190) p1191)) p1190) p1068) (node (node (node (node p1188 p1188) (node (node (node p1189 p1189) p1190) p1191)) p1190) p1068)) (node (node (node p1066 p1066) (node (node (node p1188 p1188) (node (node (node p1189 p1189) p1190) p1191)) p1190)) (node (node (node (node p1188 p1188) (node (node (node p1189 p1189) p1190) p1191)) p1190) p1066))) (node (node (node p1188 p1188) (node (node (node p1189 p1189) p1190) p1191)) p1190)) (node (node (node p1188 p1188) (node (node (node p1189 p1189) p1190) p1191)) p1190))
            have hn47 : ¬ c1 (node (node (node (node (node (node (node p1188 p1188) (node (node (node p1189 p1189) p1190) p1191)) p1190) p1068) (node (node (node (node p1188 p1188) (node (node (node p1189 p1189) p1190) p1191)) p1190) p1068)) (node (node (node p1066 p1066) (node (node (node p1188 p1188) (node (node (node p1189 p1189) p1190) p1191)) p1190)) (node (node (node (node p1188 p1188) (node (node (node p1189 p1189) p1190) p1191)) p1190) p1066))) (node (node (node p1188 p1188) (node (node (node p1189 p1189) p1190) p1191)) p1190)) (node (node (node p1188 p1188) (node (node (node p1189 p1189) p1190) p1191)) p1190) := by
              intro h
              obtain ⟨p1206, p1207, p1208, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn48 : ¬ c2 (node (node (node (node (node (node (node p1188 p1188) (node (node (node p1189 p1189) p1190) p1191)) p1190) p1068) (node (node (node (node p1188 p1188) (node (node (node p1189 p1189) p1190) p1191)) p1190) p1068)) (node (node (node p1066 p1066) (node (node (node p1188 p1188) (node (node (node p1189 p1189) p1190) p1191)) p1190)) (node (node (node (node p1188 p1188) (node (node (node p1189 p1189) p1190) p1191)) p1190) p1066))) (node (node (node p1188 p1188) (node (node (node p1189 p1189) p1190) p1191)) p1190)) (node (node (node p1188 p1188) (node (node (node p1189 p1189) p1190) p1191)) p1190) := by
              intro h
              obtain ⟨p1209, p1210, p1211, p1212, p1213, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hy49 : c3 (node (node (node (node (node (node (node p1188 p1188) (node (node (node p1189 p1189) p1190) p1191)) p1190) p1068) (node (node (node (node p1188 p1188) (node (node (node p1189 p1189) p1190) p1191)) p1190) p1068)) (node (node (node p1066 p1066) (node (node (node p1188 p1188) (node (node (node p1189 p1189) p1190) p1191)) p1190)) (node (node (node (node p1188 p1188) (node (node (node p1189 p1189) p1190) p1191)) p1190) p1066))) (node (node (node p1188 p1188) (node (node (node p1189 p1189) p1190) p1191)) p1190)) (node (node (node p1188 p1188) (node (node (node p1189 p1189) p1190) p1191)) p1190) := c3_intro (node (node (node (node p1188 p1188) (node (node (node p1189 p1189) p1190) p1191)) p1190) p1068) p1066 (node (node (node p1188 p1188) (node (node (node p1189 p1189) p1190) p1191)) p1190)
            rw [op_c3 hn47 hn48 hy49]
            show (node (node (node p1066 p1066) (node (node (node p1188 p1188) (node (node (node p1189 p1189) p1190) p1191)) p1190)) (node (node (node (node p1188 p1188) (node (node (node p1189 p1189) p1190) p1191)) p1190) p1066)) = (node (node (node p1066 p1066) (node (node (node p1188 p1188) (node (node (node p1189 p1189) p1190) p1191)) p1190)) (node (node (node (node p1188 p1188) (node (node (node p1189 p1189) p1190) p1191)) p1190) p1066))
            rfl
          · rw [op_free hm29 hn33 hn34 hm35 hn39 hn40 hn41 hm42 hm46]
            show (node (node (node p1066 p1066) p1067) (node p1067 p1066)) = (op (node (node (node (node p1067 p1068) (node p1067 p1068)) (node (node (node p1066 p1066) p1067) (node p1067 p1066))) p1067) (node (node (node (node p1066 p1066) p1067) (node p1067 p1066)) v2))
            have hn50 : ¬ c1 (node (node (node (node p1067 p1068) (node p1067 p1068)) (node (node (node p1066 p1066) p1067) (node p1067 p1066))) p1067) (node (node (node (node p1066 p1066) p1067) (node p1067 p1066)) v2) := by
              intro h
              obtain ⟨p1217, p1218, p1219, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hy51 : c2 (node (node (node (node p1067 p1068) (node p1067 p1068)) (node (node (node p1066 p1066) p1067) (node p1067 p1066))) p1067) (node (node (node (node p1066 p1066) p1067) (node p1067 p1066)) v2) := c2_intro (node p1067 p1068) p1066 p1067 (node p1067 p1066) v2
            rw [op_c2 hn50 hy51]
            show (node (node (node p1066 p1066) p1067) (node p1067 p1066)) = (node (node (node p1066 p1066) p1067) (node p1067 p1066))
            rfl
  · by_cases hm52 : c2 v0 v1
    · obtain ⟨p1225, p1226, p1227, p1228, p1229, ea52, eb52⟩ := c2_elim hm52
      have e52_0 : (node (node (node p1225 p1225) (node (node (node p1226 p1226) p1227) p1228)) p1227) = v0 := by grind
      subst e52_0
      have e52_1 : (node (node (node (node p1226 p1226) p1227) p1228) p1229) = v1 := by grind
      subst e52_1
      rw [op_c2 hm19 hm52]
      show (node (node (node p1225 p1225) (node (node (node p1226 p1226) p1227) p1228)) p1227) = (op (op (node (node (node (node (node (node p1226 p1226) p1227) p1228) p1229) (node (node (node (node p1226 p1226) p1227) p1228) p1229)) (node (node (node p1225 p1225) (node (node (node p1226 p1226) p1227) p1228)) p1227)) (node (node (node p1226 p1226) p1227) p1228)) (op (node (node (node p1225 p1225) (node (node (node p1226 p1226) p1227) p1228)) p1227) v2))
      have hn53 : ¬ c1 (node (node (node (node (node (node p1226 p1226) p1227) p1228) p1229) (node (node (node (node p1226 p1226) p1227) p1228) p1229)) (node (node (node p1225 p1225) (node (node (node p1226 p1226) p1227) p1228)) p1227)) (node (node (node p1226 p1226) p1227) p1228) := by
        intro h
        obtain ⟨p1238, p1239, p1240, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn54 : ¬ c2 (node (node (node (node (node (node p1226 p1226) p1227) p1228) p1229) (node (node (node (node p1226 p1226) p1227) p1228) p1229)) (node (node (node p1225 p1225) (node (node (node p1226 p1226) p1227) p1228)) p1227)) (node (node (node p1226 p1226) p1227) p1228) := by
        intro h
        obtain ⟨p1241, p1242, p1243, p1244, p1245, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn55 : ¬ c3 (node (node (node (node (node (node p1226 p1226) p1227) p1228) p1229) (node (node (node (node p1226 p1226) p1227) p1228) p1229)) (node (node (node p1225 p1225) (node (node (node p1226 p1226) p1227) p1228)) p1227)) (node (node (node p1226 p1226) p1227) p1228) := by
        intro h
        obtain ⟨p1246, p1247, p1248, ea, eb⟩ := c3_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn56 : ¬ c4 (node (node (node (node (node (node p1226 p1226) p1227) p1228) p1229) (node (node (node (node p1226 p1226) p1227) p1228) p1229)) (node (node (node p1225 p1225) (node (node (node p1226 p1226) p1227) p1228)) p1227)) (node (node (node p1226 p1226) p1227) p1228) := by
        intro h
        obtain ⟨p1249, p1250, p1251, ea, eb⟩ := c4_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn57 : ¬ c5 (node (node (node (node (node (node p1226 p1226) p1227) p1228) p1229) (node (node (node (node p1226 p1226) p1227) p1228) p1229)) (node (node (node p1225 p1225) (node (node (node p1226 p1226) p1227) p1228)) p1227)) (node (node (node p1226 p1226) p1227) p1228) := by
        intro h
        obtain ⟨p1252, p1253, p1254, p1255, p1256, ea, eb⟩ := c5_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn58 : ¬ c6 (node (node (node (node (node (node p1226 p1226) p1227) p1228) p1229) (node (node (node (node p1226 p1226) p1227) p1228) p1229)) (node (node (node p1225 p1225) (node (node (node p1226 p1226) p1227) p1228)) p1227)) (node (node (node p1226 p1226) p1227) p1228) := by
        intro h
        obtain ⟨p1257, p1258, p1259, ea, eb⟩ := c6_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn59 : ¬ c7 (node (node (node (node (node (node p1226 p1226) p1227) p1228) p1229) (node (node (node (node p1226 p1226) p1227) p1228) p1229)) (node (node (node p1225 p1225) (node (node (node p1226 p1226) p1227) p1228)) p1227)) (node (node (node p1226 p1226) p1227) p1228) := by
        intro h
        obtain ⟨p1260, p1261, p1262, ea, eb⟩ := c7_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn60 : ¬ c8 (node (node (node (node (node (node p1226 p1226) p1227) p1228) p1229) (node (node (node (node p1226 p1226) p1227) p1228) p1229)) (node (node (node p1225 p1225) (node (node (node p1226 p1226) p1227) p1228)) p1227)) (node (node (node p1226 p1226) p1227) p1228) := by
        intro h
        obtain ⟨p1263, p1264, p1265, ea, eb⟩ := c8_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn61 : ¬ c9 (node (node (node (node (node (node p1226 p1226) p1227) p1228) p1229) (node (node (node (node p1226 p1226) p1227) p1228) p1229)) (node (node (node p1225 p1225) (node (node (node p1226 p1226) p1227) p1228)) p1227)) (node (node (node p1226 p1226) p1227) p1228) := by
        intro h
        obtain ⟨p1266, p1267, p1268, p1269, p1270, ea, eb⟩ := c9_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      rw [op_free hn53 hn54 hn55 hn56 hn57 hn58 hn59 hn60 hn61]
      show (node (node (node p1225 p1225) (node (node (node p1226 p1226) p1227) p1228)) p1227) = (op (node (node (node (node (node (node (node p1226 p1226) p1227) p1228) p1229) (node (node (node (node p1226 p1226) p1227) p1228) p1229)) (node (node (node p1225 p1225) (node (node (node p1226 p1226) p1227) p1228)) p1227)) (node (node (node p1226 p1226) p1227) p1228)) (op (node (node (node p1225 p1225) (node (node (node p1226 p1226) p1227) p1228)) p1227) v2))
      have hn62 : ¬ c1 (node (node (node p1225 p1225) (node (node (node p1226 p1226) p1227) p1228)) p1227) v2 := by
        intro h
        obtain ⟨p1271, p1272, p1273, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      by_cases hm63 : c2 (node (node (node p1225 p1225) (node (node (node p1226 p1226) p1227) p1228)) p1227) v2
      · obtain ⟨p1274, p1275, p1276, p1277, p1278, ea63, eb63⟩ := c2_elim hm63
        have e63_0 : (node (node (node (node p1226 p1226) p1227) p1228) p1278) = v2 := by grind
        subst e63_0
        have e63_1 : p1225 = p1274 := by grind
        subst e63_1
        have e63_2 : p1226 = p1275 := by grind
        subst e63_2
        have e63_3 : p1227 = p1276 := by grind
        subst e63_3
        have e63_4 : p1228 = p1277 := by grind
        subst e63_4
        rw [op_c2 hn62 hm63]
        show (node (node (node p1225 p1225) (node (node (node p1226 p1226) p1227) p1228)) p1227) = (op (node (node (node (node (node (node (node p1226 p1226) p1227) p1228) p1229) (node (node (node (node p1226 p1226) p1227) p1228) p1229)) (node (node (node p1225 p1225) (node (node (node p1226 p1226) p1227) p1228)) p1227)) (node (node (node p1226 p1226) p1227) p1228)) (node (node (node p1226 p1226) p1227) p1228))
        have hn64 : ¬ c1 (node (node (node (node (node (node (node p1226 p1226) p1227) p1228) p1229) (node (node (node (node p1226 p1226) p1227) p1228) p1229)) (node (node (node p1225 p1225) (node (node (node p1226 p1226) p1227) p1228)) p1227)) (node (node (node p1226 p1226) p1227) p1228)) (node (node (node p1226 p1226) p1227) p1228) := by
          intro h
          obtain ⟨p1287, p1288, p1289, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn65 : ¬ c2 (node (node (node (node (node (node (node p1226 p1226) p1227) p1228) p1229) (node (node (node (node p1226 p1226) p1227) p1228) p1229)) (node (node (node p1225 p1225) (node (node (node p1226 p1226) p1227) p1228)) p1227)) (node (node (node p1226 p1226) p1227) p1228)) (node (node (node p1226 p1226) p1227) p1228) := by
          intro h
          obtain ⟨p1290, p1291, p1292, p1293, p1294, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn66 : ¬ c3 (node (node (node (node (node (node (node p1226 p1226) p1227) p1228) p1229) (node (node (node (node p1226 p1226) p1227) p1228) p1229)) (node (node (node p1225 p1225) (node (node (node p1226 p1226) p1227) p1228)) p1227)) (node (node (node p1226 p1226) p1227) p1228)) (node (node (node p1226 p1226) p1227) p1228) := by
          intro h
          obtain ⟨p1295, p1296, p1297, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn67 : ¬ c4 (node (node (node (node (node (node (node p1226 p1226) p1227) p1228) p1229) (node (node (node (node p1226 p1226) p1227) p1228) p1229)) (node (node (node p1225 p1225) (node (node (node p1226 p1226) p1227) p1228)) p1227)) (node (node (node p1226 p1226) p1227) p1228)) (node (node (node p1226 p1226) p1227) p1228) := by
          intro h
          obtain ⟨p1298, p1299, p1300, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hy68 : c5 (node (node (node (node (node (node (node p1226 p1226) p1227) p1228) p1229) (node (node (node (node p1226 p1226) p1227) p1228) p1229)) (node (node (node p1225 p1225) (node (node (node p1226 p1226) p1227) p1228)) p1227)) (node (node (node p1226 p1226) p1227) p1228)) (node (node (node p1226 p1226) p1227) p1228) := c5_intro (node (node (node (node p1226 p1226) p1227) p1228) p1229) p1225 p1226 p1227 p1228
        rw [op_c5 hn64 hn65 hn66 hn67 hy68]
        show (node (node (node p1225 p1225) (node (node (node p1226 p1226) p1227) p1228)) p1227) = (node (node (node p1225 p1225) (node (node (node p1226 p1226) p1227) p1228)) p1227)
        rfl
      · by_cases hm69 : c3 (node (node (node p1225 p1225) (node (node (node p1226 p1226) p1227) p1228)) p1227) v2
        · obtain ⟨p1306, p1307, p1308, ea69, eb69⟩ := c3_elim hm69
          have e69_0 : p1227 = v2 := by grind
          subst e69_0
          have e69_1 : (node p1227 p1226) = p1228 := by grind
          subst e69_1
          have e69_2 : p1225 = p1306 := by grind
          subst e69_2
          have e69_3 : p1226 = p1307 := by grind
          subst e69_3
          have e69_4 : p1227 = p1308 := by grind
          subst e69_4
          rw [op_c3 hn62 hm63 hm69]
          show (node (node (node p1225 p1225) (node (node (node p1226 p1226) p1227) (node p1227 p1226))) p1227) = (op (node (node (node (node (node (node (node p1226 p1226) p1227) (node p1227 p1226)) p1229) (node (node (node (node p1226 p1226) p1227) (node p1227 p1226)) p1229)) (node (node (node p1225 p1225) (node (node (node p1226 p1226) p1227) (node p1227 p1226))) p1227)) (node (node (node p1226 p1226) p1227) (node p1227 p1226))) (node (node (node p1226 p1226) p1227) (node p1227 p1226)))
          have hn70 : ¬ c1 (node (node (node (node (node (node (node p1226 p1226) p1227) (node p1227 p1226)) p1229) (node (node (node (node p1226 p1226) p1227) (node p1227 p1226)) p1229)) (node (node (node p1225 p1225) (node (node (node p1226 p1226) p1227) (node p1227 p1226))) p1227)) (node (node (node p1226 p1226) p1227) (node p1227 p1226))) (node (node (node p1226 p1226) p1227) (node p1227 p1226)) := by
            intro h
            obtain ⟨p1320, p1321, p1322, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn71 : ¬ c2 (node (node (node (node (node (node (node p1226 p1226) p1227) (node p1227 p1226)) p1229) (node (node (node (node p1226 p1226) p1227) (node p1227 p1226)) p1229)) (node (node (node p1225 p1225) (node (node (node p1226 p1226) p1227) (node p1227 p1226))) p1227)) (node (node (node p1226 p1226) p1227) (node p1227 p1226))) (node (node (node p1226 p1226) p1227) (node p1227 p1226)) := by
            intro h
            obtain ⟨p1323, p1324, p1325, p1326, p1327, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn72 : ¬ c3 (node (node (node (node (node (node (node p1226 p1226) p1227) (node p1227 p1226)) p1229) (node (node (node (node p1226 p1226) p1227) (node p1227 p1226)) p1229)) (node (node (node p1225 p1225) (node (node (node p1226 p1226) p1227) (node p1227 p1226))) p1227)) (node (node (node p1226 p1226) p1227) (node p1227 p1226))) (node (node (node p1226 p1226) p1227) (node p1227 p1226)) := by
            intro h
            obtain ⟨p1328, p1329, p1330, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn73 : ¬ c4 (node (node (node (node (node (node (node p1226 p1226) p1227) (node p1227 p1226)) p1229) (node (node (node (node p1226 p1226) p1227) (node p1227 p1226)) p1229)) (node (node (node p1225 p1225) (node (node (node p1226 p1226) p1227) (node p1227 p1226))) p1227)) (node (node (node p1226 p1226) p1227) (node p1227 p1226))) (node (node (node p1226 p1226) p1227) (node p1227 p1226)) := by
            intro h
            obtain ⟨p1331, p1332, p1333, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hy74 : c5 (node (node (node (node (node (node (node p1226 p1226) p1227) (node p1227 p1226)) p1229) (node (node (node (node p1226 p1226) p1227) (node p1227 p1226)) p1229)) (node (node (node p1225 p1225) (node (node (node p1226 p1226) p1227) (node p1227 p1226))) p1227)) (node (node (node p1226 p1226) p1227) (node p1227 p1226))) (node (node (node p1226 p1226) p1227) (node p1227 p1226)) := c5_intro (node (node (node (node p1226 p1226) p1227) (node p1227 p1226)) p1229) p1225 p1226 p1227 (node p1227 p1226)
          rw [op_c5 hn70 hn71 hn72 hn73 hy74]
          show (node (node (node p1225 p1225) (node (node (node p1226 p1226) p1227) (node p1227 p1226))) p1227) = (node (node (node p1225 p1225) (node (node (node p1226 p1226) p1227) (node p1227 p1226))) p1227)
          rfl
        · have hn75 : ¬ c4 (node (node (node p1225 p1225) (node (node (node p1226 p1226) p1227) p1228)) p1227) v2 := by
            intro h
            obtain ⟨p1339, p1340, p1341, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          by_cases hm76 : c5 (node (node (node p1225 p1225) (node (node (node p1226 p1226) p1227) p1228)) p1227) v2
          · obtain ⟨p1342, p1343, p1344, p1345, p1346, ea76, eb76⟩ := c5_elim hm76
            have e76_0 : (node (node (node p1344 p1344) p1228) p1346) = v2 := by grind
            subst e76_0
            have e76_1 : (node (node (node p1344 p1344) p1228) p1346) = p1227 := by grind
            subst e76_1
            have e76_2 : p1225 = p1342 := by grind
            subst e76_2
            have e76_3 : p1226 = p1343 := by grind
            subst e76_3
            have e76_4 : p1228 = p1345 := by grind
            subst e76_4
            rw [op_c5 hn62 hm63 hm69 hn75 hm76]
            show (node (node (node p1225 p1225) (node (node (node p1226 p1226) (node (node (node p1344 p1344) p1228) p1346)) p1228)) (node (node (node p1344 p1344) p1228) p1346)) = (op (node (node (node (node (node (node (node p1226 p1226) (node (node (node p1344 p1344) p1228) p1346)) p1228) p1229) (node (node (node (node p1226 p1226) (node (node (node p1344 p1344) p1228) p1346)) p1228) p1229)) (node (node (node p1225 p1225) (node (node (node p1226 p1226) (node (node (node p1344 p1344) p1228) p1346)) p1228)) (node (node (node p1344 p1344) p1228) p1346))) (node (node (node p1226 p1226) (node (node (node p1344 p1344) p1228) p1346)) p1228)) (node (node (node p1226 p1226) (node (node (node p1344 p1344) p1228) p1346)) p1228))
            have hn77 : ¬ c1 (node (node (node (node (node (node (node p1226 p1226) (node (node (node p1344 p1344) p1228) p1346)) p1228) p1229) (node (node (node (node p1226 p1226) (node (node (node p1344 p1344) p1228) p1346)) p1228) p1229)) (node (node (node p1225 p1225) (node (node (node p1226 p1226) (node (node (node p1344 p1344) p1228) p1346)) p1228)) (node (node (node p1344 p1344) p1228) p1346))) (node (node (node p1226 p1226) (node (node (node p1344 p1344) p1228) p1346)) p1228)) (node (node (node p1226 p1226) (node (node (node p1344 p1344) p1228) p1346)) p1228) := by
              intro h
              obtain ⟨p1363, p1364, p1365, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn78 : ¬ c2 (node (node (node (node (node (node (node p1226 p1226) (node (node (node p1344 p1344) p1228) p1346)) p1228) p1229) (node (node (node (node p1226 p1226) (node (node (node p1344 p1344) p1228) p1346)) p1228) p1229)) (node (node (node p1225 p1225) (node (node (node p1226 p1226) (node (node (node p1344 p1344) p1228) p1346)) p1228)) (node (node (node p1344 p1344) p1228) p1346))) (node (node (node p1226 p1226) (node (node (node p1344 p1344) p1228) p1346)) p1228)) (node (node (node p1226 p1226) (node (node (node p1344 p1344) p1228) p1346)) p1228) := by
              intro h
              obtain ⟨p1366, p1367, p1368, p1369, p1370, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn79 : ¬ c3 (node (node (node (node (node (node (node p1226 p1226) (node (node (node p1344 p1344) p1228) p1346)) p1228) p1229) (node (node (node (node p1226 p1226) (node (node (node p1344 p1344) p1228) p1346)) p1228) p1229)) (node (node (node p1225 p1225) (node (node (node p1226 p1226) (node (node (node p1344 p1344) p1228) p1346)) p1228)) (node (node (node p1344 p1344) p1228) p1346))) (node (node (node p1226 p1226) (node (node (node p1344 p1344) p1228) p1346)) p1228)) (node (node (node p1226 p1226) (node (node (node p1344 p1344) p1228) p1346)) p1228) := by
              intro h
              obtain ⟨p1371, p1372, p1373, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn80 : ¬ c4 (node (node (node (node (node (node (node p1226 p1226) (node (node (node p1344 p1344) p1228) p1346)) p1228) p1229) (node (node (node (node p1226 p1226) (node (node (node p1344 p1344) p1228) p1346)) p1228) p1229)) (node (node (node p1225 p1225) (node (node (node p1226 p1226) (node (node (node p1344 p1344) p1228) p1346)) p1228)) (node (node (node p1344 p1344) p1228) p1346))) (node (node (node p1226 p1226) (node (node (node p1344 p1344) p1228) p1346)) p1228)) (node (node (node p1226 p1226) (node (node (node p1344 p1344) p1228) p1346)) p1228) := by
              intro h
              obtain ⟨p1374, p1375, p1376, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hy81 : c5 (node (node (node (node (node (node (node p1226 p1226) (node (node (node p1344 p1344) p1228) p1346)) p1228) p1229) (node (node (node (node p1226 p1226) (node (node (node p1344 p1344) p1228) p1346)) p1228) p1229)) (node (node (node p1225 p1225) (node (node (node p1226 p1226) (node (node (node p1344 p1344) p1228) p1346)) p1228)) (node (node (node p1344 p1344) p1228) p1346))) (node (node (node p1226 p1226) (node (node (node p1344 p1344) p1228) p1346)) p1228)) (node (node (node p1226 p1226) (node (node (node p1344 p1344) p1228) p1346)) p1228) := c5_intro (node (node (node (node p1226 p1226) (node (node (node p1344 p1344) p1228) p1346)) p1228) p1229) p1225 p1226 (node (node (node p1344 p1344) p1228) p1346) p1228
            rw [op_c5 hn77 hn78 hn79 hn80 hy81]
            show (node (node (node p1225 p1225) (node (node (node p1226 p1226) (node (node (node p1344 p1344) p1228) p1346)) p1228)) (node (node (node p1344 p1344) p1228) p1346)) = (node (node (node p1225 p1225) (node (node (node p1226 p1226) (node (node (node p1344 p1344) p1228) p1346)) p1228)) (node (node (node p1344 p1344) p1228) p1346))
            rfl
          · have hn82 : ¬ c6 (node (node (node p1225 p1225) (node (node (node p1226 p1226) p1227) p1228)) p1227) v2 := by
              intro h
              obtain ⟨p1382, p1383, p1384, ea, eb⟩ := c6_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            by_cases hm83 : c7 (node (node (node p1225 p1225) (node (node (node p1226 p1226) p1227) p1228)) p1227) v2
            · obtain ⟨p1385, p1386, p1387, ea83, eb83⟩ := c7_elim hm83
              have e83_0 : (node p1387 p1387) = v2 := by grind
              subst e83_0
              have e83_1 : (node p1387 p1387) = p1227 := by grind
              subst e83_1
              have e83_2 : (node (node p1387 p1387) p1387) = p1228 := by grind
              subst e83_2
              have e83_3 : p1225 = p1385 := by grind
              subst e83_3
              have e83_4 : p1226 = p1386 := by grind
              subst e83_4
              rw [op_c7 hn62 hm63 hm69 hn75 hm76 hn82 hm83]
              show (node (node (node p1225 p1225) (node (node (node p1226 p1226) (node p1387 p1387)) (node (node p1387 p1387) p1387))) (node p1387 p1387)) = (op (node (node (node (node (node (node (node p1226 p1226) (node p1387 p1387)) (node (node p1387 p1387) p1387)) p1229) (node (node (node (node p1226 p1226) (node p1387 p1387)) (node (node p1387 p1387) p1387)) p1229)) (node (node (node p1225 p1225) (node (node (node p1226 p1226) (node p1387 p1387)) (node (node p1387 p1387) p1387))) (node p1387 p1387))) (node (node (node p1226 p1226) (node p1387 p1387)) (node (node p1387 p1387) p1387))) (node (node (node p1226 p1226) (node p1387 p1387)) (node (node p1387 p1387) p1387)))
              have hn84 : ¬ c1 (node (node (node (node (node (node (node p1226 p1226) (node p1387 p1387)) (node (node p1387 p1387) p1387)) p1229) (node (node (node (node p1226 p1226) (node p1387 p1387)) (node (node p1387 p1387) p1387)) p1229)) (node (node (node p1225 p1225) (node (node (node p1226 p1226) (node p1387 p1387)) (node (node p1387 p1387) p1387))) (node p1387 p1387))) (node (node (node p1226 p1226) (node p1387 p1387)) (node (node p1387 p1387) p1387))) (node (node (node p1226 p1226) (node p1387 p1387)) (node (node p1387 p1387) p1387)) := by
                intro h
                obtain ⟨p1407, p1408, p1409, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn85 : ¬ c2 (node (node (node (node (node (node (node p1226 p1226) (node p1387 p1387)) (node (node p1387 p1387) p1387)) p1229) (node (node (node (node p1226 p1226) (node p1387 p1387)) (node (node p1387 p1387) p1387)) p1229)) (node (node (node p1225 p1225) (node (node (node p1226 p1226) (node p1387 p1387)) (node (node p1387 p1387) p1387))) (node p1387 p1387))) (node (node (node p1226 p1226) (node p1387 p1387)) (node (node p1387 p1387) p1387))) (node (node (node p1226 p1226) (node p1387 p1387)) (node (node p1387 p1387) p1387)) := by
                intro h
                obtain ⟨p1410, p1411, p1412, p1413, p1414, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn86 : ¬ c3 (node (node (node (node (node (node (node p1226 p1226) (node p1387 p1387)) (node (node p1387 p1387) p1387)) p1229) (node (node (node (node p1226 p1226) (node p1387 p1387)) (node (node p1387 p1387) p1387)) p1229)) (node (node (node p1225 p1225) (node (node (node p1226 p1226) (node p1387 p1387)) (node (node p1387 p1387) p1387))) (node p1387 p1387))) (node (node (node p1226 p1226) (node p1387 p1387)) (node (node p1387 p1387) p1387))) (node (node (node p1226 p1226) (node p1387 p1387)) (node (node p1387 p1387) p1387)) := by
                intro h
                obtain ⟨p1415, p1416, p1417, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn87 : ¬ c4 (node (node (node (node (node (node (node p1226 p1226) (node p1387 p1387)) (node (node p1387 p1387) p1387)) p1229) (node (node (node (node p1226 p1226) (node p1387 p1387)) (node (node p1387 p1387) p1387)) p1229)) (node (node (node p1225 p1225) (node (node (node p1226 p1226) (node p1387 p1387)) (node (node p1387 p1387) p1387))) (node p1387 p1387))) (node (node (node p1226 p1226) (node p1387 p1387)) (node (node p1387 p1387) p1387))) (node (node (node p1226 p1226) (node p1387 p1387)) (node (node p1387 p1387) p1387)) := by
                intro h
                obtain ⟨p1418, p1419, p1420, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hy88 : c5 (node (node (node (node (node (node (node p1226 p1226) (node p1387 p1387)) (node (node p1387 p1387) p1387)) p1229) (node (node (node (node p1226 p1226) (node p1387 p1387)) (node (node p1387 p1387) p1387)) p1229)) (node (node (node p1225 p1225) (node (node (node p1226 p1226) (node p1387 p1387)) (node (node p1387 p1387) p1387))) (node p1387 p1387))) (node (node (node p1226 p1226) (node p1387 p1387)) (node (node p1387 p1387) p1387))) (node (node (node p1226 p1226) (node p1387 p1387)) (node (node p1387 p1387) p1387)) := c5_intro (node (node (node (node p1226 p1226) (node p1387 p1387)) (node (node p1387 p1387) p1387)) p1229) p1225 p1226 (node p1387 p1387) (node (node p1387 p1387) p1387)
              rw [op_c5 hn84 hn85 hn86 hn87 hy88]
              show (node (node (node p1225 p1225) (node (node (node p1226 p1226) (node p1387 p1387)) (node (node p1387 p1387) p1387))) (node p1387 p1387)) = (node (node (node p1225 p1225) (node (node (node p1226 p1226) (node p1387 p1387)) (node (node p1387 p1387) p1387))) (node p1387 p1387))
              rfl
            · have hn89 : ¬ c8 (node (node (node p1225 p1225) (node (node (node p1226 p1226) p1227) p1228)) p1227) v2 := by
                intro h
                obtain ⟨p1426, p1427, p1428, ea, eb⟩ := c8_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn90 : ¬ c9 (node (node (node p1225 p1225) (node (node (node p1226 p1226) p1227) p1228)) p1227) v2 := by
                intro h
                obtain ⟨p1429, p1430, p1431, p1432, p1433, ea, eb⟩ := c9_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn62 hm63 hm69 hn75 hm76 hn82 hm83 hn89 hn90]
              show (node (node (node p1225 p1225) (node (node (node p1226 p1226) p1227) p1228)) p1227) = (op (node (node (node (node (node (node (node p1226 p1226) p1227) p1228) p1229) (node (node (node (node p1226 p1226) p1227) p1228) p1229)) (node (node (node p1225 p1225) (node (node (node p1226 p1226) p1227) p1228)) p1227)) (node (node (node p1226 p1226) p1227) p1228)) (node (node (node (node p1225 p1225) (node (node (node p1226 p1226) p1227) p1228)) p1227) v2))
              have hn91 : ¬ c1 (node (node (node (node (node (node (node p1226 p1226) p1227) p1228) p1229) (node (node (node (node p1226 p1226) p1227) p1228) p1229)) (node (node (node p1225 p1225) (node (node (node p1226 p1226) p1227) p1228)) p1227)) (node (node (node p1226 p1226) p1227) p1228)) (node (node (node (node p1225 p1225) (node (node (node p1226 p1226) p1227) p1228)) p1227) v2) := by
                intro h
                obtain ⟨p1434, p1435, p1436, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hy92 : c2 (node (node (node (node (node (node (node p1226 p1226) p1227) p1228) p1229) (node (node (node (node p1226 p1226) p1227) p1228) p1229)) (node (node (node p1225 p1225) (node (node (node p1226 p1226) p1227) p1228)) p1227)) (node (node (node p1226 p1226) p1227) p1228)) (node (node (node (node p1225 p1225) (node (node (node p1226 p1226) p1227) p1228)) p1227) v2) := c2_intro (node (node (node (node p1226 p1226) p1227) p1228) p1229) p1225 (node (node (node p1226 p1226) p1227) p1228) p1227 v2
              rw [op_c2 hn91 hy92]
              show (node (node (node p1225 p1225) (node (node (node p1226 p1226) p1227) p1228)) p1227) = (node (node (node p1225 p1225) (node (node (node p1226 p1226) p1227) p1228)) p1227)
              rfl
    · by_cases hm93 : c3 v0 v1
      · obtain ⟨p1442, p1443, p1444, ea93, eb93⟩ := c3_elim hm93
        have e93_0 : (node (node (node p1442 p1442) (node (node (node p1443 p1443) v1) (node v1 p1443))) v1) = v0 := by grind
        subst e93_0
        have e93_1 : v1 = p1444 := by grind
        subst e93_1
        rw [op_c3 hm19 hm52 hm93]
        show (node (node (node p1442 p1442) (node (node (node p1443 p1443) v1) (node v1 p1443))) v1) = (op (op (node (node v1 v1) (node (node (node p1442 p1442) (node (node (node p1443 p1443) v1) (node v1 p1443))) v1)) (node (node (node p1443 p1443) v1) (node v1 p1443))) (op (node (node (node p1442 p1442) (node (node (node p1443 p1443) v1) (node v1 p1443))) v1) v2))
        have hn94 : ¬ c1 (node (node v1 v1) (node (node (node p1442 p1442) (node (node (node p1443 p1443) v1) (node v1 p1443))) v1)) (node (node (node p1443 p1443) v1) (node v1 p1443)) := by
          intro h
          obtain ⟨p1456, p1457, p1458, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn95 : ¬ c2 (node (node v1 v1) (node (node (node p1442 p1442) (node (node (node p1443 p1443) v1) (node v1 p1443))) v1)) (node (node (node p1443 p1443) v1) (node v1 p1443)) := by
          intro h
          obtain ⟨p1459, p1460, p1461, p1462, p1463, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn96 : ¬ c3 (node (node v1 v1) (node (node (node p1442 p1442) (node (node (node p1443 p1443) v1) (node v1 p1443))) v1)) (node (node (node p1443 p1443) v1) (node v1 p1443)) := by
          intro h
          obtain ⟨p1464, p1465, p1466, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn97 : ¬ c4 (node (node v1 v1) (node (node (node p1442 p1442) (node (node (node p1443 p1443) v1) (node v1 p1443))) v1)) (node (node (node p1443 p1443) v1) (node v1 p1443)) := by
          intro h
          obtain ⟨p1467, p1468, p1469, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn98 : ¬ c5 (node (node v1 v1) (node (node (node p1442 p1442) (node (node (node p1443 p1443) v1) (node v1 p1443))) v1)) (node (node (node p1443 p1443) v1) (node v1 p1443)) := by
          intro h
          obtain ⟨p1470, p1471, p1472, p1473, p1474, ea, eb⟩ := c5_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn99 : ¬ c6 (node (node v1 v1) (node (node (node p1442 p1442) (node (node (node p1443 p1443) v1) (node v1 p1443))) v1)) (node (node (node p1443 p1443) v1) (node v1 p1443)) := by
          intro h
          obtain ⟨p1475, p1476, p1477, ea, eb⟩ := c6_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn100 : ¬ c7 (node (node v1 v1) (node (node (node p1442 p1442) (node (node (node p1443 p1443) v1) (node v1 p1443))) v1)) (node (node (node p1443 p1443) v1) (node v1 p1443)) := by
          intro h
          obtain ⟨p1478, p1479, p1480, ea, eb⟩ := c7_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn101 : ¬ c8 (node (node v1 v1) (node (node (node p1442 p1442) (node (node (node p1443 p1443) v1) (node v1 p1443))) v1)) (node (node (node p1443 p1443) v1) (node v1 p1443)) := by
          intro h
          obtain ⟨p1481, p1482, p1483, ea, eb⟩ := c8_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn102 : ¬ c9 (node (node v1 v1) (node (node (node p1442 p1442) (node (node (node p1443 p1443) v1) (node v1 p1443))) v1)) (node (node (node p1443 p1443) v1) (node v1 p1443)) := by
          intro h
          obtain ⟨p1484, p1485, p1486, p1487, p1488, ea, eb⟩ := c9_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn94 hn95 hn96 hn97 hn98 hn99 hn100 hn101 hn102]
        show (node (node (node p1442 p1442) (node (node (node p1443 p1443) v1) (node v1 p1443))) v1) = (op (node (node (node v1 v1) (node (node (node p1442 p1442) (node (node (node p1443 p1443) v1) (node v1 p1443))) v1)) (node (node (node p1443 p1443) v1) (node v1 p1443))) (op (node (node (node p1442 p1442) (node (node (node p1443 p1443) v1) (node v1 p1443))) v1) v2))
        have hn103 : ¬ c1 (node (node (node p1442 p1442) (node (node (node p1443 p1443) v1) (node v1 p1443))) v1) v2 := by
          intro h
          obtain ⟨p1489, p1490, p1491, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        by_cases hm104 : c2 (node (node (node p1442 p1442) (node (node (node p1443 p1443) v1) (node v1 p1443))) v1) v2
        · obtain ⟨p1492, p1493, p1494, p1495, p1496, ea104, eb104⟩ := c2_elim hm104
          have e104_0 : (node (node (node (node p1443 p1443) v1) (node v1 p1443)) p1496) = v2 := by grind
          subst e104_0
          have e104_1 : p1442 = p1492 := by grind
          subst e104_1
          have e104_2 : p1443 = p1493 := by grind
          subst e104_2
          have e104_3 : v1 = p1494 := by grind
          subst e104_3
          have e104_4 : (node v1 p1443) = p1495 := by grind
          subst e104_4
          rw [op_c2 hn103 hm104]
          show (node (node (node p1442 p1442) (node (node (node p1443 p1443) v1) (node v1 p1443))) v1) = (op (node (node (node v1 v1) (node (node (node p1442 p1442) (node (node (node p1443 p1443) v1) (node v1 p1443))) v1)) (node (node (node p1443 p1443) v1) (node v1 p1443))) (node (node (node p1443 p1443) v1) (node v1 p1443)))
          have hn105 : ¬ c1 (node (node (node v1 v1) (node (node (node p1442 p1442) (node (node (node p1443 p1443) v1) (node v1 p1443))) v1)) (node (node (node p1443 p1443) v1) (node v1 p1443))) (node (node (node p1443 p1443) v1) (node v1 p1443)) := by
            intro h
            obtain ⟨p1510, p1511, p1512, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn106 : ¬ c2 (node (node (node v1 v1) (node (node (node p1442 p1442) (node (node (node p1443 p1443) v1) (node v1 p1443))) v1)) (node (node (node p1443 p1443) v1) (node v1 p1443))) (node (node (node p1443 p1443) v1) (node v1 p1443)) := by
            intro h
            obtain ⟨p1513, p1514, p1515, p1516, p1517, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn107 : ¬ c3 (node (node (node v1 v1) (node (node (node p1442 p1442) (node (node (node p1443 p1443) v1) (node v1 p1443))) v1)) (node (node (node p1443 p1443) v1) (node v1 p1443))) (node (node (node p1443 p1443) v1) (node v1 p1443)) := by
            intro h
            obtain ⟨p1518, p1519, p1520, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn108 : ¬ c4 (node (node (node v1 v1) (node (node (node p1442 p1442) (node (node (node p1443 p1443) v1) (node v1 p1443))) v1)) (node (node (node p1443 p1443) v1) (node v1 p1443))) (node (node (node p1443 p1443) v1) (node v1 p1443)) := by
            intro h
            obtain ⟨p1521, p1522, p1523, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hy109 : c5 (node (node (node v1 v1) (node (node (node p1442 p1442) (node (node (node p1443 p1443) v1) (node v1 p1443))) v1)) (node (node (node p1443 p1443) v1) (node v1 p1443))) (node (node (node p1443 p1443) v1) (node v1 p1443)) := c5_intro v1 p1442 p1443 v1 (node v1 p1443)
          rw [op_c5 hn105 hn106 hn107 hn108 hy109]
          show (node (node (node p1442 p1442) (node (node (node p1443 p1443) v1) (node v1 p1443))) v1) = (node (node (node p1442 p1442) (node (node (node p1443 p1443) v1) (node v1 p1443))) v1)
          rfl
        · by_cases hm110 : c3 (node (node (node p1442 p1442) (node (node (node p1443 p1443) v1) (node v1 p1443))) v1) v2
          · obtain ⟨p1529, p1530, p1531, ea110, eb110⟩ := c3_elim hm110
            have e110_0 : v1 = v2 := by grind
            subst e110_0
            have e110_1 : p1442 = p1529 := by grind
            subst e110_1
            have e110_2 : p1443 = p1530 := by grind
            subst e110_2
            have e110_3 : v1 = p1531 := by grind
            subst e110_3
            rw [op_c3 hn103 hm104 hm110]
            show (node (node (node p1442 p1442) (node (node (node p1443 p1443) v1) (node v1 p1443))) v1) = (op (node (node (node v1 v1) (node (node (node p1442 p1442) (node (node (node p1443 p1443) v1) (node v1 p1443))) v1)) (node (node (node p1443 p1443) v1) (node v1 p1443))) (node (node (node p1443 p1443) v1) (node v1 p1443)))
            have hn111 : ¬ c1 (node (node (node v1 v1) (node (node (node p1442 p1442) (node (node (node p1443 p1443) v1) (node v1 p1443))) v1)) (node (node (node p1443 p1443) v1) (node v1 p1443))) (node (node (node p1443 p1443) v1) (node v1 p1443)) := by
              intro h
              obtain ⟨p1548, p1549, p1550, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn112 : ¬ c2 (node (node (node v1 v1) (node (node (node p1442 p1442) (node (node (node p1443 p1443) v1) (node v1 p1443))) v1)) (node (node (node p1443 p1443) v1) (node v1 p1443))) (node (node (node p1443 p1443) v1) (node v1 p1443)) := by
              intro h
              obtain ⟨p1551, p1552, p1553, p1554, p1555, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn113 : ¬ c3 (node (node (node v1 v1) (node (node (node p1442 p1442) (node (node (node p1443 p1443) v1) (node v1 p1443))) v1)) (node (node (node p1443 p1443) v1) (node v1 p1443))) (node (node (node p1443 p1443) v1) (node v1 p1443)) := by
              intro h
              obtain ⟨p1556, p1557, p1558, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn114 : ¬ c4 (node (node (node v1 v1) (node (node (node p1442 p1442) (node (node (node p1443 p1443) v1) (node v1 p1443))) v1)) (node (node (node p1443 p1443) v1) (node v1 p1443))) (node (node (node p1443 p1443) v1) (node v1 p1443)) := by
              intro h
              obtain ⟨p1559, p1560, p1561, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hy115 : c5 (node (node (node v1 v1) (node (node (node p1442 p1442) (node (node (node p1443 p1443) v1) (node v1 p1443))) v1)) (node (node (node p1443 p1443) v1) (node v1 p1443))) (node (node (node p1443 p1443) v1) (node v1 p1443)) := c5_intro v1 p1442 p1443 v1 (node v1 p1443)
            rw [op_c5 hn111 hn112 hn113 hn114 hy115]
            show (node (node (node p1442 p1442) (node (node (node p1443 p1443) v1) (node v1 p1443))) v1) = (node (node (node p1442 p1442) (node (node (node p1443 p1443) v1) (node v1 p1443))) v1)
            rfl
          · have hn116 : ¬ c4 (node (node (node p1442 p1442) (node (node (node p1443 p1443) v1) (node v1 p1443))) v1) v2 := by
              intro h
              obtain ⟨p1567, p1568, p1569, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn117 : ¬ c5 (node (node (node p1442 p1442) (node (node (node p1443 p1443) v1) (node v1 p1443))) v1) v2 := by
              intro h
              obtain ⟨p1570, p1571, p1572, p1573, p1574, ea, eb⟩ := c5_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn118 : ¬ c6 (node (node (node p1442 p1442) (node (node (node p1443 p1443) v1) (node v1 p1443))) v1) v2 := by
              intro h
              obtain ⟨p1575, p1576, p1577, ea, eb⟩ := c6_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn119 : ¬ c7 (node (node (node p1442 p1442) (node (node (node p1443 p1443) v1) (node v1 p1443))) v1) v2 := by
              intro h
              obtain ⟨p1578, p1579, p1580, ea, eb⟩ := c7_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              have w := c3_intro p1442 p1443 (node p1443 p1443)
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn120 : ¬ c8 (node (node (node p1442 p1442) (node (node (node p1443 p1443) v1) (node v1 p1443))) v1) v2 := by
              intro h
              obtain ⟨p1597, p1598, p1599, ea, eb⟩ := c8_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn121 : ¬ c9 (node (node (node p1442 p1442) (node (node (node p1443 p1443) v1) (node v1 p1443))) v1) v2 := by
              intro h
              obtain ⟨p1600, p1601, p1602, p1603, p1604, ea, eb⟩ := c9_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn103 hm104 hm110 hn116 hn117 hn118 hn119 hn120 hn121]
            show (node (node (node p1442 p1442) (node (node (node p1443 p1443) v1) (node v1 p1443))) v1) = (op (node (node (node v1 v1) (node (node (node p1442 p1442) (node (node (node p1443 p1443) v1) (node v1 p1443))) v1)) (node (node (node p1443 p1443) v1) (node v1 p1443))) (node (node (node (node p1442 p1442) (node (node (node p1443 p1443) v1) (node v1 p1443))) v1) v2))
            have hn122 : ¬ c1 (node (node (node v1 v1) (node (node (node p1442 p1442) (node (node (node p1443 p1443) v1) (node v1 p1443))) v1)) (node (node (node p1443 p1443) v1) (node v1 p1443))) (node (node (node (node p1442 p1442) (node (node (node p1443 p1443) v1) (node v1 p1443))) v1) v2) := by
              intro h
              obtain ⟨p1605, p1606, p1607, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hy123 : c2 (node (node (node v1 v1) (node (node (node p1442 p1442) (node (node (node p1443 p1443) v1) (node v1 p1443))) v1)) (node (node (node p1443 p1443) v1) (node v1 p1443))) (node (node (node (node p1442 p1442) (node (node (node p1443 p1443) v1) (node v1 p1443))) v1) v2) := c2_intro v1 p1442 (node (node (node p1443 p1443) v1) (node v1 p1443)) v1 v2
            rw [op_c2 hn122 hy123]
            show (node (node (node p1442 p1442) (node (node (node p1443 p1443) v1) (node v1 p1443))) v1) = (node (node (node p1442 p1442) (node (node (node p1443 p1443) v1) (node v1 p1443))) v1)
            rfl
      · by_cases hm124 : c4 v0 v1
        · obtain ⟨p1613, p1614, p1615, ea124, eb124⟩ := c4_elim hm124
          have e124_0 : (node (node (node p1613 p1613) (node (node (node p1614 p1614) v1) (node v1 p1614))) (node (node (node (node p1614 p1614) v1) (node v1 p1614)) p1613)) = v0 := by grind
          subst e124_0
          have e124_1 : v1 = p1615 := by grind
          subst e124_1
          rw [op_c4 hm19 hm52 hm93 hm124]
          show (node (node (node p1613 p1613) (node (node (node p1614 p1614) v1) (node v1 p1614))) (node (node (node (node p1614 p1614) v1) (node v1 p1614)) p1613)) = (op (op (node (node v1 v1) (node (node (node p1613 p1613) (node (node (node p1614 p1614) v1) (node v1 p1614))) (node (node (node (node p1614 p1614) v1) (node v1 p1614)) p1613))) (node (node (node p1614 p1614) v1) (node v1 p1614))) (op (node (node (node p1613 p1613) (node (node (node p1614 p1614) v1) (node v1 p1614))) (node (node (node (node p1614 p1614) v1) (node v1 p1614)) p1613)) v2))
          have hn125 : ¬ c1 (node (node v1 v1) (node (node (node p1613 p1613) (node (node (node p1614 p1614) v1) (node v1 p1614))) (node (node (node (node p1614 p1614) v1) (node v1 p1614)) p1613))) (node (node (node p1614 p1614) v1) (node v1 p1614)) := by
            intro h
            obtain ⟨p1630, p1631, p1632, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn126 : ¬ c2 (node (node v1 v1) (node (node (node p1613 p1613) (node (node (node p1614 p1614) v1) (node v1 p1614))) (node (node (node (node p1614 p1614) v1) (node v1 p1614)) p1613))) (node (node (node p1614 p1614) v1) (node v1 p1614)) := by
            intro h
            obtain ⟨p1633, p1634, p1635, p1636, p1637, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn127 : ¬ c3 (node (node v1 v1) (node (node (node p1613 p1613) (node (node (node p1614 p1614) v1) (node v1 p1614))) (node (node (node (node p1614 p1614) v1) (node v1 p1614)) p1613))) (node (node (node p1614 p1614) v1) (node v1 p1614)) := by
            intro h
            obtain ⟨p1638, p1639, p1640, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn128 : ¬ c4 (node (node v1 v1) (node (node (node p1613 p1613) (node (node (node p1614 p1614) v1) (node v1 p1614))) (node (node (node (node p1614 p1614) v1) (node v1 p1614)) p1613))) (node (node (node p1614 p1614) v1) (node v1 p1614)) := by
            intro h
            obtain ⟨p1641, p1642, p1643, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn129 : ¬ c5 (node (node v1 v1) (node (node (node p1613 p1613) (node (node (node p1614 p1614) v1) (node v1 p1614))) (node (node (node (node p1614 p1614) v1) (node v1 p1614)) p1613))) (node (node (node p1614 p1614) v1) (node v1 p1614)) := by
            intro h
            obtain ⟨p1644, p1645, p1646, p1647, p1648, ea, eb⟩ := c5_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn130 : ¬ c6 (node (node v1 v1) (node (node (node p1613 p1613) (node (node (node p1614 p1614) v1) (node v1 p1614))) (node (node (node (node p1614 p1614) v1) (node v1 p1614)) p1613))) (node (node (node p1614 p1614) v1) (node v1 p1614)) := by
            intro h
            obtain ⟨p1649, p1650, p1651, ea, eb⟩ := c6_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn131 : ¬ c7 (node (node v1 v1) (node (node (node p1613 p1613) (node (node (node p1614 p1614) v1) (node v1 p1614))) (node (node (node (node p1614 p1614) v1) (node v1 p1614)) p1613))) (node (node (node p1614 p1614) v1) (node v1 p1614)) := by
            intro h
            obtain ⟨p1652, p1653, p1654, ea, eb⟩ := c7_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn132 : ¬ c8 (node (node v1 v1) (node (node (node p1613 p1613) (node (node (node p1614 p1614) v1) (node v1 p1614))) (node (node (node (node p1614 p1614) v1) (node v1 p1614)) p1613))) (node (node (node p1614 p1614) v1) (node v1 p1614)) := by
            intro h
            obtain ⟨p1655, p1656, p1657, ea, eb⟩ := c8_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn133 : ¬ c9 (node (node v1 v1) (node (node (node p1613 p1613) (node (node (node p1614 p1614) v1) (node v1 p1614))) (node (node (node (node p1614 p1614) v1) (node v1 p1614)) p1613))) (node (node (node p1614 p1614) v1) (node v1 p1614)) := by
            intro h
            obtain ⟨p1658, p1659, p1660, p1661, p1662, ea, eb⟩ := c9_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn125 hn126 hn127 hn128 hn129 hn130 hn131 hn132 hn133]
          show (node (node (node p1613 p1613) (node (node (node p1614 p1614) v1) (node v1 p1614))) (node (node (node (node p1614 p1614) v1) (node v1 p1614)) p1613)) = (op (node (node (node v1 v1) (node (node (node p1613 p1613) (node (node (node p1614 p1614) v1) (node v1 p1614))) (node (node (node (node p1614 p1614) v1) (node v1 p1614)) p1613))) (node (node (node p1614 p1614) v1) (node v1 p1614))) (op (node (node (node p1613 p1613) (node (node (node p1614 p1614) v1) (node v1 p1614))) (node (node (node (node p1614 p1614) v1) (node v1 p1614)) p1613)) v2))
          by_cases hm134 : c1 (node (node (node p1613 p1613) (node (node (node p1614 p1614) v1) (node v1 p1614))) (node (node (node (node p1614 p1614) v1) (node v1 p1614)) p1613)) v2
          · obtain ⟨p1663, p1664, p1665, ea134, eb134⟩ := c1_elim hm134
            have e134_0 : (node (node (node (node p1614 p1614) v1) (node v1 p1614)) p1665) = v2 := by grind
            subst e134_0
            have e134_1 : p1613 = p1663 := by grind
            subst e134_1
            have e134_2 : (node (node (node p1614 p1614) v1) (node v1 p1614)) = p1664 := by grind
            subst e134_2
            rw [op_c1 hm134]
            show (node (node (node p1613 p1613) (node (node (node p1614 p1614) v1) (node v1 p1614))) (node (node (node (node p1614 p1614) v1) (node v1 p1614)) p1613)) = (op (node (node (node v1 v1) (node (node (node p1613 p1613) (node (node (node p1614 p1614) v1) (node v1 p1614))) (node (node (node (node p1614 p1614) v1) (node v1 p1614)) p1613))) (node (node (node p1614 p1614) v1) (node v1 p1614))) (node (node (node p1614 p1614) v1) (node v1 p1614)))
            have hn135 : ¬ c1 (node (node (node v1 v1) (node (node (node p1613 p1613) (node (node (node p1614 p1614) v1) (node v1 p1614))) (node (node (node (node p1614 p1614) v1) (node v1 p1614)) p1613))) (node (node (node p1614 p1614) v1) (node v1 p1614))) (node (node (node p1614 p1614) v1) (node v1 p1614)) := by
              intro h
              obtain ⟨p1680, p1681, p1682, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn136 : ¬ c2 (node (node (node v1 v1) (node (node (node p1613 p1613) (node (node (node p1614 p1614) v1) (node v1 p1614))) (node (node (node (node p1614 p1614) v1) (node v1 p1614)) p1613))) (node (node (node p1614 p1614) v1) (node v1 p1614))) (node (node (node p1614 p1614) v1) (node v1 p1614)) := by
              intro h
              obtain ⟨p1683, p1684, p1685, p1686, p1687, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hy137 : c3 (node (node (node v1 v1) (node (node (node p1613 p1613) (node (node (node p1614 p1614) v1) (node v1 p1614))) (node (node (node (node p1614 p1614) v1) (node v1 p1614)) p1613))) (node (node (node p1614 p1614) v1) (node v1 p1614))) (node (node (node p1614 p1614) v1) (node v1 p1614)) := c3_intro v1 p1613 (node (node (node p1614 p1614) v1) (node v1 p1614))
            rw [op_c3 hn135 hn136 hy137]
            show (node (node (node p1613 p1613) (node (node (node p1614 p1614) v1) (node v1 p1614))) (node (node (node (node p1614 p1614) v1) (node v1 p1614)) p1613)) = (node (node (node p1613 p1613) (node (node (node p1614 p1614) v1) (node v1 p1614))) (node (node (node (node p1614 p1614) v1) (node v1 p1614)) p1613))
            rfl
          · have hn138 : ¬ c2 (node (node (node p1613 p1613) (node (node (node p1614 p1614) v1) (node v1 p1614))) (node (node (node (node p1614 p1614) v1) (node v1 p1614)) p1613)) v2 := by
              intro h
              obtain ⟨p1691, p1692, p1693, p1694, p1695, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn139 : ¬ c3 (node (node (node p1613 p1613) (node (node (node p1614 p1614) v1) (node v1 p1614))) (node (node (node (node p1614 p1614) v1) (node v1 p1614)) p1613)) v2 := by
              intro h
              obtain ⟨p1696, p1697, p1698, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            by_cases hm140 : c4 (node (node (node p1613 p1613) (node (node (node p1614 p1614) v1) (node v1 p1614))) (node (node (node (node p1614 p1614) v1) (node v1 p1614)) p1613)) v2
            · obtain ⟨p1699, p1700, p1701, ea140, eb140⟩ := c4_elim hm140
              have e140_0 : v1 = v2 := by grind
              subst e140_0
              have e140_1 : p1613 = p1699 := by grind
              subst e140_1
              have e140_2 : p1614 = p1700 := by grind
              subst e140_2
              have e140_3 : v1 = p1701 := by grind
              subst e140_3
              rw [op_c4 hm134 hn138 hn139 hm140]
              show (node (node (node p1613 p1613) (node (node (node p1614 p1614) v1) (node v1 p1614))) (node (node (node (node p1614 p1614) v1) (node v1 p1614)) p1613)) = (op (node (node (node v1 v1) (node (node (node p1613 p1613) (node (node (node p1614 p1614) v1) (node v1 p1614))) (node (node (node (node p1614 p1614) v1) (node v1 p1614)) p1613))) (node (node (node p1614 p1614) v1) (node v1 p1614))) (node (node (node p1614 p1614) v1) (node v1 p1614)))
              have hn141 : ¬ c1 (node (node (node v1 v1) (node (node (node p1613 p1613) (node (node (node p1614 p1614) v1) (node v1 p1614))) (node (node (node (node p1614 p1614) v1) (node v1 p1614)) p1613))) (node (node (node p1614 p1614) v1) (node v1 p1614))) (node (node (node p1614 p1614) v1) (node v1 p1614)) := by
                intro h
                obtain ⟨p1719, p1720, p1721, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn142 : ¬ c2 (node (node (node v1 v1) (node (node (node p1613 p1613) (node (node (node p1614 p1614) v1) (node v1 p1614))) (node (node (node (node p1614 p1614) v1) (node v1 p1614)) p1613))) (node (node (node p1614 p1614) v1) (node v1 p1614))) (node (node (node p1614 p1614) v1) (node v1 p1614)) := by
                intro h
                obtain ⟨p1722, p1723, p1724, p1725, p1726, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hy143 : c3 (node (node (node v1 v1) (node (node (node p1613 p1613) (node (node (node p1614 p1614) v1) (node v1 p1614))) (node (node (node (node p1614 p1614) v1) (node v1 p1614)) p1613))) (node (node (node p1614 p1614) v1) (node v1 p1614))) (node (node (node p1614 p1614) v1) (node v1 p1614)) := c3_intro v1 p1613 (node (node (node p1614 p1614) v1) (node v1 p1614))
              rw [op_c3 hn141 hn142 hy143]
              show (node (node (node p1613 p1613) (node (node (node p1614 p1614) v1) (node v1 p1614))) (node (node (node (node p1614 p1614) v1) (node v1 p1614)) p1613)) = (node (node (node p1613 p1613) (node (node (node p1614 p1614) v1) (node v1 p1614))) (node (node (node (node p1614 p1614) v1) (node v1 p1614)) p1613))
              rfl
            · have hn144 : ¬ c5 (node (node (node p1613 p1613) (node (node (node p1614 p1614) v1) (node v1 p1614))) (node (node (node (node p1614 p1614) v1) (node v1 p1614)) p1613)) v2 := by
                intro h
                obtain ⟨p1730, p1731, p1732, p1733, p1734, ea, eb⟩ := c5_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn145 : ¬ c6 (node (node (node p1613 p1613) (node (node (node p1614 p1614) v1) (node v1 p1614))) (node (node (node (node p1614 p1614) v1) (node v1 p1614)) p1613)) v2 := by
                intro h
                obtain ⟨p1735, p1736, p1737, ea, eb⟩ := c6_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn146 : ¬ c7 (node (node (node p1613 p1613) (node (node (node p1614 p1614) v1) (node v1 p1614))) (node (node (node (node p1614 p1614) v1) (node v1 p1614)) p1613)) v2 := by
                intro h
                obtain ⟨p1738, p1739, p1740, ea, eb⟩ := c7_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn147 : ¬ c8 (node (node (node p1613 p1613) (node (node (node p1614 p1614) v1) (node v1 p1614))) (node (node (node (node p1614 p1614) v1) (node v1 p1614)) p1613)) v2 := by
                intro h
                obtain ⟨p1741, p1742, p1743, ea, eb⟩ := c8_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                have w := c4_intro p1613 p1614 (node p1614 p1614)
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn148 : ¬ c9 (node (node (node p1613 p1613) (node (node (node p1614 p1614) v1) (node v1 p1614))) (node (node (node (node p1614 p1614) v1) (node v1 p1614)) p1613)) v2 := by
                intro h
                obtain ⟨p1761, p1762, p1763, p1764, p1765, ea, eb⟩ := c9_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hm134 hn138 hn139 hm140 hn144 hn145 hn146 hn147 hn148]
              show (node (node (node p1613 p1613) (node (node (node p1614 p1614) v1) (node v1 p1614))) (node (node (node (node p1614 p1614) v1) (node v1 p1614)) p1613)) = (op (node (node (node v1 v1) (node (node (node p1613 p1613) (node (node (node p1614 p1614) v1) (node v1 p1614))) (node (node (node (node p1614 p1614) v1) (node v1 p1614)) p1613))) (node (node (node p1614 p1614) v1) (node v1 p1614))) (node (node (node (node p1613 p1613) (node (node (node p1614 p1614) v1) (node v1 p1614))) (node (node (node (node p1614 p1614) v1) (node v1 p1614)) p1613)) v2))
              have hn149 : ¬ c1 (node (node (node v1 v1) (node (node (node p1613 p1613) (node (node (node p1614 p1614) v1) (node v1 p1614))) (node (node (node (node p1614 p1614) v1) (node v1 p1614)) p1613))) (node (node (node p1614 p1614) v1) (node v1 p1614))) (node (node (node (node p1613 p1613) (node (node (node p1614 p1614) v1) (node v1 p1614))) (node (node (node (node p1614 p1614) v1) (node v1 p1614)) p1613)) v2) := by
                intro h
                obtain ⟨p1766, p1767, p1768, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hy150 : c2 (node (node (node v1 v1) (node (node (node p1613 p1613) (node (node (node p1614 p1614) v1) (node v1 p1614))) (node (node (node (node p1614 p1614) v1) (node v1 p1614)) p1613))) (node (node (node p1614 p1614) v1) (node v1 p1614))) (node (node (node (node p1613 p1613) (node (node (node p1614 p1614) v1) (node v1 p1614))) (node (node (node (node p1614 p1614) v1) (node v1 p1614)) p1613)) v2) := c2_intro v1 p1613 (node (node (node p1614 p1614) v1) (node v1 p1614)) (node (node (node (node p1614 p1614) v1) (node v1 p1614)) p1613) v2
              rw [op_c2 hn149 hy150]
              show (node (node (node p1613 p1613) (node (node (node p1614 p1614) v1) (node v1 p1614))) (node (node (node (node p1614 p1614) v1) (node v1 p1614)) p1613)) = (node (node (node p1613 p1613) (node (node (node p1614 p1614) v1) (node v1 p1614))) (node (node (node (node p1614 p1614) v1) (node v1 p1614)) p1613))
              rfl
        · by_cases hm151 : c5 v0 v1
          · obtain ⟨p1774, p1775, p1776, p1777, p1778, ea151, eb151⟩ := c5_elim hm151
            have e151_0 : (node (node (node p1774 p1774) (node (node (node p1775 p1775) (node (node (node p1776 p1776) p1777) p1778)) p1777)) (node (node (node p1776 p1776) p1777) p1778)) = v0 := by grind
            subst e151_0
            have e151_1 : (node (node (node p1776 p1776) p1777) p1778) = v1 := by grind
            subst e151_1
            rw [op_c5 hm19 hm52 hm93 hm124 hm151]
            show (node (node (node p1774 p1774) (node (node (node p1775 p1775) (node (node (node p1776 p1776) p1777) p1778)) p1777)) (node (node (node p1776 p1776) p1777) p1778)) = (op (op (node (node (node (node (node p1776 p1776) p1777) p1778) (node (node (node p1776 p1776) p1777) p1778)) (node (node (node p1774 p1774) (node (node (node p1775 p1775) (node (node (node p1776 p1776) p1777) p1778)) p1777)) (node (node (node p1776 p1776) p1777) p1778))) (node (node (node p1775 p1775) (node (node (node p1776 p1776) p1777) p1778)) p1777)) (op (node (node (node p1774 p1774) (node (node (node p1775 p1775) (node (node (node p1776 p1776) p1777) p1778)) p1777)) (node (node (node p1776 p1776) p1777) p1778)) v2))
            have hn152 : ¬ c1 (node (node (node (node (node p1776 p1776) p1777) p1778) (node (node (node p1776 p1776) p1777) p1778)) (node (node (node p1774 p1774) (node (node (node p1775 p1775) (node (node (node p1776 p1776) p1777) p1778)) p1777)) (node (node (node p1776 p1776) p1777) p1778))) (node (node (node p1775 p1775) (node (node (node p1776 p1776) p1777) p1778)) p1777) := by
              intro h
              obtain ⟨p1798, p1799, p1800, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn153 : ¬ c2 (node (node (node (node (node p1776 p1776) p1777) p1778) (node (node (node p1776 p1776) p1777) p1778)) (node (node (node p1774 p1774) (node (node (node p1775 p1775) (node (node (node p1776 p1776) p1777) p1778)) p1777)) (node (node (node p1776 p1776) p1777) p1778))) (node (node (node p1775 p1775) (node (node (node p1776 p1776) p1777) p1778)) p1777) := by
              intro h
              obtain ⟨p1801, p1802, p1803, p1804, p1805, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn154 : ¬ c3 (node (node (node (node (node p1776 p1776) p1777) p1778) (node (node (node p1776 p1776) p1777) p1778)) (node (node (node p1774 p1774) (node (node (node p1775 p1775) (node (node (node p1776 p1776) p1777) p1778)) p1777)) (node (node (node p1776 p1776) p1777) p1778))) (node (node (node p1775 p1775) (node (node (node p1776 p1776) p1777) p1778)) p1777) := by
              intro h
              obtain ⟨p1806, p1807, p1808, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn155 : ¬ c4 (node (node (node (node (node p1776 p1776) p1777) p1778) (node (node (node p1776 p1776) p1777) p1778)) (node (node (node p1774 p1774) (node (node (node p1775 p1775) (node (node (node p1776 p1776) p1777) p1778)) p1777)) (node (node (node p1776 p1776) p1777) p1778))) (node (node (node p1775 p1775) (node (node (node p1776 p1776) p1777) p1778)) p1777) := by
              intro h
              obtain ⟨p1809, p1810, p1811, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn156 : ¬ c5 (node (node (node (node (node p1776 p1776) p1777) p1778) (node (node (node p1776 p1776) p1777) p1778)) (node (node (node p1774 p1774) (node (node (node p1775 p1775) (node (node (node p1776 p1776) p1777) p1778)) p1777)) (node (node (node p1776 p1776) p1777) p1778))) (node (node (node p1775 p1775) (node (node (node p1776 p1776) p1777) p1778)) p1777) := by
              intro h
              obtain ⟨p1812, p1813, p1814, p1815, p1816, ea, eb⟩ := c5_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn157 : ¬ c6 (node (node (node (node (node p1776 p1776) p1777) p1778) (node (node (node p1776 p1776) p1777) p1778)) (node (node (node p1774 p1774) (node (node (node p1775 p1775) (node (node (node p1776 p1776) p1777) p1778)) p1777)) (node (node (node p1776 p1776) p1777) p1778))) (node (node (node p1775 p1775) (node (node (node p1776 p1776) p1777) p1778)) p1777) := by
              intro h
              obtain ⟨p1817, p1818, p1819, ea, eb⟩ := c6_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn158 : ¬ c7 (node (node (node (node (node p1776 p1776) p1777) p1778) (node (node (node p1776 p1776) p1777) p1778)) (node (node (node p1774 p1774) (node (node (node p1775 p1775) (node (node (node p1776 p1776) p1777) p1778)) p1777)) (node (node (node p1776 p1776) p1777) p1778))) (node (node (node p1775 p1775) (node (node (node p1776 p1776) p1777) p1778)) p1777) := by
              intro h
              obtain ⟨p1820, p1821, p1822, ea, eb⟩ := c7_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn159 : ¬ c8 (node (node (node (node (node p1776 p1776) p1777) p1778) (node (node (node p1776 p1776) p1777) p1778)) (node (node (node p1774 p1774) (node (node (node p1775 p1775) (node (node (node p1776 p1776) p1777) p1778)) p1777)) (node (node (node p1776 p1776) p1777) p1778))) (node (node (node p1775 p1775) (node (node (node p1776 p1776) p1777) p1778)) p1777) := by
              intro h
              obtain ⟨p1823, p1824, p1825, ea, eb⟩ := c8_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn160 : ¬ c9 (node (node (node (node (node p1776 p1776) p1777) p1778) (node (node (node p1776 p1776) p1777) p1778)) (node (node (node p1774 p1774) (node (node (node p1775 p1775) (node (node (node p1776 p1776) p1777) p1778)) p1777)) (node (node (node p1776 p1776) p1777) p1778))) (node (node (node p1775 p1775) (node (node (node p1776 p1776) p1777) p1778)) p1777) := by
              intro h
              obtain ⟨p1826, p1827, p1828, p1829, p1830, ea, eb⟩ := c9_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn152 hn153 hn154 hn155 hn156 hn157 hn158 hn159 hn160]
            show (node (node (node p1774 p1774) (node (node (node p1775 p1775) (node (node (node p1776 p1776) p1777) p1778)) p1777)) (node (node (node p1776 p1776) p1777) p1778)) = (op (node (node (node (node (node (node p1776 p1776) p1777) p1778) (node (node (node p1776 p1776) p1777) p1778)) (node (node (node p1774 p1774) (node (node (node p1775 p1775) (node (node (node p1776 p1776) p1777) p1778)) p1777)) (node (node (node p1776 p1776) p1777) p1778))) (node (node (node p1775 p1775) (node (node (node p1776 p1776) p1777) p1778)) p1777)) (op (node (node (node p1774 p1774) (node (node (node p1775 p1775) (node (node (node p1776 p1776) p1777) p1778)) p1777)) (node (node (node p1776 p1776) p1777) p1778)) v2))
            have hn161 : ¬ c1 (node (node (node p1774 p1774) (node (node (node p1775 p1775) (node (node (node p1776 p1776) p1777) p1778)) p1777)) (node (node (node p1776 p1776) p1777) p1778)) v2 := by
              intro h
              obtain ⟨p1831, p1832, p1833, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            by_cases hm162 : c2 (node (node (node p1774 p1774) (node (node (node p1775 p1775) (node (node (node p1776 p1776) p1777) p1778)) p1777)) (node (node (node p1776 p1776) p1777) p1778)) v2
            · obtain ⟨p1834, p1835, p1836, p1837, p1838, ea162, eb162⟩ := c2_elim hm162
              have e162_0 : (node (node (node (node p1775 p1775) (node (node (node p1776 p1776) p1777) p1778)) p1777) p1838) = v2 := by grind
              subst e162_0
              have e162_1 : p1774 = p1834 := by grind
              subst e162_1
              have e162_2 : p1775 = p1835 := by grind
              subst e162_2
              have e162_3 : (node (node (node p1776 p1776) p1777) p1778) = p1836 := by grind
              subst e162_3
              have e162_4 : p1777 = p1837 := by grind
              subst e162_4
              rw [op_c2 hn161 hm162]
              show (node (node (node p1774 p1774) (node (node (node p1775 p1775) (node (node (node p1776 p1776) p1777) p1778)) p1777)) (node (node (node p1776 p1776) p1777) p1778)) = (op (node (node (node (node (node (node p1776 p1776) p1777) p1778) (node (node (node p1776 p1776) p1777) p1778)) (node (node (node p1774 p1774) (node (node (node p1775 p1775) (node (node (node p1776 p1776) p1777) p1778)) p1777)) (node (node (node p1776 p1776) p1777) p1778))) (node (node (node p1775 p1775) (node (node (node p1776 p1776) p1777) p1778)) p1777)) (node (node (node p1775 p1775) (node (node (node p1776 p1776) p1777) p1778)) p1777))
              have hn163 : ¬ c1 (node (node (node (node (node (node p1776 p1776) p1777) p1778) (node (node (node p1776 p1776) p1777) p1778)) (node (node (node p1774 p1774) (node (node (node p1775 p1775) (node (node (node p1776 p1776) p1777) p1778)) p1777)) (node (node (node p1776 p1776) p1777) p1778))) (node (node (node p1775 p1775) (node (node (node p1776 p1776) p1777) p1778)) p1777)) (node (node (node p1775 p1775) (node (node (node p1776 p1776) p1777) p1778)) p1777) := by
                intro h
                obtain ⟨p1858, p1859, p1860, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn164 : ¬ c2 (node (node (node (node (node (node p1776 p1776) p1777) p1778) (node (node (node p1776 p1776) p1777) p1778)) (node (node (node p1774 p1774) (node (node (node p1775 p1775) (node (node (node p1776 p1776) p1777) p1778)) p1777)) (node (node (node p1776 p1776) p1777) p1778))) (node (node (node p1775 p1775) (node (node (node p1776 p1776) p1777) p1778)) p1777)) (node (node (node p1775 p1775) (node (node (node p1776 p1776) p1777) p1778)) p1777) := by
                intro h
                obtain ⟨p1861, p1862, p1863, p1864, p1865, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn165 : ¬ c3 (node (node (node (node (node (node p1776 p1776) p1777) p1778) (node (node (node p1776 p1776) p1777) p1778)) (node (node (node p1774 p1774) (node (node (node p1775 p1775) (node (node (node p1776 p1776) p1777) p1778)) p1777)) (node (node (node p1776 p1776) p1777) p1778))) (node (node (node p1775 p1775) (node (node (node p1776 p1776) p1777) p1778)) p1777)) (node (node (node p1775 p1775) (node (node (node p1776 p1776) p1777) p1778)) p1777) := by
                intro h
                obtain ⟨p1866, p1867, p1868, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn166 : ¬ c4 (node (node (node (node (node (node p1776 p1776) p1777) p1778) (node (node (node p1776 p1776) p1777) p1778)) (node (node (node p1774 p1774) (node (node (node p1775 p1775) (node (node (node p1776 p1776) p1777) p1778)) p1777)) (node (node (node p1776 p1776) p1777) p1778))) (node (node (node p1775 p1775) (node (node (node p1776 p1776) p1777) p1778)) p1777)) (node (node (node p1775 p1775) (node (node (node p1776 p1776) p1777) p1778)) p1777) := by
                intro h
                obtain ⟨p1869, p1870, p1871, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hy167 : c5 (node (node (node (node (node (node p1776 p1776) p1777) p1778) (node (node (node p1776 p1776) p1777) p1778)) (node (node (node p1774 p1774) (node (node (node p1775 p1775) (node (node (node p1776 p1776) p1777) p1778)) p1777)) (node (node (node p1776 p1776) p1777) p1778))) (node (node (node p1775 p1775) (node (node (node p1776 p1776) p1777) p1778)) p1777)) (node (node (node p1775 p1775) (node (node (node p1776 p1776) p1777) p1778)) p1777) := c5_intro (node (node (node p1776 p1776) p1777) p1778) p1774 p1775 (node (node (node p1776 p1776) p1777) p1778) p1777
              rw [op_c5 hn163 hn164 hn165 hn166 hy167]
              show (node (node (node p1774 p1774) (node (node (node p1775 p1775) (node (node (node p1776 p1776) p1777) p1778)) p1777)) (node (node (node p1776 p1776) p1777) p1778)) = (node (node (node p1774 p1774) (node (node (node p1775 p1775) (node (node (node p1776 p1776) p1777) p1778)) p1777)) (node (node (node p1776 p1776) p1777) p1778))
              rfl
            · have hn168 : ¬ c3 (node (node (node p1774 p1774) (node (node (node p1775 p1775) (node (node (node p1776 p1776) p1777) p1778)) p1777)) (node (node (node p1776 p1776) p1777) p1778)) v2 := by
                intro h
                obtain ⟨p1877, p1878, p1879, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn169 : ¬ c4 (node (node (node p1774 p1774) (node (node (node p1775 p1775) (node (node (node p1776 p1776) p1777) p1778)) p1777)) (node (node (node p1776 p1776) p1777) p1778)) v2 := by
                intro h
                obtain ⟨p1880, p1881, p1882, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              by_cases hm170 : c5 (node (node (node p1774 p1774) (node (node (node p1775 p1775) (node (node (node p1776 p1776) p1777) p1778)) p1777)) (node (node (node p1776 p1776) p1777) p1778)) v2
              · obtain ⟨p1883, p1884, p1885, p1886, p1887, ea170, eb170⟩ := c5_elim hm170
                have e170_0 : (node (node (node p1776 p1776) p1777) p1778) = v2 := by grind
                subst e170_0
                have e170_1 : p1774 = p1883 := by grind
                subst e170_1
                have e170_2 : p1775 = p1884 := by grind
                subst e170_2
                have e170_3 : p1776 = p1885 := by grind
                subst e170_3
                have e170_4 : p1777 = p1886 := by grind
                subst e170_4
                have e170_5 : p1778 = p1887 := by grind
                subst e170_5
                rw [op_c5 hn161 hm162 hn168 hn169 hm170]
                show (node (node (node p1774 p1774) (node (node (node p1775 p1775) (node (node (node p1776 p1776) p1777) p1778)) p1777)) (node (node (node p1776 p1776) p1777) p1778)) = (op (node (node (node (node (node (node p1776 p1776) p1777) p1778) (node (node (node p1776 p1776) p1777) p1778)) (node (node (node p1774 p1774) (node (node (node p1775 p1775) (node (node (node p1776 p1776) p1777) p1778)) p1777)) (node (node (node p1776 p1776) p1777) p1778))) (node (node (node p1775 p1775) (node (node (node p1776 p1776) p1777) p1778)) p1777)) (node (node (node p1775 p1775) (node (node (node p1776 p1776) p1777) p1778)) p1777))
                have hn171 : ¬ c1 (node (node (node (node (node (node p1776 p1776) p1777) p1778) (node (node (node p1776 p1776) p1777) p1778)) (node (node (node p1774 p1774) (node (node (node p1775 p1775) (node (node (node p1776 p1776) p1777) p1778)) p1777)) (node (node (node p1776 p1776) p1777) p1778))) (node (node (node p1775 p1775) (node (node (node p1776 p1776) p1777) p1778)) p1777)) (node (node (node p1775 p1775) (node (node (node p1776 p1776) p1777) p1778)) p1777) := by
                  intro h
                  obtain ⟨p1912, p1913, p1914, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn172 : ¬ c2 (node (node (node (node (node (node p1776 p1776) p1777) p1778) (node (node (node p1776 p1776) p1777) p1778)) (node (node (node p1774 p1774) (node (node (node p1775 p1775) (node (node (node p1776 p1776) p1777) p1778)) p1777)) (node (node (node p1776 p1776) p1777) p1778))) (node (node (node p1775 p1775) (node (node (node p1776 p1776) p1777) p1778)) p1777)) (node (node (node p1775 p1775) (node (node (node p1776 p1776) p1777) p1778)) p1777) := by
                  intro h
                  obtain ⟨p1915, p1916, p1917, p1918, p1919, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn173 : ¬ c3 (node (node (node (node (node (node p1776 p1776) p1777) p1778) (node (node (node p1776 p1776) p1777) p1778)) (node (node (node p1774 p1774) (node (node (node p1775 p1775) (node (node (node p1776 p1776) p1777) p1778)) p1777)) (node (node (node p1776 p1776) p1777) p1778))) (node (node (node p1775 p1775) (node (node (node p1776 p1776) p1777) p1778)) p1777)) (node (node (node p1775 p1775) (node (node (node p1776 p1776) p1777) p1778)) p1777) := by
                  intro h
                  obtain ⟨p1920, p1921, p1922, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn174 : ¬ c4 (node (node (node (node (node (node p1776 p1776) p1777) p1778) (node (node (node p1776 p1776) p1777) p1778)) (node (node (node p1774 p1774) (node (node (node p1775 p1775) (node (node (node p1776 p1776) p1777) p1778)) p1777)) (node (node (node p1776 p1776) p1777) p1778))) (node (node (node p1775 p1775) (node (node (node p1776 p1776) p1777) p1778)) p1777)) (node (node (node p1775 p1775) (node (node (node p1776 p1776) p1777) p1778)) p1777) := by
                  intro h
                  obtain ⟨p1923, p1924, p1925, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hy175 : c5 (node (node (node (node (node (node p1776 p1776) p1777) p1778) (node (node (node p1776 p1776) p1777) p1778)) (node (node (node p1774 p1774) (node (node (node p1775 p1775) (node (node (node p1776 p1776) p1777) p1778)) p1777)) (node (node (node p1776 p1776) p1777) p1778))) (node (node (node p1775 p1775) (node (node (node p1776 p1776) p1777) p1778)) p1777)) (node (node (node p1775 p1775) (node (node (node p1776 p1776) p1777) p1778)) p1777) := c5_intro (node (node (node p1776 p1776) p1777) p1778) p1774 p1775 (node (node (node p1776 p1776) p1777) p1778) p1777
                rw [op_c5 hn171 hn172 hn173 hn174 hy175]
                show (node (node (node p1774 p1774) (node (node (node p1775 p1775) (node (node (node p1776 p1776) p1777) p1778)) p1777)) (node (node (node p1776 p1776) p1777) p1778)) = (node (node (node p1774 p1774) (node (node (node p1775 p1775) (node (node (node p1776 p1776) p1777) p1778)) p1777)) (node (node (node p1776 p1776) p1777) p1778))
                rfl
              · have hn176 : ¬ c6 (node (node (node p1774 p1774) (node (node (node p1775 p1775) (node (node (node p1776 p1776) p1777) p1778)) p1777)) (node (node (node p1776 p1776) p1777) p1778)) v2 := by
                  intro h
                  obtain ⟨p1931, p1932, p1933, ea, eb⟩ := c6_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn177 : ¬ c7 (node (node (node p1774 p1774) (node (node (node p1775 p1775) (node (node (node p1776 p1776) p1777) p1778)) p1777)) (node (node (node p1776 p1776) p1777) p1778)) v2 := by
                  intro h
                  obtain ⟨p1934, p1935, p1936, ea, eb⟩ := c7_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn178 : ¬ c8 (node (node (node p1774 p1774) (node (node (node p1775 p1775) (node (node (node p1776 p1776) p1777) p1778)) p1777)) (node (node (node p1776 p1776) p1777) p1778)) v2 := by
                  intro h
                  obtain ⟨p1937, p1938, p1939, ea, eb⟩ := c8_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn179 : ¬ c9 (node (node (node p1774 p1774) (node (node (node p1775 p1775) (node (node (node p1776 p1776) p1777) p1778)) p1777)) (node (node (node p1776 p1776) p1777) p1778)) v2 := by
                  intro h
                  obtain ⟨p1940, p1941, p1942, p1943, p1944, ea, eb⟩ := c9_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                rw [op_free hn161 hm162 hn168 hn169 hm170 hn176 hn177 hn178 hn179]
                show (node (node (node p1774 p1774) (node (node (node p1775 p1775) (node (node (node p1776 p1776) p1777) p1778)) p1777)) (node (node (node p1776 p1776) p1777) p1778)) = (op (node (node (node (node (node (node p1776 p1776) p1777) p1778) (node (node (node p1776 p1776) p1777) p1778)) (node (node (node p1774 p1774) (node (node (node p1775 p1775) (node (node (node p1776 p1776) p1777) p1778)) p1777)) (node (node (node p1776 p1776) p1777) p1778))) (node (node (node p1775 p1775) (node (node (node p1776 p1776) p1777) p1778)) p1777)) (node (node (node (node p1774 p1774) (node (node (node p1775 p1775) (node (node (node p1776 p1776) p1777) p1778)) p1777)) (node (node (node p1776 p1776) p1777) p1778)) v2))
                have hn180 : ¬ c1 (node (node (node (node (node (node p1776 p1776) p1777) p1778) (node (node (node p1776 p1776) p1777) p1778)) (node (node (node p1774 p1774) (node (node (node p1775 p1775) (node (node (node p1776 p1776) p1777) p1778)) p1777)) (node (node (node p1776 p1776) p1777) p1778))) (node (node (node p1775 p1775) (node (node (node p1776 p1776) p1777) p1778)) p1777)) (node (node (node (node p1774 p1774) (node (node (node p1775 p1775) (node (node (node p1776 p1776) p1777) p1778)) p1777)) (node (node (node p1776 p1776) p1777) p1778)) v2) := by
                  intro h
                  obtain ⟨p1945, p1946, p1947, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hy181 : c2 (node (node (node (node (node (node p1776 p1776) p1777) p1778) (node (node (node p1776 p1776) p1777) p1778)) (node (node (node p1774 p1774) (node (node (node p1775 p1775) (node (node (node p1776 p1776) p1777) p1778)) p1777)) (node (node (node p1776 p1776) p1777) p1778))) (node (node (node p1775 p1775) (node (node (node p1776 p1776) p1777) p1778)) p1777)) (node (node (node (node p1774 p1774) (node (node (node p1775 p1775) (node (node (node p1776 p1776) p1777) p1778)) p1777)) (node (node (node p1776 p1776) p1777) p1778)) v2) := c2_intro (node (node (node p1776 p1776) p1777) p1778) p1774 (node (node (node p1775 p1775) (node (node (node p1776 p1776) p1777) p1778)) p1777) (node (node (node p1776 p1776) p1777) p1778) v2
                rw [op_c2 hn180 hy181]
                show (node (node (node p1774 p1774) (node (node (node p1775 p1775) (node (node (node p1776 p1776) p1777) p1778)) p1777)) (node (node (node p1776 p1776) p1777) p1778)) = (node (node (node p1774 p1774) (node (node (node p1775 p1775) (node (node (node p1776 p1776) p1777) p1778)) p1777)) (node (node (node p1776 p1776) p1777) p1778))
                rfl
          · by_cases hm182 : c6 v0 v1
            · obtain ⟨p1953, p1954, p1955, ea182, eb182⟩ := c6_elim hm182
              have e182_0 : (node (node (node p1953 p1953) (node p1954 p1954)) (node (node p1954 p1954) p1954)) = v0 := by grind
              subst e182_0
              have e182_1 : (node (node p1954 p1954) p1955) = v1 := by grind
              subst e182_1
              rw [op_c6 hm19 hm52 hm93 hm124 hm151 hm182]
              show (node (node (node p1953 p1953) (node p1954 p1954)) (node (node p1954 p1954) p1954)) = (op (op (node (node (node (node p1954 p1954) p1955) (node (node p1954 p1954) p1955)) (node (node (node p1953 p1953) (node p1954 p1954)) (node (node p1954 p1954) p1954))) (node p1954 p1954)) (op (node (node (node p1953 p1953) (node p1954 p1954)) (node (node p1954 p1954) p1954)) v2))
              have hn183 : ¬ c1 (node (node (node (node p1954 p1954) p1955) (node (node p1954 p1954) p1955)) (node (node (node p1953 p1953) (node p1954 p1954)) (node (node p1954 p1954) p1954))) (node p1954 p1954) := by
                intro h
                obtain ⟨p1978, p1979, p1980, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn184 : ¬ c2 (node (node (node (node p1954 p1954) p1955) (node (node p1954 p1954) p1955)) (node (node (node p1953 p1953) (node p1954 p1954)) (node (node p1954 p1954) p1954))) (node p1954 p1954) := by
                intro h
                obtain ⟨p1981, p1982, p1983, p1984, p1985, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn185 : ¬ c3 (node (node (node (node p1954 p1954) p1955) (node (node p1954 p1954) p1955)) (node (node (node p1953 p1953) (node p1954 p1954)) (node (node p1954 p1954) p1954))) (node p1954 p1954) := by
                intro h
                obtain ⟨p1986, p1987, p1988, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn186 : ¬ c4 (node (node (node (node p1954 p1954) p1955) (node (node p1954 p1954) p1955)) (node (node (node p1953 p1953) (node p1954 p1954)) (node (node p1954 p1954) p1954))) (node p1954 p1954) := by
                intro h
                obtain ⟨p1989, p1990, p1991, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn187 : ¬ c5 (node (node (node (node p1954 p1954) p1955) (node (node p1954 p1954) p1955)) (node (node (node p1953 p1953) (node p1954 p1954)) (node (node p1954 p1954) p1954))) (node p1954 p1954) := by
                intro h
                obtain ⟨p1992, p1993, p1994, p1995, p1996, ea, eb⟩ := c5_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn188 : ¬ c6 (node (node (node (node p1954 p1954) p1955) (node (node p1954 p1954) p1955)) (node (node (node p1953 p1953) (node p1954 p1954)) (node (node p1954 p1954) p1954))) (node p1954 p1954) := by
                intro h
                obtain ⟨p1997, p1998, p1999, ea, eb⟩ := c6_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn189 : ¬ c7 (node (node (node (node p1954 p1954) p1955) (node (node p1954 p1954) p1955)) (node (node (node p1953 p1953) (node p1954 p1954)) (node (node p1954 p1954) p1954))) (node p1954 p1954) := by
                intro h
                obtain ⟨p2000, p2001, p2002, ea, eb⟩ := c7_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn190 : ¬ c8 (node (node (node (node p1954 p1954) p1955) (node (node p1954 p1954) p1955)) (node (node (node p1953 p1953) (node p1954 p1954)) (node (node p1954 p1954) p1954))) (node p1954 p1954) := by
                intro h
                obtain ⟨p2003, p2004, p2005, ea, eb⟩ := c8_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn191 : ¬ c9 (node (node (node (node p1954 p1954) p1955) (node (node p1954 p1954) p1955)) (node (node (node p1953 p1953) (node p1954 p1954)) (node (node p1954 p1954) p1954))) (node p1954 p1954) := by
                intro h
                obtain ⟨p2006, p2007, p2008, p2009, p2010, ea, eb⟩ := c9_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn183 hn184 hn185 hn186 hn187 hn188 hn189 hn190 hn191]
              show (node (node (node p1953 p1953) (node p1954 p1954)) (node (node p1954 p1954) p1954)) = (op (node (node (node (node (node p1954 p1954) p1955) (node (node p1954 p1954) p1955)) (node (node (node p1953 p1953) (node p1954 p1954)) (node (node p1954 p1954) p1954))) (node p1954 p1954)) (op (node (node (node p1953 p1953) (node p1954 p1954)) (node (node p1954 p1954) p1954)) v2))
              have hn192 : ¬ c1 (node (node (node p1953 p1953) (node p1954 p1954)) (node (node p1954 p1954) p1954)) v2 := by
                intro h
                obtain ⟨p2011, p2012, p2013, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                have w := c1_intro p1953 (node p1953 p1953) p1955
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn193 : ¬ c2 (node (node (node p1953 p1953) (node p1954 p1954)) (node (node p1954 p1954) p1954)) v2 := by
                intro h
                obtain ⟨p2017, p2018, p2019, p2020, p2021, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn194 : ¬ c3 (node (node (node p1953 p1953) (node p1954 p1954)) (node (node p1954 p1954) p1954)) v2 := by
                intro h
                obtain ⟨p2022, p2023, p2024, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn195 : ¬ c4 (node (node (node p1953 p1953) (node p1954 p1954)) (node (node p1954 p1954) p1954)) v2 := by
                intro h
                obtain ⟨p2025, p2026, p2027, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn196 : ¬ c5 (node (node (node p1953 p1953) (node p1954 p1954)) (node (node p1954 p1954) p1954)) v2 := by
                intro h
                obtain ⟨p2028, p2029, p2030, p2031, p2032, ea, eb⟩ := c5_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              by_cases hm197 : c6 (node (node (node p1953 p1953) (node p1954 p1954)) (node (node p1954 p1954) p1954)) v2
              · obtain ⟨p2033, p2034, p2035, ea197, eb197⟩ := c6_elim hm197
                have e197_0 : (node (node p1954 p1954) p2035) = v2 := by grind
                subst e197_0
                have e197_1 : p1953 = p2033 := by grind
                subst e197_1
                have e197_2 : p1954 = p2034 := by grind
                subst e197_2
                rw [op_c6 hn192 hn193 hn194 hn195 hn196 hm197]
                show (node (node (node p1953 p1953) (node p1954 p1954)) (node (node p1954 p1954) p1954)) = (op (node (node (node (node (node p1954 p1954) p1955) (node (node p1954 p1954) p1955)) (node (node (node p1953 p1953) (node p1954 p1954)) (node (node p1954 p1954) p1954))) (node p1954 p1954)) (node p1954 p1954))
                have hn198 : ¬ c1 (node (node (node (node (node p1954 p1954) p1955) (node (node p1954 p1954) p1955)) (node (node (node p1953 p1953) (node p1954 p1954)) (node (node p1954 p1954) p1954))) (node p1954 p1954)) (node p1954 p1954) := by
                  intro h
                  obtain ⟨p2058, p2059, p2060, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn199 : ¬ c2 (node (node (node (node (node p1954 p1954) p1955) (node (node p1954 p1954) p1955)) (node (node (node p1953 p1953) (node p1954 p1954)) (node (node p1954 p1954) p1954))) (node p1954 p1954)) (node p1954 p1954) := by
                  intro h
                  obtain ⟨p2061, p2062, p2063, p2064, p2065, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn200 : ¬ c3 (node (node (node (node (node p1954 p1954) p1955) (node (node p1954 p1954) p1955)) (node (node (node p1953 p1953) (node p1954 p1954)) (node (node p1954 p1954) p1954))) (node p1954 p1954)) (node p1954 p1954) := by
                  intro h
                  obtain ⟨p2066, p2067, p2068, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  have w := c1_intro p1953 (node p1953 p1953) p1955
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn201 : ¬ c4 (node (node (node (node (node p1954 p1954) p1955) (node (node p1954 p1954) p1955)) (node (node (node p1953 p1953) (node p1954 p1954)) (node (node p1954 p1954) p1954))) (node p1954 p1954)) (node p1954 p1954) := by
                  intro h
                  obtain ⟨p2072, p2073, p2074, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn202 : ¬ c5 (node (node (node (node (node p1954 p1954) p1955) (node (node p1954 p1954) p1955)) (node (node (node p1953 p1953) (node p1954 p1954)) (node (node p1954 p1954) p1954))) (node p1954 p1954)) (node p1954 p1954) := by
                  intro h
                  obtain ⟨p2075, p2076, p2077, p2078, p2079, ea, eb⟩ := c5_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn203 : ¬ c6 (node (node (node (node (node p1954 p1954) p1955) (node (node p1954 p1954) p1955)) (node (node (node p1953 p1953) (node p1954 p1954)) (node (node p1954 p1954) p1954))) (node p1954 p1954)) (node p1954 p1954) := by
                  intro h
                  obtain ⟨p2080, p2081, p2082, ea, eb⟩ := c6_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hy204 : c7 (node (node (node (node (node p1954 p1954) p1955) (node (node p1954 p1954) p1955)) (node (node (node p1953 p1953) (node p1954 p1954)) (node (node p1954 p1954) p1954))) (node p1954 p1954)) (node p1954 p1954) := c7_intro (node (node p1954 p1954) p1955) p1953 p1954
                rw [op_c7 hn198 hn199 hn200 hn201 hn202 hn203 hy204]
                show (node (node (node p1953 p1953) (node p1954 p1954)) (node (node p1954 p1954) p1954)) = (node (node (node p1953 p1953) (node p1954 p1954)) (node (node p1954 p1954) p1954))
                rfl
              · have hn205 : ¬ c7 (node (node (node p1953 p1953) (node p1954 p1954)) (node (node p1954 p1954) p1954)) v2 := by
                  intro h
                  obtain ⟨p2086, p2087, p2088, ea, eb⟩ := c7_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn206 : ¬ c8 (node (node (node p1953 p1953) (node p1954 p1954)) (node (node p1954 p1954) p1954)) v2 := by
                  intro h
                  obtain ⟨p2089, p2090, p2091, ea, eb⟩ := c8_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn207 : ¬ c9 (node (node (node p1953 p1953) (node p1954 p1954)) (node (node p1954 p1954) p1954)) v2 := by
                  intro h
                  obtain ⟨p2092, p2093, p2094, p2095, p2096, ea, eb⟩ := c9_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                rw [op_free hn192 hn193 hn194 hn195 hn196 hm197 hn205 hn206 hn207]
                show (node (node (node p1953 p1953) (node p1954 p1954)) (node (node p1954 p1954) p1954)) = (op (node (node (node (node (node p1954 p1954) p1955) (node (node p1954 p1954) p1955)) (node (node (node p1953 p1953) (node p1954 p1954)) (node (node p1954 p1954) p1954))) (node p1954 p1954)) (node (node (node (node p1953 p1953) (node p1954 p1954)) (node (node p1954 p1954) p1954)) v2))
                have hn208 : ¬ c1 (node (node (node (node (node p1954 p1954) p1955) (node (node p1954 p1954) p1955)) (node (node (node p1953 p1953) (node p1954 p1954)) (node (node p1954 p1954) p1954))) (node p1954 p1954)) (node (node (node (node p1953 p1953) (node p1954 p1954)) (node (node p1954 p1954) p1954)) v2) := by
                  intro h
                  obtain ⟨p2097, p2098, p2099, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hy209 : c2 (node (node (node (node (node p1954 p1954) p1955) (node (node p1954 p1954) p1955)) (node (node (node p1953 p1953) (node p1954 p1954)) (node (node p1954 p1954) p1954))) (node p1954 p1954)) (node (node (node (node p1953 p1953) (node p1954 p1954)) (node (node p1954 p1954) p1954)) v2) := c2_intro (node (node p1954 p1954) p1955) p1953 (node p1954 p1954) (node (node p1954 p1954) p1954) v2
                rw [op_c2 hn208 hy209]
                show (node (node (node p1953 p1953) (node p1954 p1954)) (node (node p1954 p1954) p1954)) = (node (node (node p1953 p1953) (node p1954 p1954)) (node (node p1954 p1954) p1954))
                rfl
            · by_cases hm210 : c7 v0 v1
              · obtain ⟨p2105, p2106, p2107, ea210, eb210⟩ := c7_elim hm210
                have e210_0 : (node (node (node p2105 p2105) (node (node (node p2106 p2106) (node p2107 p2107)) (node (node p2107 p2107) p2107))) (node p2107 p2107)) = v0 := by grind
                subst e210_0
                have e210_1 : (node p2107 p2107) = v1 := by grind
                subst e210_1
                rw [op_c7 hm19 hm52 hm93 hm124 hm151 hm182 hm210]
                show (node (node (node p2105 p2105) (node (node (node p2106 p2106) (node p2107 p2107)) (node (node p2107 p2107) p2107))) (node p2107 p2107)) = (op (op (node (node (node p2107 p2107) (node p2107 p2107)) (node (node (node p2105 p2105) (node (node (node p2106 p2106) (node p2107 p2107)) (node (node p2107 p2107) p2107))) (node p2107 p2107))) (node (node (node p2106 p2106) (node p2107 p2107)) (node (node p2107 p2107) p2107))) (op (node (node (node p2105 p2105) (node (node (node p2106 p2106) (node p2107 p2107)) (node (node p2107 p2107) p2107))) (node p2107 p2107)) v2))
                have hn211 : ¬ c1 (node (node (node p2107 p2107) (node p2107 p2107)) (node (node (node p2105 p2105) (node (node (node p2106 p2106) (node p2107 p2107)) (node (node p2107 p2107) p2107))) (node p2107 p2107))) (node (node (node p2106 p2106) (node p2107 p2107)) (node (node p2107 p2107) p2107)) := by
                  intro h
                  obtain ⟨p2133, p2134, p2135, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn212 : ¬ c2 (node (node (node p2107 p2107) (node p2107 p2107)) (node (node (node p2105 p2105) (node (node (node p2106 p2106) (node p2107 p2107)) (node (node p2107 p2107) p2107))) (node p2107 p2107))) (node (node (node p2106 p2106) (node p2107 p2107)) (node (node p2107 p2107) p2107)) := by
                  intro h
                  obtain ⟨p2136, p2137, p2138, p2139, p2140, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn213 : ¬ c3 (node (node (node p2107 p2107) (node p2107 p2107)) (node (node (node p2105 p2105) (node (node (node p2106 p2106) (node p2107 p2107)) (node (node p2107 p2107) p2107))) (node p2107 p2107))) (node (node (node p2106 p2106) (node p2107 p2107)) (node (node p2107 p2107) p2107)) := by
                  intro h
                  obtain ⟨p2141, p2142, p2143, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn214 : ¬ c4 (node (node (node p2107 p2107) (node p2107 p2107)) (node (node (node p2105 p2105) (node (node (node p2106 p2106) (node p2107 p2107)) (node (node p2107 p2107) p2107))) (node p2107 p2107))) (node (node (node p2106 p2106) (node p2107 p2107)) (node (node p2107 p2107) p2107)) := by
                  intro h
                  obtain ⟨p2144, p2145, p2146, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn215 : ¬ c5 (node (node (node p2107 p2107) (node p2107 p2107)) (node (node (node p2105 p2105) (node (node (node p2106 p2106) (node p2107 p2107)) (node (node p2107 p2107) p2107))) (node p2107 p2107))) (node (node (node p2106 p2106) (node p2107 p2107)) (node (node p2107 p2107) p2107)) := by
                  intro h
                  obtain ⟨p2147, p2148, p2149, p2150, p2151, ea, eb⟩ := c5_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn216 : ¬ c6 (node (node (node p2107 p2107) (node p2107 p2107)) (node (node (node p2105 p2105) (node (node (node p2106 p2106) (node p2107 p2107)) (node (node p2107 p2107) p2107))) (node p2107 p2107))) (node (node (node p2106 p2106) (node p2107 p2107)) (node (node p2107 p2107) p2107)) := by
                  intro h
                  obtain ⟨p2152, p2153, p2154, ea, eb⟩ := c6_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn217 : ¬ c7 (node (node (node p2107 p2107) (node p2107 p2107)) (node (node (node p2105 p2105) (node (node (node p2106 p2106) (node p2107 p2107)) (node (node p2107 p2107) p2107))) (node p2107 p2107))) (node (node (node p2106 p2106) (node p2107 p2107)) (node (node p2107 p2107) p2107)) := by
                  intro h
                  obtain ⟨p2155, p2156, p2157, ea, eb⟩ := c7_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn218 : ¬ c8 (node (node (node p2107 p2107) (node p2107 p2107)) (node (node (node p2105 p2105) (node (node (node p2106 p2106) (node p2107 p2107)) (node (node p2107 p2107) p2107))) (node p2107 p2107))) (node (node (node p2106 p2106) (node p2107 p2107)) (node (node p2107 p2107) p2107)) := by
                  intro h
                  obtain ⟨p2158, p2159, p2160, ea, eb⟩ := c8_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn219 : ¬ c9 (node (node (node p2107 p2107) (node p2107 p2107)) (node (node (node p2105 p2105) (node (node (node p2106 p2106) (node p2107 p2107)) (node (node p2107 p2107) p2107))) (node p2107 p2107))) (node (node (node p2106 p2106) (node p2107 p2107)) (node (node p2107 p2107) p2107)) := by
                  intro h
                  obtain ⟨p2161, p2162, p2163, p2164, p2165, ea, eb⟩ := c9_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                rw [op_free hn211 hn212 hn213 hn214 hn215 hn216 hn217 hn218 hn219]
                show (node (node (node p2105 p2105) (node (node (node p2106 p2106) (node p2107 p2107)) (node (node p2107 p2107) p2107))) (node p2107 p2107)) = (op (node (node (node (node p2107 p2107) (node p2107 p2107)) (node (node (node p2105 p2105) (node (node (node p2106 p2106) (node p2107 p2107)) (node (node p2107 p2107) p2107))) (node p2107 p2107))) (node (node (node p2106 p2106) (node p2107 p2107)) (node (node p2107 p2107) p2107))) (op (node (node (node p2105 p2105) (node (node (node p2106 p2106) (node p2107 p2107)) (node (node p2107 p2107) p2107))) (node p2107 p2107)) v2))
                have hn220 : ¬ c1 (node (node (node p2105 p2105) (node (node (node p2106 p2106) (node p2107 p2107)) (node (node p2107 p2107) p2107))) (node p2107 p2107)) v2 := by
                  intro h
                  obtain ⟨p2166, p2167, p2168, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                by_cases hm221 : c2 (node (node (node p2105 p2105) (node (node (node p2106 p2106) (node p2107 p2107)) (node (node p2107 p2107) p2107))) (node p2107 p2107)) v2
                · obtain ⟨p2169, p2170, p2171, p2172, p2173, ea221, eb221⟩ := c2_elim hm221
                  have e221_0 : (node (node (node (node p2106 p2106) (node p2107 p2107)) (node (node p2107 p2107) p2107)) p2173) = v2 := by grind
                  subst e221_0
                  have e221_1 : p2105 = p2169 := by grind
                  subst e221_1
                  have e221_2 : p2106 = p2170 := by grind
                  subst e221_2
                  have e221_3 : (node p2107 p2107) = p2171 := by grind
                  subst e221_3
                  have e221_4 : (node (node p2107 p2107) p2107) = p2172 := by grind
                  subst e221_4
                  rw [op_c2 hn220 hm221]
                  show (node (node (node p2105 p2105) (node (node (node p2106 p2106) (node p2107 p2107)) (node (node p2107 p2107) p2107))) (node p2107 p2107)) = (op (node (node (node (node p2107 p2107) (node p2107 p2107)) (node (node (node p2105 p2105) (node (node (node p2106 p2106) (node p2107 p2107)) (node (node p2107 p2107) p2107))) (node p2107 p2107))) (node (node (node p2106 p2106) (node p2107 p2107)) (node (node p2107 p2107) p2107))) (node (node (node p2106 p2106) (node p2107 p2107)) (node (node p2107 p2107) p2107)))
                  have hn222 : ¬ c1 (node (node (node (node p2107 p2107) (node p2107 p2107)) (node (node (node p2105 p2105) (node (node (node p2106 p2106) (node p2107 p2107)) (node (node p2107 p2107) p2107))) (node p2107 p2107))) (node (node (node p2106 p2106) (node p2107 p2107)) (node (node p2107 p2107) p2107))) (node (node (node p2106 p2106) (node p2107 p2107)) (node (node p2107 p2107) p2107)) := by
                    intro h
                    obtain ⟨p2201, p2202, p2203, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn223 : ¬ c2 (node (node (node (node p2107 p2107) (node p2107 p2107)) (node (node (node p2105 p2105) (node (node (node p2106 p2106) (node p2107 p2107)) (node (node p2107 p2107) p2107))) (node p2107 p2107))) (node (node (node p2106 p2106) (node p2107 p2107)) (node (node p2107 p2107) p2107))) (node (node (node p2106 p2106) (node p2107 p2107)) (node (node p2107 p2107) p2107)) := by
                    intro h
                    obtain ⟨p2204, p2205, p2206, p2207, p2208, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn224 : ¬ c3 (node (node (node (node p2107 p2107) (node p2107 p2107)) (node (node (node p2105 p2105) (node (node (node p2106 p2106) (node p2107 p2107)) (node (node p2107 p2107) p2107))) (node p2107 p2107))) (node (node (node p2106 p2106) (node p2107 p2107)) (node (node p2107 p2107) p2107))) (node (node (node p2106 p2106) (node p2107 p2107)) (node (node p2107 p2107) p2107)) := by
                    intro h
                    obtain ⟨p2209, p2210, p2211, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn225 : ¬ c4 (node (node (node (node p2107 p2107) (node p2107 p2107)) (node (node (node p2105 p2105) (node (node (node p2106 p2106) (node p2107 p2107)) (node (node p2107 p2107) p2107))) (node p2107 p2107))) (node (node (node p2106 p2106) (node p2107 p2107)) (node (node p2107 p2107) p2107))) (node (node (node p2106 p2106) (node p2107 p2107)) (node (node p2107 p2107) p2107)) := by
                    intro h
                    obtain ⟨p2212, p2213, p2214, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hy226 : c5 (node (node (node (node p2107 p2107) (node p2107 p2107)) (node (node (node p2105 p2105) (node (node (node p2106 p2106) (node p2107 p2107)) (node (node p2107 p2107) p2107))) (node p2107 p2107))) (node (node (node p2106 p2106) (node p2107 p2107)) (node (node p2107 p2107) p2107))) (node (node (node p2106 p2106) (node p2107 p2107)) (node (node p2107 p2107) p2107)) := c5_intro (node p2107 p2107) p2105 p2106 (node p2107 p2107) (node (node p2107 p2107) p2107)
                  rw [op_c5 hn222 hn223 hn224 hn225 hy226]
                  show (node (node (node p2105 p2105) (node (node (node p2106 p2106) (node p2107 p2107)) (node (node p2107 p2107) p2107))) (node p2107 p2107)) = (node (node (node p2105 p2105) (node (node (node p2106 p2106) (node p2107 p2107)) (node (node p2107 p2107) p2107))) (node p2107 p2107))
                  rfl
                · have hn227 : ¬ c3 (node (node (node p2105 p2105) (node (node (node p2106 p2106) (node p2107 p2107)) (node (node p2107 p2107) p2107))) (node p2107 p2107)) v2 := by
                    intro h
                    obtain ⟨p2220, p2221, p2222, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    have w := c3_intro p2105 p2106 (node p2106 p2106)
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn228 : ¬ c4 (node (node (node p2105 p2105) (node (node (node p2106 p2106) (node p2107 p2107)) (node (node p2107 p2107) p2107))) (node p2107 p2107)) v2 := by
                    intro h
                    obtain ⟨p2234, p2235, p2236, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn229 : ¬ c5 (node (node (node p2105 p2105) (node (node (node p2106 p2106) (node p2107 p2107)) (node (node p2107 p2107) p2107))) (node p2107 p2107)) v2 := by
                    intro h
                    obtain ⟨p2237, p2238, p2239, p2240, p2241, ea, eb⟩ := c5_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn230 : ¬ c6 (node (node (node p2105 p2105) (node (node (node p2106 p2106) (node p2107 p2107)) (node (node p2107 p2107) p2107))) (node p2107 p2107)) v2 := by
                    intro h
                    obtain ⟨p2242, p2243, p2244, ea, eb⟩ := c6_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  by_cases hm231 : c7 (node (node (node p2105 p2105) (node (node (node p2106 p2106) (node p2107 p2107)) (node (node p2107 p2107) p2107))) (node p2107 p2107)) v2
                  · obtain ⟨p2245, p2246, p2247, ea231, eb231⟩ := c7_elim hm231
                    have e231_0 : (node p2107 p2107) = v2 := by grind
                    subst e231_0
                    have e231_1 : p2105 = p2245 := by grind
                    subst e231_1
                    have e231_2 : p2106 = p2246 := by grind
                    subst e231_2
                    have e231_3 : p2107 = p2247 := by grind
                    subst e231_3
                    rw [op_c7 hn220 hm221 hn227 hn228 hn229 hn230 hm231]
                    show (node (node (node p2105 p2105) (node (node (node p2106 p2106) (node p2107 p2107)) (node (node p2107 p2107) p2107))) (node p2107 p2107)) = (op (node (node (node (node p2107 p2107) (node p2107 p2107)) (node (node (node p2105 p2105) (node (node (node p2106 p2106) (node p2107 p2107)) (node (node p2107 p2107) p2107))) (node p2107 p2107))) (node (node (node p2106 p2106) (node p2107 p2107)) (node (node p2107 p2107) p2107))) (node (node (node p2106 p2106) (node p2107 p2107)) (node (node p2107 p2107) p2107)))
                    have hn232 : ¬ c1 (node (node (node (node p2107 p2107) (node p2107 p2107)) (node (node (node p2105 p2105) (node (node (node p2106 p2106) (node p2107 p2107)) (node (node p2107 p2107) p2107))) (node p2107 p2107))) (node (node (node p2106 p2106) (node p2107 p2107)) (node (node p2107 p2107) p2107))) (node (node (node p2106 p2106) (node p2107 p2107)) (node (node p2107 p2107) p2107)) := by
                      intro h
                      obtain ⟨p2278, p2279, p2280, ea, eb⟩ := c1_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn233 : ¬ c2 (node (node (node (node p2107 p2107) (node p2107 p2107)) (node (node (node p2105 p2105) (node (node (node p2106 p2106) (node p2107 p2107)) (node (node p2107 p2107) p2107))) (node p2107 p2107))) (node (node (node p2106 p2106) (node p2107 p2107)) (node (node p2107 p2107) p2107))) (node (node (node p2106 p2106) (node p2107 p2107)) (node (node p2107 p2107) p2107)) := by
                      intro h
                      obtain ⟨p2281, p2282, p2283, p2284, p2285, ea, eb⟩ := c2_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn234 : ¬ c3 (node (node (node (node p2107 p2107) (node p2107 p2107)) (node (node (node p2105 p2105) (node (node (node p2106 p2106) (node p2107 p2107)) (node (node p2107 p2107) p2107))) (node p2107 p2107))) (node (node (node p2106 p2106) (node p2107 p2107)) (node (node p2107 p2107) p2107))) (node (node (node p2106 p2106) (node p2107 p2107)) (node (node p2107 p2107) p2107)) := by
                      intro h
                      obtain ⟨p2286, p2287, p2288, ea, eb⟩ := c3_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn235 : ¬ c4 (node (node (node (node p2107 p2107) (node p2107 p2107)) (node (node (node p2105 p2105) (node (node (node p2106 p2106) (node p2107 p2107)) (node (node p2107 p2107) p2107))) (node p2107 p2107))) (node (node (node p2106 p2106) (node p2107 p2107)) (node (node p2107 p2107) p2107))) (node (node (node p2106 p2106) (node p2107 p2107)) (node (node p2107 p2107) p2107)) := by
                      intro h
                      obtain ⟨p2289, p2290, p2291, ea, eb⟩ := c4_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hy236 : c5 (node (node (node (node p2107 p2107) (node p2107 p2107)) (node (node (node p2105 p2105) (node (node (node p2106 p2106) (node p2107 p2107)) (node (node p2107 p2107) p2107))) (node p2107 p2107))) (node (node (node p2106 p2106) (node p2107 p2107)) (node (node p2107 p2107) p2107))) (node (node (node p2106 p2106) (node p2107 p2107)) (node (node p2107 p2107) p2107)) := c5_intro (node p2107 p2107) p2105 p2106 (node p2107 p2107) (node (node p2107 p2107) p2107)
                    rw [op_c5 hn232 hn233 hn234 hn235 hy236]
                    show (node (node (node p2105 p2105) (node (node (node p2106 p2106) (node p2107 p2107)) (node (node p2107 p2107) p2107))) (node p2107 p2107)) = (node (node (node p2105 p2105) (node (node (node p2106 p2106) (node p2107 p2107)) (node (node p2107 p2107) p2107))) (node p2107 p2107))
                    rfl
                  · have hn237 : ¬ c8 (node (node (node p2105 p2105) (node (node (node p2106 p2106) (node p2107 p2107)) (node (node p2107 p2107) p2107))) (node p2107 p2107)) v2 := by
                      intro h
                      obtain ⟨p2297, p2298, p2299, ea, eb⟩ := c8_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn238 : ¬ c9 (node (node (node p2105 p2105) (node (node (node p2106 p2106) (node p2107 p2107)) (node (node p2107 p2107) p2107))) (node p2107 p2107)) v2 := by
                      intro h
                      obtain ⟨p2300, p2301, p2302, p2303, p2304, ea, eb⟩ := c9_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    rw [op_free hn220 hm221 hn227 hn228 hn229 hn230 hm231 hn237 hn238]
                    show (node (node (node p2105 p2105) (node (node (node p2106 p2106) (node p2107 p2107)) (node (node p2107 p2107) p2107))) (node p2107 p2107)) = (op (node (node (node (node p2107 p2107) (node p2107 p2107)) (node (node (node p2105 p2105) (node (node (node p2106 p2106) (node p2107 p2107)) (node (node p2107 p2107) p2107))) (node p2107 p2107))) (node (node (node p2106 p2106) (node p2107 p2107)) (node (node p2107 p2107) p2107))) (node (node (node (node p2105 p2105) (node (node (node p2106 p2106) (node p2107 p2107)) (node (node p2107 p2107) p2107))) (node p2107 p2107)) v2))
                    have hn239 : ¬ c1 (node (node (node (node p2107 p2107) (node p2107 p2107)) (node (node (node p2105 p2105) (node (node (node p2106 p2106) (node p2107 p2107)) (node (node p2107 p2107) p2107))) (node p2107 p2107))) (node (node (node p2106 p2106) (node p2107 p2107)) (node (node p2107 p2107) p2107))) (node (node (node (node p2105 p2105) (node (node (node p2106 p2106) (node p2107 p2107)) (node (node p2107 p2107) p2107))) (node p2107 p2107)) v2) := by
                      intro h
                      obtain ⟨p2305, p2306, p2307, ea, eb⟩ := c1_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hy240 : c2 (node (node (node (node p2107 p2107) (node p2107 p2107)) (node (node (node p2105 p2105) (node (node (node p2106 p2106) (node p2107 p2107)) (node (node p2107 p2107) p2107))) (node p2107 p2107))) (node (node (node p2106 p2106) (node p2107 p2107)) (node (node p2107 p2107) p2107))) (node (node (node (node p2105 p2105) (node (node (node p2106 p2106) (node p2107 p2107)) (node (node p2107 p2107) p2107))) (node p2107 p2107)) v2) := c2_intro (node p2107 p2107) p2105 (node (node (node p2106 p2106) (node p2107 p2107)) (node (node p2107 p2107) p2107)) (node p2107 p2107) v2
                    rw [op_c2 hn239 hy240]
                    show (node (node (node p2105 p2105) (node (node (node p2106 p2106) (node p2107 p2107)) (node (node p2107 p2107) p2107))) (node p2107 p2107)) = (node (node (node p2105 p2105) (node (node (node p2106 p2106) (node p2107 p2107)) (node (node p2107 p2107) p2107))) (node p2107 p2107))
                    rfl
              · by_cases hm241 : c8 v0 v1
                · obtain ⟨p2313, p2314, p2315, ea241, eb241⟩ := c8_elim hm241
                  have e241_0 : (node (node (node p2313 p2313) (node (node (node p2314 p2314) (node p2315 p2315)) (node (node p2315 p2315) p2315))) (node (node (node (node p2314 p2314) (node p2315 p2315)) (node (node p2315 p2315) p2315)) p2313)) = v0 := by grind
                  subst e241_0
                  have e241_1 : (node p2315 p2315) = v1 := by grind
                  subst e241_1
                  rw [op_c8 hm19 hm52 hm93 hm124 hm151 hm182 hm210 hm241]
                  show (node (node (node p2313 p2313) (node (node (node p2314 p2314) (node p2315 p2315)) (node (node p2315 p2315) p2315))) (node (node (node (node p2314 p2314) (node p2315 p2315)) (node (node p2315 p2315) p2315)) p2313)) = (op (op (node (node (node p2315 p2315) (node p2315 p2315)) (node (node (node p2313 p2313) (node (node (node p2314 p2314) (node p2315 p2315)) (node (node p2315 p2315) p2315))) (node (node (node (node p2314 p2314) (node p2315 p2315)) (node (node p2315 p2315) p2315)) p2313))) (node (node (node p2314 p2314) (node p2315 p2315)) (node (node p2315 p2315) p2315))) (op (node (node (node p2313 p2313) (node (node (node p2314 p2314) (node p2315 p2315)) (node (node p2315 p2315) p2315))) (node (node (node (node p2314 p2314) (node p2315 p2315)) (node (node p2315 p2315) p2315)) p2313)) v2))
                  have hn242 : ¬ c1 (node (node (node p2315 p2315) (node p2315 p2315)) (node (node (node p2313 p2313) (node (node (node p2314 p2314) (node p2315 p2315)) (node (node p2315 p2315) p2315))) (node (node (node (node p2314 p2314) (node p2315 p2315)) (node (node p2315 p2315) p2315)) p2313))) (node (node (node p2314 p2314) (node p2315 p2315)) (node (node p2315 p2315) p2315)) := by
                    intro h
                    obtain ⟨p2344, p2345, p2346, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn243 : ¬ c2 (node (node (node p2315 p2315) (node p2315 p2315)) (node (node (node p2313 p2313) (node (node (node p2314 p2314) (node p2315 p2315)) (node (node p2315 p2315) p2315))) (node (node (node (node p2314 p2314) (node p2315 p2315)) (node (node p2315 p2315) p2315)) p2313))) (node (node (node p2314 p2314) (node p2315 p2315)) (node (node p2315 p2315) p2315)) := by
                    intro h
                    obtain ⟨p2347, p2348, p2349, p2350, p2351, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn244 : ¬ c3 (node (node (node p2315 p2315) (node p2315 p2315)) (node (node (node p2313 p2313) (node (node (node p2314 p2314) (node p2315 p2315)) (node (node p2315 p2315) p2315))) (node (node (node (node p2314 p2314) (node p2315 p2315)) (node (node p2315 p2315) p2315)) p2313))) (node (node (node p2314 p2314) (node p2315 p2315)) (node (node p2315 p2315) p2315)) := by
                    intro h
                    obtain ⟨p2352, p2353, p2354, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn245 : ¬ c4 (node (node (node p2315 p2315) (node p2315 p2315)) (node (node (node p2313 p2313) (node (node (node p2314 p2314) (node p2315 p2315)) (node (node p2315 p2315) p2315))) (node (node (node (node p2314 p2314) (node p2315 p2315)) (node (node p2315 p2315) p2315)) p2313))) (node (node (node p2314 p2314) (node p2315 p2315)) (node (node p2315 p2315) p2315)) := by
                    intro h
                    obtain ⟨p2355, p2356, p2357, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn246 : ¬ c5 (node (node (node p2315 p2315) (node p2315 p2315)) (node (node (node p2313 p2313) (node (node (node p2314 p2314) (node p2315 p2315)) (node (node p2315 p2315) p2315))) (node (node (node (node p2314 p2314) (node p2315 p2315)) (node (node p2315 p2315) p2315)) p2313))) (node (node (node p2314 p2314) (node p2315 p2315)) (node (node p2315 p2315) p2315)) := by
                    intro h
                    obtain ⟨p2358, p2359, p2360, p2361, p2362, ea, eb⟩ := c5_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn247 : ¬ c6 (node (node (node p2315 p2315) (node p2315 p2315)) (node (node (node p2313 p2313) (node (node (node p2314 p2314) (node p2315 p2315)) (node (node p2315 p2315) p2315))) (node (node (node (node p2314 p2314) (node p2315 p2315)) (node (node p2315 p2315) p2315)) p2313))) (node (node (node p2314 p2314) (node p2315 p2315)) (node (node p2315 p2315) p2315)) := by
                    intro h
                    obtain ⟨p2363, p2364, p2365, ea, eb⟩ := c6_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn248 : ¬ c7 (node (node (node p2315 p2315) (node p2315 p2315)) (node (node (node p2313 p2313) (node (node (node p2314 p2314) (node p2315 p2315)) (node (node p2315 p2315) p2315))) (node (node (node (node p2314 p2314) (node p2315 p2315)) (node (node p2315 p2315) p2315)) p2313))) (node (node (node p2314 p2314) (node p2315 p2315)) (node (node p2315 p2315) p2315)) := by
                    intro h
                    obtain ⟨p2366, p2367, p2368, ea, eb⟩ := c7_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn249 : ¬ c8 (node (node (node p2315 p2315) (node p2315 p2315)) (node (node (node p2313 p2313) (node (node (node p2314 p2314) (node p2315 p2315)) (node (node p2315 p2315) p2315))) (node (node (node (node p2314 p2314) (node p2315 p2315)) (node (node p2315 p2315) p2315)) p2313))) (node (node (node p2314 p2314) (node p2315 p2315)) (node (node p2315 p2315) p2315)) := by
                    intro h
                    obtain ⟨p2369, p2370, p2371, ea, eb⟩ := c8_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn250 : ¬ c9 (node (node (node p2315 p2315) (node p2315 p2315)) (node (node (node p2313 p2313) (node (node (node p2314 p2314) (node p2315 p2315)) (node (node p2315 p2315) p2315))) (node (node (node (node p2314 p2314) (node p2315 p2315)) (node (node p2315 p2315) p2315)) p2313))) (node (node (node p2314 p2314) (node p2315 p2315)) (node (node p2315 p2315) p2315)) := by
                    intro h
                    obtain ⟨p2372, p2373, p2374, p2375, p2376, ea, eb⟩ := c9_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  rw [op_free hn242 hn243 hn244 hn245 hn246 hn247 hn248 hn249 hn250]
                  show (node (node (node p2313 p2313) (node (node (node p2314 p2314) (node p2315 p2315)) (node (node p2315 p2315) p2315))) (node (node (node (node p2314 p2314) (node p2315 p2315)) (node (node p2315 p2315) p2315)) p2313)) = (op (node (node (node (node p2315 p2315) (node p2315 p2315)) (node (node (node p2313 p2313) (node (node (node p2314 p2314) (node p2315 p2315)) (node (node p2315 p2315) p2315))) (node (node (node (node p2314 p2314) (node p2315 p2315)) (node (node p2315 p2315) p2315)) p2313))) (node (node (node p2314 p2314) (node p2315 p2315)) (node (node p2315 p2315) p2315))) (op (node (node (node p2313 p2313) (node (node (node p2314 p2314) (node p2315 p2315)) (node (node p2315 p2315) p2315))) (node (node (node (node p2314 p2314) (node p2315 p2315)) (node (node p2315 p2315) p2315)) p2313)) v2))
                  by_cases hm251 : c1 (node (node (node p2313 p2313) (node (node (node p2314 p2314) (node p2315 p2315)) (node (node p2315 p2315) p2315))) (node (node (node (node p2314 p2314) (node p2315 p2315)) (node (node p2315 p2315) p2315)) p2313)) v2
                  · obtain ⟨p2377, p2378, p2379, ea251, eb251⟩ := c1_elim hm251
                    have e251_0 : (node (node (node (node p2314 p2314) (node p2315 p2315)) (node (node p2315 p2315) p2315)) p2379) = v2 := by grind
                    subst e251_0
                    have e251_1 : p2313 = p2377 := by grind
                    subst e251_1
                    have e251_2 : (node (node (node p2314 p2314) (node p2315 p2315)) (node (node p2315 p2315) p2315)) = p2378 := by grind
                    subst e251_2
                    rw [op_c1 hm251]
                    show (node (node (node p2313 p2313) (node (node (node p2314 p2314) (node p2315 p2315)) (node (node p2315 p2315) p2315))) (node (node (node (node p2314 p2314) (node p2315 p2315)) (node (node p2315 p2315) p2315)) p2313)) = (op (node (node (node (node p2315 p2315) (node p2315 p2315)) (node (node (node p2313 p2313) (node (node (node p2314 p2314) (node p2315 p2315)) (node (node p2315 p2315) p2315))) (node (node (node (node p2314 p2314) (node p2315 p2315)) (node (node p2315 p2315) p2315)) p2313))) (node (node (node p2314 p2314) (node p2315 p2315)) (node (node p2315 p2315) p2315))) (node (node (node p2314 p2314) (node p2315 p2315)) (node (node p2315 p2315) p2315)))
                    have hn252 : ¬ c1 (node (node (node (node p2315 p2315) (node p2315 p2315)) (node (node (node p2313 p2313) (node (node (node p2314 p2314) (node p2315 p2315)) (node (node p2315 p2315) p2315))) (node (node (node (node p2314 p2314) (node p2315 p2315)) (node (node p2315 p2315) p2315)) p2313))) (node (node (node p2314 p2314) (node p2315 p2315)) (node (node p2315 p2315) p2315))) (node (node (node p2314 p2314) (node p2315 p2315)) (node (node p2315 p2315) p2315)) := by
                      intro h
                      obtain ⟨p2408, p2409, p2410, ea, eb⟩ := c1_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn253 : ¬ c2 (node (node (node (node p2315 p2315) (node p2315 p2315)) (node (node (node p2313 p2313) (node (node (node p2314 p2314) (node p2315 p2315)) (node (node p2315 p2315) p2315))) (node (node (node (node p2314 p2314) (node p2315 p2315)) (node (node p2315 p2315) p2315)) p2313))) (node (node (node p2314 p2314) (node p2315 p2315)) (node (node p2315 p2315) p2315))) (node (node (node p2314 p2314) (node p2315 p2315)) (node (node p2315 p2315) p2315)) := by
                      intro h
                      obtain ⟨p2411, p2412, p2413, p2414, p2415, ea, eb⟩ := c2_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hy254 : c3 (node (node (node (node p2315 p2315) (node p2315 p2315)) (node (node (node p2313 p2313) (node (node (node p2314 p2314) (node p2315 p2315)) (node (node p2315 p2315) p2315))) (node (node (node (node p2314 p2314) (node p2315 p2315)) (node (node p2315 p2315) p2315)) p2313))) (node (node (node p2314 p2314) (node p2315 p2315)) (node (node p2315 p2315) p2315))) (node (node (node p2314 p2314) (node p2315 p2315)) (node (node p2315 p2315) p2315)) := c3_intro (node p2315 p2315) p2313 (node (node (node p2314 p2314) (node p2315 p2315)) (node (node p2315 p2315) p2315))
                    rw [op_c3 hn252 hn253 hy254]
                    show (node (node (node p2313 p2313) (node (node (node p2314 p2314) (node p2315 p2315)) (node (node p2315 p2315) p2315))) (node (node (node (node p2314 p2314) (node p2315 p2315)) (node (node p2315 p2315) p2315)) p2313)) = (node (node (node p2313 p2313) (node (node (node p2314 p2314) (node p2315 p2315)) (node (node p2315 p2315) p2315))) (node (node (node (node p2314 p2314) (node p2315 p2315)) (node (node p2315 p2315) p2315)) p2313))
                    rfl
                  · have hn255 : ¬ c2 (node (node (node p2313 p2313) (node (node (node p2314 p2314) (node p2315 p2315)) (node (node p2315 p2315) p2315))) (node (node (node (node p2314 p2314) (node p2315 p2315)) (node (node p2315 p2315) p2315)) p2313)) v2 := by
                      intro h
                      obtain ⟨p2419, p2420, p2421, p2422, p2423, ea, eb⟩ := c2_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn256 : ¬ c3 (node (node (node p2313 p2313) (node (node (node p2314 p2314) (node p2315 p2315)) (node (node p2315 p2315) p2315))) (node (node (node (node p2314 p2314) (node p2315 p2315)) (node (node p2315 p2315) p2315)) p2313)) v2 := by
                      intro h
                      obtain ⟨p2424, p2425, p2426, ea, eb⟩ := c3_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn257 : ¬ c4 (node (node (node p2313 p2313) (node (node (node p2314 p2314) (node p2315 p2315)) (node (node p2315 p2315) p2315))) (node (node (node (node p2314 p2314) (node p2315 p2315)) (node (node p2315 p2315) p2315)) p2313)) v2 := by
                      intro h
                      obtain ⟨p2427, p2428, p2429, ea, eb⟩ := c4_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      have w := c4_intro p2313 p2314 (node p2314 p2314)
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn258 : ¬ c5 (node (node (node p2313 p2313) (node (node (node p2314 p2314) (node p2315 p2315)) (node (node p2315 p2315) p2315))) (node (node (node (node p2314 p2314) (node p2315 p2315)) (node (node p2315 p2315) p2315)) p2313)) v2 := by
                      intro h
                      obtain ⟨p2444, p2445, p2446, p2447, p2448, ea, eb⟩ := c5_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn259 : ¬ c6 (node (node (node p2313 p2313) (node (node (node p2314 p2314) (node p2315 p2315)) (node (node p2315 p2315) p2315))) (node (node (node (node p2314 p2314) (node p2315 p2315)) (node (node p2315 p2315) p2315)) p2313)) v2 := by
                      intro h
                      obtain ⟨p2449, p2450, p2451, ea, eb⟩ := c6_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn260 : ¬ c7 (node (node (node p2313 p2313) (node (node (node p2314 p2314) (node p2315 p2315)) (node (node p2315 p2315) p2315))) (node (node (node (node p2314 p2314) (node p2315 p2315)) (node (node p2315 p2315) p2315)) p2313)) v2 := by
                      intro h
                      obtain ⟨p2452, p2453, p2454, ea, eb⟩ := c7_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    by_cases hm261 : c8 (node (node (node p2313 p2313) (node (node (node p2314 p2314) (node p2315 p2315)) (node (node p2315 p2315) p2315))) (node (node (node (node p2314 p2314) (node p2315 p2315)) (node (node p2315 p2315) p2315)) p2313)) v2
                    · obtain ⟨p2455, p2456, p2457, ea261, eb261⟩ := c8_elim hm261
                      have e261_0 : (node p2315 p2315) = v2 := by grind
                      subst e261_0
                      have e261_1 : p2313 = p2455 := by grind
                      subst e261_1
                      have e261_2 : p2314 = p2456 := by grind
                      subst e261_2
                      have e261_3 : p2315 = p2457 := by grind
                      subst e261_3
                      rw [op_c8 hm251 hn255 hn256 hn257 hn258 hn259 hn260 hm261]
                      show (node (node (node p2313 p2313) (node (node (node p2314 p2314) (node p2315 p2315)) (node (node p2315 p2315) p2315))) (node (node (node (node p2314 p2314) (node p2315 p2315)) (node (node p2315 p2315) p2315)) p2313)) = (op (node (node (node (node p2315 p2315) (node p2315 p2315)) (node (node (node p2313 p2313) (node (node (node p2314 p2314) (node p2315 p2315)) (node (node p2315 p2315) p2315))) (node (node (node (node p2314 p2314) (node p2315 p2315)) (node (node p2315 p2315) p2315)) p2313))) (node (node (node p2314 p2314) (node p2315 p2315)) (node (node p2315 p2315) p2315))) (node (node (node p2314 p2314) (node p2315 p2315)) (node (node p2315 p2315) p2315)))
                      have hn262 : ¬ c1 (node (node (node (node p2315 p2315) (node p2315 p2315)) (node (node (node p2313 p2313) (node (node (node p2314 p2314) (node p2315 p2315)) (node (node p2315 p2315) p2315))) (node (node (node (node p2314 p2314) (node p2315 p2315)) (node (node p2315 p2315) p2315)) p2313))) (node (node (node p2314 p2314) (node p2315 p2315)) (node (node p2315 p2315) p2315))) (node (node (node p2314 p2314) (node p2315 p2315)) (node (node p2315 p2315) p2315)) := by
                        intro h
                        obtain ⟨p2489, p2490, p2491, ea, eb⟩ := c1_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn263 : ¬ c2 (node (node (node (node p2315 p2315) (node p2315 p2315)) (node (node (node p2313 p2313) (node (node (node p2314 p2314) (node p2315 p2315)) (node (node p2315 p2315) p2315))) (node (node (node (node p2314 p2314) (node p2315 p2315)) (node (node p2315 p2315) p2315)) p2313))) (node (node (node p2314 p2314) (node p2315 p2315)) (node (node p2315 p2315) p2315))) (node (node (node p2314 p2314) (node p2315 p2315)) (node (node p2315 p2315) p2315)) := by
                        intro h
                        obtain ⟨p2492, p2493, p2494, p2495, p2496, ea, eb⟩ := c2_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hy264 : c3 (node (node (node (node p2315 p2315) (node p2315 p2315)) (node (node (node p2313 p2313) (node (node (node p2314 p2314) (node p2315 p2315)) (node (node p2315 p2315) p2315))) (node (node (node (node p2314 p2314) (node p2315 p2315)) (node (node p2315 p2315) p2315)) p2313))) (node (node (node p2314 p2314) (node p2315 p2315)) (node (node p2315 p2315) p2315))) (node (node (node p2314 p2314) (node p2315 p2315)) (node (node p2315 p2315) p2315)) := c3_intro (node p2315 p2315) p2313 (node (node (node p2314 p2314) (node p2315 p2315)) (node (node p2315 p2315) p2315))
                      rw [op_c3 hn262 hn263 hy264]
                      show (node (node (node p2313 p2313) (node (node (node p2314 p2314) (node p2315 p2315)) (node (node p2315 p2315) p2315))) (node (node (node (node p2314 p2314) (node p2315 p2315)) (node (node p2315 p2315) p2315)) p2313)) = (node (node (node p2313 p2313) (node (node (node p2314 p2314) (node p2315 p2315)) (node (node p2315 p2315) p2315))) (node (node (node (node p2314 p2314) (node p2315 p2315)) (node (node p2315 p2315) p2315)) p2313))
                      rfl
                    · have hn265 : ¬ c9 (node (node (node p2313 p2313) (node (node (node p2314 p2314) (node p2315 p2315)) (node (node p2315 p2315) p2315))) (node (node (node (node p2314 p2314) (node p2315 p2315)) (node (node p2315 p2315) p2315)) p2313)) v2 := by
                        intro h
                        obtain ⟨p2500, p2501, p2502, p2503, p2504, ea, eb⟩ := c9_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      rw [op_free hm251 hn255 hn256 hn257 hn258 hn259 hn260 hm261 hn265]
                      show (node (node (node p2313 p2313) (node (node (node p2314 p2314) (node p2315 p2315)) (node (node p2315 p2315) p2315))) (node (node (node (node p2314 p2314) (node p2315 p2315)) (node (node p2315 p2315) p2315)) p2313)) = (op (node (node (node (node p2315 p2315) (node p2315 p2315)) (node (node (node p2313 p2313) (node (node (node p2314 p2314) (node p2315 p2315)) (node (node p2315 p2315) p2315))) (node (node (node (node p2314 p2314) (node p2315 p2315)) (node (node p2315 p2315) p2315)) p2313))) (node (node (node p2314 p2314) (node p2315 p2315)) (node (node p2315 p2315) p2315))) (node (node (node (node p2313 p2313) (node (node (node p2314 p2314) (node p2315 p2315)) (node (node p2315 p2315) p2315))) (node (node (node (node p2314 p2314) (node p2315 p2315)) (node (node p2315 p2315) p2315)) p2313)) v2))
                      have hn266 : ¬ c1 (node (node (node (node p2315 p2315) (node p2315 p2315)) (node (node (node p2313 p2313) (node (node (node p2314 p2314) (node p2315 p2315)) (node (node p2315 p2315) p2315))) (node (node (node (node p2314 p2314) (node p2315 p2315)) (node (node p2315 p2315) p2315)) p2313))) (node (node (node p2314 p2314) (node p2315 p2315)) (node (node p2315 p2315) p2315))) (node (node (node (node p2313 p2313) (node (node (node p2314 p2314) (node p2315 p2315)) (node (node p2315 p2315) p2315))) (node (node (node (node p2314 p2314) (node p2315 p2315)) (node (node p2315 p2315) p2315)) p2313)) v2) := by
                        intro h
                        obtain ⟨p2505, p2506, p2507, ea, eb⟩ := c1_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hy267 : c2 (node (node (node (node p2315 p2315) (node p2315 p2315)) (node (node (node p2313 p2313) (node (node (node p2314 p2314) (node p2315 p2315)) (node (node p2315 p2315) p2315))) (node (node (node (node p2314 p2314) (node p2315 p2315)) (node (node p2315 p2315) p2315)) p2313))) (node (node (node p2314 p2314) (node p2315 p2315)) (node (node p2315 p2315) p2315))) (node (node (node (node p2313 p2313) (node (node (node p2314 p2314) (node p2315 p2315)) (node (node p2315 p2315) p2315))) (node (node (node (node p2314 p2314) (node p2315 p2315)) (node (node p2315 p2315) p2315)) p2313)) v2) := c2_intro (node p2315 p2315) p2313 (node (node (node p2314 p2314) (node p2315 p2315)) (node (node p2315 p2315) p2315)) (node (node (node (node p2314 p2314) (node p2315 p2315)) (node (node p2315 p2315) p2315)) p2313) v2
                      rw [op_c2 hn266 hy267]
                      show (node (node (node p2313 p2313) (node (node (node p2314 p2314) (node p2315 p2315)) (node (node p2315 p2315) p2315))) (node (node (node (node p2314 p2314) (node p2315 p2315)) (node (node p2315 p2315) p2315)) p2313)) = (node (node (node p2313 p2313) (node (node (node p2314 p2314) (node p2315 p2315)) (node (node p2315 p2315) p2315))) (node (node (node (node p2314 p2314) (node p2315 p2315)) (node (node p2315 p2315) p2315)) p2313))
                      rfl
                · by_cases hm268 : c9 v0 v1
                  · obtain ⟨p2513, p2514, p2515, p2516, p2517, ea268, eb268⟩ := c9_elim hm268
                    have e268_0 : (node (node (node p2513 p2513) (node (node (node p2514 p2514) (node (node (node p2515 p2515) p2516) p2517)) p2516)) (node (node (node (node p2514 p2514) (node (node (node p2515 p2515) p2516) p2517)) p2516) p2513)) = v0 := by grind
                    subst e268_0
                    have e268_1 : (node (node (node p2515 p2515) p2516) p2517) = v1 := by grind
                    subst e268_1
                    rw [op_c9 hm19 hm52 hm93 hm124 hm151 hm182 hm210 hm241 hm268]
                    show (node (node (node p2513 p2513) (node (node (node p2514 p2514) (node (node (node p2515 p2515) p2516) p2517)) p2516)) (node (node (node (node p2514 p2514) (node (node (node p2515 p2515) p2516) p2517)) p2516) p2513)) = (op (op (node (node (node (node (node p2515 p2515) p2516) p2517) (node (node (node p2515 p2515) p2516) p2517)) (node (node (node p2513 p2513) (node (node (node p2514 p2514) (node (node (node p2515 p2515) p2516) p2517)) p2516)) (node (node (node (node p2514 p2514) (node (node (node p2515 p2515) p2516) p2517)) p2516) p2513))) (node (node (node p2514 p2514) (node (node (node p2515 p2515) p2516) p2517)) p2516)) (op (node (node (node p2513 p2513) (node (node (node p2514 p2514) (node (node (node p2515 p2515) p2516) p2517)) p2516)) (node (node (node (node p2514 p2514) (node (node (node p2515 p2515) p2516) p2517)) p2516) p2513)) v2))
                    have hn269 : ¬ c1 (node (node (node (node (node p2515 p2515) p2516) p2517) (node (node (node p2515 p2515) p2516) p2517)) (node (node (node p2513 p2513) (node (node (node p2514 p2514) (node (node (node p2515 p2515) p2516) p2517)) p2516)) (node (node (node (node p2514 p2514) (node (node (node p2515 p2515) p2516) p2517)) p2516) p2513))) (node (node (node p2514 p2514) (node (node (node p2515 p2515) p2516) p2517)) p2516) := by
                      intro h
                      obtain ⟨p2551, p2552, p2553, ea, eb⟩ := c1_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn270 : ¬ c2 (node (node (node (node (node p2515 p2515) p2516) p2517) (node (node (node p2515 p2515) p2516) p2517)) (node (node (node p2513 p2513) (node (node (node p2514 p2514) (node (node (node p2515 p2515) p2516) p2517)) p2516)) (node (node (node (node p2514 p2514) (node (node (node p2515 p2515) p2516) p2517)) p2516) p2513))) (node (node (node p2514 p2514) (node (node (node p2515 p2515) p2516) p2517)) p2516) := by
                      intro h
                      obtain ⟨p2554, p2555, p2556, p2557, p2558, ea, eb⟩ := c2_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn271 : ¬ c3 (node (node (node (node (node p2515 p2515) p2516) p2517) (node (node (node p2515 p2515) p2516) p2517)) (node (node (node p2513 p2513) (node (node (node p2514 p2514) (node (node (node p2515 p2515) p2516) p2517)) p2516)) (node (node (node (node p2514 p2514) (node (node (node p2515 p2515) p2516) p2517)) p2516) p2513))) (node (node (node p2514 p2514) (node (node (node p2515 p2515) p2516) p2517)) p2516) := by
                      intro h
                      obtain ⟨p2559, p2560, p2561, ea, eb⟩ := c3_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn272 : ¬ c4 (node (node (node (node (node p2515 p2515) p2516) p2517) (node (node (node p2515 p2515) p2516) p2517)) (node (node (node p2513 p2513) (node (node (node p2514 p2514) (node (node (node p2515 p2515) p2516) p2517)) p2516)) (node (node (node (node p2514 p2514) (node (node (node p2515 p2515) p2516) p2517)) p2516) p2513))) (node (node (node p2514 p2514) (node (node (node p2515 p2515) p2516) p2517)) p2516) := by
                      intro h
                      obtain ⟨p2562, p2563, p2564, ea, eb⟩ := c4_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn273 : ¬ c5 (node (node (node (node (node p2515 p2515) p2516) p2517) (node (node (node p2515 p2515) p2516) p2517)) (node (node (node p2513 p2513) (node (node (node p2514 p2514) (node (node (node p2515 p2515) p2516) p2517)) p2516)) (node (node (node (node p2514 p2514) (node (node (node p2515 p2515) p2516) p2517)) p2516) p2513))) (node (node (node p2514 p2514) (node (node (node p2515 p2515) p2516) p2517)) p2516) := by
                      intro h
                      obtain ⟨p2565, p2566, p2567, p2568, p2569, ea, eb⟩ := c5_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn274 : ¬ c6 (node (node (node (node (node p2515 p2515) p2516) p2517) (node (node (node p2515 p2515) p2516) p2517)) (node (node (node p2513 p2513) (node (node (node p2514 p2514) (node (node (node p2515 p2515) p2516) p2517)) p2516)) (node (node (node (node p2514 p2514) (node (node (node p2515 p2515) p2516) p2517)) p2516) p2513))) (node (node (node p2514 p2514) (node (node (node p2515 p2515) p2516) p2517)) p2516) := by
                      intro h
                      obtain ⟨p2570, p2571, p2572, ea, eb⟩ := c6_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn275 : ¬ c7 (node (node (node (node (node p2515 p2515) p2516) p2517) (node (node (node p2515 p2515) p2516) p2517)) (node (node (node p2513 p2513) (node (node (node p2514 p2514) (node (node (node p2515 p2515) p2516) p2517)) p2516)) (node (node (node (node p2514 p2514) (node (node (node p2515 p2515) p2516) p2517)) p2516) p2513))) (node (node (node p2514 p2514) (node (node (node p2515 p2515) p2516) p2517)) p2516) := by
                      intro h
                      obtain ⟨p2573, p2574, p2575, ea, eb⟩ := c7_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn276 : ¬ c8 (node (node (node (node (node p2515 p2515) p2516) p2517) (node (node (node p2515 p2515) p2516) p2517)) (node (node (node p2513 p2513) (node (node (node p2514 p2514) (node (node (node p2515 p2515) p2516) p2517)) p2516)) (node (node (node (node p2514 p2514) (node (node (node p2515 p2515) p2516) p2517)) p2516) p2513))) (node (node (node p2514 p2514) (node (node (node p2515 p2515) p2516) p2517)) p2516) := by
                      intro h
                      obtain ⟨p2576, p2577, p2578, ea, eb⟩ := c8_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn277 : ¬ c9 (node (node (node (node (node p2515 p2515) p2516) p2517) (node (node (node p2515 p2515) p2516) p2517)) (node (node (node p2513 p2513) (node (node (node p2514 p2514) (node (node (node p2515 p2515) p2516) p2517)) p2516)) (node (node (node (node p2514 p2514) (node (node (node p2515 p2515) p2516) p2517)) p2516) p2513))) (node (node (node p2514 p2514) (node (node (node p2515 p2515) p2516) p2517)) p2516) := by
                      intro h
                      obtain ⟨p2579, p2580, p2581, p2582, p2583, ea, eb⟩ := c9_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    rw [op_free hn269 hn270 hn271 hn272 hn273 hn274 hn275 hn276 hn277]
                    show (node (node (node p2513 p2513) (node (node (node p2514 p2514) (node (node (node p2515 p2515) p2516) p2517)) p2516)) (node (node (node (node p2514 p2514) (node (node (node p2515 p2515) p2516) p2517)) p2516) p2513)) = (op (node (node (node (node (node (node p2515 p2515) p2516) p2517) (node (node (node p2515 p2515) p2516) p2517)) (node (node (node p2513 p2513) (node (node (node p2514 p2514) (node (node (node p2515 p2515) p2516) p2517)) p2516)) (node (node (node (node p2514 p2514) (node (node (node p2515 p2515) p2516) p2517)) p2516) p2513))) (node (node (node p2514 p2514) (node (node (node p2515 p2515) p2516) p2517)) p2516)) (op (node (node (node p2513 p2513) (node (node (node p2514 p2514) (node (node (node p2515 p2515) p2516) p2517)) p2516)) (node (node (node (node p2514 p2514) (node (node (node p2515 p2515) p2516) p2517)) p2516) p2513)) v2))
                    by_cases hm278 : c1 (node (node (node p2513 p2513) (node (node (node p2514 p2514) (node (node (node p2515 p2515) p2516) p2517)) p2516)) (node (node (node (node p2514 p2514) (node (node (node p2515 p2515) p2516) p2517)) p2516) p2513)) v2
                    · obtain ⟨p2584, p2585, p2586, ea278, eb278⟩ := c1_elim hm278
                      have e278_0 : (node (node (node (node p2514 p2514) (node (node (node p2515 p2515) p2516) p2517)) p2516) p2586) = v2 := by grind
                      subst e278_0
                      have e278_1 : p2513 = p2584 := by grind
                      subst e278_1
                      have e278_2 : (node (node (node p2514 p2514) (node (node (node p2515 p2515) p2516) p2517)) p2516) = p2585 := by grind
                      subst e278_2
                      rw [op_c1 hm278]
                      show (node (node (node p2513 p2513) (node (node (node p2514 p2514) (node (node (node p2515 p2515) p2516) p2517)) p2516)) (node (node (node (node p2514 p2514) (node (node (node p2515 p2515) p2516) p2517)) p2516) p2513)) = (op (node (node (node (node (node (node p2515 p2515) p2516) p2517) (node (node (node p2515 p2515) p2516) p2517)) (node (node (node p2513 p2513) (node (node (node p2514 p2514) (node (node (node p2515 p2515) p2516) p2517)) p2516)) (node (node (node (node p2514 p2514) (node (node (node p2515 p2515) p2516) p2517)) p2516) p2513))) (node (node (node p2514 p2514) (node (node (node p2515 p2515) p2516) p2517)) p2516)) (node (node (node p2514 p2514) (node (node (node p2515 p2515) p2516) p2517)) p2516))
                      have hn279 : ¬ c1 (node (node (node (node (node (node p2515 p2515) p2516) p2517) (node (node (node p2515 p2515) p2516) p2517)) (node (node (node p2513 p2513) (node (node (node p2514 p2514) (node (node (node p2515 p2515) p2516) p2517)) p2516)) (node (node (node (node p2514 p2514) (node (node (node p2515 p2515) p2516) p2517)) p2516) p2513))) (node (node (node p2514 p2514) (node (node (node p2515 p2515) p2516) p2517)) p2516)) (node (node (node p2514 p2514) (node (node (node p2515 p2515) p2516) p2517)) p2516) := by
                        intro h
                        obtain ⟨p2618, p2619, p2620, ea, eb⟩ := c1_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn280 : ¬ c2 (node (node (node (node (node (node p2515 p2515) p2516) p2517) (node (node (node p2515 p2515) p2516) p2517)) (node (node (node p2513 p2513) (node (node (node p2514 p2514) (node (node (node p2515 p2515) p2516) p2517)) p2516)) (node (node (node (node p2514 p2514) (node (node (node p2515 p2515) p2516) p2517)) p2516) p2513))) (node (node (node p2514 p2514) (node (node (node p2515 p2515) p2516) p2517)) p2516)) (node (node (node p2514 p2514) (node (node (node p2515 p2515) p2516) p2517)) p2516) := by
                        intro h
                        obtain ⟨p2621, p2622, p2623, p2624, p2625, ea, eb⟩ := c2_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hy281 : c3 (node (node (node (node (node (node p2515 p2515) p2516) p2517) (node (node (node p2515 p2515) p2516) p2517)) (node (node (node p2513 p2513) (node (node (node p2514 p2514) (node (node (node p2515 p2515) p2516) p2517)) p2516)) (node (node (node (node p2514 p2514) (node (node (node p2515 p2515) p2516) p2517)) p2516) p2513))) (node (node (node p2514 p2514) (node (node (node p2515 p2515) p2516) p2517)) p2516)) (node (node (node p2514 p2514) (node (node (node p2515 p2515) p2516) p2517)) p2516) := c3_intro (node (node (node p2515 p2515) p2516) p2517) p2513 (node (node (node p2514 p2514) (node (node (node p2515 p2515) p2516) p2517)) p2516)
                      rw [op_c3 hn279 hn280 hy281]
                      show (node (node (node p2513 p2513) (node (node (node p2514 p2514) (node (node (node p2515 p2515) p2516) p2517)) p2516)) (node (node (node (node p2514 p2514) (node (node (node p2515 p2515) p2516) p2517)) p2516) p2513)) = (node (node (node p2513 p2513) (node (node (node p2514 p2514) (node (node (node p2515 p2515) p2516) p2517)) p2516)) (node (node (node (node p2514 p2514) (node (node (node p2515 p2515) p2516) p2517)) p2516) p2513))
                      rfl
                    · have hn282 : ¬ c2 (node (node (node p2513 p2513) (node (node (node p2514 p2514) (node (node (node p2515 p2515) p2516) p2517)) p2516)) (node (node (node (node p2514 p2514) (node (node (node p2515 p2515) p2516) p2517)) p2516) p2513)) v2 := by
                        intro h
                        obtain ⟨p2629, p2630, p2631, p2632, p2633, ea, eb⟩ := c2_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn283 : ¬ c3 (node (node (node p2513 p2513) (node (node (node p2514 p2514) (node (node (node p2515 p2515) p2516) p2517)) p2516)) (node (node (node (node p2514 p2514) (node (node (node p2515 p2515) p2516) p2517)) p2516) p2513)) v2 := by
                        intro h
                        obtain ⟨p2634, p2635, p2636, ea, eb⟩ := c3_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn284 : ¬ c4 (node (node (node p2513 p2513) (node (node (node p2514 p2514) (node (node (node p2515 p2515) p2516) p2517)) p2516)) (node (node (node (node p2514 p2514) (node (node (node p2515 p2515) p2516) p2517)) p2516) p2513)) v2 := by
                        intro h
                        obtain ⟨p2637, p2638, p2639, ea, eb⟩ := c4_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn285 : ¬ c5 (node (node (node p2513 p2513) (node (node (node p2514 p2514) (node (node (node p2515 p2515) p2516) p2517)) p2516)) (node (node (node (node p2514 p2514) (node (node (node p2515 p2515) p2516) p2517)) p2516) p2513)) v2 := by
                        intro h
                        obtain ⟨p2640, p2641, p2642, p2643, p2644, ea, eb⟩ := c5_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn286 : ¬ c6 (node (node (node p2513 p2513) (node (node (node p2514 p2514) (node (node (node p2515 p2515) p2516) p2517)) p2516)) (node (node (node (node p2514 p2514) (node (node (node p2515 p2515) p2516) p2517)) p2516) p2513)) v2 := by
                        intro h
                        obtain ⟨p2645, p2646, p2647, ea, eb⟩ := c6_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn287 : ¬ c7 (node (node (node p2513 p2513) (node (node (node p2514 p2514) (node (node (node p2515 p2515) p2516) p2517)) p2516)) (node (node (node (node p2514 p2514) (node (node (node p2515 p2515) p2516) p2517)) p2516) p2513)) v2 := by
                        intro h
                        obtain ⟨p2648, p2649, p2650, ea, eb⟩ := c7_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn288 : ¬ c8 (node (node (node p2513 p2513) (node (node (node p2514 p2514) (node (node (node p2515 p2515) p2516) p2517)) p2516)) (node (node (node (node p2514 p2514) (node (node (node p2515 p2515) p2516) p2517)) p2516) p2513)) v2 := by
                        intro h
                        obtain ⟨p2651, p2652, p2653, ea, eb⟩ := c8_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      by_cases hm289 : c9 (node (node (node p2513 p2513) (node (node (node p2514 p2514) (node (node (node p2515 p2515) p2516) p2517)) p2516)) (node (node (node (node p2514 p2514) (node (node (node p2515 p2515) p2516) p2517)) p2516) p2513)) v2
                      · obtain ⟨p2654, p2655, p2656, p2657, p2658, ea289, eb289⟩ := c9_elim hm289
                        have e289_0 : (node (node (node p2515 p2515) p2516) p2517) = v2 := by grind
                        subst e289_0
                        have e289_1 : p2513 = p2654 := by grind
                        subst e289_1
                        have e289_2 : p2514 = p2655 := by grind
                        subst e289_2
                        have e289_3 : p2515 = p2656 := by grind
                        subst e289_3
                        have e289_4 : p2516 = p2657 := by grind
                        subst e289_4
                        have e289_5 : p2517 = p2658 := by grind
                        subst e289_5
                        rw [op_c9 hm278 hn282 hn283 hn284 hn285 hn286 hn287 hn288 hm289]
                        show (node (node (node p2513 p2513) (node (node (node p2514 p2514) (node (node (node p2515 p2515) p2516) p2517)) p2516)) (node (node (node (node p2514 p2514) (node (node (node p2515 p2515) p2516) p2517)) p2516) p2513)) = (op (node (node (node (node (node (node p2515 p2515) p2516) p2517) (node (node (node p2515 p2515) p2516) p2517)) (node (node (node p2513 p2513) (node (node (node p2514 p2514) (node (node (node p2515 p2515) p2516) p2517)) p2516)) (node (node (node (node p2514 p2514) (node (node (node p2515 p2515) p2516) p2517)) p2516) p2513))) (node (node (node p2514 p2514) (node (node (node p2515 p2515) p2516) p2517)) p2516)) (node (node (node p2514 p2514) (node (node (node p2515 p2515) p2516) p2517)) p2516))
                        have hn290 : ¬ c1 (node (node (node (node (node (node p2515 p2515) p2516) p2517) (node (node (node p2515 p2515) p2516) p2517)) (node (node (node p2513 p2513) (node (node (node p2514 p2514) (node (node (node p2515 p2515) p2516) p2517)) p2516)) (node (node (node (node p2514 p2514) (node (node (node p2515 p2515) p2516) p2517)) p2516) p2513))) (node (node (node p2514 p2514) (node (node (node p2515 p2515) p2516) p2517)) p2516)) (node (node (node p2514 p2514) (node (node (node p2515 p2515) p2516) p2517)) p2516) := by
                          intro h
                          obtain ⟨p2695, p2696, p2697, ea, eb⟩ := c1_elim h
                          have s1 := congrArg sz ea
                          have s2 := congrArg sz eb
                          first
                            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                            | grind [sz]
                        have hn291 : ¬ c2 (node (node (node (node (node (node p2515 p2515) p2516) p2517) (node (node (node p2515 p2515) p2516) p2517)) (node (node (node p2513 p2513) (node (node (node p2514 p2514) (node (node (node p2515 p2515) p2516) p2517)) p2516)) (node (node (node (node p2514 p2514) (node (node (node p2515 p2515) p2516) p2517)) p2516) p2513))) (node (node (node p2514 p2514) (node (node (node p2515 p2515) p2516) p2517)) p2516)) (node (node (node p2514 p2514) (node (node (node p2515 p2515) p2516) p2517)) p2516) := by
                          intro h
                          obtain ⟨p2698, p2699, p2700, p2701, p2702, ea, eb⟩ := c2_elim h
                          have s1 := congrArg sz ea
                          have s2 := congrArg sz eb
                          first
                            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                            | grind [sz]
                        have hy292 : c3 (node (node (node (node (node (node p2515 p2515) p2516) p2517) (node (node (node p2515 p2515) p2516) p2517)) (node (node (node p2513 p2513) (node (node (node p2514 p2514) (node (node (node p2515 p2515) p2516) p2517)) p2516)) (node (node (node (node p2514 p2514) (node (node (node p2515 p2515) p2516) p2517)) p2516) p2513))) (node (node (node p2514 p2514) (node (node (node p2515 p2515) p2516) p2517)) p2516)) (node (node (node p2514 p2514) (node (node (node p2515 p2515) p2516) p2517)) p2516) := c3_intro (node (node (node p2515 p2515) p2516) p2517) p2513 (node (node (node p2514 p2514) (node (node (node p2515 p2515) p2516) p2517)) p2516)
                        rw [op_c3 hn290 hn291 hy292]
                        show (node (node (node p2513 p2513) (node (node (node p2514 p2514) (node (node (node p2515 p2515) p2516) p2517)) p2516)) (node (node (node (node p2514 p2514) (node (node (node p2515 p2515) p2516) p2517)) p2516) p2513)) = (node (node (node p2513 p2513) (node (node (node p2514 p2514) (node (node (node p2515 p2515) p2516) p2517)) p2516)) (node (node (node (node p2514 p2514) (node (node (node p2515 p2515) p2516) p2517)) p2516) p2513))
                        rfl
                      · rw [op_free hm278 hn282 hn283 hn284 hn285 hn286 hn287 hn288 hm289]
                        show (node (node (node p2513 p2513) (node (node (node p2514 p2514) (node (node (node p2515 p2515) p2516) p2517)) p2516)) (node (node (node (node p2514 p2514) (node (node (node p2515 p2515) p2516) p2517)) p2516) p2513)) = (op (node (node (node (node (node (node p2515 p2515) p2516) p2517) (node (node (node p2515 p2515) p2516) p2517)) (node (node (node p2513 p2513) (node (node (node p2514 p2514) (node (node (node p2515 p2515) p2516) p2517)) p2516)) (node (node (node (node p2514 p2514) (node (node (node p2515 p2515) p2516) p2517)) p2516) p2513))) (node (node (node p2514 p2514) (node (node (node p2515 p2515) p2516) p2517)) p2516)) (node (node (node (node p2513 p2513) (node (node (node p2514 p2514) (node (node (node p2515 p2515) p2516) p2517)) p2516)) (node (node (node (node p2514 p2514) (node (node (node p2515 p2515) p2516) p2517)) p2516) p2513)) v2))
                        have hn293 : ¬ c1 (node (node (node (node (node (node p2515 p2515) p2516) p2517) (node (node (node p2515 p2515) p2516) p2517)) (node (node (node p2513 p2513) (node (node (node p2514 p2514) (node (node (node p2515 p2515) p2516) p2517)) p2516)) (node (node (node (node p2514 p2514) (node (node (node p2515 p2515) p2516) p2517)) p2516) p2513))) (node (node (node p2514 p2514) (node (node (node p2515 p2515) p2516) p2517)) p2516)) (node (node (node (node p2513 p2513) (node (node (node p2514 p2514) (node (node (node p2515 p2515) p2516) p2517)) p2516)) (node (node (node (node p2514 p2514) (node (node (node p2515 p2515) p2516) p2517)) p2516) p2513)) v2) := by
                          intro h
                          obtain ⟨p2706, p2707, p2708, ea, eb⟩ := c1_elim h
                          have s1 := congrArg sz ea
                          have s2 := congrArg sz eb
                          first
                            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                            | grind [sz]
                        have hy294 : c2 (node (node (node (node (node (node p2515 p2515) p2516) p2517) (node (node (node p2515 p2515) p2516) p2517)) (node (node (node p2513 p2513) (node (node (node p2514 p2514) (node (node (node p2515 p2515) p2516) p2517)) p2516)) (node (node (node (node p2514 p2514) (node (node (node p2515 p2515) p2516) p2517)) p2516) p2513))) (node (node (node p2514 p2514) (node (node (node p2515 p2515) p2516) p2517)) p2516)) (node (node (node (node p2513 p2513) (node (node (node p2514 p2514) (node (node (node p2515 p2515) p2516) p2517)) p2516)) (node (node (node (node p2514 p2514) (node (node (node p2515 p2515) p2516) p2517)) p2516) p2513)) v2) := c2_intro (node (node (node p2515 p2515) p2516) p2517) p2513 (node (node (node p2514 p2514) (node (node (node p2515 p2515) p2516) p2517)) p2516) (node (node (node (node p2514 p2514) (node (node (node p2515 p2515) p2516) p2517)) p2516) p2513) v2
                        rw [op_c2 hn293 hy294]
                        show (node (node (node p2513 p2513) (node (node (node p2514 p2514) (node (node (node p2515 p2515) p2516) p2517)) p2516)) (node (node (node (node p2514 p2514) (node (node (node p2515 p2515) p2516) p2517)) p2516) p2513)) = (node (node (node p2513 p2513) (node (node (node p2514 p2514) (node (node (node p2515 p2515) p2516) p2517)) p2516)) (node (node (node (node p2514 p2514) (node (node (node p2515 p2515) p2516) p2517)) p2516) p2513))
                        rfl
                  · rw [op_free hm19 hm52 hm93 hm124 hm151 hm182 hm210 hm241 hm268]
                    show v0 = (op (op (node (node v1 v1) v0) (node v0 v1)) (op v0 v2))
                    have hn295 : ¬ c1 (node (node v1 v1) v0) (node v0 v1) := by
                      intro h
                      obtain ⟨p2714, p2715, p2716, ea, eb⟩ := c1_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn296 : ¬ c2 (node (node v1 v1) v0) (node v0 v1) := by
                      intro h
                      obtain ⟨p2717, p2718, p2719, p2720, p2721, ea, eb⟩ := c2_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn297 : ¬ c3 (node (node v1 v1) v0) (node v0 v1) := by
                      intro h
                      obtain ⟨p2722, p2723, p2724, ea, eb⟩ := c3_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn298 : ¬ c4 (node (node v1 v1) v0) (node v0 v1) := by
                      intro h
                      obtain ⟨p2725, p2726, p2727, ea, eb⟩ := c4_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn299 : ¬ c5 (node (node v1 v1) v0) (node v0 v1) := by
                      intro h
                      obtain ⟨p2728, p2729, p2730, p2731, p2732, ea, eb⟩ := c5_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn300 : ¬ c6 (node (node v1 v1) v0) (node v0 v1) := by
                      intro h
                      obtain ⟨p2733, p2734, p2735, ea, eb⟩ := c6_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn301 : ¬ c7 (node (node v1 v1) v0) (node v0 v1) := by
                      intro h
                      obtain ⟨p2736, p2737, p2738, ea, eb⟩ := c7_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn302 : ¬ c8 (node (node v1 v1) v0) (node v0 v1) := by
                      intro h
                      obtain ⟨p2739, p2740, p2741, ea, eb⟩ := c8_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn303 : ¬ c9 (node (node v1 v1) v0) (node v0 v1) := by
                      intro h
                      obtain ⟨p2742, p2743, p2744, p2745, p2746, ea, eb⟩ := c9_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    rw [op_free hn295 hn296 hn297 hn298 hn299 hn300 hn301 hn302 hn303]
                    show v0 = (op (node (node (node v1 v1) v0) (node v0 v1)) (op v0 v2))
                    by_cases hm304 : c1 v0 v2
                    · obtain ⟨p2747, p2748, p2749, ea304, eb304⟩ := c1_elim hm304
                      have e304_0 : (node (node (node p2747 p2747) p2748) (node p2748 p2747)) = v0 := by grind
                      subst e304_0
                      have e304_1 : (node p2748 p2749) = v2 := by grind
                      subst e304_1
                      rw [op_c1 hm304]
                      show (node (node (node p2747 p2747) p2748) (node p2748 p2747)) = (op (node (node (node v1 v1) (node (node (node p2747 p2747) p2748) (node p2748 p2747))) (node (node (node (node p2747 p2747) p2748) (node p2748 p2747)) v1)) p2748)
                      have hn305 : ¬ c1 (node (node (node v1 v1) (node (node (node p2747 p2747) p2748) (node p2748 p2747))) (node (node (node (node p2747 p2747) p2748) (node p2748 p2747)) v1)) p2748 := by
                        intro h
                        obtain ⟨p2786, p2787, p2788, ea, eb⟩ := c1_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn306 : ¬ c2 (node (node (node v1 v1) (node (node (node p2747 p2747) p2748) (node p2748 p2747))) (node (node (node (node p2747 p2747) p2748) (node p2748 p2747)) v1)) p2748 := by
                        intro h
                        obtain ⟨p2789, p2790, p2791, p2792, p2793, ea, eb⟩ := c2_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn307 : ¬ c3 (node (node (node v1 v1) (node (node (node p2747 p2747) p2748) (node p2748 p2747))) (node (node (node (node p2747 p2747) p2748) (node p2748 p2747)) v1)) p2748 := by
                        intro h
                        obtain ⟨p2794, p2795, p2796, ea, eb⟩ := c3_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hy308 : c4 (node (node (node v1 v1) (node (node (node p2747 p2747) p2748) (node p2748 p2747))) (node (node (node (node p2747 p2747) p2748) (node p2748 p2747)) v1)) p2748 := c4_intro v1 p2747 p2748
                      rw [op_c4 hn305 hn306 hn307 hy308]
                      show (node (node (node p2747 p2747) p2748) (node p2748 p2747)) = (node (node (node p2747 p2747) p2748) (node p2748 p2747))
                      rfl
                    · by_cases hm309 : c2 v0 v2
                      · obtain ⟨p2800, p2801, p2802, p2803, p2804, ea309, eb309⟩ := c2_elim hm309
                        have e309_0 : (node (node (node p2800 p2800) (node (node (node p2801 p2801) p2802) p2803)) p2802) = v0 := by grind
                        subst e309_0
                        have e309_1 : (node (node (node (node p2801 p2801) p2802) p2803) p2804) = v2 := by grind
                        subst e309_1
                        rw [op_c2 hm304 hm309]
                        show (node (node (node p2800 p2800) (node (node (node p2801 p2801) p2802) p2803)) p2802) = (op (node (node (node v1 v1) (node (node (node p2800 p2800) (node (node (node p2801 p2801) p2802) p2803)) p2802)) (node (node (node (node p2800 p2800) (node (node (node p2801 p2801) p2802) p2803)) p2802) v1)) (node (node (node p2801 p2801) p2802) p2803))
                        have hn310 : ¬ c1 (node (node (node v1 v1) (node (node (node p2800 p2800) (node (node (node p2801 p2801) p2802) p2803)) p2802)) (node (node (node (node p2800 p2800) (node (node (node p2801 p2801) p2802) p2803)) p2802) v1)) (node (node (node p2801 p2801) p2802) p2803) := by
                          intro h
                          obtain ⟨p2846, p2847, p2848, ea, eb⟩ := c1_elim h
                          have s1 := congrArg sz ea
                          have s2 := congrArg sz eb
                          first
                            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                            | grind [sz]
                        have hn311 : ¬ c2 (node (node (node v1 v1) (node (node (node p2800 p2800) (node (node (node p2801 p2801) p2802) p2803)) p2802)) (node (node (node (node p2800 p2800) (node (node (node p2801 p2801) p2802) p2803)) p2802) v1)) (node (node (node p2801 p2801) p2802) p2803) := by
                          intro h
                          obtain ⟨p2849, p2850, p2851, p2852, p2853, ea, eb⟩ := c2_elim h
                          have s1 := congrArg sz ea
                          have s2 := congrArg sz eb
                          first
                            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                            | grind [sz]
                        have hn312 : ¬ c3 (node (node (node v1 v1) (node (node (node p2800 p2800) (node (node (node p2801 p2801) p2802) p2803)) p2802)) (node (node (node (node p2800 p2800) (node (node (node p2801 p2801) p2802) p2803)) p2802) v1)) (node (node (node p2801 p2801) p2802) p2803) := by
                          intro h
                          obtain ⟨p2854, p2855, p2856, ea, eb⟩ := c3_elim h
                          have s1 := congrArg sz ea
                          have s2 := congrArg sz eb
                          first
                            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                            | grind [sz]
                        have hn313 : ¬ c4 (node (node (node v1 v1) (node (node (node p2800 p2800) (node (node (node p2801 p2801) p2802) p2803)) p2802)) (node (node (node (node p2800 p2800) (node (node (node p2801 p2801) p2802) p2803)) p2802) v1)) (node (node (node p2801 p2801) p2802) p2803) := by
                          intro h
                          obtain ⟨p2857, p2858, p2859, ea, eb⟩ := c4_elim h
                          have s1 := congrArg sz ea
                          have s2 := congrArg sz eb
                          first
                            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                            | grind [sz]
                        have hn314 : ¬ c5 (node (node (node v1 v1) (node (node (node p2800 p2800) (node (node (node p2801 p2801) p2802) p2803)) p2802)) (node (node (node (node p2800 p2800) (node (node (node p2801 p2801) p2802) p2803)) p2802) v1)) (node (node (node p2801 p2801) p2802) p2803) := by
                          intro h
                          obtain ⟨p2860, p2861, p2862, p2863, p2864, ea, eb⟩ := c5_elim h
                          have s1 := congrArg sz ea
                          have s2 := congrArg sz eb
                          first
                            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                            | grind [sz]
                        have hn315 : ¬ c6 (node (node (node v1 v1) (node (node (node p2800 p2800) (node (node (node p2801 p2801) p2802) p2803)) p2802)) (node (node (node (node p2800 p2800) (node (node (node p2801 p2801) p2802) p2803)) p2802) v1)) (node (node (node p2801 p2801) p2802) p2803) := by
                          intro h
                          obtain ⟨p2865, p2866, p2867, ea, eb⟩ := c6_elim h
                          have s1 := congrArg sz ea
                          have s2 := congrArg sz eb
                          first
                            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                            | grind [sz]
                        have hn316 : ¬ c7 (node (node (node v1 v1) (node (node (node p2800 p2800) (node (node (node p2801 p2801) p2802) p2803)) p2802)) (node (node (node (node p2800 p2800) (node (node (node p2801 p2801) p2802) p2803)) p2802) v1)) (node (node (node p2801 p2801) p2802) p2803) := by
                          intro h
                          obtain ⟨p2868, p2869, p2870, ea, eb⟩ := c7_elim h
                          have s1 := congrArg sz ea
                          have s2 := congrArg sz eb
                          first
                            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                            | grind [sz]
                        have hn317 : ¬ c8 (node (node (node v1 v1) (node (node (node p2800 p2800) (node (node (node p2801 p2801) p2802) p2803)) p2802)) (node (node (node (node p2800 p2800) (node (node (node p2801 p2801) p2802) p2803)) p2802) v1)) (node (node (node p2801 p2801) p2802) p2803) := by
                          intro h
                          obtain ⟨p2871, p2872, p2873, ea, eb⟩ := c8_elim h
                          have s1 := congrArg sz ea
                          have s2 := congrArg sz eb
                          first
                            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                            | grind [sz]
                        have hy318 : c9 (node (node (node v1 v1) (node (node (node p2800 p2800) (node (node (node p2801 p2801) p2802) p2803)) p2802)) (node (node (node (node p2800 p2800) (node (node (node p2801 p2801) p2802) p2803)) p2802) v1)) (node (node (node p2801 p2801) p2802) p2803) := c9_intro v1 p2800 p2801 p2802 p2803
                        rw [op_c9 hn310 hn311 hn312 hn313 hn314 hn315 hn316 hn317 hy318]
                        show (node (node (node p2800 p2800) (node (node (node p2801 p2801) p2802) p2803)) p2802) = (node (node (node p2800 p2800) (node (node (node p2801 p2801) p2802) p2803)) p2802)
                        rfl
                      · by_cases hm319 : c3 v0 v2
                        · obtain ⟨p2879, p2880, p2881, ea319, eb319⟩ := c3_elim hm319
                          have e319_0 : (node (node (node p2879 p2879) (node (node (node p2880 p2880) v2) (node v2 p2880))) v2) = v0 := by grind
                          subst e319_0
                          have e319_1 : v2 = p2881 := by grind
                          subst e319_1
                          rw [op_c3 hm304 hm309 hm319]
                          show (node (node (node p2879 p2879) (node (node (node p2880 p2880) v2) (node v2 p2880))) v2) = (op (node (node (node v1 v1) (node (node (node p2879 p2879) (node (node (node p2880 p2880) v2) (node v2 p2880))) v2)) (node (node (node (node p2879 p2879) (node (node (node p2880 p2880) v2) (node v2 p2880))) v2) v1)) (node (node (node p2880 p2880) v2) (node v2 p2880)))
                          have hn320 : ¬ c1 (node (node (node v1 v1) (node (node (node p2879 p2879) (node (node (node p2880 p2880) v2) (node v2 p2880))) v2)) (node (node (node (node p2879 p2879) (node (node (node p2880 p2880) v2) (node v2 p2880))) v2) v1)) (node (node (node p2880 p2880) v2) (node v2 p2880)) := by
                            intro h
                            obtain ⟨p2926, p2927, p2928, ea, eb⟩ := c1_elim h
                            have s1 := congrArg sz ea
                            have s2 := congrArg sz eb
                            first
                              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                              | grind [sz]
                          have hn321 : ¬ c2 (node (node (node v1 v1) (node (node (node p2879 p2879) (node (node (node p2880 p2880) v2) (node v2 p2880))) v2)) (node (node (node (node p2879 p2879) (node (node (node p2880 p2880) v2) (node v2 p2880))) v2) v1)) (node (node (node p2880 p2880) v2) (node v2 p2880)) := by
                            intro h
                            obtain ⟨p2929, p2930, p2931, p2932, p2933, ea, eb⟩ := c2_elim h
                            have s1 := congrArg sz ea
                            have s2 := congrArg sz eb
                            first
                              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                              | grind [sz]
                          have hn322 : ¬ c3 (node (node (node v1 v1) (node (node (node p2879 p2879) (node (node (node p2880 p2880) v2) (node v2 p2880))) v2)) (node (node (node (node p2879 p2879) (node (node (node p2880 p2880) v2) (node v2 p2880))) v2) v1)) (node (node (node p2880 p2880) v2) (node v2 p2880)) := by
                            intro h
                            obtain ⟨p2934, p2935, p2936, ea, eb⟩ := c3_elim h
                            have s1 := congrArg sz ea
                            have s2 := congrArg sz eb
                            first
                              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                              | grind [sz]
                          have hn323 : ¬ c4 (node (node (node v1 v1) (node (node (node p2879 p2879) (node (node (node p2880 p2880) v2) (node v2 p2880))) v2)) (node (node (node (node p2879 p2879) (node (node (node p2880 p2880) v2) (node v2 p2880))) v2) v1)) (node (node (node p2880 p2880) v2) (node v2 p2880)) := by
                            intro h
                            obtain ⟨p2937, p2938, p2939, ea, eb⟩ := c4_elim h
                            have s1 := congrArg sz ea
                            have s2 := congrArg sz eb
                            first
                              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                              | grind [sz]
                          have hn324 : ¬ c5 (node (node (node v1 v1) (node (node (node p2879 p2879) (node (node (node p2880 p2880) v2) (node v2 p2880))) v2)) (node (node (node (node p2879 p2879) (node (node (node p2880 p2880) v2) (node v2 p2880))) v2) v1)) (node (node (node p2880 p2880) v2) (node v2 p2880)) := by
                            intro h
                            obtain ⟨p2940, p2941, p2942, p2943, p2944, ea, eb⟩ := c5_elim h
                            have s1 := congrArg sz ea
                            have s2 := congrArg sz eb
                            first
                              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                              | grind [sz]
                          have hn325 : ¬ c6 (node (node (node v1 v1) (node (node (node p2879 p2879) (node (node (node p2880 p2880) v2) (node v2 p2880))) v2)) (node (node (node (node p2879 p2879) (node (node (node p2880 p2880) v2) (node v2 p2880))) v2) v1)) (node (node (node p2880 p2880) v2) (node v2 p2880)) := by
                            intro h
                            obtain ⟨p2945, p2946, p2947, ea, eb⟩ := c6_elim h
                            have s1 := congrArg sz ea
                            have s2 := congrArg sz eb
                            first
                              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                              | grind [sz]
                          have hn326 : ¬ c7 (node (node (node v1 v1) (node (node (node p2879 p2879) (node (node (node p2880 p2880) v2) (node v2 p2880))) v2)) (node (node (node (node p2879 p2879) (node (node (node p2880 p2880) v2) (node v2 p2880))) v2) v1)) (node (node (node p2880 p2880) v2) (node v2 p2880)) := by
                            intro h
                            obtain ⟨p2948, p2949, p2950, ea, eb⟩ := c7_elim h
                            have s1 := congrArg sz ea
                            have s2 := congrArg sz eb
                            first
                              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                              | grind [sz]
                          have hn327 : ¬ c8 (node (node (node v1 v1) (node (node (node p2879 p2879) (node (node (node p2880 p2880) v2) (node v2 p2880))) v2)) (node (node (node (node p2879 p2879) (node (node (node p2880 p2880) v2) (node v2 p2880))) v2) v1)) (node (node (node p2880 p2880) v2) (node v2 p2880)) := by
                            intro h
                            obtain ⟨p2951, p2952, p2953, ea, eb⟩ := c8_elim h
                            have s1 := congrArg sz ea
                            have s2 := congrArg sz eb
                            first
                              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                              | grind [sz]
                          have hy328 : c9 (node (node (node v1 v1) (node (node (node p2879 p2879) (node (node (node p2880 p2880) v2) (node v2 p2880))) v2)) (node (node (node (node p2879 p2879) (node (node (node p2880 p2880) v2) (node v2 p2880))) v2) v1)) (node (node (node p2880 p2880) v2) (node v2 p2880)) := c9_intro v1 p2879 p2880 v2 (node v2 p2880)
                          rw [op_c9 hn320 hn321 hn322 hn323 hn324 hn325 hn326 hn327 hy328]
                          show (node (node (node p2879 p2879) (node (node (node p2880 p2880) v2) (node v2 p2880))) v2) = (node (node (node p2879 p2879) (node (node (node p2880 p2880) v2) (node v2 p2880))) v2)
                          rfl
                        · by_cases hm329 : c4 v0 v2
                          · obtain ⟨p2959, p2960, p2961, ea329, eb329⟩ := c4_elim hm329
                            have e329_0 : (node (node (node p2959 p2959) (node (node (node p2960 p2960) v2) (node v2 p2960))) (node (node (node (node p2960 p2960) v2) (node v2 p2960)) p2959)) = v0 := by grind
                            subst e329_0
                            have e329_1 : v2 = p2961 := by grind
                            subst e329_1
                            rw [op_c4 hm304 hm309 hm319 hm329]
                            show (node (node (node p2959 p2959) (node (node (node p2960 p2960) v2) (node v2 p2960))) (node (node (node (node p2960 p2960) v2) (node v2 p2960)) p2959)) = (op (node (node (node v1 v1) (node (node (node p2959 p2959) (node (node (node p2960 p2960) v2) (node v2 p2960))) (node (node (node (node p2960 p2960) v2) (node v2 p2960)) p2959))) (node (node (node (node p2959 p2959) (node (node (node p2960 p2960) v2) (node v2 p2960))) (node (node (node (node p2960 p2960) v2) (node v2 p2960)) p2959)) v1)) (node (node (node p2960 p2960) v2) (node v2 p2960)))
                            have hn330 : ¬ c1 (node (node (node v1 v1) (node (node (node p2959 p2959) (node (node (node p2960 p2960) v2) (node v2 p2960))) (node (node (node (node p2960 p2960) v2) (node v2 p2960)) p2959))) (node (node (node (node p2959 p2959) (node (node (node p2960 p2960) v2) (node v2 p2960))) (node (node (node (node p2960 p2960) v2) (node v2 p2960)) p2959)) v1)) (node (node (node p2960 p2960) v2) (node v2 p2960)) := by
                              intro h
                              obtain ⟨p3009, p3010, p3011, ea, eb⟩ := c1_elim h
                              have s1 := congrArg sz ea
                              have s2 := congrArg sz eb
                              first
                                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                                | grind [sz]
                            have hn331 : ¬ c2 (node (node (node v1 v1) (node (node (node p2959 p2959) (node (node (node p2960 p2960) v2) (node v2 p2960))) (node (node (node (node p2960 p2960) v2) (node v2 p2960)) p2959))) (node (node (node (node p2959 p2959) (node (node (node p2960 p2960) v2) (node v2 p2960))) (node (node (node (node p2960 p2960) v2) (node v2 p2960)) p2959)) v1)) (node (node (node p2960 p2960) v2) (node v2 p2960)) := by
                              intro h
                              obtain ⟨p3012, p3013, p3014, p3015, p3016, ea, eb⟩ := c2_elim h
                              have s1 := congrArg sz ea
                              have s2 := congrArg sz eb
                              first
                                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                                | grind [sz]
                            have hn332 : ¬ c3 (node (node (node v1 v1) (node (node (node p2959 p2959) (node (node (node p2960 p2960) v2) (node v2 p2960))) (node (node (node (node p2960 p2960) v2) (node v2 p2960)) p2959))) (node (node (node (node p2959 p2959) (node (node (node p2960 p2960) v2) (node v2 p2960))) (node (node (node (node p2960 p2960) v2) (node v2 p2960)) p2959)) v1)) (node (node (node p2960 p2960) v2) (node v2 p2960)) := by
                              intro h
                              obtain ⟨p3017, p3018, p3019, ea, eb⟩ := c3_elim h
                              have s1 := congrArg sz ea
                              have s2 := congrArg sz eb
                              first
                                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                                | grind [sz]
                            have hy333 : c4 (node (node (node v1 v1) (node (node (node p2959 p2959) (node (node (node p2960 p2960) v2) (node v2 p2960))) (node (node (node (node p2960 p2960) v2) (node v2 p2960)) p2959))) (node (node (node (node p2959 p2959) (node (node (node p2960 p2960) v2) (node v2 p2960))) (node (node (node (node p2960 p2960) v2) (node v2 p2960)) p2959)) v1)) (node (node (node p2960 p2960) v2) (node v2 p2960)) := c4_intro v1 p2959 (node (node (node p2960 p2960) v2) (node v2 p2960))
                            rw [op_c4 hn330 hn331 hn332 hy333]
                            show (node (node (node p2959 p2959) (node (node (node p2960 p2960) v2) (node v2 p2960))) (node (node (node (node p2960 p2960) v2) (node v2 p2960)) p2959)) = (node (node (node p2959 p2959) (node (node (node p2960 p2960) v2) (node v2 p2960))) (node (node (node (node p2960 p2960) v2) (node v2 p2960)) p2959))
                            rfl
                          · by_cases hm334 : c5 v0 v2
                            · obtain ⟨p3023, p3024, p3025, p3026, p3027, ea334, eb334⟩ := c5_elim hm334
                              have e334_0 : (node (node (node p3023 p3023) (node (node (node p3024 p3024) (node (node (node p3025 p3025) p3026) p3027)) p3026)) (node (node (node p3025 p3025) p3026) p3027)) = v0 := by grind
                              subst e334_0
                              have e334_1 : (node (node (node p3025 p3025) p3026) p3027) = v2 := by grind
                              subst e334_1
                              rw [op_c5 hm304 hm309 hm319 hm329 hm334]
                              show (node (node (node p3023 p3023) (node (node (node p3024 p3024) (node (node (node p3025 p3025) p3026) p3027)) p3026)) (node (node (node p3025 p3025) p3026) p3027)) = (op (node (node (node v1 v1) (node (node (node p3023 p3023) (node (node (node p3024 p3024) (node (node (node p3025 p3025) p3026) p3027)) p3026)) (node (node (node p3025 p3025) p3026) p3027))) (node (node (node (node p3023 p3023) (node (node (node p3024 p3024) (node (node (node p3025 p3025) p3026) p3027)) p3026)) (node (node (node p3025 p3025) p3026) p3027)) v1)) (node (node (node p3024 p3024) (node (node (node p3025 p3025) p3026) p3027)) p3026))
                              have hn335 : ¬ c1 (node (node (node v1 v1) (node (node (node p3023 p3023) (node (node (node p3024 p3024) (node (node (node p3025 p3025) p3026) p3027)) p3026)) (node (node (node p3025 p3025) p3026) p3027))) (node (node (node (node p3023 p3023) (node (node (node p3024 p3024) (node (node (node p3025 p3025) p3026) p3027)) p3026)) (node (node (node p3025 p3025) p3026) p3027)) v1)) (node (node (node p3024 p3024) (node (node (node p3025 p3025) p3026) p3027)) p3026) := by
                                intro h
                                obtain ⟨p3080, p3081, p3082, ea, eb⟩ := c1_elim h
                                have s1 := congrArg sz ea
                                have s2 := congrArg sz eb
                                first
                                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                                  | grind [sz]
                              have hn336 : ¬ c2 (node (node (node v1 v1) (node (node (node p3023 p3023) (node (node (node p3024 p3024) (node (node (node p3025 p3025) p3026) p3027)) p3026)) (node (node (node p3025 p3025) p3026) p3027))) (node (node (node (node p3023 p3023) (node (node (node p3024 p3024) (node (node (node p3025 p3025) p3026) p3027)) p3026)) (node (node (node p3025 p3025) p3026) p3027)) v1)) (node (node (node p3024 p3024) (node (node (node p3025 p3025) p3026) p3027)) p3026) := by
                                intro h
                                obtain ⟨p3083, p3084, p3085, p3086, p3087, ea, eb⟩ := c2_elim h
                                have s1 := congrArg sz ea
                                have s2 := congrArg sz eb
                                first
                                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                                  | grind [sz]
                              have hn337 : ¬ c3 (node (node (node v1 v1) (node (node (node p3023 p3023) (node (node (node p3024 p3024) (node (node (node p3025 p3025) p3026) p3027)) p3026)) (node (node (node p3025 p3025) p3026) p3027))) (node (node (node (node p3023 p3023) (node (node (node p3024 p3024) (node (node (node p3025 p3025) p3026) p3027)) p3026)) (node (node (node p3025 p3025) p3026) p3027)) v1)) (node (node (node p3024 p3024) (node (node (node p3025 p3025) p3026) p3027)) p3026) := by
                                intro h
                                obtain ⟨p3088, p3089, p3090, ea, eb⟩ := c3_elim h
                                have s1 := congrArg sz ea
                                have s2 := congrArg sz eb
                                first
                                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                                  | grind [sz]
                              have hn338 : ¬ c4 (node (node (node v1 v1) (node (node (node p3023 p3023) (node (node (node p3024 p3024) (node (node (node p3025 p3025) p3026) p3027)) p3026)) (node (node (node p3025 p3025) p3026) p3027))) (node (node (node (node p3023 p3023) (node (node (node p3024 p3024) (node (node (node p3025 p3025) p3026) p3027)) p3026)) (node (node (node p3025 p3025) p3026) p3027)) v1)) (node (node (node p3024 p3024) (node (node (node p3025 p3025) p3026) p3027)) p3026) := by
                                intro h
                                obtain ⟨p3091, p3092, p3093, ea, eb⟩ := c4_elim h
                                have s1 := congrArg sz ea
                                have s2 := congrArg sz eb
                                first
                                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                                  | grind [sz]
                              have hn339 : ¬ c5 (node (node (node v1 v1) (node (node (node p3023 p3023) (node (node (node p3024 p3024) (node (node (node p3025 p3025) p3026) p3027)) p3026)) (node (node (node p3025 p3025) p3026) p3027))) (node (node (node (node p3023 p3023) (node (node (node p3024 p3024) (node (node (node p3025 p3025) p3026) p3027)) p3026)) (node (node (node p3025 p3025) p3026) p3027)) v1)) (node (node (node p3024 p3024) (node (node (node p3025 p3025) p3026) p3027)) p3026) := by
                                intro h
                                obtain ⟨p3094, p3095, p3096, p3097, p3098, ea, eb⟩ := c5_elim h
                                have s1 := congrArg sz ea
                                have s2 := congrArg sz eb
                                first
                                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                                  | grind [sz]
                              have hn340 : ¬ c6 (node (node (node v1 v1) (node (node (node p3023 p3023) (node (node (node p3024 p3024) (node (node (node p3025 p3025) p3026) p3027)) p3026)) (node (node (node p3025 p3025) p3026) p3027))) (node (node (node (node p3023 p3023) (node (node (node p3024 p3024) (node (node (node p3025 p3025) p3026) p3027)) p3026)) (node (node (node p3025 p3025) p3026) p3027)) v1)) (node (node (node p3024 p3024) (node (node (node p3025 p3025) p3026) p3027)) p3026) := by
                                intro h
                                obtain ⟨p3099, p3100, p3101, ea, eb⟩ := c6_elim h
                                have s1 := congrArg sz ea
                                have s2 := congrArg sz eb
                                first
                                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                                  | grind [sz]
                              have hn341 : ¬ c7 (node (node (node v1 v1) (node (node (node p3023 p3023) (node (node (node p3024 p3024) (node (node (node p3025 p3025) p3026) p3027)) p3026)) (node (node (node p3025 p3025) p3026) p3027))) (node (node (node (node p3023 p3023) (node (node (node p3024 p3024) (node (node (node p3025 p3025) p3026) p3027)) p3026)) (node (node (node p3025 p3025) p3026) p3027)) v1)) (node (node (node p3024 p3024) (node (node (node p3025 p3025) p3026) p3027)) p3026) := by
                                intro h
                                obtain ⟨p3102, p3103, p3104, ea, eb⟩ := c7_elim h
                                have s1 := congrArg sz ea
                                have s2 := congrArg sz eb
                                first
                                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                                  | grind [sz]
                              have hn342 : ¬ c8 (node (node (node v1 v1) (node (node (node p3023 p3023) (node (node (node p3024 p3024) (node (node (node p3025 p3025) p3026) p3027)) p3026)) (node (node (node p3025 p3025) p3026) p3027))) (node (node (node (node p3023 p3023) (node (node (node p3024 p3024) (node (node (node p3025 p3025) p3026) p3027)) p3026)) (node (node (node p3025 p3025) p3026) p3027)) v1)) (node (node (node p3024 p3024) (node (node (node p3025 p3025) p3026) p3027)) p3026) := by
                                intro h
                                obtain ⟨p3105, p3106, p3107, ea, eb⟩ := c8_elim h
                                have s1 := congrArg sz ea
                                have s2 := congrArg sz eb
                                first
                                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                                  | grind [sz]
                              have hy343 : c9 (node (node (node v1 v1) (node (node (node p3023 p3023) (node (node (node p3024 p3024) (node (node (node p3025 p3025) p3026) p3027)) p3026)) (node (node (node p3025 p3025) p3026) p3027))) (node (node (node (node p3023 p3023) (node (node (node p3024 p3024) (node (node (node p3025 p3025) p3026) p3027)) p3026)) (node (node (node p3025 p3025) p3026) p3027)) v1)) (node (node (node p3024 p3024) (node (node (node p3025 p3025) p3026) p3027)) p3026) := c9_intro v1 p3023 p3024 (node (node (node p3025 p3025) p3026) p3027) p3026
                              rw [op_c9 hn335 hn336 hn337 hn338 hn339 hn340 hn341 hn342 hy343]
                              show (node (node (node p3023 p3023) (node (node (node p3024 p3024) (node (node (node p3025 p3025) p3026) p3027)) p3026)) (node (node (node p3025 p3025) p3026) p3027)) = (node (node (node p3023 p3023) (node (node (node p3024 p3024) (node (node (node p3025 p3025) p3026) p3027)) p3026)) (node (node (node p3025 p3025) p3026) p3027))
                              rfl
                            · by_cases hm344 : c6 v0 v2
                              · obtain ⟨p3113, p3114, p3115, ea344, eb344⟩ := c6_elim hm344
                                have e344_0 : (node (node (node p3113 p3113) (node p3114 p3114)) (node (node p3114 p3114) p3114)) = v0 := by grind
                                subst e344_0
                                have e344_1 : (node (node p3114 p3114) p3115) = v2 := by grind
                                subst e344_1
                                rw [op_c6 hm304 hm309 hm319 hm329 hm334 hm344]
                                show (node (node (node p3113 p3113) (node p3114 p3114)) (node (node p3114 p3114) p3114)) = (op (node (node (node v1 v1) (node (node (node p3113 p3113) (node p3114 p3114)) (node (node p3114 p3114) p3114))) (node (node (node (node p3113 p3113) (node p3114 p3114)) (node (node p3114 p3114) p3114)) v1)) (node p3114 p3114))
                                have hn345 : ¬ c1 (node (node (node v1 v1) (node (node (node p3113 p3113) (node p3114 p3114)) (node (node p3114 p3114) p3114))) (node (node (node (node p3113 p3113) (node p3114 p3114)) (node (node p3114 p3114) p3114)) v1)) (node p3114 p3114) := by
                                  intro h
                                  obtain ⟨p3171, p3172, p3173, ea, eb⟩ := c1_elim h
                                  have s1 := congrArg sz ea
                                  have s2 := congrArg sz eb
                                  first
                                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                                    | grind [sz]
                                have hn346 : ¬ c2 (node (node (node v1 v1) (node (node (node p3113 p3113) (node p3114 p3114)) (node (node p3114 p3114) p3114))) (node (node (node (node p3113 p3113) (node p3114 p3114)) (node (node p3114 p3114) p3114)) v1)) (node p3114 p3114) := by
                                  intro h
                                  obtain ⟨p3174, p3175, p3176, p3177, p3178, ea, eb⟩ := c2_elim h
                                  have s1 := congrArg sz ea
                                  have s2 := congrArg sz eb
                                  first
                                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                                    | grind [sz]
                                have hn347 : ¬ c3 (node (node (node v1 v1) (node (node (node p3113 p3113) (node p3114 p3114)) (node (node p3114 p3114) p3114))) (node (node (node (node p3113 p3113) (node p3114 p3114)) (node (node p3114 p3114) p3114)) v1)) (node p3114 p3114) := by
                                  intro h
                                  obtain ⟨p3179, p3180, p3181, ea, eb⟩ := c3_elim h
                                  have s1 := congrArg sz ea
                                  have s2 := congrArg sz eb
                                  first
                                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                                    | grind [sz]
                                have hn348 : ¬ c4 (node (node (node v1 v1) (node (node (node p3113 p3113) (node p3114 p3114)) (node (node p3114 p3114) p3114))) (node (node (node (node p3113 p3113) (node p3114 p3114)) (node (node p3114 p3114) p3114)) v1)) (node p3114 p3114) := by
                                  intro h
                                  obtain ⟨p3182, p3183, p3184, ea, eb⟩ := c4_elim h
                                  have s1 := congrArg sz ea
                                  have s2 := congrArg sz eb
                                  have w := c1_intro p3113 (node p3113 p3113) p3115
                                  first
                                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                                    | grind [sz]
                                have hn349 : ¬ c5 (node (node (node v1 v1) (node (node (node p3113 p3113) (node p3114 p3114)) (node (node p3114 p3114) p3114))) (node (node (node (node p3113 p3113) (node p3114 p3114)) (node (node p3114 p3114) p3114)) v1)) (node p3114 p3114) := by
                                  intro h
                                  obtain ⟨p3221, p3222, p3223, p3224, p3225, ea, eb⟩ := c5_elim h
                                  have s1 := congrArg sz ea
                                  have s2 := congrArg sz eb
                                  first
                                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                                    | grind [sz]
                                have hn350 : ¬ c6 (node (node (node v1 v1) (node (node (node p3113 p3113) (node p3114 p3114)) (node (node p3114 p3114) p3114))) (node (node (node (node p3113 p3113) (node p3114 p3114)) (node (node p3114 p3114) p3114)) v1)) (node p3114 p3114) := by
                                  intro h
                                  obtain ⟨p3226, p3227, p3228, ea, eb⟩ := c6_elim h
                                  have s1 := congrArg sz ea
                                  have s2 := congrArg sz eb
                                  first
                                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                                    | grind [sz]
                                have hn351 : ¬ c7 (node (node (node v1 v1) (node (node (node p3113 p3113) (node p3114 p3114)) (node (node p3114 p3114) p3114))) (node (node (node (node p3113 p3113) (node p3114 p3114)) (node (node p3114 p3114) p3114)) v1)) (node p3114 p3114) := by
                                  intro h
                                  obtain ⟨p3229, p3230, p3231, ea, eb⟩ := c7_elim h
                                  have s1 := congrArg sz ea
                                  have s2 := congrArg sz eb
                                  first
                                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                                    | grind [sz]
                                have hy352 : c8 (node (node (node v1 v1) (node (node (node p3113 p3113) (node p3114 p3114)) (node (node p3114 p3114) p3114))) (node (node (node (node p3113 p3113) (node p3114 p3114)) (node (node p3114 p3114) p3114)) v1)) (node p3114 p3114) := c8_intro v1 p3113 p3114
                                rw [op_c8 hn345 hn346 hn347 hn348 hn349 hn350 hn351 hy352]
                                show (node (node (node p3113 p3113) (node p3114 p3114)) (node (node p3114 p3114) p3114)) = (node (node (node p3113 p3113) (node p3114 p3114)) (node (node p3114 p3114) p3114))
                                rfl
                              · by_cases hm353 : c7 v0 v2
                                · obtain ⟨p3235, p3236, p3237, ea353, eb353⟩ := c7_elim hm353
                                  have e353_0 : (node (node (node p3235 p3235) (node (node (node p3236 p3236) (node p3237 p3237)) (node (node p3237 p3237) p3237))) (node p3237 p3237)) = v0 := by grind
                                  subst e353_0
                                  have e353_1 : (node p3237 p3237) = v2 := by grind
                                  subst e353_1
                                  rw [op_c7 hm304 hm309 hm319 hm329 hm334 hm344 hm353]
                                  show (node (node (node p3235 p3235) (node (node (node p3236 p3236) (node p3237 p3237)) (node (node p3237 p3237) p3237))) (node p3237 p3237)) = (op (node (node (node v1 v1) (node (node (node p3235 p3235) (node (node (node p3236 p3236) (node p3237 p3237)) (node (node p3237 p3237) p3237))) (node p3237 p3237))) (node (node (node (node p3235 p3235) (node (node (node p3236 p3236) (node p3237 p3237)) (node (node p3237 p3237) p3237))) (node p3237 p3237)) v1)) (node (node (node p3236 p3236) (node p3237 p3237)) (node (node p3237 p3237) p3237)))
                                  have hn354 : ¬ c1 (node (node (node v1 v1) (node (node (node p3235 p3235) (node (node (node p3236 p3236) (node p3237 p3237)) (node (node p3237 p3237) p3237))) (node p3237 p3237))) (node (node (node (node p3235 p3235) (node (node (node p3236 p3236) (node p3237 p3237)) (node (node p3237 p3237) p3237))) (node p3237 p3237)) v1)) (node (node (node p3236 p3236) (node p3237 p3237)) (node (node p3237 p3237) p3237)) := by
                                    intro h
                                    obtain ⟨p3296, p3297, p3298, ea, eb⟩ := c1_elim h
                                    have s1 := congrArg sz ea
                                    have s2 := congrArg sz eb
                                    first
                                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                                      | grind [sz]
                                  have hn355 : ¬ c2 (node (node (node v1 v1) (node (node (node p3235 p3235) (node (node (node p3236 p3236) (node p3237 p3237)) (node (node p3237 p3237) p3237))) (node p3237 p3237))) (node (node (node (node p3235 p3235) (node (node (node p3236 p3236) (node p3237 p3237)) (node (node p3237 p3237) p3237))) (node p3237 p3237)) v1)) (node (node (node p3236 p3236) (node p3237 p3237)) (node (node p3237 p3237) p3237)) := by
                                    intro h
                                    obtain ⟨p3299, p3300, p3301, p3302, p3303, ea, eb⟩ := c2_elim h
                                    have s1 := congrArg sz ea
                                    have s2 := congrArg sz eb
                                    first
                                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                                      | grind [sz]
                                  have hn356 : ¬ c3 (node (node (node v1 v1) (node (node (node p3235 p3235) (node (node (node p3236 p3236) (node p3237 p3237)) (node (node p3237 p3237) p3237))) (node p3237 p3237))) (node (node (node (node p3235 p3235) (node (node (node p3236 p3236) (node p3237 p3237)) (node (node p3237 p3237) p3237))) (node p3237 p3237)) v1)) (node (node (node p3236 p3236) (node p3237 p3237)) (node (node p3237 p3237) p3237)) := by
                                    intro h
                                    obtain ⟨p3304, p3305, p3306, ea, eb⟩ := c3_elim h
                                    have s1 := congrArg sz ea
                                    have s2 := congrArg sz eb
                                    first
                                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                                      | grind [sz]
                                  have hn357 : ¬ c4 (node (node (node v1 v1) (node (node (node p3235 p3235) (node (node (node p3236 p3236) (node p3237 p3237)) (node (node p3237 p3237) p3237))) (node p3237 p3237))) (node (node (node (node p3235 p3235) (node (node (node p3236 p3236) (node p3237 p3237)) (node (node p3237 p3237) p3237))) (node p3237 p3237)) v1)) (node (node (node p3236 p3236) (node p3237 p3237)) (node (node p3237 p3237) p3237)) := by
                                    intro h
                                    obtain ⟨p3307, p3308, p3309, ea, eb⟩ := c4_elim h
                                    have s1 := congrArg sz ea
                                    have s2 := congrArg sz eb
                                    first
                                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                                      | grind [sz]
                                  have hn358 : ¬ c5 (node (node (node v1 v1) (node (node (node p3235 p3235) (node (node (node p3236 p3236) (node p3237 p3237)) (node (node p3237 p3237) p3237))) (node p3237 p3237))) (node (node (node (node p3235 p3235) (node (node (node p3236 p3236) (node p3237 p3237)) (node (node p3237 p3237) p3237))) (node p3237 p3237)) v1)) (node (node (node p3236 p3236) (node p3237 p3237)) (node (node p3237 p3237) p3237)) := by
                                    intro h
                                    obtain ⟨p3310, p3311, p3312, p3313, p3314, ea, eb⟩ := c5_elim h
                                    have s1 := congrArg sz ea
                                    have s2 := congrArg sz eb
                                    first
                                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                                      | grind [sz]
                                  have hn359 : ¬ c6 (node (node (node v1 v1) (node (node (node p3235 p3235) (node (node (node p3236 p3236) (node p3237 p3237)) (node (node p3237 p3237) p3237))) (node p3237 p3237))) (node (node (node (node p3235 p3235) (node (node (node p3236 p3236) (node p3237 p3237)) (node (node p3237 p3237) p3237))) (node p3237 p3237)) v1)) (node (node (node p3236 p3236) (node p3237 p3237)) (node (node p3237 p3237) p3237)) := by
                                    intro h
                                    obtain ⟨p3315, p3316, p3317, ea, eb⟩ := c6_elim h
                                    have s1 := congrArg sz ea
                                    have s2 := congrArg sz eb
                                    first
                                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                                      | grind [sz]
                                  have hn360 : ¬ c7 (node (node (node v1 v1) (node (node (node p3235 p3235) (node (node (node p3236 p3236) (node p3237 p3237)) (node (node p3237 p3237) p3237))) (node p3237 p3237))) (node (node (node (node p3235 p3235) (node (node (node p3236 p3236) (node p3237 p3237)) (node (node p3237 p3237) p3237))) (node p3237 p3237)) v1)) (node (node (node p3236 p3236) (node p3237 p3237)) (node (node p3237 p3237) p3237)) := by
                                    intro h
                                    obtain ⟨p3318, p3319, p3320, ea, eb⟩ := c7_elim h
                                    have s1 := congrArg sz ea
                                    have s2 := congrArg sz eb
                                    first
                                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                                      | grind [sz]
                                  have hn361 : ¬ c8 (node (node (node v1 v1) (node (node (node p3235 p3235) (node (node (node p3236 p3236) (node p3237 p3237)) (node (node p3237 p3237) p3237))) (node p3237 p3237))) (node (node (node (node p3235 p3235) (node (node (node p3236 p3236) (node p3237 p3237)) (node (node p3237 p3237) p3237))) (node p3237 p3237)) v1)) (node (node (node p3236 p3236) (node p3237 p3237)) (node (node p3237 p3237) p3237)) := by
                                    intro h
                                    obtain ⟨p3321, p3322, p3323, ea, eb⟩ := c8_elim h
                                    have s1 := congrArg sz ea
                                    have s2 := congrArg sz eb
                                    first
                                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                                      | grind [sz]
                                  have hy362 : c9 (node (node (node v1 v1) (node (node (node p3235 p3235) (node (node (node p3236 p3236) (node p3237 p3237)) (node (node p3237 p3237) p3237))) (node p3237 p3237))) (node (node (node (node p3235 p3235) (node (node (node p3236 p3236) (node p3237 p3237)) (node (node p3237 p3237) p3237))) (node p3237 p3237)) v1)) (node (node (node p3236 p3236) (node p3237 p3237)) (node (node p3237 p3237) p3237)) := c9_intro v1 p3235 p3236 (node p3237 p3237) (node (node p3237 p3237) p3237)
                                  rw [op_c9 hn354 hn355 hn356 hn357 hn358 hn359 hn360 hn361 hy362]
                                  show (node (node (node p3235 p3235) (node (node (node p3236 p3236) (node p3237 p3237)) (node (node p3237 p3237) p3237))) (node p3237 p3237)) = (node (node (node p3235 p3235) (node (node (node p3236 p3236) (node p3237 p3237)) (node (node p3237 p3237) p3237))) (node p3237 p3237))
                                  rfl
                                · by_cases hm363 : c8 v0 v2
                                  · obtain ⟨p3329, p3330, p3331, ea363, eb363⟩ := c8_elim hm363
                                    have e363_0 : (node (node (node p3329 p3329) (node (node (node p3330 p3330) (node p3331 p3331)) (node (node p3331 p3331) p3331))) (node (node (node (node p3330 p3330) (node p3331 p3331)) (node (node p3331 p3331) p3331)) p3329)) = v0 := by grind
                                    subst e363_0
                                    have e363_1 : (node p3331 p3331) = v2 := by grind
                                    subst e363_1
                                    rw [op_c8 hm304 hm309 hm319 hm329 hm334 hm344 hm353 hm363]
                                    show (node (node (node p3329 p3329) (node (node (node p3330 p3330) (node p3331 p3331)) (node (node p3331 p3331) p3331))) (node (node (node (node p3330 p3330) (node p3331 p3331)) (node (node p3331 p3331) p3331)) p3329)) = (op (node (node (node v1 v1) (node (node (node p3329 p3329) (node (node (node p3330 p3330) (node p3331 p3331)) (node (node p3331 p3331) p3331))) (node (node (node (node p3330 p3330) (node p3331 p3331)) (node (node p3331 p3331) p3331)) p3329))) (node (node (node (node p3329 p3329) (node (node (node p3330 p3330) (node p3331 p3331)) (node (node p3331 p3331) p3331))) (node (node (node (node p3330 p3330) (node p3331 p3331)) (node (node p3331 p3331) p3331)) p3329)) v1)) (node (node (node p3330 p3330) (node p3331 p3331)) (node (node p3331 p3331) p3331)))
                                    have hn364 : ¬ c1 (node (node (node v1 v1) (node (node (node p3329 p3329) (node (node (node p3330 p3330) (node p3331 p3331)) (node (node p3331 p3331) p3331))) (node (node (node (node p3330 p3330) (node p3331 p3331)) (node (node p3331 p3331) p3331)) p3329))) (node (node (node (node p3329 p3329) (node (node (node p3330 p3330) (node p3331 p3331)) (node (node p3331 p3331) p3331))) (node (node (node (node p3330 p3330) (node p3331 p3331)) (node (node p3331 p3331) p3331)) p3329)) v1)) (node (node (node p3330 p3330) (node p3331 p3331)) (node (node p3331 p3331) p3331)) := by
                                      intro h
                                      obtain ⟨p3393, p3394, p3395, ea, eb⟩ := c1_elim h
                                      have s1 := congrArg sz ea
                                      have s2 := congrArg sz eb
                                      first
                                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                                        | grind [sz]
                                    have hn365 : ¬ c2 (node (node (node v1 v1) (node (node (node p3329 p3329) (node (node (node p3330 p3330) (node p3331 p3331)) (node (node p3331 p3331) p3331))) (node (node (node (node p3330 p3330) (node p3331 p3331)) (node (node p3331 p3331) p3331)) p3329))) (node (node (node (node p3329 p3329) (node (node (node p3330 p3330) (node p3331 p3331)) (node (node p3331 p3331) p3331))) (node (node (node (node p3330 p3330) (node p3331 p3331)) (node (node p3331 p3331) p3331)) p3329)) v1)) (node (node (node p3330 p3330) (node p3331 p3331)) (node (node p3331 p3331) p3331)) := by
                                      intro h
                                      obtain ⟨p3396, p3397, p3398, p3399, p3400, ea, eb⟩ := c2_elim h
                                      have s1 := congrArg sz ea
                                      have s2 := congrArg sz eb
                                      first
                                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                                        | grind [sz]
                                    have hn366 : ¬ c3 (node (node (node v1 v1) (node (node (node p3329 p3329) (node (node (node p3330 p3330) (node p3331 p3331)) (node (node p3331 p3331) p3331))) (node (node (node (node p3330 p3330) (node p3331 p3331)) (node (node p3331 p3331) p3331)) p3329))) (node (node (node (node p3329 p3329) (node (node (node p3330 p3330) (node p3331 p3331)) (node (node p3331 p3331) p3331))) (node (node (node (node p3330 p3330) (node p3331 p3331)) (node (node p3331 p3331) p3331)) p3329)) v1)) (node (node (node p3330 p3330) (node p3331 p3331)) (node (node p3331 p3331) p3331)) := by
                                      intro h
                                      obtain ⟨p3401, p3402, p3403, ea, eb⟩ := c3_elim h
                                      have s1 := congrArg sz ea
                                      have s2 := congrArg sz eb
                                      first
                                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                                        | grind [sz]
                                    have hy367 : c4 (node (node (node v1 v1) (node (node (node p3329 p3329) (node (node (node p3330 p3330) (node p3331 p3331)) (node (node p3331 p3331) p3331))) (node (node (node (node p3330 p3330) (node p3331 p3331)) (node (node p3331 p3331) p3331)) p3329))) (node (node (node (node p3329 p3329) (node (node (node p3330 p3330) (node p3331 p3331)) (node (node p3331 p3331) p3331))) (node (node (node (node p3330 p3330) (node p3331 p3331)) (node (node p3331 p3331) p3331)) p3329)) v1)) (node (node (node p3330 p3330) (node p3331 p3331)) (node (node p3331 p3331) p3331)) := c4_intro v1 p3329 (node (node (node p3330 p3330) (node p3331 p3331)) (node (node p3331 p3331) p3331))
                                    rw [op_c4 hn364 hn365 hn366 hy367]
                                    show (node (node (node p3329 p3329) (node (node (node p3330 p3330) (node p3331 p3331)) (node (node p3331 p3331) p3331))) (node (node (node (node p3330 p3330) (node p3331 p3331)) (node (node p3331 p3331) p3331)) p3329)) = (node (node (node p3329 p3329) (node (node (node p3330 p3330) (node p3331 p3331)) (node (node p3331 p3331) p3331))) (node (node (node (node p3330 p3330) (node p3331 p3331)) (node (node p3331 p3331) p3331)) p3329))
                                    rfl
                                  · by_cases hm368 : c9 v0 v2
                                    · obtain ⟨p3407, p3408, p3409, p3410, p3411, ea368, eb368⟩ := c9_elim hm368
                                      have e368_0 : (node (node (node p3407 p3407) (node (node (node p3408 p3408) (node (node (node p3409 p3409) p3410) p3411)) p3410)) (node (node (node (node p3408 p3408) (node (node (node p3409 p3409) p3410) p3411)) p3410) p3407)) = v0 := by grind
                                      subst e368_0
                                      have e368_1 : (node (node (node p3409 p3409) p3410) p3411) = v2 := by grind
                                      subst e368_1
                                      rw [op_c9 hm304 hm309 hm319 hm329 hm334 hm344 hm353 hm363 hm368]
                                      show (node (node (node p3407 p3407) (node (node (node p3408 p3408) (node (node (node p3409 p3409) p3410) p3411)) p3410)) (node (node (node (node p3408 p3408) (node (node (node p3409 p3409) p3410) p3411)) p3410) p3407)) = (op (node (node (node v1 v1) (node (node (node p3407 p3407) (node (node (node p3408 p3408) (node (node (node p3409 p3409) p3410) p3411)) p3410)) (node (node (node (node p3408 p3408) (node (node (node p3409 p3409) p3410) p3411)) p3410) p3407))) (node (node (node (node p3407 p3407) (node (node (node p3408 p3408) (node (node (node p3409 p3409) p3410) p3411)) p3410)) (node (node (node (node p3408 p3408) (node (node (node p3409 p3409) p3410) p3411)) p3410) p3407)) v1)) (node (node (node p3408 p3408) (node (node (node p3409 p3409) p3410) p3411)) p3410))
                                      have hn369 : ¬ c1 (node (node (node v1 v1) (node (node (node p3407 p3407) (node (node (node p3408 p3408) (node (node (node p3409 p3409) p3410) p3411)) p3410)) (node (node (node (node p3408 p3408) (node (node (node p3409 p3409) p3410) p3411)) p3410) p3407))) (node (node (node (node p3407 p3407) (node (node (node p3408 p3408) (node (node (node p3409 p3409) p3410) p3411)) p3410)) (node (node (node (node p3408 p3408) (node (node (node p3409 p3409) p3410) p3411)) p3410) p3407)) v1)) (node (node (node p3408 p3408) (node (node (node p3409 p3409) p3410) p3411)) p3410) := by
                                        intro h
                                        obtain ⟨p3478, p3479, p3480, ea, eb⟩ := c1_elim h
                                        have s1 := congrArg sz ea
                                        have s2 := congrArg sz eb
                                        first
                                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                                          | grind [sz]
                                      have hn370 : ¬ c2 (node (node (node v1 v1) (node (node (node p3407 p3407) (node (node (node p3408 p3408) (node (node (node p3409 p3409) p3410) p3411)) p3410)) (node (node (node (node p3408 p3408) (node (node (node p3409 p3409) p3410) p3411)) p3410) p3407))) (node (node (node (node p3407 p3407) (node (node (node p3408 p3408) (node (node (node p3409 p3409) p3410) p3411)) p3410)) (node (node (node (node p3408 p3408) (node (node (node p3409 p3409) p3410) p3411)) p3410) p3407)) v1)) (node (node (node p3408 p3408) (node (node (node p3409 p3409) p3410) p3411)) p3410) := by
                                        intro h
                                        obtain ⟨p3481, p3482, p3483, p3484, p3485, ea, eb⟩ := c2_elim h
                                        have s1 := congrArg sz ea
                                        have s2 := congrArg sz eb
                                        first
                                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                                          | grind [sz]
                                      have hn371 : ¬ c3 (node (node (node v1 v1) (node (node (node p3407 p3407) (node (node (node p3408 p3408) (node (node (node p3409 p3409) p3410) p3411)) p3410)) (node (node (node (node p3408 p3408) (node (node (node p3409 p3409) p3410) p3411)) p3410) p3407))) (node (node (node (node p3407 p3407) (node (node (node p3408 p3408) (node (node (node p3409 p3409) p3410) p3411)) p3410)) (node (node (node (node p3408 p3408) (node (node (node p3409 p3409) p3410) p3411)) p3410) p3407)) v1)) (node (node (node p3408 p3408) (node (node (node p3409 p3409) p3410) p3411)) p3410) := by
                                        intro h
                                        obtain ⟨p3486, p3487, p3488, ea, eb⟩ := c3_elim h
                                        have s1 := congrArg sz ea
                                        have s2 := congrArg sz eb
                                        first
                                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                                          | grind [sz]
                                      have hy372 : c4 (node (node (node v1 v1) (node (node (node p3407 p3407) (node (node (node p3408 p3408) (node (node (node p3409 p3409) p3410) p3411)) p3410)) (node (node (node (node p3408 p3408) (node (node (node p3409 p3409) p3410) p3411)) p3410) p3407))) (node (node (node (node p3407 p3407) (node (node (node p3408 p3408) (node (node (node p3409 p3409) p3410) p3411)) p3410)) (node (node (node (node p3408 p3408) (node (node (node p3409 p3409) p3410) p3411)) p3410) p3407)) v1)) (node (node (node p3408 p3408) (node (node (node p3409 p3409) p3410) p3411)) p3410) := c4_intro v1 p3407 (node (node (node p3408 p3408) (node (node (node p3409 p3409) p3410) p3411)) p3410)
                                      rw [op_c4 hn369 hn370 hn371 hy372]
                                      show (node (node (node p3407 p3407) (node (node (node p3408 p3408) (node (node (node p3409 p3409) p3410) p3411)) p3410)) (node (node (node (node p3408 p3408) (node (node (node p3409 p3409) p3410) p3411)) p3410) p3407)) = (node (node (node p3407 p3407) (node (node (node p3408 p3408) (node (node (node p3409 p3409) p3410) p3411)) p3410)) (node (node (node (node p3408 p3408) (node (node (node p3409 p3409) p3410) p3411)) p3410) p3407))
                                      rfl
                                    · rw [op_free hm304 hm309 hm319 hm329 hm334 hm344 hm353 hm363 hm368]
                                      show v0 = (op (node (node (node v1 v1) v0) (node v0 v1)) (node v0 v2))
                                      have hy373 : c1 (node (node (node v1 v1) v0) (node v0 v1)) (node v0 v2) := c1_intro v1 v0 v2
                                      rw [op_c1 hy373]
                                      show v0 = v0
                                      rfl

end MDLab.TermModel.A3a4011d89e

#print axioms MDLab.TermModel.A3a4011d89e.law
