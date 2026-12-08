/-!
# A term model for  x = (((y*y)*x)*(x*y))*(x*z)  (9 rules)

Written by p8/leanmodel9.py from the exact completion (p8/kb9.py) of the law.  Carrier: all binary trees;
product: the first rule whose left side the pair matches, else the node.  Core Lean 4, no imports.
-/

namespace MDLab.TermModel.A598008c166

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

/-- rule 2:  (node (node (node X0 X0) (node X1 X1)) (node (node X1 X1) X1)) * (node (node X1 X1) X2)  ->  (node X1 X1) -/
def c2 (a b : Tr) : Prop := a = (node (node (node (l (l (l a))) (l (l (l a)))) (node (l (r (l a))) (l (r (l a))))) (node (node (l (r (l a))) (l (r (l a)))) (l (r (l a))))) ∧ b = (node (node (l (r (l a))) (l (r (l a)))) (r b))

instance (a b : Tr) : Decidable (c2 a b) := by unfold c2; exact inferInstance

theorem c2_elim {a b : Tr} (h : c2 a b) : ∃ X0 X1 X2, a = (node (node (node X0 X0) (node X1 X1)) (node (node X1 X1) X1)) ∧ b = (node (node X1 X1) X2) :=
  ⟨(l (l (l a))), (l (r (l a))), (r b), h.1, h.2⟩

theorem c2_intro (X0 X1 X2 : Tr) : c2 (node (node (node X0 X0) (node X1 X1)) (node (node X1 X1) X1)) (node (node X1 X1) X2) := by
  simp [c2, l, r]

/-- rule 3:  (node (node (node X0 X0) (node (node (node X1 X1) X2) (node X2 X1))) X2) * X2  ->  (node (node (node X1 X1) X2) (node X2 X1)) -/
def c3 (a b : Tr) : Prop := a = (node (node (node (l (l (l a))) (l (l (l a)))) (node (node (node (l (l (l (r (l a))))) (l (l (l (r (l a)))))) (r (l (r (l a))))) (node (r (l (r (l a)))) (l (l (l (r (l a)))))))) (r (l (r (l a))))) ∧ b = (r (l (r (l a))))

instance (a b : Tr) : Decidable (c3 a b) := by unfold c3; exact inferInstance

theorem c3_elim {a b : Tr} (h : c3 a b) : ∃ X0 X1 X2, a = (node (node (node X0 X0) (node (node (node X1 X1) X2) (node X2 X1))) X2) ∧ b = X2 :=
  ⟨(l (l (l a))), (l (l (l (r (l a))))), (r (l (r (l a)))), h.1, h.2⟩

theorem c3_intro (X0 X1 X2 : Tr) : c3 (node (node (node X0 X0) (node (node (node X1 X1) X2) (node X2 X1))) X2) X2 := by
  simp [c3, l, r]

/-- rule 4:  (node (node (node X0 X0) (node (node (node X1 X1) X2) X3)) X2) * (node (node (node (node X1 X1) X2) X3) X4)  ->  (node (node (node X1 X1) X2) X3) -/
def c4 (a b : Tr) : Prop := a = (node (node (node (l (l (l a))) (l (l (l a)))) (node (node (node (l (l (l (r (l a))))) (l (l (l (r (l a)))))) (r (l (r (l a))))) (r (r (l a))))) (r (l (r (l a))))) ∧ b = (node (node (node (node (l (l (l (r (l a))))) (l (l (l (r (l a)))))) (r (l (r (l a))))) (r (r (l a)))) (r b))

instance (a b : Tr) : Decidable (c4 a b) := by unfold c4; exact inferInstance

theorem c4_elim {a b : Tr} (h : c4 a b) : ∃ X0 X1 X2 X3 X4, a = (node (node (node X0 X0) (node (node (node X1 X1) X2) X3)) X2) ∧ b = (node (node (node (node X1 X1) X2) X3) X4) :=
  ⟨(l (l (l a))), (l (l (l (r (l a))))), (r (l (r (l a)))), (r (r (l a))), (r b), h.1, h.2⟩

theorem c4_intro (X0 X1 X2 X3 X4 : Tr) : c4 (node (node (node X0 X0) (node (node (node X1 X1) X2) X3)) X2) (node (node (node (node X1 X1) X2) X3) X4) := by
  simp [c4, l, r]

/-- rule 5:  (node (node (node X0 X0) (node (node (node X1 X1) X2) (node X2 X1))) (node (node (node (node X1 X1) X2) (node X2 X1)) X0)) * X2  ->  (node (node (node X1 X1) X2) (node X2 X1)) -/
def c5 (a b : Tr) : Prop := a = (node (node (node (l (l (l a))) (l (l (l a)))) (node (node (node (l (l (l (r (l a))))) (l (l (l (r (l a)))))) (r (l (r (l a))))) (node (r (l (r (l a)))) (l (l (l (r (l a)))))))) (node (node (node (node (l (l (l (r (l a))))) (l (l (l (r (l a)))))) (r (l (r (l a))))) (node (r (l (r (l a)))) (l (l (l (r (l a))))))) (l (l (l a))))) ∧ b = (r (l (r (l a))))

instance (a b : Tr) : Decidable (c5 a b) := by unfold c5; exact inferInstance

theorem c5_elim {a b : Tr} (h : c5 a b) : ∃ X0 X1 X2, a = (node (node (node X0 X0) (node (node (node X1 X1) X2) (node X2 X1))) (node (node (node (node X1 X1) X2) (node X2 X1)) X0)) ∧ b = X2 :=
  ⟨(l (l (l a))), (l (l (l (r (l a))))), (r (l (r (l a)))), h.1, h.2⟩

theorem c5_intro (X0 X1 X2 : Tr) : c5 (node (node (node X0 X0) (node (node (node X1 X1) X2) (node X2 X1))) (node (node (node (node X1 X1) X2) (node X2 X1)) X0)) X2 := by
  simp [c5, l, r]

/-- rule 6:  (node (node (node X0 X0) (node (node (node X1 X1) (node X2 X2)) (node (node X2 X2) X2))) (node X2 X2)) * (node X2 X2)  ->  (node (node (node X1 X1) (node X2 X2)) (node (node X2 X2) X2)) -/
def c6 (a b : Tr) : Prop := a = (node (node (node (l (l (l a))) (l (l (l a)))) (node (node (node (l (l (l (r (l a))))) (l (l (l (r (l a)))))) (node (l (r (l (r (l a))))) (l (r (l (r (l a))))))) (node (node (l (r (l (r (l a))))) (l (r (l (r (l a)))))) (l (r (l (r (l a)))))))) (node (l (r (l (r (l a))))) (l (r (l (r (l a))))))) ∧ b = (node (l (r (l (r (l a))))) (l (r (l (r (l a))))))

instance (a b : Tr) : Decidable (c6 a b) := by unfold c6; exact inferInstance

theorem c6_elim {a b : Tr} (h : c6 a b) : ∃ X0 X1 X2, a = (node (node (node X0 X0) (node (node (node X1 X1) (node X2 X2)) (node (node X2 X2) X2))) (node X2 X2)) ∧ b = (node X2 X2) :=
  ⟨(l (l (l a))), (l (l (l (r (l a))))), (l (r (l (r (l a))))), h.1, h.2⟩

theorem c6_intro (X0 X1 X2 : Tr) : c6 (node (node (node X0 X0) (node (node (node X1 X1) (node X2 X2)) (node (node X2 X2) X2))) (node X2 X2)) (node X2 X2) := by
  simp [c6, l, r]

/-- rule 7:  (node (node (node X0 X0) (node (node (node X1 X1) (node (node (node X2 X2) X3) X4)) X3)) (node (node (node X2 X2) X3) X4)) * (node (node (node X2 X2) X3) X4)  ->  (node (node (node X1 X1) (node (node (node X2 X2) X3) X4)) X3) -/
def c7 (a b : Tr) : Prop := a = (node (node (node (l (l (l a))) (l (l (l a)))) (node (node (node (l (l (l (r (l a))))) (l (l (l (r (l a)))))) (node (node (node (l (l (l (r (l (r (l a))))))) (l (l (l (r (l (r (l a)))))))) (r (l (r (l (r (l a))))))) (r (r (l (r (l a))))))) (r (l (r (l (r (l a)))))))) (node (node (node (l (l (l (r (l (r (l a))))))) (l (l (l (r (l (r (l a)))))))) (r (l (r (l (r (l a))))))) (r (r (l (r (l a))))))) ∧ b = (node (node (node (l (l (l (r (l (r (l a))))))) (l (l (l (r (l (r (l a)))))))) (r (l (r (l (r (l a))))))) (r (r (l (r (l a))))))

instance (a b : Tr) : Decidable (c7 a b) := by unfold c7; exact inferInstance

theorem c7_elim {a b : Tr} (h : c7 a b) : ∃ X0 X1 X2 X3 X4, a = (node (node (node X0 X0) (node (node (node X1 X1) (node (node (node X2 X2) X3) X4)) X3)) (node (node (node X2 X2) X3) X4)) ∧ b = (node (node (node X2 X2) X3) X4) :=
  ⟨(l (l (l a))), (l (l (l (r (l a))))), (l (l (l (r (l (r (l a))))))), (r (l (r (l (r (l a)))))), (r (r (l (r (l a))))), h.1, h.2⟩

theorem c7_intro (X0 X1 X2 X3 X4 : Tr) : c7 (node (node (node X0 X0) (node (node (node X1 X1) (node (node (node X2 X2) X3) X4)) X3)) (node (node (node X2 X2) X3) X4)) (node (node (node X2 X2) X3) X4) := by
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

def op (a b : Tr) : Tr := if c1 a b then (r (l a)) else if c2 a b then (node (l (r (l a))) (l (r (l a)))) else if c3 a b then (node (node (node (l (l (l (r (l a))))) (l (l (l (r (l a)))))) (r (l (r (l a))))) (node (r (l (r (l a)))) (l (l (l (r (l a))))))) else if c4 a b then (node (node (node (l (l (l (r (l a))))) (l (l (l (r (l a)))))) (r (l (r (l a))))) (r (r (l a)))) else if c5 a b then (node (node (node (l (l (l (r (l a))))) (l (l (l (r (l a)))))) (r (l (r (l a))))) (node (r (l (r (l a)))) (l (l (l (r (l a))))))) else if c6 a b then (node (node (node (l (l (l (r (l a))))) (l (l (l (r (l a)))))) (node (l (r (l (r (l a))))) (l (r (l (r (l a))))))) (node (node (l (r (l (r (l a))))) (l (r (l (r (l a)))))) (l (r (l (r (l a))))))) else if c7 a b then (node (node (node (l (l (l (r (l a))))) (l (l (l (r (l a)))))) (node (node (node (l (l (l (r (l (r (l a))))))) (l (l (l (r (l (r (l a)))))))) (r (l (r (l (r (l a))))))) (r (r (l (r (l a))))))) (r (l (r (l (r (l a))))))) else if c8 a b then (node (node (node (l (l (l (r (l a))))) (l (l (l (r (l a)))))) (node (l (r (l (r (l a))))) (l (r (l (r (l a))))))) (node (node (l (r (l (r (l a))))) (l (r (l (r (l a)))))) (l (r (l (r (l a))))))) else if c9 a b then (node (node (node (l (l (l (r (l a))))) (l (l (l (r (l a)))))) (node (node (node (l (l (l (r (l (r (l a))))))) (l (l (l (r (l (r (l a)))))))) (r (l (r (l (r (l a))))))) (r (r (l (r (l a))))))) (r (l (r (l (r (l a))))))) else node a b

theorem op_free {a b : Tr} (h1 : ¬ c1 a b) (h2 : ¬ c2 a b) (h3 : ¬ c3 a b) (h4 : ¬ c4 a b) (h5 : ¬ c5 a b) (h6 : ¬ c6 a b) (h7 : ¬ c7 a b) (h8 : ¬ c8 a b) (h9 : ¬ c9 a b) : op a b = node a b := by
  simp [op, h1, h2, h3, h4, h5, h6, h7, h8, h9]

theorem op_c1 {a b : Tr} (h1 : c1 a b) : op a b = (r (l a)) := by
  simp [op, h1]

theorem op_c2 {a b : Tr} (h1 : ¬ c1 a b) (h2 : c2 a b) : op a b = (node (l (r (l a))) (l (r (l a)))) := by
  simp [op, h1, h2]

theorem op_c3 {a b : Tr} (h1 : ¬ c1 a b) (h2 : ¬ c2 a b) (h3 : c3 a b) : op a b = (node (node (node (l (l (l (r (l a))))) (l (l (l (r (l a)))))) (r (l (r (l a))))) (node (r (l (r (l a)))) (l (l (l (r (l a))))))) := by
  simp [op, h1, h2, h3]

theorem op_c4 {a b : Tr} (h1 : ¬ c1 a b) (h2 : ¬ c2 a b) (h3 : ¬ c3 a b) (h4 : c4 a b) : op a b = (node (node (node (l (l (l (r (l a))))) (l (l (l (r (l a)))))) (r (l (r (l a))))) (r (r (l a)))) := by
  simp [op, h1, h2, h3, h4]

theorem op_c5 {a b : Tr} (h1 : ¬ c1 a b) (h2 : ¬ c2 a b) (h3 : ¬ c3 a b) (h4 : ¬ c4 a b) (h5 : c5 a b) : op a b = (node (node (node (l (l (l (r (l a))))) (l (l (l (r (l a)))))) (r (l (r (l a))))) (node (r (l (r (l a)))) (l (l (l (r (l a))))))) := by
  simp [op, h1, h2, h3, h4, h5]

theorem op_c6 {a b : Tr} (h1 : ¬ c1 a b) (h2 : ¬ c2 a b) (h3 : ¬ c3 a b) (h4 : ¬ c4 a b) (h5 : ¬ c5 a b) (h6 : c6 a b) : op a b = (node (node (node (l (l (l (r (l a))))) (l (l (l (r (l a)))))) (node (l (r (l (r (l a))))) (l (r (l (r (l a))))))) (node (node (l (r (l (r (l a))))) (l (r (l (r (l a)))))) (l (r (l (r (l a))))))) := by
  simp [op, h1, h2, h3, h4, h5, h6]

theorem op_c7 {a b : Tr} (h1 : ¬ c1 a b) (h2 : ¬ c2 a b) (h3 : ¬ c3 a b) (h4 : ¬ c4 a b) (h5 : ¬ c5 a b) (h6 : ¬ c6 a b) (h7 : c7 a b) : op a b = (node (node (node (l (l (l (r (l a))))) (l (l (l (r (l a)))))) (node (node (node (l (l (l (r (l (r (l a))))))) (l (l (l (r (l (r (l a)))))))) (r (l (r (l (r (l a))))))) (r (r (l (r (l a))))))) (r (l (r (l (r (l a))))))) := by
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
    obtain ⟨p1003, p1004, p1005, ea, eb⟩ := c2_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  have hn3 : ¬ c3 v1 v1 := by
    intro h
    obtain ⟨p1006, p1007, p1008, ea, eb⟩ := c3_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  have hn4 : ¬ c4 v1 v1 := by
    intro h
    obtain ⟨p1009, p1010, p1011, p1012, p1013, ea, eb⟩ := c4_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  have hn5 : ¬ c5 v1 v1 := by
    intro h
    obtain ⟨p1014, p1015, p1016, ea, eb⟩ := c5_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  have hn6 : ¬ c6 v1 v1 := by
    intro h
    obtain ⟨p1017, p1018, p1019, ea, eb⟩ := c6_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  have hn7 : ¬ c7 v1 v1 := by
    intro h
    obtain ⟨p1020, p1021, p1022, p1023, p1024, ea, eb⟩ := c7_elim h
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
    obtain ⟨p1036, p1037, p1038, ea, eb⟩ := c2_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  have hn12 : ¬ c3 (node v1 v1) v0 := by
    intro h
    obtain ⟨p1039, p1040, p1041, ea, eb⟩ := c3_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  have hn13 : ¬ c4 (node v1 v1) v0 := by
    intro h
    obtain ⟨p1042, p1043, p1044, p1045, p1046, ea, eb⟩ := c4_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  have hn14 : ¬ c5 (node v1 v1) v0 := by
    intro h
    obtain ⟨p1047, p1048, p1049, ea, eb⟩ := c5_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  have hn15 : ¬ c6 (node v1 v1) v0 := by
    intro h
    obtain ⟨p1050, p1051, p1052, ea, eb⟩ := c6_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  have hn16 : ¬ c7 (node v1 v1) v0 := by
    intro h
    obtain ⟨p1053, p1054, p1055, p1056, p1057, ea, eb⟩ := c7_elim h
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
      obtain ⟨p1075, p1076, p1077, ea, eb⟩ := c2_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    have hn22 : ¬ c3 (node (node (node p1067 p1068) (node p1067 p1068)) (node (node (node p1066 p1066) p1067) (node p1067 p1066))) p1067 := by
      intro h
      obtain ⟨p1078, p1079, p1080, ea, eb⟩ := c3_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    have hn23 : ¬ c4 (node (node (node p1067 p1068) (node p1067 p1068)) (node (node (node p1066 p1066) p1067) (node p1067 p1066))) p1067 := by
      intro h
      obtain ⟨p1081, p1082, p1083, p1084, p1085, ea, eb⟩ := c4_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    have hn24 : ¬ c5 (node (node (node p1067 p1068) (node p1067 p1068)) (node (node (node p1066 p1066) p1067) (node p1067 p1066))) p1067 := by
      intro h
      obtain ⟨p1086, p1087, p1088, ea, eb⟩ := c5_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    have hn25 : ¬ c6 (node (node (node p1067 p1068) (node p1067 p1068)) (node (node (node p1066 p1066) p1067) (node p1067 p1066))) p1067 := by
      intro h
      obtain ⟨p1089, p1090, p1091, ea, eb⟩ := c6_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    have hn26 : ¬ c7 (node (node (node p1067 p1068) (node p1067 p1068)) (node (node (node p1066 p1066) p1067) (node p1067 p1066))) p1067 := by
      intro h
      obtain ⟨p1092, p1093, p1094, p1095, p1096, ea, eb⟩ := c7_elim h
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
        obtain ⟨p1114, p1115, p1116, ea, eb⟩ := c2_elim h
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
        obtain ⟨p1120, p1121, p1122, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        have w := c1_intro p1066 (node p1066 p1066) p1122
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn34 : ¬ c3 (node (node (node p1066 p1066) p1067) (node p1067 p1066)) v2 := by
        intro h
        obtain ⟨p1126, p1127, p1128, ea, eb⟩ := c3_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn35 : ¬ c4 (node (node (node p1066 p1066) p1067) (node p1067 p1066)) v2 := by
        intro h
        obtain ⟨p1129, p1130, p1131, p1132, p1133, ea, eb⟩ := c4_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      by_cases hm36 : c5 (node (node (node p1066 p1066) p1067) (node p1067 p1066)) v2
      · obtain ⟨p1134, p1135, p1136, ea36, eb36⟩ := c5_elim hm36
        have e36_0 : (node (node (node p1135 p1135) v2) (node v2 p1135)) = p1067 := by grind
        subst e36_0
        have e36_1 : p1066 = p1134 := by grind
        subst e36_1
        have e36_2 : v2 = p1136 := by grind
        subst e36_2
        rw [op_c5 hm29 hn33 hn34 hn35 hm36]
        show (node (node (node p1066 p1066) (node (node (node p1135 p1135) v2) (node v2 p1135))) (node (node (node (node p1135 p1135) v2) (node v2 p1135)) p1066)) = (op (node (node (node (node (node (node (node p1135 p1135) v2) (node v2 p1135)) p1068) (node (node (node (node p1135 p1135) v2) (node v2 p1135)) p1068)) (node (node (node p1066 p1066) (node (node (node p1135 p1135) v2) (node v2 p1135))) (node (node (node (node p1135 p1135) v2) (node v2 p1135)) p1066))) (node (node (node p1135 p1135) v2) (node v2 p1135))) (node (node (node p1135 p1135) v2) (node v2 p1135)))
        have hn37 : ¬ c1 (node (node (node (node (node (node (node p1135 p1135) v2) (node v2 p1135)) p1068) (node (node (node (node p1135 p1135) v2) (node v2 p1135)) p1068)) (node (node (node p1066 p1066) (node (node (node p1135 p1135) v2) (node v2 p1135))) (node (node (node (node p1135 p1135) v2) (node v2 p1135)) p1066))) (node (node (node p1135 p1135) v2) (node v2 p1135))) (node (node (node p1135 p1135) v2) (node v2 p1135)) := by
          intro h
          obtain ⟨p1143, p1144, p1145, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn38 : ¬ c2 (node (node (node (node (node (node (node p1135 p1135) v2) (node v2 p1135)) p1068) (node (node (node (node p1135 p1135) v2) (node v2 p1135)) p1068)) (node (node (node p1066 p1066) (node (node (node p1135 p1135) v2) (node v2 p1135))) (node (node (node (node p1135 p1135) v2) (node v2 p1135)) p1066))) (node (node (node p1135 p1135) v2) (node v2 p1135))) (node (node (node p1135 p1135) v2) (node v2 p1135)) := by
          intro h
          obtain ⟨p1146, p1147, p1148, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hy39 : c3 (node (node (node (node (node (node (node p1135 p1135) v2) (node v2 p1135)) p1068) (node (node (node (node p1135 p1135) v2) (node v2 p1135)) p1068)) (node (node (node p1066 p1066) (node (node (node p1135 p1135) v2) (node v2 p1135))) (node (node (node (node p1135 p1135) v2) (node v2 p1135)) p1066))) (node (node (node p1135 p1135) v2) (node v2 p1135))) (node (node (node p1135 p1135) v2) (node v2 p1135)) := c3_intro (node (node (node (node p1135 p1135) v2) (node v2 p1135)) p1068) p1066 (node (node (node p1135 p1135) v2) (node v2 p1135))
        rw [op_c3 hn37 hn38 hy39]
        show (node (node (node p1066 p1066) (node (node (node p1135 p1135) v2) (node v2 p1135))) (node (node (node (node p1135 p1135) v2) (node v2 p1135)) p1066)) = (node (node (node p1066 p1066) (node (node (node p1135 p1135) v2) (node v2 p1135))) (node (node (node (node p1135 p1135) v2) (node v2 p1135)) p1066))
        rfl
      · have hn40 : ¬ c6 (node (node (node p1066 p1066) p1067) (node p1067 p1066)) v2 := by
          intro h
          obtain ⟨p1152, p1153, p1154, ea, eb⟩ := c6_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn41 : ¬ c7 (node (node (node p1066 p1066) p1067) (node p1067 p1066)) v2 := by
          intro h
          obtain ⟨p1155, p1156, p1157, p1158, p1159, ea, eb⟩ := c7_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        by_cases hm42 : c8 (node (node (node p1066 p1066) p1067) (node p1067 p1066)) v2
        · obtain ⟨p1160, p1161, p1162, ea42, eb42⟩ := c8_elim hm42
          have e42_0 : (node p1162 p1162) = v2 := by grind
          subst e42_0
          have e42_1 : (node (node (node p1161 p1161) (node p1162 p1162)) (node (node p1162 p1162) p1162)) = p1067 := by grind
          subst e42_1
          have e42_2 : p1066 = p1160 := by grind
          subst e42_2
          rw [op_c8 hm29 hn33 hn34 hn35 hm36 hn40 hn41 hm42]
          show (node (node (node p1066 p1066) (node (node (node p1161 p1161) (node p1162 p1162)) (node (node p1162 p1162) p1162))) (node (node (node (node p1161 p1161) (node p1162 p1162)) (node (node p1162 p1162) p1162)) p1066)) = (op (node (node (node (node (node (node (node p1161 p1161) (node p1162 p1162)) (node (node p1162 p1162) p1162)) p1068) (node (node (node (node p1161 p1161) (node p1162 p1162)) (node (node p1162 p1162) p1162)) p1068)) (node (node (node p1066 p1066) (node (node (node p1161 p1161) (node p1162 p1162)) (node (node p1162 p1162) p1162))) (node (node (node (node p1161 p1161) (node p1162 p1162)) (node (node p1162 p1162) p1162)) p1066))) (node (node (node p1161 p1161) (node p1162 p1162)) (node (node p1162 p1162) p1162))) (node (node (node p1161 p1161) (node p1162 p1162)) (node (node p1162 p1162) p1162)))
          have hn43 : ¬ c1 (node (node (node (node (node (node (node p1161 p1161) (node p1162 p1162)) (node (node p1162 p1162) p1162)) p1068) (node (node (node (node p1161 p1161) (node p1162 p1162)) (node (node p1162 p1162) p1162)) p1068)) (node (node (node p1066 p1066) (node (node (node p1161 p1161) (node p1162 p1162)) (node (node p1162 p1162) p1162))) (node (node (node (node p1161 p1161) (node p1162 p1162)) (node (node p1162 p1162) p1162)) p1066))) (node (node (node p1161 p1161) (node p1162 p1162)) (node (node p1162 p1162) p1162))) (node (node (node p1161 p1161) (node p1162 p1162)) (node (node p1162 p1162) p1162)) := by
            intro h
            obtain ⟨p1172, p1173, p1174, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn44 : ¬ c2 (node (node (node (node (node (node (node p1161 p1161) (node p1162 p1162)) (node (node p1162 p1162) p1162)) p1068) (node (node (node (node p1161 p1161) (node p1162 p1162)) (node (node p1162 p1162) p1162)) p1068)) (node (node (node p1066 p1066) (node (node (node p1161 p1161) (node p1162 p1162)) (node (node p1162 p1162) p1162))) (node (node (node (node p1161 p1161) (node p1162 p1162)) (node (node p1162 p1162) p1162)) p1066))) (node (node (node p1161 p1161) (node p1162 p1162)) (node (node p1162 p1162) p1162))) (node (node (node p1161 p1161) (node p1162 p1162)) (node (node p1162 p1162) p1162)) := by
            intro h
            obtain ⟨p1175, p1176, p1177, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hy45 : c3 (node (node (node (node (node (node (node p1161 p1161) (node p1162 p1162)) (node (node p1162 p1162) p1162)) p1068) (node (node (node (node p1161 p1161) (node p1162 p1162)) (node (node p1162 p1162) p1162)) p1068)) (node (node (node p1066 p1066) (node (node (node p1161 p1161) (node p1162 p1162)) (node (node p1162 p1162) p1162))) (node (node (node (node p1161 p1161) (node p1162 p1162)) (node (node p1162 p1162) p1162)) p1066))) (node (node (node p1161 p1161) (node p1162 p1162)) (node (node p1162 p1162) p1162))) (node (node (node p1161 p1161) (node p1162 p1162)) (node (node p1162 p1162) p1162)) := c3_intro (node (node (node (node p1161 p1161) (node p1162 p1162)) (node (node p1162 p1162) p1162)) p1068) p1066 (node (node (node p1161 p1161) (node p1162 p1162)) (node (node p1162 p1162) p1162))
          rw [op_c3 hn43 hn44 hy45]
          show (node (node (node p1066 p1066) (node (node (node p1161 p1161) (node p1162 p1162)) (node (node p1162 p1162) p1162))) (node (node (node (node p1161 p1161) (node p1162 p1162)) (node (node p1162 p1162) p1162)) p1066)) = (node (node (node p1066 p1066) (node (node (node p1161 p1161) (node p1162 p1162)) (node (node p1162 p1162) p1162))) (node (node (node (node p1161 p1161) (node p1162 p1162)) (node (node p1162 p1162) p1162)) p1066))
          rfl
        · by_cases hm46 : c9 (node (node (node p1066 p1066) p1067) (node p1067 p1066)) v2
          · obtain ⟨p1181, p1182, p1183, p1184, p1185, ea46, eb46⟩ := c9_elim hm46
            have e46_0 : (node (node (node p1183 p1183) p1184) p1185) = v2 := by grind
            subst e46_0
            have e46_1 : (node (node (node p1182 p1182) (node (node (node p1183 p1183) p1184) p1185)) p1184) = p1067 := by grind
            subst e46_1
            have e46_2 : p1066 = p1181 := by grind
            subst e46_2
            rw [op_c9 hm29 hn33 hn34 hn35 hm36 hn40 hn41 hm42 hm46]
            show (node (node (node p1066 p1066) (node (node (node p1182 p1182) (node (node (node p1183 p1183) p1184) p1185)) p1184)) (node (node (node (node p1182 p1182) (node (node (node p1183 p1183) p1184) p1185)) p1184) p1066)) = (op (node (node (node (node (node (node (node p1182 p1182) (node (node (node p1183 p1183) p1184) p1185)) p1184) p1068) (node (node (node (node p1182 p1182) (node (node (node p1183 p1183) p1184) p1185)) p1184) p1068)) (node (node (node p1066 p1066) (node (node (node p1182 p1182) (node (node (node p1183 p1183) p1184) p1185)) p1184)) (node (node (node (node p1182 p1182) (node (node (node p1183 p1183) p1184) p1185)) p1184) p1066))) (node (node (node p1182 p1182) (node (node (node p1183 p1183) p1184) p1185)) p1184)) (node (node (node p1182 p1182) (node (node (node p1183 p1183) p1184) p1185)) p1184))
            have hn47 : ¬ c1 (node (node (node (node (node (node (node p1182 p1182) (node (node (node p1183 p1183) p1184) p1185)) p1184) p1068) (node (node (node (node p1182 p1182) (node (node (node p1183 p1183) p1184) p1185)) p1184) p1068)) (node (node (node p1066 p1066) (node (node (node p1182 p1182) (node (node (node p1183 p1183) p1184) p1185)) p1184)) (node (node (node (node p1182 p1182) (node (node (node p1183 p1183) p1184) p1185)) p1184) p1066))) (node (node (node p1182 p1182) (node (node (node p1183 p1183) p1184) p1185)) p1184)) (node (node (node p1182 p1182) (node (node (node p1183 p1183) p1184) p1185)) p1184) := by
              intro h
              obtain ⟨p1200, p1201, p1202, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn48 : ¬ c2 (node (node (node (node (node (node (node p1182 p1182) (node (node (node p1183 p1183) p1184) p1185)) p1184) p1068) (node (node (node (node p1182 p1182) (node (node (node p1183 p1183) p1184) p1185)) p1184) p1068)) (node (node (node p1066 p1066) (node (node (node p1182 p1182) (node (node (node p1183 p1183) p1184) p1185)) p1184)) (node (node (node (node p1182 p1182) (node (node (node p1183 p1183) p1184) p1185)) p1184) p1066))) (node (node (node p1182 p1182) (node (node (node p1183 p1183) p1184) p1185)) p1184)) (node (node (node p1182 p1182) (node (node (node p1183 p1183) p1184) p1185)) p1184) := by
              intro h
              obtain ⟨p1203, p1204, p1205, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hy49 : c3 (node (node (node (node (node (node (node p1182 p1182) (node (node (node p1183 p1183) p1184) p1185)) p1184) p1068) (node (node (node (node p1182 p1182) (node (node (node p1183 p1183) p1184) p1185)) p1184) p1068)) (node (node (node p1066 p1066) (node (node (node p1182 p1182) (node (node (node p1183 p1183) p1184) p1185)) p1184)) (node (node (node (node p1182 p1182) (node (node (node p1183 p1183) p1184) p1185)) p1184) p1066))) (node (node (node p1182 p1182) (node (node (node p1183 p1183) p1184) p1185)) p1184)) (node (node (node p1182 p1182) (node (node (node p1183 p1183) p1184) p1185)) p1184) := c3_intro (node (node (node (node p1182 p1182) (node (node (node p1183 p1183) p1184) p1185)) p1184) p1068) p1066 (node (node (node p1182 p1182) (node (node (node p1183 p1183) p1184) p1185)) p1184)
            rw [op_c3 hn47 hn48 hy49]
            show (node (node (node p1066 p1066) (node (node (node p1182 p1182) (node (node (node p1183 p1183) p1184) p1185)) p1184)) (node (node (node (node p1182 p1182) (node (node (node p1183 p1183) p1184) p1185)) p1184) p1066)) = (node (node (node p1066 p1066) (node (node (node p1182 p1182) (node (node (node p1183 p1183) p1184) p1185)) p1184)) (node (node (node (node p1182 p1182) (node (node (node p1183 p1183) p1184) p1185)) p1184) p1066))
            rfl
          · rw [op_free hm29 hn33 hn34 hn35 hm36 hn40 hn41 hm42 hm46]
            show (node (node (node p1066 p1066) p1067) (node p1067 p1066)) = (op (node (node (node (node p1067 p1068) (node p1067 p1068)) (node (node (node p1066 p1066) p1067) (node p1067 p1066))) p1067) (node (node (node (node p1066 p1066) p1067) (node p1067 p1066)) v2))
            have hn50 : ¬ c1 (node (node (node (node p1067 p1068) (node p1067 p1068)) (node (node (node p1066 p1066) p1067) (node p1067 p1066))) p1067) (node (node (node (node p1066 p1066) p1067) (node p1067 p1066)) v2) := by
              intro h
              obtain ⟨p1209, p1210, p1211, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn51 : ¬ c2 (node (node (node (node p1067 p1068) (node p1067 p1068)) (node (node (node p1066 p1066) p1067) (node p1067 p1066))) p1067) (node (node (node (node p1066 p1066) p1067) (node p1067 p1066)) v2) := by
              intro h
              obtain ⟨p1212, p1213, p1214, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn52 : ¬ c3 (node (node (node (node p1067 p1068) (node p1067 p1068)) (node (node (node p1066 p1066) p1067) (node p1067 p1066))) p1067) (node (node (node (node p1066 p1066) p1067) (node p1067 p1066)) v2) := by
              intro h
              obtain ⟨p1215, p1216, p1217, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hy53 : c4 (node (node (node (node p1067 p1068) (node p1067 p1068)) (node (node (node p1066 p1066) p1067) (node p1067 p1066))) p1067) (node (node (node (node p1066 p1066) p1067) (node p1067 p1066)) v2) := c4_intro (node p1067 p1068) p1066 p1067 (node p1067 p1066) v2
            rw [op_c4 hn50 hn51 hn52 hy53]
            show (node (node (node p1066 p1066) p1067) (node p1067 p1066)) = (node (node (node p1066 p1066) p1067) (node p1067 p1066))
            rfl
  · by_cases hm54 : c2 v0 v1
    · obtain ⟨p1223, p1224, p1225, ea54, eb54⟩ := c2_elim hm54
      have e54_0 : (node (node (node p1223 p1223) (node p1224 p1224)) (node (node p1224 p1224) p1224)) = v0 := by grind
      subst e54_0
      have e54_1 : (node (node p1224 p1224) p1225) = v1 := by grind
      subst e54_1
      rw [op_c2 hm19 hm54]
      show (node (node (node p1223 p1223) (node p1224 p1224)) (node (node p1224 p1224) p1224)) = (op (op (node (node (node (node p1224 p1224) p1225) (node (node p1224 p1224) p1225)) (node (node (node p1223 p1223) (node p1224 p1224)) (node (node p1224 p1224) p1224))) (node p1224 p1224)) (op (node (node (node p1223 p1223) (node p1224 p1224)) (node (node p1224 p1224) p1224)) v2))
      have hn55 : ¬ c1 (node (node (node (node p1224 p1224) p1225) (node (node p1224 p1224) p1225)) (node (node (node p1223 p1223) (node p1224 p1224)) (node (node p1224 p1224) p1224))) (node p1224 p1224) := by
        intro h
        obtain ⟨p1232, p1233, p1234, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn56 : ¬ c2 (node (node (node (node p1224 p1224) p1225) (node (node p1224 p1224) p1225)) (node (node (node p1223 p1223) (node p1224 p1224)) (node (node p1224 p1224) p1224))) (node p1224 p1224) := by
        intro h
        obtain ⟨p1235, p1236, p1237, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn57 : ¬ c3 (node (node (node (node p1224 p1224) p1225) (node (node p1224 p1224) p1225)) (node (node (node p1223 p1223) (node p1224 p1224)) (node (node p1224 p1224) p1224))) (node p1224 p1224) := by
        intro h
        obtain ⟨p1238, p1239, p1240, ea, eb⟩ := c3_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn58 : ¬ c4 (node (node (node (node p1224 p1224) p1225) (node (node p1224 p1224) p1225)) (node (node (node p1223 p1223) (node p1224 p1224)) (node (node p1224 p1224) p1224))) (node p1224 p1224) := by
        intro h
        obtain ⟨p1241, p1242, p1243, p1244, p1245, ea, eb⟩ := c4_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn59 : ¬ c5 (node (node (node (node p1224 p1224) p1225) (node (node p1224 p1224) p1225)) (node (node (node p1223 p1223) (node p1224 p1224)) (node (node p1224 p1224) p1224))) (node p1224 p1224) := by
        intro h
        obtain ⟨p1246, p1247, p1248, ea, eb⟩ := c5_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn60 : ¬ c6 (node (node (node (node p1224 p1224) p1225) (node (node p1224 p1224) p1225)) (node (node (node p1223 p1223) (node p1224 p1224)) (node (node p1224 p1224) p1224))) (node p1224 p1224) := by
        intro h
        obtain ⟨p1249, p1250, p1251, ea, eb⟩ := c6_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn61 : ¬ c7 (node (node (node (node p1224 p1224) p1225) (node (node p1224 p1224) p1225)) (node (node (node p1223 p1223) (node p1224 p1224)) (node (node p1224 p1224) p1224))) (node p1224 p1224) := by
        intro h
        obtain ⟨p1252, p1253, p1254, p1255, p1256, ea, eb⟩ := c7_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn62 : ¬ c8 (node (node (node (node p1224 p1224) p1225) (node (node p1224 p1224) p1225)) (node (node (node p1223 p1223) (node p1224 p1224)) (node (node p1224 p1224) p1224))) (node p1224 p1224) := by
        intro h
        obtain ⟨p1257, p1258, p1259, ea, eb⟩ := c8_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn63 : ¬ c9 (node (node (node (node p1224 p1224) p1225) (node (node p1224 p1224) p1225)) (node (node (node p1223 p1223) (node p1224 p1224)) (node (node p1224 p1224) p1224))) (node p1224 p1224) := by
        intro h
        obtain ⟨p1260, p1261, p1262, p1263, p1264, ea, eb⟩ := c9_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      rw [op_free hn55 hn56 hn57 hn58 hn59 hn60 hn61 hn62 hn63]
      show (node (node (node p1223 p1223) (node p1224 p1224)) (node (node p1224 p1224) p1224)) = (op (node (node (node (node (node p1224 p1224) p1225) (node (node p1224 p1224) p1225)) (node (node (node p1223 p1223) (node p1224 p1224)) (node (node p1224 p1224) p1224))) (node p1224 p1224)) (op (node (node (node p1223 p1223) (node p1224 p1224)) (node (node p1224 p1224) p1224)) v2))
      have hn64 : ¬ c1 (node (node (node p1223 p1223) (node p1224 p1224)) (node (node p1224 p1224) p1224)) v2 := by
        intro h
        obtain ⟨p1265, p1266, p1267, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        have w := c1_intro p1223 (node p1223 p1223) p1225
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      by_cases hm65 : c2 (node (node (node p1223 p1223) (node p1224 p1224)) (node (node p1224 p1224) p1224)) v2
      · obtain ⟨p1271, p1272, p1273, ea65, eb65⟩ := c2_elim hm65
        have e65_0 : (node (node p1224 p1224) p1273) = v2 := by grind
        subst e65_0
        have e65_1 : p1223 = p1271 := by grind
        subst e65_1
        have e65_2 : p1224 = p1272 := by grind
        subst e65_2
        rw [op_c2 hn64 hm65]
        show (node (node (node p1223 p1223) (node p1224 p1224)) (node (node p1224 p1224) p1224)) = (op (node (node (node (node (node p1224 p1224) p1225) (node (node p1224 p1224) p1225)) (node (node (node p1223 p1223) (node p1224 p1224)) (node (node p1224 p1224) p1224))) (node p1224 p1224)) (node p1224 p1224))
        have hn66 : ¬ c1 (node (node (node (node (node p1224 p1224) p1225) (node (node p1224 p1224) p1225)) (node (node (node p1223 p1223) (node p1224 p1224)) (node (node p1224 p1224) p1224))) (node p1224 p1224)) (node p1224 p1224) := by
          intro h
          obtain ⟨p1280, p1281, p1282, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn67 : ¬ c2 (node (node (node (node (node p1224 p1224) p1225) (node (node p1224 p1224) p1225)) (node (node (node p1223 p1223) (node p1224 p1224)) (node (node p1224 p1224) p1224))) (node p1224 p1224)) (node p1224 p1224) := by
          intro h
          obtain ⟨p1283, p1284, p1285, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn68 : ¬ c3 (node (node (node (node (node p1224 p1224) p1225) (node (node p1224 p1224) p1225)) (node (node (node p1223 p1223) (node p1224 p1224)) (node (node p1224 p1224) p1224))) (node p1224 p1224)) (node p1224 p1224) := by
          intro h
          obtain ⟨p1286, p1287, p1288, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          have w := c1_intro p1223 (node p1223 p1223) p1225
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn69 : ¬ c4 (node (node (node (node (node p1224 p1224) p1225) (node (node p1224 p1224) p1225)) (node (node (node p1223 p1223) (node p1224 p1224)) (node (node p1224 p1224) p1224))) (node p1224 p1224)) (node p1224 p1224) := by
          intro h
          obtain ⟨p1292, p1293, p1294, p1295, p1296, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn70 : ¬ c5 (node (node (node (node (node p1224 p1224) p1225) (node (node p1224 p1224) p1225)) (node (node (node p1223 p1223) (node p1224 p1224)) (node (node p1224 p1224) p1224))) (node p1224 p1224)) (node p1224 p1224) := by
          intro h
          obtain ⟨p1297, p1298, p1299, ea, eb⟩ := c5_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hy71 : c6 (node (node (node (node (node p1224 p1224) p1225) (node (node p1224 p1224) p1225)) (node (node (node p1223 p1223) (node p1224 p1224)) (node (node p1224 p1224) p1224))) (node p1224 p1224)) (node p1224 p1224) := c6_intro (node (node p1224 p1224) p1225) p1223 p1224
        rw [op_c6 hn66 hn67 hn68 hn69 hn70 hy71]
        show (node (node (node p1223 p1223) (node p1224 p1224)) (node (node p1224 p1224) p1224)) = (node (node (node p1223 p1223) (node p1224 p1224)) (node (node p1224 p1224) p1224))
        rfl
      · have hn72 : ¬ c3 (node (node (node p1223 p1223) (node p1224 p1224)) (node (node p1224 p1224) p1224)) v2 := by
          intro h
          obtain ⟨p1303, p1304, p1305, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn73 : ¬ c4 (node (node (node p1223 p1223) (node p1224 p1224)) (node (node p1224 p1224) p1224)) v2 := by
          intro h
          obtain ⟨p1306, p1307, p1308, p1309, p1310, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn74 : ¬ c5 (node (node (node p1223 p1223) (node p1224 p1224)) (node (node p1224 p1224) p1224)) v2 := by
          intro h
          obtain ⟨p1311, p1312, p1313, ea, eb⟩ := c5_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn75 : ¬ c6 (node (node (node p1223 p1223) (node p1224 p1224)) (node (node p1224 p1224) p1224)) v2 := by
          intro h
          obtain ⟨p1314, p1315, p1316, ea, eb⟩ := c6_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn76 : ¬ c7 (node (node (node p1223 p1223) (node p1224 p1224)) (node (node p1224 p1224) p1224)) v2 := by
          intro h
          obtain ⟨p1317, p1318, p1319, p1320, p1321, ea, eb⟩ := c7_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn77 : ¬ c8 (node (node (node p1223 p1223) (node p1224 p1224)) (node (node p1224 p1224) p1224)) v2 := by
          intro h
          obtain ⟨p1322, p1323, p1324, ea, eb⟩ := c8_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn78 : ¬ c9 (node (node (node p1223 p1223) (node p1224 p1224)) (node (node p1224 p1224) p1224)) v2 := by
          intro h
          obtain ⟨p1325, p1326, p1327, p1328, p1329, ea, eb⟩ := c9_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn64 hm65 hn72 hn73 hn74 hn75 hn76 hn77 hn78]
        show (node (node (node p1223 p1223) (node p1224 p1224)) (node (node p1224 p1224) p1224)) = (op (node (node (node (node (node p1224 p1224) p1225) (node (node p1224 p1224) p1225)) (node (node (node p1223 p1223) (node p1224 p1224)) (node (node p1224 p1224) p1224))) (node p1224 p1224)) (node (node (node (node p1223 p1223) (node p1224 p1224)) (node (node p1224 p1224) p1224)) v2))
        have hn79 : ¬ c1 (node (node (node (node (node p1224 p1224) p1225) (node (node p1224 p1224) p1225)) (node (node (node p1223 p1223) (node p1224 p1224)) (node (node p1224 p1224) p1224))) (node p1224 p1224)) (node (node (node (node p1223 p1223) (node p1224 p1224)) (node (node p1224 p1224) p1224)) v2) := by
          intro h
          obtain ⟨p1330, p1331, p1332, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn80 : ¬ c2 (node (node (node (node (node p1224 p1224) p1225) (node (node p1224 p1224) p1225)) (node (node (node p1223 p1223) (node p1224 p1224)) (node (node p1224 p1224) p1224))) (node p1224 p1224)) (node (node (node (node p1223 p1223) (node p1224 p1224)) (node (node p1224 p1224) p1224)) v2) := by
          intro h
          obtain ⟨p1333, p1334, p1335, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn81 : ¬ c3 (node (node (node (node (node p1224 p1224) p1225) (node (node p1224 p1224) p1225)) (node (node (node p1223 p1223) (node p1224 p1224)) (node (node p1224 p1224) p1224))) (node p1224 p1224)) (node (node (node (node p1223 p1223) (node p1224 p1224)) (node (node p1224 p1224) p1224)) v2) := by
          intro h
          obtain ⟨p1336, p1337, p1338, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hy82 : c4 (node (node (node (node (node p1224 p1224) p1225) (node (node p1224 p1224) p1225)) (node (node (node p1223 p1223) (node p1224 p1224)) (node (node p1224 p1224) p1224))) (node p1224 p1224)) (node (node (node (node p1223 p1223) (node p1224 p1224)) (node (node p1224 p1224) p1224)) v2) := c4_intro (node (node p1224 p1224) p1225) p1223 (node p1224 p1224) (node (node p1224 p1224) p1224) v2
        rw [op_c4 hn79 hn80 hn81 hy82]
        show (node (node (node p1223 p1223) (node p1224 p1224)) (node (node p1224 p1224) p1224)) = (node (node (node p1223 p1223) (node p1224 p1224)) (node (node p1224 p1224) p1224))
        rfl
    · by_cases hm83 : c3 v0 v1
      · obtain ⟨p1344, p1345, p1346, ea83, eb83⟩ := c3_elim hm83
        have e83_0 : (node (node (node p1344 p1344) (node (node (node p1345 p1345) v1) (node v1 p1345))) v1) = v0 := by grind
        subst e83_0
        have e83_1 : v1 = p1346 := by grind
        subst e83_1
        rw [op_c3 hm19 hm54 hm83]
        show (node (node (node p1344 p1344) (node (node (node p1345 p1345) v1) (node v1 p1345))) v1) = (op (op (node (node v1 v1) (node (node (node p1344 p1344) (node (node (node p1345 p1345) v1) (node v1 p1345))) v1)) (node (node (node p1345 p1345) v1) (node v1 p1345))) (op (node (node (node p1344 p1344) (node (node (node p1345 p1345) v1) (node v1 p1345))) v1) v2))
        have hn84 : ¬ c1 (node (node v1 v1) (node (node (node p1344 p1344) (node (node (node p1345 p1345) v1) (node v1 p1345))) v1)) (node (node (node p1345 p1345) v1) (node v1 p1345)) := by
          intro h
          obtain ⟨p1356, p1357, p1358, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn85 : ¬ c2 (node (node v1 v1) (node (node (node p1344 p1344) (node (node (node p1345 p1345) v1) (node v1 p1345))) v1)) (node (node (node p1345 p1345) v1) (node v1 p1345)) := by
          intro h
          obtain ⟨p1359, p1360, p1361, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn86 : ¬ c3 (node (node v1 v1) (node (node (node p1344 p1344) (node (node (node p1345 p1345) v1) (node v1 p1345))) v1)) (node (node (node p1345 p1345) v1) (node v1 p1345)) := by
          intro h
          obtain ⟨p1362, p1363, p1364, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn87 : ¬ c4 (node (node v1 v1) (node (node (node p1344 p1344) (node (node (node p1345 p1345) v1) (node v1 p1345))) v1)) (node (node (node p1345 p1345) v1) (node v1 p1345)) := by
          intro h
          obtain ⟨p1365, p1366, p1367, p1368, p1369, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn88 : ¬ c5 (node (node v1 v1) (node (node (node p1344 p1344) (node (node (node p1345 p1345) v1) (node v1 p1345))) v1)) (node (node (node p1345 p1345) v1) (node v1 p1345)) := by
          intro h
          obtain ⟨p1370, p1371, p1372, ea, eb⟩ := c5_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn89 : ¬ c6 (node (node v1 v1) (node (node (node p1344 p1344) (node (node (node p1345 p1345) v1) (node v1 p1345))) v1)) (node (node (node p1345 p1345) v1) (node v1 p1345)) := by
          intro h
          obtain ⟨p1373, p1374, p1375, ea, eb⟩ := c6_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn90 : ¬ c7 (node (node v1 v1) (node (node (node p1344 p1344) (node (node (node p1345 p1345) v1) (node v1 p1345))) v1)) (node (node (node p1345 p1345) v1) (node v1 p1345)) := by
          intro h
          obtain ⟨p1376, p1377, p1378, p1379, p1380, ea, eb⟩ := c7_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn91 : ¬ c8 (node (node v1 v1) (node (node (node p1344 p1344) (node (node (node p1345 p1345) v1) (node v1 p1345))) v1)) (node (node (node p1345 p1345) v1) (node v1 p1345)) := by
          intro h
          obtain ⟨p1381, p1382, p1383, ea, eb⟩ := c8_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn92 : ¬ c9 (node (node v1 v1) (node (node (node p1344 p1344) (node (node (node p1345 p1345) v1) (node v1 p1345))) v1)) (node (node (node p1345 p1345) v1) (node v1 p1345)) := by
          intro h
          obtain ⟨p1384, p1385, p1386, p1387, p1388, ea, eb⟩ := c9_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn84 hn85 hn86 hn87 hn88 hn89 hn90 hn91 hn92]
        show (node (node (node p1344 p1344) (node (node (node p1345 p1345) v1) (node v1 p1345))) v1) = (op (node (node (node v1 v1) (node (node (node p1344 p1344) (node (node (node p1345 p1345) v1) (node v1 p1345))) v1)) (node (node (node p1345 p1345) v1) (node v1 p1345))) (op (node (node (node p1344 p1344) (node (node (node p1345 p1345) v1) (node v1 p1345))) v1) v2))
        have hn93 : ¬ c1 (node (node (node p1344 p1344) (node (node (node p1345 p1345) v1) (node v1 p1345))) v1) v2 := by
          intro h
          obtain ⟨p1389, p1390, p1391, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn94 : ¬ c2 (node (node (node p1344 p1344) (node (node (node p1345 p1345) v1) (node v1 p1345))) v1) v2 := by
          intro h
          obtain ⟨p1392, p1393, p1394, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        by_cases hm95 : c3 (node (node (node p1344 p1344) (node (node (node p1345 p1345) v1) (node v1 p1345))) v1) v2
        · obtain ⟨p1395, p1396, p1397, ea95, eb95⟩ := c3_elim hm95
          have e95_0 : v1 = v2 := by grind
          subst e95_0
          have e95_1 : p1344 = p1395 := by grind
          subst e95_1
          have e95_2 : p1345 = p1396 := by grind
          subst e95_2
          have e95_3 : v1 = p1397 := by grind
          subst e95_3
          rw [op_c3 hn93 hn94 hm95]
          show (node (node (node p1344 p1344) (node (node (node p1345 p1345) v1) (node v1 p1345))) v1) = (op (node (node (node v1 v1) (node (node (node p1344 p1344) (node (node (node p1345 p1345) v1) (node v1 p1345))) v1)) (node (node (node p1345 p1345) v1) (node v1 p1345))) (node (node (node p1345 p1345) v1) (node v1 p1345)))
          have hn96 : ¬ c1 (node (node (node v1 v1) (node (node (node p1344 p1344) (node (node (node p1345 p1345) v1) (node v1 p1345))) v1)) (node (node (node p1345 p1345) v1) (node v1 p1345))) (node (node (node p1345 p1345) v1) (node v1 p1345)) := by
            intro h
            obtain ⟨p1407, p1408, p1409, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn97 : ¬ c2 (node (node (node v1 v1) (node (node (node p1344 p1344) (node (node (node p1345 p1345) v1) (node v1 p1345))) v1)) (node (node (node p1345 p1345) v1) (node v1 p1345))) (node (node (node p1345 p1345) v1) (node v1 p1345)) := by
            intro h
            obtain ⟨p1410, p1411, p1412, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn98 : ¬ c3 (node (node (node v1 v1) (node (node (node p1344 p1344) (node (node (node p1345 p1345) v1) (node v1 p1345))) v1)) (node (node (node p1345 p1345) v1) (node v1 p1345))) (node (node (node p1345 p1345) v1) (node v1 p1345)) := by
            intro h
            obtain ⟨p1413, p1414, p1415, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn99 : ¬ c4 (node (node (node v1 v1) (node (node (node p1344 p1344) (node (node (node p1345 p1345) v1) (node v1 p1345))) v1)) (node (node (node p1345 p1345) v1) (node v1 p1345))) (node (node (node p1345 p1345) v1) (node v1 p1345)) := by
            intro h
            obtain ⟨p1416, p1417, p1418, p1419, p1420, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn100 : ¬ c5 (node (node (node v1 v1) (node (node (node p1344 p1344) (node (node (node p1345 p1345) v1) (node v1 p1345))) v1)) (node (node (node p1345 p1345) v1) (node v1 p1345))) (node (node (node p1345 p1345) v1) (node v1 p1345)) := by
            intro h
            obtain ⟨p1421, p1422, p1423, ea, eb⟩ := c5_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn101 : ¬ c6 (node (node (node v1 v1) (node (node (node p1344 p1344) (node (node (node p1345 p1345) v1) (node v1 p1345))) v1)) (node (node (node p1345 p1345) v1) (node v1 p1345))) (node (node (node p1345 p1345) v1) (node v1 p1345)) := by
            intro h
            obtain ⟨p1424, p1425, p1426, ea, eb⟩ := c6_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hy102 : c7 (node (node (node v1 v1) (node (node (node p1344 p1344) (node (node (node p1345 p1345) v1) (node v1 p1345))) v1)) (node (node (node p1345 p1345) v1) (node v1 p1345))) (node (node (node p1345 p1345) v1) (node v1 p1345)) := c7_intro v1 p1344 p1345 v1 (node v1 p1345)
          rw [op_c7 hn96 hn97 hn98 hn99 hn100 hn101 hy102]
          show (node (node (node p1344 p1344) (node (node (node p1345 p1345) v1) (node v1 p1345))) v1) = (node (node (node p1344 p1344) (node (node (node p1345 p1345) v1) (node v1 p1345))) v1)
          rfl
        · by_cases hm103 : c4 (node (node (node p1344 p1344) (node (node (node p1345 p1345) v1) (node v1 p1345))) v1) v2
          · obtain ⟨p1432, p1433, p1434, p1435, p1436, ea103, eb103⟩ := c4_elim hm103
            have e103_0 : (node (node (node (node p1345 p1345) v1) (node v1 p1345)) p1436) = v2 := by grind
            subst e103_0
            have e103_1 : p1344 = p1432 := by grind
            subst e103_1
            have e103_2 : p1345 = p1433 := by grind
            subst e103_2
            have e103_3 : v1 = p1434 := by grind
            subst e103_3
            have e103_4 : (node v1 p1345) = p1435 := by grind
            subst e103_4
            rw [op_c4 hn93 hn94 hm95 hm103]
            show (node (node (node p1344 p1344) (node (node (node p1345 p1345) v1) (node v1 p1345))) v1) = (op (node (node (node v1 v1) (node (node (node p1344 p1344) (node (node (node p1345 p1345) v1) (node v1 p1345))) v1)) (node (node (node p1345 p1345) v1) (node v1 p1345))) (node (node (node p1345 p1345) v1) (node v1 p1345)))
            have hn104 : ¬ c1 (node (node (node v1 v1) (node (node (node p1344 p1344) (node (node (node p1345 p1345) v1) (node v1 p1345))) v1)) (node (node (node p1345 p1345) v1) (node v1 p1345))) (node (node (node p1345 p1345) v1) (node v1 p1345)) := by
              intro h
              obtain ⟨p1451, p1452, p1453, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn105 : ¬ c2 (node (node (node v1 v1) (node (node (node p1344 p1344) (node (node (node p1345 p1345) v1) (node v1 p1345))) v1)) (node (node (node p1345 p1345) v1) (node v1 p1345))) (node (node (node p1345 p1345) v1) (node v1 p1345)) := by
              intro h
              obtain ⟨p1454, p1455, p1456, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn106 : ¬ c3 (node (node (node v1 v1) (node (node (node p1344 p1344) (node (node (node p1345 p1345) v1) (node v1 p1345))) v1)) (node (node (node p1345 p1345) v1) (node v1 p1345))) (node (node (node p1345 p1345) v1) (node v1 p1345)) := by
              intro h
              obtain ⟨p1457, p1458, p1459, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn107 : ¬ c4 (node (node (node v1 v1) (node (node (node p1344 p1344) (node (node (node p1345 p1345) v1) (node v1 p1345))) v1)) (node (node (node p1345 p1345) v1) (node v1 p1345))) (node (node (node p1345 p1345) v1) (node v1 p1345)) := by
              intro h
              obtain ⟨p1460, p1461, p1462, p1463, p1464, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn108 : ¬ c5 (node (node (node v1 v1) (node (node (node p1344 p1344) (node (node (node p1345 p1345) v1) (node v1 p1345))) v1)) (node (node (node p1345 p1345) v1) (node v1 p1345))) (node (node (node p1345 p1345) v1) (node v1 p1345)) := by
              intro h
              obtain ⟨p1465, p1466, p1467, ea, eb⟩ := c5_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn109 : ¬ c6 (node (node (node v1 v1) (node (node (node p1344 p1344) (node (node (node p1345 p1345) v1) (node v1 p1345))) v1)) (node (node (node p1345 p1345) v1) (node v1 p1345))) (node (node (node p1345 p1345) v1) (node v1 p1345)) := by
              intro h
              obtain ⟨p1468, p1469, p1470, ea, eb⟩ := c6_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hy110 : c7 (node (node (node v1 v1) (node (node (node p1344 p1344) (node (node (node p1345 p1345) v1) (node v1 p1345))) v1)) (node (node (node p1345 p1345) v1) (node v1 p1345))) (node (node (node p1345 p1345) v1) (node v1 p1345)) := c7_intro v1 p1344 p1345 v1 (node v1 p1345)
            rw [op_c7 hn104 hn105 hn106 hn107 hn108 hn109 hy110]
            show (node (node (node p1344 p1344) (node (node (node p1345 p1345) v1) (node v1 p1345))) v1) = (node (node (node p1344 p1344) (node (node (node p1345 p1345) v1) (node v1 p1345))) v1)
            rfl
          · have hn111 : ¬ c5 (node (node (node p1344 p1344) (node (node (node p1345 p1345) v1) (node v1 p1345))) v1) v2 := by
              intro h
              obtain ⟨p1476, p1477, p1478, ea, eb⟩ := c5_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn112 : ¬ c6 (node (node (node p1344 p1344) (node (node (node p1345 p1345) v1) (node v1 p1345))) v1) v2 := by
              intro h
              obtain ⟨p1479, p1480, p1481, ea, eb⟩ := c6_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              have w := c3_intro p1344 p1345 (node p1345 p1345)
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn113 : ¬ c7 (node (node (node p1344 p1344) (node (node (node p1345 p1345) v1) (node v1 p1345))) v1) v2 := by
              intro h
              obtain ⟨p1491, p1492, p1493, p1494, p1495, ea, eb⟩ := c7_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn114 : ¬ c8 (node (node (node p1344 p1344) (node (node (node p1345 p1345) v1) (node v1 p1345))) v1) v2 := by
              intro h
              obtain ⟨p1496, p1497, p1498, ea, eb⟩ := c8_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn115 : ¬ c9 (node (node (node p1344 p1344) (node (node (node p1345 p1345) v1) (node v1 p1345))) v1) v2 := by
              intro h
              obtain ⟨p1499, p1500, p1501, p1502, p1503, ea, eb⟩ := c9_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn93 hn94 hm95 hm103 hn111 hn112 hn113 hn114 hn115]
            show (node (node (node p1344 p1344) (node (node (node p1345 p1345) v1) (node v1 p1345))) v1) = (op (node (node (node v1 v1) (node (node (node p1344 p1344) (node (node (node p1345 p1345) v1) (node v1 p1345))) v1)) (node (node (node p1345 p1345) v1) (node v1 p1345))) (node (node (node (node p1344 p1344) (node (node (node p1345 p1345) v1) (node v1 p1345))) v1) v2))
            have hn116 : ¬ c1 (node (node (node v1 v1) (node (node (node p1344 p1344) (node (node (node p1345 p1345) v1) (node v1 p1345))) v1)) (node (node (node p1345 p1345) v1) (node v1 p1345))) (node (node (node (node p1344 p1344) (node (node (node p1345 p1345) v1) (node v1 p1345))) v1) v2) := by
              intro h
              obtain ⟨p1504, p1505, p1506, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn117 : ¬ c2 (node (node (node v1 v1) (node (node (node p1344 p1344) (node (node (node p1345 p1345) v1) (node v1 p1345))) v1)) (node (node (node p1345 p1345) v1) (node v1 p1345))) (node (node (node (node p1344 p1344) (node (node (node p1345 p1345) v1) (node v1 p1345))) v1) v2) := by
              intro h
              obtain ⟨p1507, p1508, p1509, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn118 : ¬ c3 (node (node (node v1 v1) (node (node (node p1344 p1344) (node (node (node p1345 p1345) v1) (node v1 p1345))) v1)) (node (node (node p1345 p1345) v1) (node v1 p1345))) (node (node (node (node p1344 p1344) (node (node (node p1345 p1345) v1) (node v1 p1345))) v1) v2) := by
              intro h
              obtain ⟨p1510, p1511, p1512, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hy119 : c4 (node (node (node v1 v1) (node (node (node p1344 p1344) (node (node (node p1345 p1345) v1) (node v1 p1345))) v1)) (node (node (node p1345 p1345) v1) (node v1 p1345))) (node (node (node (node p1344 p1344) (node (node (node p1345 p1345) v1) (node v1 p1345))) v1) v2) := c4_intro v1 p1344 (node (node (node p1345 p1345) v1) (node v1 p1345)) v1 v2
            rw [op_c4 hn116 hn117 hn118 hy119]
            show (node (node (node p1344 p1344) (node (node (node p1345 p1345) v1) (node v1 p1345))) v1) = (node (node (node p1344 p1344) (node (node (node p1345 p1345) v1) (node v1 p1345))) v1)
            rfl
      · by_cases hm120 : c4 v0 v1
        · obtain ⟨p1518, p1519, p1520, p1521, p1522, ea120, eb120⟩ := c4_elim hm120
          have e120_0 : (node (node (node p1518 p1518) (node (node (node p1519 p1519) p1520) p1521)) p1520) = v0 := by grind
          subst e120_0
          have e120_1 : (node (node (node (node p1519 p1519) p1520) p1521) p1522) = v1 := by grind
          subst e120_1
          rw [op_c4 hm19 hm54 hm83 hm120]
          show (node (node (node p1518 p1518) (node (node (node p1519 p1519) p1520) p1521)) p1520) = (op (op (node (node (node (node (node (node p1519 p1519) p1520) p1521) p1522) (node (node (node (node p1519 p1519) p1520) p1521) p1522)) (node (node (node p1518 p1518) (node (node (node p1519 p1519) p1520) p1521)) p1520)) (node (node (node p1519 p1519) p1520) p1521)) (op (node (node (node p1518 p1518) (node (node (node p1519 p1519) p1520) p1521)) p1520) v2))
          have hn121 : ¬ c1 (node (node (node (node (node (node p1519 p1519) p1520) p1521) p1522) (node (node (node (node p1519 p1519) p1520) p1521) p1522)) (node (node (node p1518 p1518) (node (node (node p1519 p1519) p1520) p1521)) p1520)) (node (node (node p1519 p1519) p1520) p1521) := by
            intro h
            obtain ⟨p1537, p1538, p1539, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn122 : ¬ c2 (node (node (node (node (node (node p1519 p1519) p1520) p1521) p1522) (node (node (node (node p1519 p1519) p1520) p1521) p1522)) (node (node (node p1518 p1518) (node (node (node p1519 p1519) p1520) p1521)) p1520)) (node (node (node p1519 p1519) p1520) p1521) := by
            intro h
            obtain ⟨p1540, p1541, p1542, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn123 : ¬ c3 (node (node (node (node (node (node p1519 p1519) p1520) p1521) p1522) (node (node (node (node p1519 p1519) p1520) p1521) p1522)) (node (node (node p1518 p1518) (node (node (node p1519 p1519) p1520) p1521)) p1520)) (node (node (node p1519 p1519) p1520) p1521) := by
            intro h
            obtain ⟨p1543, p1544, p1545, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn124 : ¬ c4 (node (node (node (node (node (node p1519 p1519) p1520) p1521) p1522) (node (node (node (node p1519 p1519) p1520) p1521) p1522)) (node (node (node p1518 p1518) (node (node (node p1519 p1519) p1520) p1521)) p1520)) (node (node (node p1519 p1519) p1520) p1521) := by
            intro h
            obtain ⟨p1546, p1547, p1548, p1549, p1550, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn125 : ¬ c5 (node (node (node (node (node (node p1519 p1519) p1520) p1521) p1522) (node (node (node (node p1519 p1519) p1520) p1521) p1522)) (node (node (node p1518 p1518) (node (node (node p1519 p1519) p1520) p1521)) p1520)) (node (node (node p1519 p1519) p1520) p1521) := by
            intro h
            obtain ⟨p1551, p1552, p1553, ea, eb⟩ := c5_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn126 : ¬ c6 (node (node (node (node (node (node p1519 p1519) p1520) p1521) p1522) (node (node (node (node p1519 p1519) p1520) p1521) p1522)) (node (node (node p1518 p1518) (node (node (node p1519 p1519) p1520) p1521)) p1520)) (node (node (node p1519 p1519) p1520) p1521) := by
            intro h
            obtain ⟨p1554, p1555, p1556, ea, eb⟩ := c6_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn127 : ¬ c7 (node (node (node (node (node (node p1519 p1519) p1520) p1521) p1522) (node (node (node (node p1519 p1519) p1520) p1521) p1522)) (node (node (node p1518 p1518) (node (node (node p1519 p1519) p1520) p1521)) p1520)) (node (node (node p1519 p1519) p1520) p1521) := by
            intro h
            obtain ⟨p1557, p1558, p1559, p1560, p1561, ea, eb⟩ := c7_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn128 : ¬ c8 (node (node (node (node (node (node p1519 p1519) p1520) p1521) p1522) (node (node (node (node p1519 p1519) p1520) p1521) p1522)) (node (node (node p1518 p1518) (node (node (node p1519 p1519) p1520) p1521)) p1520)) (node (node (node p1519 p1519) p1520) p1521) := by
            intro h
            obtain ⟨p1562, p1563, p1564, ea, eb⟩ := c8_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn129 : ¬ c9 (node (node (node (node (node (node p1519 p1519) p1520) p1521) p1522) (node (node (node (node p1519 p1519) p1520) p1521) p1522)) (node (node (node p1518 p1518) (node (node (node p1519 p1519) p1520) p1521)) p1520)) (node (node (node p1519 p1519) p1520) p1521) := by
            intro h
            obtain ⟨p1565, p1566, p1567, p1568, p1569, ea, eb⟩ := c9_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn121 hn122 hn123 hn124 hn125 hn126 hn127 hn128 hn129]
          show (node (node (node p1518 p1518) (node (node (node p1519 p1519) p1520) p1521)) p1520) = (op (node (node (node (node (node (node (node p1519 p1519) p1520) p1521) p1522) (node (node (node (node p1519 p1519) p1520) p1521) p1522)) (node (node (node p1518 p1518) (node (node (node p1519 p1519) p1520) p1521)) p1520)) (node (node (node p1519 p1519) p1520) p1521)) (op (node (node (node p1518 p1518) (node (node (node p1519 p1519) p1520) p1521)) p1520) v2))
          have hn130 : ¬ c1 (node (node (node p1518 p1518) (node (node (node p1519 p1519) p1520) p1521)) p1520) v2 := by
            intro h
            obtain ⟨p1570, p1571, p1572, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn131 : ¬ c2 (node (node (node p1518 p1518) (node (node (node p1519 p1519) p1520) p1521)) p1520) v2 := by
            intro h
            obtain ⟨p1573, p1574, p1575, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          by_cases hm132 : c3 (node (node (node p1518 p1518) (node (node (node p1519 p1519) p1520) p1521)) p1520) v2
          · obtain ⟨p1576, p1577, p1578, ea132, eb132⟩ := c3_elim hm132
            have e132_0 : p1520 = v2 := by grind
            subst e132_0
            have e132_1 : (node p1520 p1519) = p1521 := by grind
            subst e132_1
            have e132_2 : p1518 = p1576 := by grind
            subst e132_2
            have e132_3 : p1519 = p1577 := by grind
            subst e132_3
            have e132_4 : p1520 = p1578 := by grind
            subst e132_4
            rw [op_c3 hn130 hn131 hm132]
            show (node (node (node p1518 p1518) (node (node (node p1519 p1519) p1520) (node p1520 p1519))) p1520) = (op (node (node (node (node (node (node (node p1519 p1519) p1520) (node p1520 p1519)) p1522) (node (node (node (node p1519 p1519) p1520) (node p1520 p1519)) p1522)) (node (node (node p1518 p1518) (node (node (node p1519 p1519) p1520) (node p1520 p1519))) p1520)) (node (node (node p1519 p1519) p1520) (node p1520 p1519))) (node (node (node p1519 p1519) p1520) (node p1520 p1519)))
            have hn133 : ¬ c1 (node (node (node (node (node (node (node p1519 p1519) p1520) (node p1520 p1519)) p1522) (node (node (node (node p1519 p1519) p1520) (node p1520 p1519)) p1522)) (node (node (node p1518 p1518) (node (node (node p1519 p1519) p1520) (node p1520 p1519))) p1520)) (node (node (node p1519 p1519) p1520) (node p1520 p1519))) (node (node (node p1519 p1519) p1520) (node p1520 p1519)) := by
              intro h
              obtain ⟨p1591, p1592, p1593, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn134 : ¬ c2 (node (node (node (node (node (node (node p1519 p1519) p1520) (node p1520 p1519)) p1522) (node (node (node (node p1519 p1519) p1520) (node p1520 p1519)) p1522)) (node (node (node p1518 p1518) (node (node (node p1519 p1519) p1520) (node p1520 p1519))) p1520)) (node (node (node p1519 p1519) p1520) (node p1520 p1519))) (node (node (node p1519 p1519) p1520) (node p1520 p1519)) := by
              intro h
              obtain ⟨p1594, p1595, p1596, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn135 : ¬ c3 (node (node (node (node (node (node (node p1519 p1519) p1520) (node p1520 p1519)) p1522) (node (node (node (node p1519 p1519) p1520) (node p1520 p1519)) p1522)) (node (node (node p1518 p1518) (node (node (node p1519 p1519) p1520) (node p1520 p1519))) p1520)) (node (node (node p1519 p1519) p1520) (node p1520 p1519))) (node (node (node p1519 p1519) p1520) (node p1520 p1519)) := by
              intro h
              obtain ⟨p1597, p1598, p1599, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn136 : ¬ c4 (node (node (node (node (node (node (node p1519 p1519) p1520) (node p1520 p1519)) p1522) (node (node (node (node p1519 p1519) p1520) (node p1520 p1519)) p1522)) (node (node (node p1518 p1518) (node (node (node p1519 p1519) p1520) (node p1520 p1519))) p1520)) (node (node (node p1519 p1519) p1520) (node p1520 p1519))) (node (node (node p1519 p1519) p1520) (node p1520 p1519)) := by
              intro h
              obtain ⟨p1600, p1601, p1602, p1603, p1604, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn137 : ¬ c5 (node (node (node (node (node (node (node p1519 p1519) p1520) (node p1520 p1519)) p1522) (node (node (node (node p1519 p1519) p1520) (node p1520 p1519)) p1522)) (node (node (node p1518 p1518) (node (node (node p1519 p1519) p1520) (node p1520 p1519))) p1520)) (node (node (node p1519 p1519) p1520) (node p1520 p1519))) (node (node (node p1519 p1519) p1520) (node p1520 p1519)) := by
              intro h
              obtain ⟨p1605, p1606, p1607, ea, eb⟩ := c5_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn138 : ¬ c6 (node (node (node (node (node (node (node p1519 p1519) p1520) (node p1520 p1519)) p1522) (node (node (node (node p1519 p1519) p1520) (node p1520 p1519)) p1522)) (node (node (node p1518 p1518) (node (node (node p1519 p1519) p1520) (node p1520 p1519))) p1520)) (node (node (node p1519 p1519) p1520) (node p1520 p1519))) (node (node (node p1519 p1519) p1520) (node p1520 p1519)) := by
              intro h
              obtain ⟨p1608, p1609, p1610, ea, eb⟩ := c6_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hy139 : c7 (node (node (node (node (node (node (node p1519 p1519) p1520) (node p1520 p1519)) p1522) (node (node (node (node p1519 p1519) p1520) (node p1520 p1519)) p1522)) (node (node (node p1518 p1518) (node (node (node p1519 p1519) p1520) (node p1520 p1519))) p1520)) (node (node (node p1519 p1519) p1520) (node p1520 p1519))) (node (node (node p1519 p1519) p1520) (node p1520 p1519)) := c7_intro (node (node (node (node p1519 p1519) p1520) (node p1520 p1519)) p1522) p1518 p1519 p1520 (node p1520 p1519)
            rw [op_c7 hn133 hn134 hn135 hn136 hn137 hn138 hy139]
            show (node (node (node p1518 p1518) (node (node (node p1519 p1519) p1520) (node p1520 p1519))) p1520) = (node (node (node p1518 p1518) (node (node (node p1519 p1519) p1520) (node p1520 p1519))) p1520)
            rfl
          · by_cases hm140 : c4 (node (node (node p1518 p1518) (node (node (node p1519 p1519) p1520) p1521)) p1520) v2
            · obtain ⟨p1616, p1617, p1618, p1619, p1620, ea140, eb140⟩ := c4_elim hm140
              have e140_0 : (node (node (node (node p1519 p1519) p1520) p1521) p1620) = v2 := by grind
              subst e140_0
              have e140_1 : p1518 = p1616 := by grind
              subst e140_1
              have e140_2 : p1519 = p1617 := by grind
              subst e140_2
              have e140_3 : p1520 = p1618 := by grind
              subst e140_3
              have e140_4 : p1521 = p1619 := by grind
              subst e140_4
              rw [op_c4 hn130 hn131 hm132 hm140]
              show (node (node (node p1518 p1518) (node (node (node p1519 p1519) p1520) p1521)) p1520) = (op (node (node (node (node (node (node (node p1519 p1519) p1520) p1521) p1522) (node (node (node (node p1519 p1519) p1520) p1521) p1522)) (node (node (node p1518 p1518) (node (node (node p1519 p1519) p1520) p1521)) p1520)) (node (node (node p1519 p1519) p1520) p1521)) (node (node (node p1519 p1519) p1520) p1521))
              have hn141 : ¬ c1 (node (node (node (node (node (node (node p1519 p1519) p1520) p1521) p1522) (node (node (node (node p1519 p1519) p1520) p1521) p1522)) (node (node (node p1518 p1518) (node (node (node p1519 p1519) p1520) p1521)) p1520)) (node (node (node p1519 p1519) p1520) p1521)) (node (node (node p1519 p1519) p1520) p1521) := by
                intro h
                obtain ⟨p1638, p1639, p1640, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn142 : ¬ c2 (node (node (node (node (node (node (node p1519 p1519) p1520) p1521) p1522) (node (node (node (node p1519 p1519) p1520) p1521) p1522)) (node (node (node p1518 p1518) (node (node (node p1519 p1519) p1520) p1521)) p1520)) (node (node (node p1519 p1519) p1520) p1521)) (node (node (node p1519 p1519) p1520) p1521) := by
                intro h
                obtain ⟨p1641, p1642, p1643, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn143 : ¬ c3 (node (node (node (node (node (node (node p1519 p1519) p1520) p1521) p1522) (node (node (node (node p1519 p1519) p1520) p1521) p1522)) (node (node (node p1518 p1518) (node (node (node p1519 p1519) p1520) p1521)) p1520)) (node (node (node p1519 p1519) p1520) p1521)) (node (node (node p1519 p1519) p1520) p1521) := by
                intro h
                obtain ⟨p1644, p1645, p1646, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn144 : ¬ c4 (node (node (node (node (node (node (node p1519 p1519) p1520) p1521) p1522) (node (node (node (node p1519 p1519) p1520) p1521) p1522)) (node (node (node p1518 p1518) (node (node (node p1519 p1519) p1520) p1521)) p1520)) (node (node (node p1519 p1519) p1520) p1521)) (node (node (node p1519 p1519) p1520) p1521) := by
                intro h
                obtain ⟨p1647, p1648, p1649, p1650, p1651, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn145 : ¬ c5 (node (node (node (node (node (node (node p1519 p1519) p1520) p1521) p1522) (node (node (node (node p1519 p1519) p1520) p1521) p1522)) (node (node (node p1518 p1518) (node (node (node p1519 p1519) p1520) p1521)) p1520)) (node (node (node p1519 p1519) p1520) p1521)) (node (node (node p1519 p1519) p1520) p1521) := by
                intro h
                obtain ⟨p1652, p1653, p1654, ea, eb⟩ := c5_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn146 : ¬ c6 (node (node (node (node (node (node (node p1519 p1519) p1520) p1521) p1522) (node (node (node (node p1519 p1519) p1520) p1521) p1522)) (node (node (node p1518 p1518) (node (node (node p1519 p1519) p1520) p1521)) p1520)) (node (node (node p1519 p1519) p1520) p1521)) (node (node (node p1519 p1519) p1520) p1521) := by
                intro h
                obtain ⟨p1655, p1656, p1657, ea, eb⟩ := c6_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hy147 : c7 (node (node (node (node (node (node (node p1519 p1519) p1520) p1521) p1522) (node (node (node (node p1519 p1519) p1520) p1521) p1522)) (node (node (node p1518 p1518) (node (node (node p1519 p1519) p1520) p1521)) p1520)) (node (node (node p1519 p1519) p1520) p1521)) (node (node (node p1519 p1519) p1520) p1521) := c7_intro (node (node (node (node p1519 p1519) p1520) p1521) p1522) p1518 p1519 p1520 p1521
              rw [op_c7 hn141 hn142 hn143 hn144 hn145 hn146 hy147]
              show (node (node (node p1518 p1518) (node (node (node p1519 p1519) p1520) p1521)) p1520) = (node (node (node p1518 p1518) (node (node (node p1519 p1519) p1520) p1521)) p1520)
              rfl
            · have hn148 : ¬ c5 (node (node (node p1518 p1518) (node (node (node p1519 p1519) p1520) p1521)) p1520) v2 := by
                intro h
                obtain ⟨p1663, p1664, p1665, ea, eb⟩ := c5_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              by_cases hm149 : c6 (node (node (node p1518 p1518) (node (node (node p1519 p1519) p1520) p1521)) p1520) v2
              · obtain ⟨p1666, p1667, p1668, ea149, eb149⟩ := c6_elim hm149
                have e149_0 : (node p1668 p1668) = v2 := by grind
                subst e149_0
                have e149_1 : (node p1668 p1668) = p1520 := by grind
                subst e149_1
                have e149_2 : (node (node p1668 p1668) p1668) = p1521 := by grind
                subst e149_2
                have e149_3 : p1518 = p1666 := by grind
                subst e149_3
                have e149_4 : p1519 = p1667 := by grind
                subst e149_4
                rw [op_c6 hn130 hn131 hm132 hm140 hn148 hm149]
                show (node (node (node p1518 p1518) (node (node (node p1519 p1519) (node p1668 p1668)) (node (node p1668 p1668) p1668))) (node p1668 p1668)) = (op (node (node (node (node (node (node (node p1519 p1519) (node p1668 p1668)) (node (node p1668 p1668) p1668)) p1522) (node (node (node (node p1519 p1519) (node p1668 p1668)) (node (node p1668 p1668) p1668)) p1522)) (node (node (node p1518 p1518) (node (node (node p1519 p1519) (node p1668 p1668)) (node (node p1668 p1668) p1668))) (node p1668 p1668))) (node (node (node p1519 p1519) (node p1668 p1668)) (node (node p1668 p1668) p1668))) (node (node (node p1519 p1519) (node p1668 p1668)) (node (node p1668 p1668) p1668)))
                have hn150 : ¬ c1 (node (node (node (node (node (node (node p1519 p1519) (node p1668 p1668)) (node (node p1668 p1668) p1668)) p1522) (node (node (node (node p1519 p1519) (node p1668 p1668)) (node (node p1668 p1668) p1668)) p1522)) (node (node (node p1518 p1518) (node (node (node p1519 p1519) (node p1668 p1668)) (node (node p1668 p1668) p1668))) (node p1668 p1668))) (node (node (node p1519 p1519) (node p1668 p1668)) (node (node p1668 p1668) p1668))) (node (node (node p1519 p1519) (node p1668 p1668)) (node (node p1668 p1668) p1668)) := by
                  intro h
                  obtain ⟨p1689, p1690, p1691, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn151 : ¬ c2 (node (node (node (node (node (node (node p1519 p1519) (node p1668 p1668)) (node (node p1668 p1668) p1668)) p1522) (node (node (node (node p1519 p1519) (node p1668 p1668)) (node (node p1668 p1668) p1668)) p1522)) (node (node (node p1518 p1518) (node (node (node p1519 p1519) (node p1668 p1668)) (node (node p1668 p1668) p1668))) (node p1668 p1668))) (node (node (node p1519 p1519) (node p1668 p1668)) (node (node p1668 p1668) p1668))) (node (node (node p1519 p1519) (node p1668 p1668)) (node (node p1668 p1668) p1668)) := by
                  intro h
                  obtain ⟨p1692, p1693, p1694, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn152 : ¬ c3 (node (node (node (node (node (node (node p1519 p1519) (node p1668 p1668)) (node (node p1668 p1668) p1668)) p1522) (node (node (node (node p1519 p1519) (node p1668 p1668)) (node (node p1668 p1668) p1668)) p1522)) (node (node (node p1518 p1518) (node (node (node p1519 p1519) (node p1668 p1668)) (node (node p1668 p1668) p1668))) (node p1668 p1668))) (node (node (node p1519 p1519) (node p1668 p1668)) (node (node p1668 p1668) p1668))) (node (node (node p1519 p1519) (node p1668 p1668)) (node (node p1668 p1668) p1668)) := by
                  intro h
                  obtain ⟨p1695, p1696, p1697, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn153 : ¬ c4 (node (node (node (node (node (node (node p1519 p1519) (node p1668 p1668)) (node (node p1668 p1668) p1668)) p1522) (node (node (node (node p1519 p1519) (node p1668 p1668)) (node (node p1668 p1668) p1668)) p1522)) (node (node (node p1518 p1518) (node (node (node p1519 p1519) (node p1668 p1668)) (node (node p1668 p1668) p1668))) (node p1668 p1668))) (node (node (node p1519 p1519) (node p1668 p1668)) (node (node p1668 p1668) p1668))) (node (node (node p1519 p1519) (node p1668 p1668)) (node (node p1668 p1668) p1668)) := by
                  intro h
                  obtain ⟨p1698, p1699, p1700, p1701, p1702, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn154 : ¬ c5 (node (node (node (node (node (node (node p1519 p1519) (node p1668 p1668)) (node (node p1668 p1668) p1668)) p1522) (node (node (node (node p1519 p1519) (node p1668 p1668)) (node (node p1668 p1668) p1668)) p1522)) (node (node (node p1518 p1518) (node (node (node p1519 p1519) (node p1668 p1668)) (node (node p1668 p1668) p1668))) (node p1668 p1668))) (node (node (node p1519 p1519) (node p1668 p1668)) (node (node p1668 p1668) p1668))) (node (node (node p1519 p1519) (node p1668 p1668)) (node (node p1668 p1668) p1668)) := by
                  intro h
                  obtain ⟨p1703, p1704, p1705, ea, eb⟩ := c5_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn155 : ¬ c6 (node (node (node (node (node (node (node p1519 p1519) (node p1668 p1668)) (node (node p1668 p1668) p1668)) p1522) (node (node (node (node p1519 p1519) (node p1668 p1668)) (node (node p1668 p1668) p1668)) p1522)) (node (node (node p1518 p1518) (node (node (node p1519 p1519) (node p1668 p1668)) (node (node p1668 p1668) p1668))) (node p1668 p1668))) (node (node (node p1519 p1519) (node p1668 p1668)) (node (node p1668 p1668) p1668))) (node (node (node p1519 p1519) (node p1668 p1668)) (node (node p1668 p1668) p1668)) := by
                  intro h
                  obtain ⟨p1706, p1707, p1708, ea, eb⟩ := c6_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hy156 : c7 (node (node (node (node (node (node (node p1519 p1519) (node p1668 p1668)) (node (node p1668 p1668) p1668)) p1522) (node (node (node (node p1519 p1519) (node p1668 p1668)) (node (node p1668 p1668) p1668)) p1522)) (node (node (node p1518 p1518) (node (node (node p1519 p1519) (node p1668 p1668)) (node (node p1668 p1668) p1668))) (node p1668 p1668))) (node (node (node p1519 p1519) (node p1668 p1668)) (node (node p1668 p1668) p1668))) (node (node (node p1519 p1519) (node p1668 p1668)) (node (node p1668 p1668) p1668)) := c7_intro (node (node (node (node p1519 p1519) (node p1668 p1668)) (node (node p1668 p1668) p1668)) p1522) p1518 p1519 (node p1668 p1668) (node (node p1668 p1668) p1668)
                rw [op_c7 hn150 hn151 hn152 hn153 hn154 hn155 hy156]
                show (node (node (node p1518 p1518) (node (node (node p1519 p1519) (node p1668 p1668)) (node (node p1668 p1668) p1668))) (node p1668 p1668)) = (node (node (node p1518 p1518) (node (node (node p1519 p1519) (node p1668 p1668)) (node (node p1668 p1668) p1668))) (node p1668 p1668))
                rfl
              · by_cases hm157 : c7 (node (node (node p1518 p1518) (node (node (node p1519 p1519) p1520) p1521)) p1520) v2
                · obtain ⟨p1714, p1715, p1716, p1717, p1718, ea157, eb157⟩ := c7_elim hm157
                  have e157_0 : (node (node (node p1716 p1716) p1521) p1718) = v2 := by grind
                  subst e157_0
                  have e157_1 : (node (node (node p1716 p1716) p1521) p1718) = p1520 := by grind
                  subst e157_1
                  have e157_2 : p1518 = p1714 := by grind
                  subst e157_2
                  have e157_3 : p1519 = p1715 := by grind
                  subst e157_3
                  have e157_4 : p1521 = p1717 := by grind
                  subst e157_4
                  rw [op_c7 hn130 hn131 hm132 hm140 hn148 hm149 hm157]
                  show (node (node (node p1518 p1518) (node (node (node p1519 p1519) (node (node (node p1716 p1716) p1521) p1718)) p1521)) (node (node (node p1716 p1716) p1521) p1718)) = (op (node (node (node (node (node (node (node p1519 p1519) (node (node (node p1716 p1716) p1521) p1718)) p1521) p1522) (node (node (node (node p1519 p1519) (node (node (node p1716 p1716) p1521) p1718)) p1521) p1522)) (node (node (node p1518 p1518) (node (node (node p1519 p1519) (node (node (node p1716 p1716) p1521) p1718)) p1521)) (node (node (node p1716 p1716) p1521) p1718))) (node (node (node p1519 p1519) (node (node (node p1716 p1716) p1521) p1718)) p1521)) (node (node (node p1519 p1519) (node (node (node p1716 p1716) p1521) p1718)) p1521))
                  have hn158 : ¬ c1 (node (node (node (node (node (node (node p1519 p1519) (node (node (node p1716 p1716) p1521) p1718)) p1521) p1522) (node (node (node (node p1519 p1519) (node (node (node p1716 p1716) p1521) p1718)) p1521) p1522)) (node (node (node p1518 p1518) (node (node (node p1519 p1519) (node (node (node p1716 p1716) p1521) p1718)) p1521)) (node (node (node p1716 p1716) p1521) p1718))) (node (node (node p1519 p1519) (node (node (node p1716 p1716) p1521) p1718)) p1521)) (node (node (node p1519 p1519) (node (node (node p1716 p1716) p1521) p1718)) p1521) := by
                    intro h
                    obtain ⟨p1744, p1745, p1746, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn159 : ¬ c2 (node (node (node (node (node (node (node p1519 p1519) (node (node (node p1716 p1716) p1521) p1718)) p1521) p1522) (node (node (node (node p1519 p1519) (node (node (node p1716 p1716) p1521) p1718)) p1521) p1522)) (node (node (node p1518 p1518) (node (node (node p1519 p1519) (node (node (node p1716 p1716) p1521) p1718)) p1521)) (node (node (node p1716 p1716) p1521) p1718))) (node (node (node p1519 p1519) (node (node (node p1716 p1716) p1521) p1718)) p1521)) (node (node (node p1519 p1519) (node (node (node p1716 p1716) p1521) p1718)) p1521) := by
                    intro h
                    obtain ⟨p1747, p1748, p1749, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn160 : ¬ c3 (node (node (node (node (node (node (node p1519 p1519) (node (node (node p1716 p1716) p1521) p1718)) p1521) p1522) (node (node (node (node p1519 p1519) (node (node (node p1716 p1716) p1521) p1718)) p1521) p1522)) (node (node (node p1518 p1518) (node (node (node p1519 p1519) (node (node (node p1716 p1716) p1521) p1718)) p1521)) (node (node (node p1716 p1716) p1521) p1718))) (node (node (node p1519 p1519) (node (node (node p1716 p1716) p1521) p1718)) p1521)) (node (node (node p1519 p1519) (node (node (node p1716 p1716) p1521) p1718)) p1521) := by
                    intro h
                    obtain ⟨p1750, p1751, p1752, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn161 : ¬ c4 (node (node (node (node (node (node (node p1519 p1519) (node (node (node p1716 p1716) p1521) p1718)) p1521) p1522) (node (node (node (node p1519 p1519) (node (node (node p1716 p1716) p1521) p1718)) p1521) p1522)) (node (node (node p1518 p1518) (node (node (node p1519 p1519) (node (node (node p1716 p1716) p1521) p1718)) p1521)) (node (node (node p1716 p1716) p1521) p1718))) (node (node (node p1519 p1519) (node (node (node p1716 p1716) p1521) p1718)) p1521)) (node (node (node p1519 p1519) (node (node (node p1716 p1716) p1521) p1718)) p1521) := by
                    intro h
                    obtain ⟨p1753, p1754, p1755, p1756, p1757, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn162 : ¬ c5 (node (node (node (node (node (node (node p1519 p1519) (node (node (node p1716 p1716) p1521) p1718)) p1521) p1522) (node (node (node (node p1519 p1519) (node (node (node p1716 p1716) p1521) p1718)) p1521) p1522)) (node (node (node p1518 p1518) (node (node (node p1519 p1519) (node (node (node p1716 p1716) p1521) p1718)) p1521)) (node (node (node p1716 p1716) p1521) p1718))) (node (node (node p1519 p1519) (node (node (node p1716 p1716) p1521) p1718)) p1521)) (node (node (node p1519 p1519) (node (node (node p1716 p1716) p1521) p1718)) p1521) := by
                    intro h
                    obtain ⟨p1758, p1759, p1760, ea, eb⟩ := c5_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn163 : ¬ c6 (node (node (node (node (node (node (node p1519 p1519) (node (node (node p1716 p1716) p1521) p1718)) p1521) p1522) (node (node (node (node p1519 p1519) (node (node (node p1716 p1716) p1521) p1718)) p1521) p1522)) (node (node (node p1518 p1518) (node (node (node p1519 p1519) (node (node (node p1716 p1716) p1521) p1718)) p1521)) (node (node (node p1716 p1716) p1521) p1718))) (node (node (node p1519 p1519) (node (node (node p1716 p1716) p1521) p1718)) p1521)) (node (node (node p1519 p1519) (node (node (node p1716 p1716) p1521) p1718)) p1521) := by
                    intro h
                    obtain ⟨p1761, p1762, p1763, ea, eb⟩ := c6_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hy164 : c7 (node (node (node (node (node (node (node p1519 p1519) (node (node (node p1716 p1716) p1521) p1718)) p1521) p1522) (node (node (node (node p1519 p1519) (node (node (node p1716 p1716) p1521) p1718)) p1521) p1522)) (node (node (node p1518 p1518) (node (node (node p1519 p1519) (node (node (node p1716 p1716) p1521) p1718)) p1521)) (node (node (node p1716 p1716) p1521) p1718))) (node (node (node p1519 p1519) (node (node (node p1716 p1716) p1521) p1718)) p1521)) (node (node (node p1519 p1519) (node (node (node p1716 p1716) p1521) p1718)) p1521) := c7_intro (node (node (node (node p1519 p1519) (node (node (node p1716 p1716) p1521) p1718)) p1521) p1522) p1518 p1519 (node (node (node p1716 p1716) p1521) p1718) p1521
                  rw [op_c7 hn158 hn159 hn160 hn161 hn162 hn163 hy164]
                  show (node (node (node p1518 p1518) (node (node (node p1519 p1519) (node (node (node p1716 p1716) p1521) p1718)) p1521)) (node (node (node p1716 p1716) p1521) p1718)) = (node (node (node p1518 p1518) (node (node (node p1519 p1519) (node (node (node p1716 p1716) p1521) p1718)) p1521)) (node (node (node p1716 p1716) p1521) p1718))
                  rfl
                · have hn165 : ¬ c8 (node (node (node p1518 p1518) (node (node (node p1519 p1519) p1520) p1521)) p1520) v2 := by
                    intro h
                    obtain ⟨p1769, p1770, p1771, ea, eb⟩ := c8_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn166 : ¬ c9 (node (node (node p1518 p1518) (node (node (node p1519 p1519) p1520) p1521)) p1520) v2 := by
                    intro h
                    obtain ⟨p1772, p1773, p1774, p1775, p1776, ea, eb⟩ := c9_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  rw [op_free hn130 hn131 hm132 hm140 hn148 hm149 hm157 hn165 hn166]
                  show (node (node (node p1518 p1518) (node (node (node p1519 p1519) p1520) p1521)) p1520) = (op (node (node (node (node (node (node (node p1519 p1519) p1520) p1521) p1522) (node (node (node (node p1519 p1519) p1520) p1521) p1522)) (node (node (node p1518 p1518) (node (node (node p1519 p1519) p1520) p1521)) p1520)) (node (node (node p1519 p1519) p1520) p1521)) (node (node (node (node p1518 p1518) (node (node (node p1519 p1519) p1520) p1521)) p1520) v2))
                  have hn167 : ¬ c1 (node (node (node (node (node (node (node p1519 p1519) p1520) p1521) p1522) (node (node (node (node p1519 p1519) p1520) p1521) p1522)) (node (node (node p1518 p1518) (node (node (node p1519 p1519) p1520) p1521)) p1520)) (node (node (node p1519 p1519) p1520) p1521)) (node (node (node (node p1518 p1518) (node (node (node p1519 p1519) p1520) p1521)) p1520) v2) := by
                    intro h
                    obtain ⟨p1777, p1778, p1779, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn168 : ¬ c2 (node (node (node (node (node (node (node p1519 p1519) p1520) p1521) p1522) (node (node (node (node p1519 p1519) p1520) p1521) p1522)) (node (node (node p1518 p1518) (node (node (node p1519 p1519) p1520) p1521)) p1520)) (node (node (node p1519 p1519) p1520) p1521)) (node (node (node (node p1518 p1518) (node (node (node p1519 p1519) p1520) p1521)) p1520) v2) := by
                    intro h
                    obtain ⟨p1780, p1781, p1782, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn169 : ¬ c3 (node (node (node (node (node (node (node p1519 p1519) p1520) p1521) p1522) (node (node (node (node p1519 p1519) p1520) p1521) p1522)) (node (node (node p1518 p1518) (node (node (node p1519 p1519) p1520) p1521)) p1520)) (node (node (node p1519 p1519) p1520) p1521)) (node (node (node (node p1518 p1518) (node (node (node p1519 p1519) p1520) p1521)) p1520) v2) := by
                    intro h
                    obtain ⟨p1783, p1784, p1785, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hy170 : c4 (node (node (node (node (node (node (node p1519 p1519) p1520) p1521) p1522) (node (node (node (node p1519 p1519) p1520) p1521) p1522)) (node (node (node p1518 p1518) (node (node (node p1519 p1519) p1520) p1521)) p1520)) (node (node (node p1519 p1519) p1520) p1521)) (node (node (node (node p1518 p1518) (node (node (node p1519 p1519) p1520) p1521)) p1520) v2) := c4_intro (node (node (node (node p1519 p1519) p1520) p1521) p1522) p1518 (node (node (node p1519 p1519) p1520) p1521) p1520 v2
                  rw [op_c4 hn167 hn168 hn169 hy170]
                  show (node (node (node p1518 p1518) (node (node (node p1519 p1519) p1520) p1521)) p1520) = (node (node (node p1518 p1518) (node (node (node p1519 p1519) p1520) p1521)) p1520)
                  rfl
        · by_cases hm171 : c5 v0 v1
          · obtain ⟨p1791, p1792, p1793, ea171, eb171⟩ := c5_elim hm171
            have e171_0 : (node (node (node p1791 p1791) (node (node (node p1792 p1792) v1) (node v1 p1792))) (node (node (node (node p1792 p1792) v1) (node v1 p1792)) p1791)) = v0 := by grind
            subst e171_0
            have e171_1 : v1 = p1793 := by grind
            subst e171_1
            rw [op_c5 hm19 hm54 hm83 hm120 hm171]
            show (node (node (node p1791 p1791) (node (node (node p1792 p1792) v1) (node v1 p1792))) (node (node (node (node p1792 p1792) v1) (node v1 p1792)) p1791)) = (op (op (node (node v1 v1) (node (node (node p1791 p1791) (node (node (node p1792 p1792) v1) (node v1 p1792))) (node (node (node (node p1792 p1792) v1) (node v1 p1792)) p1791))) (node (node (node p1792 p1792) v1) (node v1 p1792))) (op (node (node (node p1791 p1791) (node (node (node p1792 p1792) v1) (node v1 p1792))) (node (node (node (node p1792 p1792) v1) (node v1 p1792)) p1791)) v2))
            have hn172 : ¬ c1 (node (node v1 v1) (node (node (node p1791 p1791) (node (node (node p1792 p1792) v1) (node v1 p1792))) (node (node (node (node p1792 p1792) v1) (node v1 p1792)) p1791))) (node (node (node p1792 p1792) v1) (node v1 p1792)) := by
              intro h
              obtain ⟨p1811, p1812, p1813, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn173 : ¬ c2 (node (node v1 v1) (node (node (node p1791 p1791) (node (node (node p1792 p1792) v1) (node v1 p1792))) (node (node (node (node p1792 p1792) v1) (node v1 p1792)) p1791))) (node (node (node p1792 p1792) v1) (node v1 p1792)) := by
              intro h
              obtain ⟨p1814, p1815, p1816, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn174 : ¬ c3 (node (node v1 v1) (node (node (node p1791 p1791) (node (node (node p1792 p1792) v1) (node v1 p1792))) (node (node (node (node p1792 p1792) v1) (node v1 p1792)) p1791))) (node (node (node p1792 p1792) v1) (node v1 p1792)) := by
              intro h
              obtain ⟨p1817, p1818, p1819, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn175 : ¬ c4 (node (node v1 v1) (node (node (node p1791 p1791) (node (node (node p1792 p1792) v1) (node v1 p1792))) (node (node (node (node p1792 p1792) v1) (node v1 p1792)) p1791))) (node (node (node p1792 p1792) v1) (node v1 p1792)) := by
              intro h
              obtain ⟨p1820, p1821, p1822, p1823, p1824, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn176 : ¬ c5 (node (node v1 v1) (node (node (node p1791 p1791) (node (node (node p1792 p1792) v1) (node v1 p1792))) (node (node (node (node p1792 p1792) v1) (node v1 p1792)) p1791))) (node (node (node p1792 p1792) v1) (node v1 p1792)) := by
              intro h
              obtain ⟨p1825, p1826, p1827, ea, eb⟩ := c5_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn177 : ¬ c6 (node (node v1 v1) (node (node (node p1791 p1791) (node (node (node p1792 p1792) v1) (node v1 p1792))) (node (node (node (node p1792 p1792) v1) (node v1 p1792)) p1791))) (node (node (node p1792 p1792) v1) (node v1 p1792)) := by
              intro h
              obtain ⟨p1828, p1829, p1830, ea, eb⟩ := c6_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn178 : ¬ c7 (node (node v1 v1) (node (node (node p1791 p1791) (node (node (node p1792 p1792) v1) (node v1 p1792))) (node (node (node (node p1792 p1792) v1) (node v1 p1792)) p1791))) (node (node (node p1792 p1792) v1) (node v1 p1792)) := by
              intro h
              obtain ⟨p1831, p1832, p1833, p1834, p1835, ea, eb⟩ := c7_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn179 : ¬ c8 (node (node v1 v1) (node (node (node p1791 p1791) (node (node (node p1792 p1792) v1) (node v1 p1792))) (node (node (node (node p1792 p1792) v1) (node v1 p1792)) p1791))) (node (node (node p1792 p1792) v1) (node v1 p1792)) := by
              intro h
              obtain ⟨p1836, p1837, p1838, ea, eb⟩ := c8_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn180 : ¬ c9 (node (node v1 v1) (node (node (node p1791 p1791) (node (node (node p1792 p1792) v1) (node v1 p1792))) (node (node (node (node p1792 p1792) v1) (node v1 p1792)) p1791))) (node (node (node p1792 p1792) v1) (node v1 p1792)) := by
              intro h
              obtain ⟨p1839, p1840, p1841, p1842, p1843, ea, eb⟩ := c9_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn172 hn173 hn174 hn175 hn176 hn177 hn178 hn179 hn180]
            show (node (node (node p1791 p1791) (node (node (node p1792 p1792) v1) (node v1 p1792))) (node (node (node (node p1792 p1792) v1) (node v1 p1792)) p1791)) = (op (node (node (node v1 v1) (node (node (node p1791 p1791) (node (node (node p1792 p1792) v1) (node v1 p1792))) (node (node (node (node p1792 p1792) v1) (node v1 p1792)) p1791))) (node (node (node p1792 p1792) v1) (node v1 p1792))) (op (node (node (node p1791 p1791) (node (node (node p1792 p1792) v1) (node v1 p1792))) (node (node (node (node p1792 p1792) v1) (node v1 p1792)) p1791)) v2))
            by_cases hm181 : c1 (node (node (node p1791 p1791) (node (node (node p1792 p1792) v1) (node v1 p1792))) (node (node (node (node p1792 p1792) v1) (node v1 p1792)) p1791)) v2
            · obtain ⟨p1844, p1845, p1846, ea181, eb181⟩ := c1_elim hm181
              have e181_0 : (node (node (node (node p1792 p1792) v1) (node v1 p1792)) p1846) = v2 := by grind
              subst e181_0
              have e181_1 : p1791 = p1844 := by grind
              subst e181_1
              have e181_2 : (node (node (node p1792 p1792) v1) (node v1 p1792)) = p1845 := by grind
              subst e181_2
              rw [op_c1 hm181]
              show (node (node (node p1791 p1791) (node (node (node p1792 p1792) v1) (node v1 p1792))) (node (node (node (node p1792 p1792) v1) (node v1 p1792)) p1791)) = (op (node (node (node v1 v1) (node (node (node p1791 p1791) (node (node (node p1792 p1792) v1) (node v1 p1792))) (node (node (node (node p1792 p1792) v1) (node v1 p1792)) p1791))) (node (node (node p1792 p1792) v1) (node v1 p1792))) (node (node (node p1792 p1792) v1) (node v1 p1792)))
              have hn182 : ¬ c1 (node (node (node v1 v1) (node (node (node p1791 p1791) (node (node (node p1792 p1792) v1) (node v1 p1792))) (node (node (node (node p1792 p1792) v1) (node v1 p1792)) p1791))) (node (node (node p1792 p1792) v1) (node v1 p1792))) (node (node (node p1792 p1792) v1) (node v1 p1792)) := by
                intro h
                obtain ⟨p1864, p1865, p1866, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn183 : ¬ c2 (node (node (node v1 v1) (node (node (node p1791 p1791) (node (node (node p1792 p1792) v1) (node v1 p1792))) (node (node (node (node p1792 p1792) v1) (node v1 p1792)) p1791))) (node (node (node p1792 p1792) v1) (node v1 p1792))) (node (node (node p1792 p1792) v1) (node v1 p1792)) := by
                intro h
                obtain ⟨p1867, p1868, p1869, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hy184 : c3 (node (node (node v1 v1) (node (node (node p1791 p1791) (node (node (node p1792 p1792) v1) (node v1 p1792))) (node (node (node (node p1792 p1792) v1) (node v1 p1792)) p1791))) (node (node (node p1792 p1792) v1) (node v1 p1792))) (node (node (node p1792 p1792) v1) (node v1 p1792)) := c3_intro v1 p1791 (node (node (node p1792 p1792) v1) (node v1 p1792))
              rw [op_c3 hn182 hn183 hy184]
              show (node (node (node p1791 p1791) (node (node (node p1792 p1792) v1) (node v1 p1792))) (node (node (node (node p1792 p1792) v1) (node v1 p1792)) p1791)) = (node (node (node p1791 p1791) (node (node (node p1792 p1792) v1) (node v1 p1792))) (node (node (node (node p1792 p1792) v1) (node v1 p1792)) p1791))
              rfl
            · have hn185 : ¬ c2 (node (node (node p1791 p1791) (node (node (node p1792 p1792) v1) (node v1 p1792))) (node (node (node (node p1792 p1792) v1) (node v1 p1792)) p1791)) v2 := by
                intro h
                obtain ⟨p1873, p1874, p1875, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn186 : ¬ c3 (node (node (node p1791 p1791) (node (node (node p1792 p1792) v1) (node v1 p1792))) (node (node (node (node p1792 p1792) v1) (node v1 p1792)) p1791)) v2 := by
                intro h
                obtain ⟨p1876, p1877, p1878, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn187 : ¬ c4 (node (node (node p1791 p1791) (node (node (node p1792 p1792) v1) (node v1 p1792))) (node (node (node (node p1792 p1792) v1) (node v1 p1792)) p1791)) v2 := by
                intro h
                obtain ⟨p1879, p1880, p1881, p1882, p1883, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              by_cases hm188 : c5 (node (node (node p1791 p1791) (node (node (node p1792 p1792) v1) (node v1 p1792))) (node (node (node (node p1792 p1792) v1) (node v1 p1792)) p1791)) v2
              · obtain ⟨p1884, p1885, p1886, ea188, eb188⟩ := c5_elim hm188
                have e188_0 : v1 = v2 := by grind
                subst e188_0
                have e188_1 : p1791 = p1884 := by grind
                subst e188_1
                have e188_2 : p1792 = p1885 := by grind
                subst e188_2
                have e188_3 : v1 = p1886 := by grind
                subst e188_3
                rw [op_c5 hm181 hn185 hn186 hn187 hm188]
                show (node (node (node p1791 p1791) (node (node (node p1792 p1792) v1) (node v1 p1792))) (node (node (node (node p1792 p1792) v1) (node v1 p1792)) p1791)) = (op (node (node (node v1 v1) (node (node (node p1791 p1791) (node (node (node p1792 p1792) v1) (node v1 p1792))) (node (node (node (node p1792 p1792) v1) (node v1 p1792)) p1791))) (node (node (node p1792 p1792) v1) (node v1 p1792))) (node (node (node p1792 p1792) v1) (node v1 p1792)))
                have hn189 : ¬ c1 (node (node (node v1 v1) (node (node (node p1791 p1791) (node (node (node p1792 p1792) v1) (node v1 p1792))) (node (node (node (node p1792 p1792) v1) (node v1 p1792)) p1791))) (node (node (node p1792 p1792) v1) (node v1 p1792))) (node (node (node p1792 p1792) v1) (node v1 p1792)) := by
                  intro h
                  obtain ⟨p1907, p1908, p1909, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn190 : ¬ c2 (node (node (node v1 v1) (node (node (node p1791 p1791) (node (node (node p1792 p1792) v1) (node v1 p1792))) (node (node (node (node p1792 p1792) v1) (node v1 p1792)) p1791))) (node (node (node p1792 p1792) v1) (node v1 p1792))) (node (node (node p1792 p1792) v1) (node v1 p1792)) := by
                  intro h
                  obtain ⟨p1910, p1911, p1912, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hy191 : c3 (node (node (node v1 v1) (node (node (node p1791 p1791) (node (node (node p1792 p1792) v1) (node v1 p1792))) (node (node (node (node p1792 p1792) v1) (node v1 p1792)) p1791))) (node (node (node p1792 p1792) v1) (node v1 p1792))) (node (node (node p1792 p1792) v1) (node v1 p1792)) := c3_intro v1 p1791 (node (node (node p1792 p1792) v1) (node v1 p1792))
                rw [op_c3 hn189 hn190 hy191]
                show (node (node (node p1791 p1791) (node (node (node p1792 p1792) v1) (node v1 p1792))) (node (node (node (node p1792 p1792) v1) (node v1 p1792)) p1791)) = (node (node (node p1791 p1791) (node (node (node p1792 p1792) v1) (node v1 p1792))) (node (node (node (node p1792 p1792) v1) (node v1 p1792)) p1791))
                rfl
              · have hn192 : ¬ c6 (node (node (node p1791 p1791) (node (node (node p1792 p1792) v1) (node v1 p1792))) (node (node (node (node p1792 p1792) v1) (node v1 p1792)) p1791)) v2 := by
                  intro h
                  obtain ⟨p1916, p1917, p1918, ea, eb⟩ := c6_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn193 : ¬ c7 (node (node (node p1791 p1791) (node (node (node p1792 p1792) v1) (node v1 p1792))) (node (node (node (node p1792 p1792) v1) (node v1 p1792)) p1791)) v2 := by
                  intro h
                  obtain ⟨p1919, p1920, p1921, p1922, p1923, ea, eb⟩ := c7_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn194 : ¬ c8 (node (node (node p1791 p1791) (node (node (node p1792 p1792) v1) (node v1 p1792))) (node (node (node (node p1792 p1792) v1) (node v1 p1792)) p1791)) v2 := by
                  intro h
                  obtain ⟨p1924, p1925, p1926, ea, eb⟩ := c8_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  have w := c5_intro p1791 p1792 (node p1792 p1792)
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn195 : ¬ c9 (node (node (node p1791 p1791) (node (node (node p1792 p1792) v1) (node v1 p1792))) (node (node (node (node p1792 p1792) v1) (node v1 p1792)) p1791)) v2 := by
                  intro h
                  obtain ⟨p1947, p1948, p1949, p1950, p1951, ea, eb⟩ := c9_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                rw [op_free hm181 hn185 hn186 hn187 hm188 hn192 hn193 hn194 hn195]
                show (node (node (node p1791 p1791) (node (node (node p1792 p1792) v1) (node v1 p1792))) (node (node (node (node p1792 p1792) v1) (node v1 p1792)) p1791)) = (op (node (node (node v1 v1) (node (node (node p1791 p1791) (node (node (node p1792 p1792) v1) (node v1 p1792))) (node (node (node (node p1792 p1792) v1) (node v1 p1792)) p1791))) (node (node (node p1792 p1792) v1) (node v1 p1792))) (node (node (node (node p1791 p1791) (node (node (node p1792 p1792) v1) (node v1 p1792))) (node (node (node (node p1792 p1792) v1) (node v1 p1792)) p1791)) v2))
                have hn196 : ¬ c1 (node (node (node v1 v1) (node (node (node p1791 p1791) (node (node (node p1792 p1792) v1) (node v1 p1792))) (node (node (node (node p1792 p1792) v1) (node v1 p1792)) p1791))) (node (node (node p1792 p1792) v1) (node v1 p1792))) (node (node (node (node p1791 p1791) (node (node (node p1792 p1792) v1) (node v1 p1792))) (node (node (node (node p1792 p1792) v1) (node v1 p1792)) p1791)) v2) := by
                  intro h
                  obtain ⟨p1952, p1953, p1954, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn197 : ¬ c2 (node (node (node v1 v1) (node (node (node p1791 p1791) (node (node (node p1792 p1792) v1) (node v1 p1792))) (node (node (node (node p1792 p1792) v1) (node v1 p1792)) p1791))) (node (node (node p1792 p1792) v1) (node v1 p1792))) (node (node (node (node p1791 p1791) (node (node (node p1792 p1792) v1) (node v1 p1792))) (node (node (node (node p1792 p1792) v1) (node v1 p1792)) p1791)) v2) := by
                  intro h
                  obtain ⟨p1955, p1956, p1957, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn198 : ¬ c3 (node (node (node v1 v1) (node (node (node p1791 p1791) (node (node (node p1792 p1792) v1) (node v1 p1792))) (node (node (node (node p1792 p1792) v1) (node v1 p1792)) p1791))) (node (node (node p1792 p1792) v1) (node v1 p1792))) (node (node (node (node p1791 p1791) (node (node (node p1792 p1792) v1) (node v1 p1792))) (node (node (node (node p1792 p1792) v1) (node v1 p1792)) p1791)) v2) := by
                  intro h
                  obtain ⟨p1958, p1959, p1960, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hy199 : c4 (node (node (node v1 v1) (node (node (node p1791 p1791) (node (node (node p1792 p1792) v1) (node v1 p1792))) (node (node (node (node p1792 p1792) v1) (node v1 p1792)) p1791))) (node (node (node p1792 p1792) v1) (node v1 p1792))) (node (node (node (node p1791 p1791) (node (node (node p1792 p1792) v1) (node v1 p1792))) (node (node (node (node p1792 p1792) v1) (node v1 p1792)) p1791)) v2) := c4_intro v1 p1791 (node (node (node p1792 p1792) v1) (node v1 p1792)) (node (node (node (node p1792 p1792) v1) (node v1 p1792)) p1791) v2
                rw [op_c4 hn196 hn197 hn198 hy199]
                show (node (node (node p1791 p1791) (node (node (node p1792 p1792) v1) (node v1 p1792))) (node (node (node (node p1792 p1792) v1) (node v1 p1792)) p1791)) = (node (node (node p1791 p1791) (node (node (node p1792 p1792) v1) (node v1 p1792))) (node (node (node (node p1792 p1792) v1) (node v1 p1792)) p1791))
                rfl
          · by_cases hm200 : c6 v0 v1
            · obtain ⟨p1966, p1967, p1968, ea200, eb200⟩ := c6_elim hm200
              have e200_0 : (node (node (node p1966 p1966) (node (node (node p1967 p1967) (node p1968 p1968)) (node (node p1968 p1968) p1968))) (node p1968 p1968)) = v0 := by grind
              subst e200_0
              have e200_1 : (node p1968 p1968) = v1 := by grind
              subst e200_1
              rw [op_c6 hm19 hm54 hm83 hm120 hm171 hm200]
              show (node (node (node p1966 p1966) (node (node (node p1967 p1967) (node p1968 p1968)) (node (node p1968 p1968) p1968))) (node p1968 p1968)) = (op (op (node (node (node p1968 p1968) (node p1968 p1968)) (node (node (node p1966 p1966) (node (node (node p1967 p1967) (node p1968 p1968)) (node (node p1968 p1968) p1968))) (node p1968 p1968))) (node (node (node p1967 p1967) (node p1968 p1968)) (node (node p1968 p1968) p1968))) (op (node (node (node p1966 p1966) (node (node (node p1967 p1967) (node p1968 p1968)) (node (node p1968 p1968) p1968))) (node p1968 p1968)) v2))
              have hn201 : ¬ c1 (node (node (node p1968 p1968) (node p1968 p1968)) (node (node (node p1966 p1966) (node (node (node p1967 p1967) (node p1968 p1968)) (node (node p1968 p1968) p1968))) (node p1968 p1968))) (node (node (node p1967 p1967) (node p1968 p1968)) (node (node p1968 p1968) p1968)) := by
                intro h
                obtain ⟨p1989, p1990, p1991, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn202 : ¬ c2 (node (node (node p1968 p1968) (node p1968 p1968)) (node (node (node p1966 p1966) (node (node (node p1967 p1967) (node p1968 p1968)) (node (node p1968 p1968) p1968))) (node p1968 p1968))) (node (node (node p1967 p1967) (node p1968 p1968)) (node (node p1968 p1968) p1968)) := by
                intro h
                obtain ⟨p1992, p1993, p1994, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn203 : ¬ c3 (node (node (node p1968 p1968) (node p1968 p1968)) (node (node (node p1966 p1966) (node (node (node p1967 p1967) (node p1968 p1968)) (node (node p1968 p1968) p1968))) (node p1968 p1968))) (node (node (node p1967 p1967) (node p1968 p1968)) (node (node p1968 p1968) p1968)) := by
                intro h
                obtain ⟨p1995, p1996, p1997, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn204 : ¬ c4 (node (node (node p1968 p1968) (node p1968 p1968)) (node (node (node p1966 p1966) (node (node (node p1967 p1967) (node p1968 p1968)) (node (node p1968 p1968) p1968))) (node p1968 p1968))) (node (node (node p1967 p1967) (node p1968 p1968)) (node (node p1968 p1968) p1968)) := by
                intro h
                obtain ⟨p1998, p1999, p2000, p2001, p2002, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn205 : ¬ c5 (node (node (node p1968 p1968) (node p1968 p1968)) (node (node (node p1966 p1966) (node (node (node p1967 p1967) (node p1968 p1968)) (node (node p1968 p1968) p1968))) (node p1968 p1968))) (node (node (node p1967 p1967) (node p1968 p1968)) (node (node p1968 p1968) p1968)) := by
                intro h
                obtain ⟨p2003, p2004, p2005, ea, eb⟩ := c5_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn206 : ¬ c6 (node (node (node p1968 p1968) (node p1968 p1968)) (node (node (node p1966 p1966) (node (node (node p1967 p1967) (node p1968 p1968)) (node (node p1968 p1968) p1968))) (node p1968 p1968))) (node (node (node p1967 p1967) (node p1968 p1968)) (node (node p1968 p1968) p1968)) := by
                intro h
                obtain ⟨p2006, p2007, p2008, ea, eb⟩ := c6_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn207 : ¬ c7 (node (node (node p1968 p1968) (node p1968 p1968)) (node (node (node p1966 p1966) (node (node (node p1967 p1967) (node p1968 p1968)) (node (node p1968 p1968) p1968))) (node p1968 p1968))) (node (node (node p1967 p1967) (node p1968 p1968)) (node (node p1968 p1968) p1968)) := by
                intro h
                obtain ⟨p2009, p2010, p2011, p2012, p2013, ea, eb⟩ := c7_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn208 : ¬ c8 (node (node (node p1968 p1968) (node p1968 p1968)) (node (node (node p1966 p1966) (node (node (node p1967 p1967) (node p1968 p1968)) (node (node p1968 p1968) p1968))) (node p1968 p1968))) (node (node (node p1967 p1967) (node p1968 p1968)) (node (node p1968 p1968) p1968)) := by
                intro h
                obtain ⟨p2014, p2015, p2016, ea, eb⟩ := c8_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn209 : ¬ c9 (node (node (node p1968 p1968) (node p1968 p1968)) (node (node (node p1966 p1966) (node (node (node p1967 p1967) (node p1968 p1968)) (node (node p1968 p1968) p1968))) (node p1968 p1968))) (node (node (node p1967 p1967) (node p1968 p1968)) (node (node p1968 p1968) p1968)) := by
                intro h
                obtain ⟨p2017, p2018, p2019, p2020, p2021, ea, eb⟩ := c9_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn201 hn202 hn203 hn204 hn205 hn206 hn207 hn208 hn209]
              show (node (node (node p1966 p1966) (node (node (node p1967 p1967) (node p1968 p1968)) (node (node p1968 p1968) p1968))) (node p1968 p1968)) = (op (node (node (node (node p1968 p1968) (node p1968 p1968)) (node (node (node p1966 p1966) (node (node (node p1967 p1967) (node p1968 p1968)) (node (node p1968 p1968) p1968))) (node p1968 p1968))) (node (node (node p1967 p1967) (node p1968 p1968)) (node (node p1968 p1968) p1968))) (op (node (node (node p1966 p1966) (node (node (node p1967 p1967) (node p1968 p1968)) (node (node p1968 p1968) p1968))) (node p1968 p1968)) v2))
              have hn210 : ¬ c1 (node (node (node p1966 p1966) (node (node (node p1967 p1967) (node p1968 p1968)) (node (node p1968 p1968) p1968))) (node p1968 p1968)) v2 := by
                intro h
                obtain ⟨p2022, p2023, p2024, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn211 : ¬ c2 (node (node (node p1966 p1966) (node (node (node p1967 p1967) (node p1968 p1968)) (node (node p1968 p1968) p1968))) (node p1968 p1968)) v2 := by
                intro h
                obtain ⟨p2025, p2026, p2027, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn212 : ¬ c3 (node (node (node p1966 p1966) (node (node (node p1967 p1967) (node p1968 p1968)) (node (node p1968 p1968) p1968))) (node p1968 p1968)) v2 := by
                intro h
                obtain ⟨p2028, p2029, p2030, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                have w := c3_intro p1966 p1967 (node p1967 p1967)
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              by_cases hm213 : c4 (node (node (node p1966 p1966) (node (node (node p1967 p1967) (node p1968 p1968)) (node (node p1968 p1968) p1968))) (node p1968 p1968)) v2
              · obtain ⟨p2040, p2041, p2042, p2043, p2044, ea213, eb213⟩ := c4_elim hm213
                have e213_0 : (node (node (node (node p1967 p1967) (node p1968 p1968)) (node (node p1968 p1968) p1968)) p2044) = v2 := by grind
                subst e213_0
                have e213_1 : p1966 = p2040 := by grind
                subst e213_1
                have e213_2 : p1967 = p2041 := by grind
                subst e213_2
                have e213_3 : (node p1968 p1968) = p2042 := by grind
                subst e213_3
                have e213_4 : (node (node p1968 p1968) p1968) = p2043 := by grind
                subst e213_4
                rw [op_c4 hn210 hn211 hn212 hm213]
                show (node (node (node p1966 p1966) (node (node (node p1967 p1967) (node p1968 p1968)) (node (node p1968 p1968) p1968))) (node p1968 p1968)) = (op (node (node (node (node p1968 p1968) (node p1968 p1968)) (node (node (node p1966 p1966) (node (node (node p1967 p1967) (node p1968 p1968)) (node (node p1968 p1968) p1968))) (node p1968 p1968))) (node (node (node p1967 p1967) (node p1968 p1968)) (node (node p1968 p1968) p1968))) (node (node (node p1967 p1967) (node p1968 p1968)) (node (node p1968 p1968) p1968)))
                have hn214 : ¬ c1 (node (node (node (node p1968 p1968) (node p1968 p1968)) (node (node (node p1966 p1966) (node (node (node p1967 p1967) (node p1968 p1968)) (node (node p1968 p1968) p1968))) (node p1968 p1968))) (node (node (node p1967 p1967) (node p1968 p1968)) (node (node p1968 p1968) p1968))) (node (node (node p1967 p1967) (node p1968 p1968)) (node (node p1968 p1968) p1968)) := by
                  intro h
                  obtain ⟨p2067, p2068, p2069, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn215 : ¬ c2 (node (node (node (node p1968 p1968) (node p1968 p1968)) (node (node (node p1966 p1966) (node (node (node p1967 p1967) (node p1968 p1968)) (node (node p1968 p1968) p1968))) (node p1968 p1968))) (node (node (node p1967 p1967) (node p1968 p1968)) (node (node p1968 p1968) p1968))) (node (node (node p1967 p1967) (node p1968 p1968)) (node (node p1968 p1968) p1968)) := by
                  intro h
                  obtain ⟨p2070, p2071, p2072, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn216 : ¬ c3 (node (node (node (node p1968 p1968) (node p1968 p1968)) (node (node (node p1966 p1966) (node (node (node p1967 p1967) (node p1968 p1968)) (node (node p1968 p1968) p1968))) (node p1968 p1968))) (node (node (node p1967 p1967) (node p1968 p1968)) (node (node p1968 p1968) p1968))) (node (node (node p1967 p1967) (node p1968 p1968)) (node (node p1968 p1968) p1968)) := by
                  intro h
                  obtain ⟨p2073, p2074, p2075, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn217 : ¬ c4 (node (node (node (node p1968 p1968) (node p1968 p1968)) (node (node (node p1966 p1966) (node (node (node p1967 p1967) (node p1968 p1968)) (node (node p1968 p1968) p1968))) (node p1968 p1968))) (node (node (node p1967 p1967) (node p1968 p1968)) (node (node p1968 p1968) p1968))) (node (node (node p1967 p1967) (node p1968 p1968)) (node (node p1968 p1968) p1968)) := by
                  intro h
                  obtain ⟨p2076, p2077, p2078, p2079, p2080, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn218 : ¬ c5 (node (node (node (node p1968 p1968) (node p1968 p1968)) (node (node (node p1966 p1966) (node (node (node p1967 p1967) (node p1968 p1968)) (node (node p1968 p1968) p1968))) (node p1968 p1968))) (node (node (node p1967 p1967) (node p1968 p1968)) (node (node p1968 p1968) p1968))) (node (node (node p1967 p1967) (node p1968 p1968)) (node (node p1968 p1968) p1968)) := by
                  intro h
                  obtain ⟨p2081, p2082, p2083, ea, eb⟩ := c5_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn219 : ¬ c6 (node (node (node (node p1968 p1968) (node p1968 p1968)) (node (node (node p1966 p1966) (node (node (node p1967 p1967) (node p1968 p1968)) (node (node p1968 p1968) p1968))) (node p1968 p1968))) (node (node (node p1967 p1967) (node p1968 p1968)) (node (node p1968 p1968) p1968))) (node (node (node p1967 p1967) (node p1968 p1968)) (node (node p1968 p1968) p1968)) := by
                  intro h
                  obtain ⟨p2084, p2085, p2086, ea, eb⟩ := c6_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hy220 : c7 (node (node (node (node p1968 p1968) (node p1968 p1968)) (node (node (node p1966 p1966) (node (node (node p1967 p1967) (node p1968 p1968)) (node (node p1968 p1968) p1968))) (node p1968 p1968))) (node (node (node p1967 p1967) (node p1968 p1968)) (node (node p1968 p1968) p1968))) (node (node (node p1967 p1967) (node p1968 p1968)) (node (node p1968 p1968) p1968)) := c7_intro (node p1968 p1968) p1966 p1967 (node p1968 p1968) (node (node p1968 p1968) p1968)
                rw [op_c7 hn214 hn215 hn216 hn217 hn218 hn219 hy220]
                show (node (node (node p1966 p1966) (node (node (node p1967 p1967) (node p1968 p1968)) (node (node p1968 p1968) p1968))) (node p1968 p1968)) = (node (node (node p1966 p1966) (node (node (node p1967 p1967) (node p1968 p1968)) (node (node p1968 p1968) p1968))) (node p1968 p1968))
                rfl
              · have hn221 : ¬ c5 (node (node (node p1966 p1966) (node (node (node p1967 p1967) (node p1968 p1968)) (node (node p1968 p1968) p1968))) (node p1968 p1968)) v2 := by
                  intro h
                  obtain ⟨p2092, p2093, p2094, ea, eb⟩ := c5_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                by_cases hm222 : c6 (node (node (node p1966 p1966) (node (node (node p1967 p1967) (node p1968 p1968)) (node (node p1968 p1968) p1968))) (node p1968 p1968)) v2
                · obtain ⟨p2095, p2096, p2097, ea222, eb222⟩ := c6_elim hm222
                  have e222_0 : (node p1968 p1968) = v2 := by grind
                  subst e222_0
                  have e222_1 : p1966 = p2095 := by grind
                  subst e222_1
                  have e222_2 : p1967 = p2096 := by grind
                  subst e222_2
                  have e222_3 : p1968 = p2097 := by grind
                  subst e222_3
                  rw [op_c6 hn210 hn211 hn212 hm213 hn221 hm222]
                  show (node (node (node p1966 p1966) (node (node (node p1967 p1967) (node p1968 p1968)) (node (node p1968 p1968) p1968))) (node p1968 p1968)) = (op (node (node (node (node p1968 p1968) (node p1968 p1968)) (node (node (node p1966 p1966) (node (node (node p1967 p1967) (node p1968 p1968)) (node (node p1968 p1968) p1968))) (node p1968 p1968))) (node (node (node p1967 p1967) (node p1968 p1968)) (node (node p1968 p1968) p1968))) (node (node (node p1967 p1967) (node p1968 p1968)) (node (node p1968 p1968) p1968)))
                  have hn223 : ¬ c1 (node (node (node (node p1968 p1968) (node p1968 p1968)) (node (node (node p1966 p1966) (node (node (node p1967 p1967) (node p1968 p1968)) (node (node p1968 p1968) p1968))) (node p1968 p1968))) (node (node (node p1967 p1967) (node p1968 p1968)) (node (node p1968 p1968) p1968))) (node (node (node p1967 p1967) (node p1968 p1968)) (node (node p1968 p1968) p1968)) := by
                    intro h
                    obtain ⟨p2123, p2124, p2125, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn224 : ¬ c2 (node (node (node (node p1968 p1968) (node p1968 p1968)) (node (node (node p1966 p1966) (node (node (node p1967 p1967) (node p1968 p1968)) (node (node p1968 p1968) p1968))) (node p1968 p1968))) (node (node (node p1967 p1967) (node p1968 p1968)) (node (node p1968 p1968) p1968))) (node (node (node p1967 p1967) (node p1968 p1968)) (node (node p1968 p1968) p1968)) := by
                    intro h
                    obtain ⟨p2126, p2127, p2128, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn225 : ¬ c3 (node (node (node (node p1968 p1968) (node p1968 p1968)) (node (node (node p1966 p1966) (node (node (node p1967 p1967) (node p1968 p1968)) (node (node p1968 p1968) p1968))) (node p1968 p1968))) (node (node (node p1967 p1967) (node p1968 p1968)) (node (node p1968 p1968) p1968))) (node (node (node p1967 p1967) (node p1968 p1968)) (node (node p1968 p1968) p1968)) := by
                    intro h
                    obtain ⟨p2129, p2130, p2131, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn226 : ¬ c4 (node (node (node (node p1968 p1968) (node p1968 p1968)) (node (node (node p1966 p1966) (node (node (node p1967 p1967) (node p1968 p1968)) (node (node p1968 p1968) p1968))) (node p1968 p1968))) (node (node (node p1967 p1967) (node p1968 p1968)) (node (node p1968 p1968) p1968))) (node (node (node p1967 p1967) (node p1968 p1968)) (node (node p1968 p1968) p1968)) := by
                    intro h
                    obtain ⟨p2132, p2133, p2134, p2135, p2136, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn227 : ¬ c5 (node (node (node (node p1968 p1968) (node p1968 p1968)) (node (node (node p1966 p1966) (node (node (node p1967 p1967) (node p1968 p1968)) (node (node p1968 p1968) p1968))) (node p1968 p1968))) (node (node (node p1967 p1967) (node p1968 p1968)) (node (node p1968 p1968) p1968))) (node (node (node p1967 p1967) (node p1968 p1968)) (node (node p1968 p1968) p1968)) := by
                    intro h
                    obtain ⟨p2137, p2138, p2139, ea, eb⟩ := c5_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn228 : ¬ c6 (node (node (node (node p1968 p1968) (node p1968 p1968)) (node (node (node p1966 p1966) (node (node (node p1967 p1967) (node p1968 p1968)) (node (node p1968 p1968) p1968))) (node p1968 p1968))) (node (node (node p1967 p1967) (node p1968 p1968)) (node (node p1968 p1968) p1968))) (node (node (node p1967 p1967) (node p1968 p1968)) (node (node p1968 p1968) p1968)) := by
                    intro h
                    obtain ⟨p2140, p2141, p2142, ea, eb⟩ := c6_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hy229 : c7 (node (node (node (node p1968 p1968) (node p1968 p1968)) (node (node (node p1966 p1966) (node (node (node p1967 p1967) (node p1968 p1968)) (node (node p1968 p1968) p1968))) (node p1968 p1968))) (node (node (node p1967 p1967) (node p1968 p1968)) (node (node p1968 p1968) p1968))) (node (node (node p1967 p1967) (node p1968 p1968)) (node (node p1968 p1968) p1968)) := c7_intro (node p1968 p1968) p1966 p1967 (node p1968 p1968) (node (node p1968 p1968) p1968)
                  rw [op_c7 hn223 hn224 hn225 hn226 hn227 hn228 hy229]
                  show (node (node (node p1966 p1966) (node (node (node p1967 p1967) (node p1968 p1968)) (node (node p1968 p1968) p1968))) (node p1968 p1968)) = (node (node (node p1966 p1966) (node (node (node p1967 p1967) (node p1968 p1968)) (node (node p1968 p1968) p1968))) (node p1968 p1968))
                  rfl
                · have hn230 : ¬ c7 (node (node (node p1966 p1966) (node (node (node p1967 p1967) (node p1968 p1968)) (node (node p1968 p1968) p1968))) (node p1968 p1968)) v2 := by
                    intro h
                    obtain ⟨p2148, p2149, p2150, p2151, p2152, ea, eb⟩ := c7_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn231 : ¬ c8 (node (node (node p1966 p1966) (node (node (node p1967 p1967) (node p1968 p1968)) (node (node p1968 p1968) p1968))) (node p1968 p1968)) v2 := by
                    intro h
                    obtain ⟨p2153, p2154, p2155, ea, eb⟩ := c8_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn232 : ¬ c9 (node (node (node p1966 p1966) (node (node (node p1967 p1967) (node p1968 p1968)) (node (node p1968 p1968) p1968))) (node p1968 p1968)) v2 := by
                    intro h
                    obtain ⟨p2156, p2157, p2158, p2159, p2160, ea, eb⟩ := c9_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  rw [op_free hn210 hn211 hn212 hm213 hn221 hm222 hn230 hn231 hn232]
                  show (node (node (node p1966 p1966) (node (node (node p1967 p1967) (node p1968 p1968)) (node (node p1968 p1968) p1968))) (node p1968 p1968)) = (op (node (node (node (node p1968 p1968) (node p1968 p1968)) (node (node (node p1966 p1966) (node (node (node p1967 p1967) (node p1968 p1968)) (node (node p1968 p1968) p1968))) (node p1968 p1968))) (node (node (node p1967 p1967) (node p1968 p1968)) (node (node p1968 p1968) p1968))) (node (node (node (node p1966 p1966) (node (node (node p1967 p1967) (node p1968 p1968)) (node (node p1968 p1968) p1968))) (node p1968 p1968)) v2))
                  have hn233 : ¬ c1 (node (node (node (node p1968 p1968) (node p1968 p1968)) (node (node (node p1966 p1966) (node (node (node p1967 p1967) (node p1968 p1968)) (node (node p1968 p1968) p1968))) (node p1968 p1968))) (node (node (node p1967 p1967) (node p1968 p1968)) (node (node p1968 p1968) p1968))) (node (node (node (node p1966 p1966) (node (node (node p1967 p1967) (node p1968 p1968)) (node (node p1968 p1968) p1968))) (node p1968 p1968)) v2) := by
                    intro h
                    obtain ⟨p2161, p2162, p2163, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn234 : ¬ c2 (node (node (node (node p1968 p1968) (node p1968 p1968)) (node (node (node p1966 p1966) (node (node (node p1967 p1967) (node p1968 p1968)) (node (node p1968 p1968) p1968))) (node p1968 p1968))) (node (node (node p1967 p1967) (node p1968 p1968)) (node (node p1968 p1968) p1968))) (node (node (node (node p1966 p1966) (node (node (node p1967 p1967) (node p1968 p1968)) (node (node p1968 p1968) p1968))) (node p1968 p1968)) v2) := by
                    intro h
                    obtain ⟨p2164, p2165, p2166, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn235 : ¬ c3 (node (node (node (node p1968 p1968) (node p1968 p1968)) (node (node (node p1966 p1966) (node (node (node p1967 p1967) (node p1968 p1968)) (node (node p1968 p1968) p1968))) (node p1968 p1968))) (node (node (node p1967 p1967) (node p1968 p1968)) (node (node p1968 p1968) p1968))) (node (node (node (node p1966 p1966) (node (node (node p1967 p1967) (node p1968 p1968)) (node (node p1968 p1968) p1968))) (node p1968 p1968)) v2) := by
                    intro h
                    obtain ⟨p2167, p2168, p2169, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hy236 : c4 (node (node (node (node p1968 p1968) (node p1968 p1968)) (node (node (node p1966 p1966) (node (node (node p1967 p1967) (node p1968 p1968)) (node (node p1968 p1968) p1968))) (node p1968 p1968))) (node (node (node p1967 p1967) (node p1968 p1968)) (node (node p1968 p1968) p1968))) (node (node (node (node p1966 p1966) (node (node (node p1967 p1967) (node p1968 p1968)) (node (node p1968 p1968) p1968))) (node p1968 p1968)) v2) := c4_intro (node p1968 p1968) p1966 (node (node (node p1967 p1967) (node p1968 p1968)) (node (node p1968 p1968) p1968)) (node p1968 p1968) v2
                  rw [op_c4 hn233 hn234 hn235 hy236]
                  show (node (node (node p1966 p1966) (node (node (node p1967 p1967) (node p1968 p1968)) (node (node p1968 p1968) p1968))) (node p1968 p1968)) = (node (node (node p1966 p1966) (node (node (node p1967 p1967) (node p1968 p1968)) (node (node p1968 p1968) p1968))) (node p1968 p1968))
                  rfl
            · by_cases hm237 : c7 v0 v1
              · obtain ⟨p2175, p2176, p2177, p2178, p2179, ea237, eb237⟩ := c7_elim hm237
                have e237_0 : (node (node (node p2175 p2175) (node (node (node p2176 p2176) (node (node (node p2177 p2177) p2178) p2179)) p2178)) (node (node (node p2177 p2177) p2178) p2179)) = v0 := by grind
                subst e237_0
                have e237_1 : (node (node (node p2177 p2177) p2178) p2179) = v1 := by grind
                subst e237_1
                rw [op_c7 hm19 hm54 hm83 hm120 hm171 hm200 hm237]
                show (node (node (node p2175 p2175) (node (node (node p2176 p2176) (node (node (node p2177 p2177) p2178) p2179)) p2178)) (node (node (node p2177 p2177) p2178) p2179)) = (op (op (node (node (node (node (node p2177 p2177) p2178) p2179) (node (node (node p2177 p2177) p2178) p2179)) (node (node (node p2175 p2175) (node (node (node p2176 p2176) (node (node (node p2177 p2177) p2178) p2179)) p2178)) (node (node (node p2177 p2177) p2178) p2179))) (node (node (node p2176 p2176) (node (node (node p2177 p2177) p2178) p2179)) p2178)) (op (node (node (node p2175 p2175) (node (node (node p2176 p2176) (node (node (node p2177 p2177) p2178) p2179)) p2178)) (node (node (node p2177 p2177) p2178) p2179)) v2))
                have hn238 : ¬ c1 (node (node (node (node (node p2177 p2177) p2178) p2179) (node (node (node p2177 p2177) p2178) p2179)) (node (node (node p2175 p2175) (node (node (node p2176 p2176) (node (node (node p2177 p2177) p2178) p2179)) p2178)) (node (node (node p2177 p2177) p2178) p2179))) (node (node (node p2176 p2176) (node (node (node p2177 p2177) p2178) p2179)) p2178) := by
                  intro h
                  obtain ⟨p2205, p2206, p2207, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn239 : ¬ c2 (node (node (node (node (node p2177 p2177) p2178) p2179) (node (node (node p2177 p2177) p2178) p2179)) (node (node (node p2175 p2175) (node (node (node p2176 p2176) (node (node (node p2177 p2177) p2178) p2179)) p2178)) (node (node (node p2177 p2177) p2178) p2179))) (node (node (node p2176 p2176) (node (node (node p2177 p2177) p2178) p2179)) p2178) := by
                  intro h
                  obtain ⟨p2208, p2209, p2210, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn240 : ¬ c3 (node (node (node (node (node p2177 p2177) p2178) p2179) (node (node (node p2177 p2177) p2178) p2179)) (node (node (node p2175 p2175) (node (node (node p2176 p2176) (node (node (node p2177 p2177) p2178) p2179)) p2178)) (node (node (node p2177 p2177) p2178) p2179))) (node (node (node p2176 p2176) (node (node (node p2177 p2177) p2178) p2179)) p2178) := by
                  intro h
                  obtain ⟨p2211, p2212, p2213, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn241 : ¬ c4 (node (node (node (node (node p2177 p2177) p2178) p2179) (node (node (node p2177 p2177) p2178) p2179)) (node (node (node p2175 p2175) (node (node (node p2176 p2176) (node (node (node p2177 p2177) p2178) p2179)) p2178)) (node (node (node p2177 p2177) p2178) p2179))) (node (node (node p2176 p2176) (node (node (node p2177 p2177) p2178) p2179)) p2178) := by
                  intro h
                  obtain ⟨p2214, p2215, p2216, p2217, p2218, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn242 : ¬ c5 (node (node (node (node (node p2177 p2177) p2178) p2179) (node (node (node p2177 p2177) p2178) p2179)) (node (node (node p2175 p2175) (node (node (node p2176 p2176) (node (node (node p2177 p2177) p2178) p2179)) p2178)) (node (node (node p2177 p2177) p2178) p2179))) (node (node (node p2176 p2176) (node (node (node p2177 p2177) p2178) p2179)) p2178) := by
                  intro h
                  obtain ⟨p2219, p2220, p2221, ea, eb⟩ := c5_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn243 : ¬ c6 (node (node (node (node (node p2177 p2177) p2178) p2179) (node (node (node p2177 p2177) p2178) p2179)) (node (node (node p2175 p2175) (node (node (node p2176 p2176) (node (node (node p2177 p2177) p2178) p2179)) p2178)) (node (node (node p2177 p2177) p2178) p2179))) (node (node (node p2176 p2176) (node (node (node p2177 p2177) p2178) p2179)) p2178) := by
                  intro h
                  obtain ⟨p2222, p2223, p2224, ea, eb⟩ := c6_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn244 : ¬ c7 (node (node (node (node (node p2177 p2177) p2178) p2179) (node (node (node p2177 p2177) p2178) p2179)) (node (node (node p2175 p2175) (node (node (node p2176 p2176) (node (node (node p2177 p2177) p2178) p2179)) p2178)) (node (node (node p2177 p2177) p2178) p2179))) (node (node (node p2176 p2176) (node (node (node p2177 p2177) p2178) p2179)) p2178) := by
                  intro h
                  obtain ⟨p2225, p2226, p2227, p2228, p2229, ea, eb⟩ := c7_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn245 : ¬ c8 (node (node (node (node (node p2177 p2177) p2178) p2179) (node (node (node p2177 p2177) p2178) p2179)) (node (node (node p2175 p2175) (node (node (node p2176 p2176) (node (node (node p2177 p2177) p2178) p2179)) p2178)) (node (node (node p2177 p2177) p2178) p2179))) (node (node (node p2176 p2176) (node (node (node p2177 p2177) p2178) p2179)) p2178) := by
                  intro h
                  obtain ⟨p2230, p2231, p2232, ea, eb⟩ := c8_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn246 : ¬ c9 (node (node (node (node (node p2177 p2177) p2178) p2179) (node (node (node p2177 p2177) p2178) p2179)) (node (node (node p2175 p2175) (node (node (node p2176 p2176) (node (node (node p2177 p2177) p2178) p2179)) p2178)) (node (node (node p2177 p2177) p2178) p2179))) (node (node (node p2176 p2176) (node (node (node p2177 p2177) p2178) p2179)) p2178) := by
                  intro h
                  obtain ⟨p2233, p2234, p2235, p2236, p2237, ea, eb⟩ := c9_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                rw [op_free hn238 hn239 hn240 hn241 hn242 hn243 hn244 hn245 hn246]
                show (node (node (node p2175 p2175) (node (node (node p2176 p2176) (node (node (node p2177 p2177) p2178) p2179)) p2178)) (node (node (node p2177 p2177) p2178) p2179)) = (op (node (node (node (node (node (node p2177 p2177) p2178) p2179) (node (node (node p2177 p2177) p2178) p2179)) (node (node (node p2175 p2175) (node (node (node p2176 p2176) (node (node (node p2177 p2177) p2178) p2179)) p2178)) (node (node (node p2177 p2177) p2178) p2179))) (node (node (node p2176 p2176) (node (node (node p2177 p2177) p2178) p2179)) p2178)) (op (node (node (node p2175 p2175) (node (node (node p2176 p2176) (node (node (node p2177 p2177) p2178) p2179)) p2178)) (node (node (node p2177 p2177) p2178) p2179)) v2))
                have hn247 : ¬ c1 (node (node (node p2175 p2175) (node (node (node p2176 p2176) (node (node (node p2177 p2177) p2178) p2179)) p2178)) (node (node (node p2177 p2177) p2178) p2179)) v2 := by
                  intro h
                  obtain ⟨p2238, p2239, p2240, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn248 : ¬ c2 (node (node (node p2175 p2175) (node (node (node p2176 p2176) (node (node (node p2177 p2177) p2178) p2179)) p2178)) (node (node (node p2177 p2177) p2178) p2179)) v2 := by
                  intro h
                  obtain ⟨p2241, p2242, p2243, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn249 : ¬ c3 (node (node (node p2175 p2175) (node (node (node p2176 p2176) (node (node (node p2177 p2177) p2178) p2179)) p2178)) (node (node (node p2177 p2177) p2178) p2179)) v2 := by
                  intro h
                  obtain ⟨p2244, p2245, p2246, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                by_cases hm250 : c4 (node (node (node p2175 p2175) (node (node (node p2176 p2176) (node (node (node p2177 p2177) p2178) p2179)) p2178)) (node (node (node p2177 p2177) p2178) p2179)) v2
                · obtain ⟨p2247, p2248, p2249, p2250, p2251, ea250, eb250⟩ := c4_elim hm250
                  have e250_0 : (node (node (node (node p2176 p2176) (node (node (node p2177 p2177) p2178) p2179)) p2178) p2251) = v2 := by grind
                  subst e250_0
                  have e250_1 : p2175 = p2247 := by grind
                  subst e250_1
                  have e250_2 : p2176 = p2248 := by grind
                  subst e250_2
                  have e250_3 : (node (node (node p2177 p2177) p2178) p2179) = p2249 := by grind
                  subst e250_3
                  have e250_4 : p2178 = p2250 := by grind
                  subst e250_4
                  rw [op_c4 hn247 hn248 hn249 hm250]
                  show (node (node (node p2175 p2175) (node (node (node p2176 p2176) (node (node (node p2177 p2177) p2178) p2179)) p2178)) (node (node (node p2177 p2177) p2178) p2179)) = (op (node (node (node (node (node (node p2177 p2177) p2178) p2179) (node (node (node p2177 p2177) p2178) p2179)) (node (node (node p2175 p2175) (node (node (node p2176 p2176) (node (node (node p2177 p2177) p2178) p2179)) p2178)) (node (node (node p2177 p2177) p2178) p2179))) (node (node (node p2176 p2176) (node (node (node p2177 p2177) p2178) p2179)) p2178)) (node (node (node p2176 p2176) (node (node (node p2177 p2177) p2178) p2179)) p2178))
                  have hn251 : ¬ c1 (node (node (node (node (node (node p2177 p2177) p2178) p2179) (node (node (node p2177 p2177) p2178) p2179)) (node (node (node p2175 p2175) (node (node (node p2176 p2176) (node (node (node p2177 p2177) p2178) p2179)) p2178)) (node (node (node p2177 p2177) p2178) p2179))) (node (node (node p2176 p2176) (node (node (node p2177 p2177) p2178) p2179)) p2178)) (node (node (node p2176 p2176) (node (node (node p2177 p2177) p2178) p2179)) p2178) := by
                    intro h
                    obtain ⟨p2277, p2278, p2279, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn252 : ¬ c2 (node (node (node (node (node (node p2177 p2177) p2178) p2179) (node (node (node p2177 p2177) p2178) p2179)) (node (node (node p2175 p2175) (node (node (node p2176 p2176) (node (node (node p2177 p2177) p2178) p2179)) p2178)) (node (node (node p2177 p2177) p2178) p2179))) (node (node (node p2176 p2176) (node (node (node p2177 p2177) p2178) p2179)) p2178)) (node (node (node p2176 p2176) (node (node (node p2177 p2177) p2178) p2179)) p2178) := by
                    intro h
                    obtain ⟨p2280, p2281, p2282, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn253 : ¬ c3 (node (node (node (node (node (node p2177 p2177) p2178) p2179) (node (node (node p2177 p2177) p2178) p2179)) (node (node (node p2175 p2175) (node (node (node p2176 p2176) (node (node (node p2177 p2177) p2178) p2179)) p2178)) (node (node (node p2177 p2177) p2178) p2179))) (node (node (node p2176 p2176) (node (node (node p2177 p2177) p2178) p2179)) p2178)) (node (node (node p2176 p2176) (node (node (node p2177 p2177) p2178) p2179)) p2178) := by
                    intro h
                    obtain ⟨p2283, p2284, p2285, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn254 : ¬ c4 (node (node (node (node (node (node p2177 p2177) p2178) p2179) (node (node (node p2177 p2177) p2178) p2179)) (node (node (node p2175 p2175) (node (node (node p2176 p2176) (node (node (node p2177 p2177) p2178) p2179)) p2178)) (node (node (node p2177 p2177) p2178) p2179))) (node (node (node p2176 p2176) (node (node (node p2177 p2177) p2178) p2179)) p2178)) (node (node (node p2176 p2176) (node (node (node p2177 p2177) p2178) p2179)) p2178) := by
                    intro h
                    obtain ⟨p2286, p2287, p2288, p2289, p2290, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn255 : ¬ c5 (node (node (node (node (node (node p2177 p2177) p2178) p2179) (node (node (node p2177 p2177) p2178) p2179)) (node (node (node p2175 p2175) (node (node (node p2176 p2176) (node (node (node p2177 p2177) p2178) p2179)) p2178)) (node (node (node p2177 p2177) p2178) p2179))) (node (node (node p2176 p2176) (node (node (node p2177 p2177) p2178) p2179)) p2178)) (node (node (node p2176 p2176) (node (node (node p2177 p2177) p2178) p2179)) p2178) := by
                    intro h
                    obtain ⟨p2291, p2292, p2293, ea, eb⟩ := c5_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn256 : ¬ c6 (node (node (node (node (node (node p2177 p2177) p2178) p2179) (node (node (node p2177 p2177) p2178) p2179)) (node (node (node p2175 p2175) (node (node (node p2176 p2176) (node (node (node p2177 p2177) p2178) p2179)) p2178)) (node (node (node p2177 p2177) p2178) p2179))) (node (node (node p2176 p2176) (node (node (node p2177 p2177) p2178) p2179)) p2178)) (node (node (node p2176 p2176) (node (node (node p2177 p2177) p2178) p2179)) p2178) := by
                    intro h
                    obtain ⟨p2294, p2295, p2296, ea, eb⟩ := c6_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hy257 : c7 (node (node (node (node (node (node p2177 p2177) p2178) p2179) (node (node (node p2177 p2177) p2178) p2179)) (node (node (node p2175 p2175) (node (node (node p2176 p2176) (node (node (node p2177 p2177) p2178) p2179)) p2178)) (node (node (node p2177 p2177) p2178) p2179))) (node (node (node p2176 p2176) (node (node (node p2177 p2177) p2178) p2179)) p2178)) (node (node (node p2176 p2176) (node (node (node p2177 p2177) p2178) p2179)) p2178) := c7_intro (node (node (node p2177 p2177) p2178) p2179) p2175 p2176 (node (node (node p2177 p2177) p2178) p2179) p2178
                  rw [op_c7 hn251 hn252 hn253 hn254 hn255 hn256 hy257]
                  show (node (node (node p2175 p2175) (node (node (node p2176 p2176) (node (node (node p2177 p2177) p2178) p2179)) p2178)) (node (node (node p2177 p2177) p2178) p2179)) = (node (node (node p2175 p2175) (node (node (node p2176 p2176) (node (node (node p2177 p2177) p2178) p2179)) p2178)) (node (node (node p2177 p2177) p2178) p2179))
                  rfl
                · have hn258 : ¬ c5 (node (node (node p2175 p2175) (node (node (node p2176 p2176) (node (node (node p2177 p2177) p2178) p2179)) p2178)) (node (node (node p2177 p2177) p2178) p2179)) v2 := by
                    intro h
                    obtain ⟨p2302, p2303, p2304, ea, eb⟩ := c5_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn259 : ¬ c6 (node (node (node p2175 p2175) (node (node (node p2176 p2176) (node (node (node p2177 p2177) p2178) p2179)) p2178)) (node (node (node p2177 p2177) p2178) p2179)) v2 := by
                    intro h
                    obtain ⟨p2305, p2306, p2307, ea, eb⟩ := c6_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  by_cases hm260 : c7 (node (node (node p2175 p2175) (node (node (node p2176 p2176) (node (node (node p2177 p2177) p2178) p2179)) p2178)) (node (node (node p2177 p2177) p2178) p2179)) v2
                  · obtain ⟨p2308, p2309, p2310, p2311, p2312, ea260, eb260⟩ := c7_elim hm260
                    have e260_0 : (node (node (node p2177 p2177) p2178) p2179) = v2 := by grind
                    subst e260_0
                    have e260_1 : p2175 = p2308 := by grind
                    subst e260_1
                    have e260_2 : p2176 = p2309 := by grind
                    subst e260_2
                    have e260_3 : p2177 = p2310 := by grind
                    subst e260_3
                    have e260_4 : p2178 = p2311 := by grind
                    subst e260_4
                    have e260_5 : p2179 = p2312 := by grind
                    subst e260_5
                    rw [op_c7 hn247 hn248 hn249 hm250 hn258 hn259 hm260]
                    show (node (node (node p2175 p2175) (node (node (node p2176 p2176) (node (node (node p2177 p2177) p2178) p2179)) p2178)) (node (node (node p2177 p2177) p2178) p2179)) = (op (node (node (node (node (node (node p2177 p2177) p2178) p2179) (node (node (node p2177 p2177) p2178) p2179)) (node (node (node p2175 p2175) (node (node (node p2176 p2176) (node (node (node p2177 p2177) p2178) p2179)) p2178)) (node (node (node p2177 p2177) p2178) p2179))) (node (node (node p2176 p2176) (node (node (node p2177 p2177) p2178) p2179)) p2178)) (node (node (node p2176 p2176) (node (node (node p2177 p2177) p2178) p2179)) p2178))
                    have hn261 : ¬ c1 (node (node (node (node (node (node p2177 p2177) p2178) p2179) (node (node (node p2177 p2177) p2178) p2179)) (node (node (node p2175 p2175) (node (node (node p2176 p2176) (node (node (node p2177 p2177) p2178) p2179)) p2178)) (node (node (node p2177 p2177) p2178) p2179))) (node (node (node p2176 p2176) (node (node (node p2177 p2177) p2178) p2179)) p2178)) (node (node (node p2176 p2176) (node (node (node p2177 p2177) p2178) p2179)) p2178) := by
                      intro h
                      obtain ⟨p2343, p2344, p2345, ea, eb⟩ := c1_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn262 : ¬ c2 (node (node (node (node (node (node p2177 p2177) p2178) p2179) (node (node (node p2177 p2177) p2178) p2179)) (node (node (node p2175 p2175) (node (node (node p2176 p2176) (node (node (node p2177 p2177) p2178) p2179)) p2178)) (node (node (node p2177 p2177) p2178) p2179))) (node (node (node p2176 p2176) (node (node (node p2177 p2177) p2178) p2179)) p2178)) (node (node (node p2176 p2176) (node (node (node p2177 p2177) p2178) p2179)) p2178) := by
                      intro h
                      obtain ⟨p2346, p2347, p2348, ea, eb⟩ := c2_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn263 : ¬ c3 (node (node (node (node (node (node p2177 p2177) p2178) p2179) (node (node (node p2177 p2177) p2178) p2179)) (node (node (node p2175 p2175) (node (node (node p2176 p2176) (node (node (node p2177 p2177) p2178) p2179)) p2178)) (node (node (node p2177 p2177) p2178) p2179))) (node (node (node p2176 p2176) (node (node (node p2177 p2177) p2178) p2179)) p2178)) (node (node (node p2176 p2176) (node (node (node p2177 p2177) p2178) p2179)) p2178) := by
                      intro h
                      obtain ⟨p2349, p2350, p2351, ea, eb⟩ := c3_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn264 : ¬ c4 (node (node (node (node (node (node p2177 p2177) p2178) p2179) (node (node (node p2177 p2177) p2178) p2179)) (node (node (node p2175 p2175) (node (node (node p2176 p2176) (node (node (node p2177 p2177) p2178) p2179)) p2178)) (node (node (node p2177 p2177) p2178) p2179))) (node (node (node p2176 p2176) (node (node (node p2177 p2177) p2178) p2179)) p2178)) (node (node (node p2176 p2176) (node (node (node p2177 p2177) p2178) p2179)) p2178) := by
                      intro h
                      obtain ⟨p2352, p2353, p2354, p2355, p2356, ea, eb⟩ := c4_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn265 : ¬ c5 (node (node (node (node (node (node p2177 p2177) p2178) p2179) (node (node (node p2177 p2177) p2178) p2179)) (node (node (node p2175 p2175) (node (node (node p2176 p2176) (node (node (node p2177 p2177) p2178) p2179)) p2178)) (node (node (node p2177 p2177) p2178) p2179))) (node (node (node p2176 p2176) (node (node (node p2177 p2177) p2178) p2179)) p2178)) (node (node (node p2176 p2176) (node (node (node p2177 p2177) p2178) p2179)) p2178) := by
                      intro h
                      obtain ⟨p2357, p2358, p2359, ea, eb⟩ := c5_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn266 : ¬ c6 (node (node (node (node (node (node p2177 p2177) p2178) p2179) (node (node (node p2177 p2177) p2178) p2179)) (node (node (node p2175 p2175) (node (node (node p2176 p2176) (node (node (node p2177 p2177) p2178) p2179)) p2178)) (node (node (node p2177 p2177) p2178) p2179))) (node (node (node p2176 p2176) (node (node (node p2177 p2177) p2178) p2179)) p2178)) (node (node (node p2176 p2176) (node (node (node p2177 p2177) p2178) p2179)) p2178) := by
                      intro h
                      obtain ⟨p2360, p2361, p2362, ea, eb⟩ := c6_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hy267 : c7 (node (node (node (node (node (node p2177 p2177) p2178) p2179) (node (node (node p2177 p2177) p2178) p2179)) (node (node (node p2175 p2175) (node (node (node p2176 p2176) (node (node (node p2177 p2177) p2178) p2179)) p2178)) (node (node (node p2177 p2177) p2178) p2179))) (node (node (node p2176 p2176) (node (node (node p2177 p2177) p2178) p2179)) p2178)) (node (node (node p2176 p2176) (node (node (node p2177 p2177) p2178) p2179)) p2178) := c7_intro (node (node (node p2177 p2177) p2178) p2179) p2175 p2176 (node (node (node p2177 p2177) p2178) p2179) p2178
                    rw [op_c7 hn261 hn262 hn263 hn264 hn265 hn266 hy267]
                    show (node (node (node p2175 p2175) (node (node (node p2176 p2176) (node (node (node p2177 p2177) p2178) p2179)) p2178)) (node (node (node p2177 p2177) p2178) p2179)) = (node (node (node p2175 p2175) (node (node (node p2176 p2176) (node (node (node p2177 p2177) p2178) p2179)) p2178)) (node (node (node p2177 p2177) p2178) p2179))
                    rfl
                  · have hn268 : ¬ c8 (node (node (node p2175 p2175) (node (node (node p2176 p2176) (node (node (node p2177 p2177) p2178) p2179)) p2178)) (node (node (node p2177 p2177) p2178) p2179)) v2 := by
                      intro h
                      obtain ⟨p2368, p2369, p2370, ea, eb⟩ := c8_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn269 : ¬ c9 (node (node (node p2175 p2175) (node (node (node p2176 p2176) (node (node (node p2177 p2177) p2178) p2179)) p2178)) (node (node (node p2177 p2177) p2178) p2179)) v2 := by
                      intro h
                      obtain ⟨p2371, p2372, p2373, p2374, p2375, ea, eb⟩ := c9_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    rw [op_free hn247 hn248 hn249 hm250 hn258 hn259 hm260 hn268 hn269]
                    show (node (node (node p2175 p2175) (node (node (node p2176 p2176) (node (node (node p2177 p2177) p2178) p2179)) p2178)) (node (node (node p2177 p2177) p2178) p2179)) = (op (node (node (node (node (node (node p2177 p2177) p2178) p2179) (node (node (node p2177 p2177) p2178) p2179)) (node (node (node p2175 p2175) (node (node (node p2176 p2176) (node (node (node p2177 p2177) p2178) p2179)) p2178)) (node (node (node p2177 p2177) p2178) p2179))) (node (node (node p2176 p2176) (node (node (node p2177 p2177) p2178) p2179)) p2178)) (node (node (node (node p2175 p2175) (node (node (node p2176 p2176) (node (node (node p2177 p2177) p2178) p2179)) p2178)) (node (node (node p2177 p2177) p2178) p2179)) v2))
                    have hn270 : ¬ c1 (node (node (node (node (node (node p2177 p2177) p2178) p2179) (node (node (node p2177 p2177) p2178) p2179)) (node (node (node p2175 p2175) (node (node (node p2176 p2176) (node (node (node p2177 p2177) p2178) p2179)) p2178)) (node (node (node p2177 p2177) p2178) p2179))) (node (node (node p2176 p2176) (node (node (node p2177 p2177) p2178) p2179)) p2178)) (node (node (node (node p2175 p2175) (node (node (node p2176 p2176) (node (node (node p2177 p2177) p2178) p2179)) p2178)) (node (node (node p2177 p2177) p2178) p2179)) v2) := by
                      intro h
                      obtain ⟨p2376, p2377, p2378, ea, eb⟩ := c1_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn271 : ¬ c2 (node (node (node (node (node (node p2177 p2177) p2178) p2179) (node (node (node p2177 p2177) p2178) p2179)) (node (node (node p2175 p2175) (node (node (node p2176 p2176) (node (node (node p2177 p2177) p2178) p2179)) p2178)) (node (node (node p2177 p2177) p2178) p2179))) (node (node (node p2176 p2176) (node (node (node p2177 p2177) p2178) p2179)) p2178)) (node (node (node (node p2175 p2175) (node (node (node p2176 p2176) (node (node (node p2177 p2177) p2178) p2179)) p2178)) (node (node (node p2177 p2177) p2178) p2179)) v2) := by
                      intro h
                      obtain ⟨p2379, p2380, p2381, ea, eb⟩ := c2_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn272 : ¬ c3 (node (node (node (node (node (node p2177 p2177) p2178) p2179) (node (node (node p2177 p2177) p2178) p2179)) (node (node (node p2175 p2175) (node (node (node p2176 p2176) (node (node (node p2177 p2177) p2178) p2179)) p2178)) (node (node (node p2177 p2177) p2178) p2179))) (node (node (node p2176 p2176) (node (node (node p2177 p2177) p2178) p2179)) p2178)) (node (node (node (node p2175 p2175) (node (node (node p2176 p2176) (node (node (node p2177 p2177) p2178) p2179)) p2178)) (node (node (node p2177 p2177) p2178) p2179)) v2) := by
                      intro h
                      obtain ⟨p2382, p2383, p2384, ea, eb⟩ := c3_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hy273 : c4 (node (node (node (node (node (node p2177 p2177) p2178) p2179) (node (node (node p2177 p2177) p2178) p2179)) (node (node (node p2175 p2175) (node (node (node p2176 p2176) (node (node (node p2177 p2177) p2178) p2179)) p2178)) (node (node (node p2177 p2177) p2178) p2179))) (node (node (node p2176 p2176) (node (node (node p2177 p2177) p2178) p2179)) p2178)) (node (node (node (node p2175 p2175) (node (node (node p2176 p2176) (node (node (node p2177 p2177) p2178) p2179)) p2178)) (node (node (node p2177 p2177) p2178) p2179)) v2) := c4_intro (node (node (node p2177 p2177) p2178) p2179) p2175 (node (node (node p2176 p2176) (node (node (node p2177 p2177) p2178) p2179)) p2178) (node (node (node p2177 p2177) p2178) p2179) v2
                    rw [op_c4 hn270 hn271 hn272 hy273]
                    show (node (node (node p2175 p2175) (node (node (node p2176 p2176) (node (node (node p2177 p2177) p2178) p2179)) p2178)) (node (node (node p2177 p2177) p2178) p2179)) = (node (node (node p2175 p2175) (node (node (node p2176 p2176) (node (node (node p2177 p2177) p2178) p2179)) p2178)) (node (node (node p2177 p2177) p2178) p2179))
                    rfl
              · by_cases hm274 : c8 v0 v1
                · obtain ⟨p2390, p2391, p2392, ea274, eb274⟩ := c8_elim hm274
                  have e274_0 : (node (node (node p2390 p2390) (node (node (node p2391 p2391) (node p2392 p2392)) (node (node p2392 p2392) p2392))) (node (node (node (node p2391 p2391) (node p2392 p2392)) (node (node p2392 p2392) p2392)) p2390)) = v0 := by grind
                  subst e274_0
                  have e274_1 : (node p2392 p2392) = v1 := by grind
                  subst e274_1
                  rw [op_c8 hm19 hm54 hm83 hm120 hm171 hm200 hm237 hm274]
                  show (node (node (node p2390 p2390) (node (node (node p2391 p2391) (node p2392 p2392)) (node (node p2392 p2392) p2392))) (node (node (node (node p2391 p2391) (node p2392 p2392)) (node (node p2392 p2392) p2392)) p2390)) = (op (op (node (node (node p2392 p2392) (node p2392 p2392)) (node (node (node p2390 p2390) (node (node (node p2391 p2391) (node p2392 p2392)) (node (node p2392 p2392) p2392))) (node (node (node (node p2391 p2391) (node p2392 p2392)) (node (node p2392 p2392) p2392)) p2390))) (node (node (node p2391 p2391) (node p2392 p2392)) (node (node p2392 p2392) p2392))) (op (node (node (node p2390 p2390) (node (node (node p2391 p2391) (node p2392 p2392)) (node (node p2392 p2392) p2392))) (node (node (node (node p2391 p2391) (node p2392 p2392)) (node (node p2392 p2392) p2392)) p2390)) v2))
                  have hn275 : ¬ c1 (node (node (node p2392 p2392) (node p2392 p2392)) (node (node (node p2390 p2390) (node (node (node p2391 p2391) (node p2392 p2392)) (node (node p2392 p2392) p2392))) (node (node (node (node p2391 p2391) (node p2392 p2392)) (node (node p2392 p2392) p2392)) p2390))) (node (node (node p2391 p2391) (node p2392 p2392)) (node (node p2392 p2392) p2392)) := by
                    intro h
                    obtain ⟨p2421, p2422, p2423, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn276 : ¬ c2 (node (node (node p2392 p2392) (node p2392 p2392)) (node (node (node p2390 p2390) (node (node (node p2391 p2391) (node p2392 p2392)) (node (node p2392 p2392) p2392))) (node (node (node (node p2391 p2391) (node p2392 p2392)) (node (node p2392 p2392) p2392)) p2390))) (node (node (node p2391 p2391) (node p2392 p2392)) (node (node p2392 p2392) p2392)) := by
                    intro h
                    obtain ⟨p2424, p2425, p2426, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn277 : ¬ c3 (node (node (node p2392 p2392) (node p2392 p2392)) (node (node (node p2390 p2390) (node (node (node p2391 p2391) (node p2392 p2392)) (node (node p2392 p2392) p2392))) (node (node (node (node p2391 p2391) (node p2392 p2392)) (node (node p2392 p2392) p2392)) p2390))) (node (node (node p2391 p2391) (node p2392 p2392)) (node (node p2392 p2392) p2392)) := by
                    intro h
                    obtain ⟨p2427, p2428, p2429, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn278 : ¬ c4 (node (node (node p2392 p2392) (node p2392 p2392)) (node (node (node p2390 p2390) (node (node (node p2391 p2391) (node p2392 p2392)) (node (node p2392 p2392) p2392))) (node (node (node (node p2391 p2391) (node p2392 p2392)) (node (node p2392 p2392) p2392)) p2390))) (node (node (node p2391 p2391) (node p2392 p2392)) (node (node p2392 p2392) p2392)) := by
                    intro h
                    obtain ⟨p2430, p2431, p2432, p2433, p2434, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn279 : ¬ c5 (node (node (node p2392 p2392) (node p2392 p2392)) (node (node (node p2390 p2390) (node (node (node p2391 p2391) (node p2392 p2392)) (node (node p2392 p2392) p2392))) (node (node (node (node p2391 p2391) (node p2392 p2392)) (node (node p2392 p2392) p2392)) p2390))) (node (node (node p2391 p2391) (node p2392 p2392)) (node (node p2392 p2392) p2392)) := by
                    intro h
                    obtain ⟨p2435, p2436, p2437, ea, eb⟩ := c5_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn280 : ¬ c6 (node (node (node p2392 p2392) (node p2392 p2392)) (node (node (node p2390 p2390) (node (node (node p2391 p2391) (node p2392 p2392)) (node (node p2392 p2392) p2392))) (node (node (node (node p2391 p2391) (node p2392 p2392)) (node (node p2392 p2392) p2392)) p2390))) (node (node (node p2391 p2391) (node p2392 p2392)) (node (node p2392 p2392) p2392)) := by
                    intro h
                    obtain ⟨p2438, p2439, p2440, ea, eb⟩ := c6_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn281 : ¬ c7 (node (node (node p2392 p2392) (node p2392 p2392)) (node (node (node p2390 p2390) (node (node (node p2391 p2391) (node p2392 p2392)) (node (node p2392 p2392) p2392))) (node (node (node (node p2391 p2391) (node p2392 p2392)) (node (node p2392 p2392) p2392)) p2390))) (node (node (node p2391 p2391) (node p2392 p2392)) (node (node p2392 p2392) p2392)) := by
                    intro h
                    obtain ⟨p2441, p2442, p2443, p2444, p2445, ea, eb⟩ := c7_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn282 : ¬ c8 (node (node (node p2392 p2392) (node p2392 p2392)) (node (node (node p2390 p2390) (node (node (node p2391 p2391) (node p2392 p2392)) (node (node p2392 p2392) p2392))) (node (node (node (node p2391 p2391) (node p2392 p2392)) (node (node p2392 p2392) p2392)) p2390))) (node (node (node p2391 p2391) (node p2392 p2392)) (node (node p2392 p2392) p2392)) := by
                    intro h
                    obtain ⟨p2446, p2447, p2448, ea, eb⟩ := c8_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn283 : ¬ c9 (node (node (node p2392 p2392) (node p2392 p2392)) (node (node (node p2390 p2390) (node (node (node p2391 p2391) (node p2392 p2392)) (node (node p2392 p2392) p2392))) (node (node (node (node p2391 p2391) (node p2392 p2392)) (node (node p2392 p2392) p2392)) p2390))) (node (node (node p2391 p2391) (node p2392 p2392)) (node (node p2392 p2392) p2392)) := by
                    intro h
                    obtain ⟨p2449, p2450, p2451, p2452, p2453, ea, eb⟩ := c9_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  rw [op_free hn275 hn276 hn277 hn278 hn279 hn280 hn281 hn282 hn283]
                  show (node (node (node p2390 p2390) (node (node (node p2391 p2391) (node p2392 p2392)) (node (node p2392 p2392) p2392))) (node (node (node (node p2391 p2391) (node p2392 p2392)) (node (node p2392 p2392) p2392)) p2390)) = (op (node (node (node (node p2392 p2392) (node p2392 p2392)) (node (node (node p2390 p2390) (node (node (node p2391 p2391) (node p2392 p2392)) (node (node p2392 p2392) p2392))) (node (node (node (node p2391 p2391) (node p2392 p2392)) (node (node p2392 p2392) p2392)) p2390))) (node (node (node p2391 p2391) (node p2392 p2392)) (node (node p2392 p2392) p2392))) (op (node (node (node p2390 p2390) (node (node (node p2391 p2391) (node p2392 p2392)) (node (node p2392 p2392) p2392))) (node (node (node (node p2391 p2391) (node p2392 p2392)) (node (node p2392 p2392) p2392)) p2390)) v2))
                  by_cases hm284 : c1 (node (node (node p2390 p2390) (node (node (node p2391 p2391) (node p2392 p2392)) (node (node p2392 p2392) p2392))) (node (node (node (node p2391 p2391) (node p2392 p2392)) (node (node p2392 p2392) p2392)) p2390)) v2
                  · obtain ⟨p2454, p2455, p2456, ea284, eb284⟩ := c1_elim hm284
                    have e284_0 : (node (node (node (node p2391 p2391) (node p2392 p2392)) (node (node p2392 p2392) p2392)) p2456) = v2 := by grind
                    subst e284_0
                    have e284_1 : p2390 = p2454 := by grind
                    subst e284_1
                    have e284_2 : (node (node (node p2391 p2391) (node p2392 p2392)) (node (node p2392 p2392) p2392)) = p2455 := by grind
                    subst e284_2
                    rw [op_c1 hm284]
                    show (node (node (node p2390 p2390) (node (node (node p2391 p2391) (node p2392 p2392)) (node (node p2392 p2392) p2392))) (node (node (node (node p2391 p2391) (node p2392 p2392)) (node (node p2392 p2392) p2392)) p2390)) = (op (node (node (node (node p2392 p2392) (node p2392 p2392)) (node (node (node p2390 p2390) (node (node (node p2391 p2391) (node p2392 p2392)) (node (node p2392 p2392) p2392))) (node (node (node (node p2391 p2391) (node p2392 p2392)) (node (node p2392 p2392) p2392)) p2390))) (node (node (node p2391 p2391) (node p2392 p2392)) (node (node p2392 p2392) p2392))) (node (node (node p2391 p2391) (node p2392 p2392)) (node (node p2392 p2392) p2392)))
                    have hn285 : ¬ c1 (node (node (node (node p2392 p2392) (node p2392 p2392)) (node (node (node p2390 p2390) (node (node (node p2391 p2391) (node p2392 p2392)) (node (node p2392 p2392) p2392))) (node (node (node (node p2391 p2391) (node p2392 p2392)) (node (node p2392 p2392) p2392)) p2390))) (node (node (node p2391 p2391) (node p2392 p2392)) (node (node p2392 p2392) p2392))) (node (node (node p2391 p2391) (node p2392 p2392)) (node (node p2392 p2392) p2392)) := by
                      intro h
                      obtain ⟨p2485, p2486, p2487, ea, eb⟩ := c1_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn286 : ¬ c2 (node (node (node (node p2392 p2392) (node p2392 p2392)) (node (node (node p2390 p2390) (node (node (node p2391 p2391) (node p2392 p2392)) (node (node p2392 p2392) p2392))) (node (node (node (node p2391 p2391) (node p2392 p2392)) (node (node p2392 p2392) p2392)) p2390))) (node (node (node p2391 p2391) (node p2392 p2392)) (node (node p2392 p2392) p2392))) (node (node (node p2391 p2391) (node p2392 p2392)) (node (node p2392 p2392) p2392)) := by
                      intro h
                      obtain ⟨p2488, p2489, p2490, ea, eb⟩ := c2_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hy287 : c3 (node (node (node (node p2392 p2392) (node p2392 p2392)) (node (node (node p2390 p2390) (node (node (node p2391 p2391) (node p2392 p2392)) (node (node p2392 p2392) p2392))) (node (node (node (node p2391 p2391) (node p2392 p2392)) (node (node p2392 p2392) p2392)) p2390))) (node (node (node p2391 p2391) (node p2392 p2392)) (node (node p2392 p2392) p2392))) (node (node (node p2391 p2391) (node p2392 p2392)) (node (node p2392 p2392) p2392)) := c3_intro (node p2392 p2392) p2390 (node (node (node p2391 p2391) (node p2392 p2392)) (node (node p2392 p2392) p2392))
                    rw [op_c3 hn285 hn286 hy287]
                    show (node (node (node p2390 p2390) (node (node (node p2391 p2391) (node p2392 p2392)) (node (node p2392 p2392) p2392))) (node (node (node (node p2391 p2391) (node p2392 p2392)) (node (node p2392 p2392) p2392)) p2390)) = (node (node (node p2390 p2390) (node (node (node p2391 p2391) (node p2392 p2392)) (node (node p2392 p2392) p2392))) (node (node (node (node p2391 p2391) (node p2392 p2392)) (node (node p2392 p2392) p2392)) p2390))
                    rfl
                  · have hn288 : ¬ c2 (node (node (node p2390 p2390) (node (node (node p2391 p2391) (node p2392 p2392)) (node (node p2392 p2392) p2392))) (node (node (node (node p2391 p2391) (node p2392 p2392)) (node (node p2392 p2392) p2392)) p2390)) v2 := by
                      intro h
                      obtain ⟨p2494, p2495, p2496, ea, eb⟩ := c2_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn289 : ¬ c3 (node (node (node p2390 p2390) (node (node (node p2391 p2391) (node p2392 p2392)) (node (node p2392 p2392) p2392))) (node (node (node (node p2391 p2391) (node p2392 p2392)) (node (node p2392 p2392) p2392)) p2390)) v2 := by
                      intro h
                      obtain ⟨p2497, p2498, p2499, ea, eb⟩ := c3_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn290 : ¬ c4 (node (node (node p2390 p2390) (node (node (node p2391 p2391) (node p2392 p2392)) (node (node p2392 p2392) p2392))) (node (node (node (node p2391 p2391) (node p2392 p2392)) (node (node p2392 p2392) p2392)) p2390)) v2 := by
                      intro h
                      obtain ⟨p2500, p2501, p2502, p2503, p2504, ea, eb⟩ := c4_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn291 : ¬ c5 (node (node (node p2390 p2390) (node (node (node p2391 p2391) (node p2392 p2392)) (node (node p2392 p2392) p2392))) (node (node (node (node p2391 p2391) (node p2392 p2392)) (node (node p2392 p2392) p2392)) p2390)) v2 := by
                      intro h
                      obtain ⟨p2505, p2506, p2507, ea, eb⟩ := c5_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      have w := c5_intro p2390 p2391 (node p2391 p2391)
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn292 : ¬ c6 (node (node (node p2390 p2390) (node (node (node p2391 p2391) (node p2392 p2392)) (node (node p2392 p2392) p2392))) (node (node (node (node p2391 p2391) (node p2392 p2392)) (node (node p2392 p2392) p2392)) p2390)) v2 := by
                      intro h
                      obtain ⟨p2525, p2526, p2527, ea, eb⟩ := c6_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn293 : ¬ c7 (node (node (node p2390 p2390) (node (node (node p2391 p2391) (node p2392 p2392)) (node (node p2392 p2392) p2392))) (node (node (node (node p2391 p2391) (node p2392 p2392)) (node (node p2392 p2392) p2392)) p2390)) v2 := by
                      intro h
                      obtain ⟨p2528, p2529, p2530, p2531, p2532, ea, eb⟩ := c7_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    by_cases hm294 : c8 (node (node (node p2390 p2390) (node (node (node p2391 p2391) (node p2392 p2392)) (node (node p2392 p2392) p2392))) (node (node (node (node p2391 p2391) (node p2392 p2392)) (node (node p2392 p2392) p2392)) p2390)) v2
                    · obtain ⟨p2533, p2534, p2535, ea294, eb294⟩ := c8_elim hm294
                      have e294_0 : (node p2392 p2392) = v2 := by grind
                      subst e294_0
                      have e294_1 : p2390 = p2533 := by grind
                      subst e294_1
                      have e294_2 : p2391 = p2534 := by grind
                      subst e294_2
                      have e294_3 : p2392 = p2535 := by grind
                      subst e294_3
                      rw [op_c8 hm284 hn288 hn289 hn290 hn291 hn292 hn293 hm294]
                      show (node (node (node p2390 p2390) (node (node (node p2391 p2391) (node p2392 p2392)) (node (node p2392 p2392) p2392))) (node (node (node (node p2391 p2391) (node p2392 p2392)) (node (node p2392 p2392) p2392)) p2390)) = (op (node (node (node (node p2392 p2392) (node p2392 p2392)) (node (node (node p2390 p2390) (node (node (node p2391 p2391) (node p2392 p2392)) (node (node p2392 p2392) p2392))) (node (node (node (node p2391 p2391) (node p2392 p2392)) (node (node p2392 p2392) p2392)) p2390))) (node (node (node p2391 p2391) (node p2392 p2392)) (node (node p2392 p2392) p2392))) (node (node (node p2391 p2391) (node p2392 p2392)) (node (node p2392 p2392) p2392)))
                      have hn295 : ¬ c1 (node (node (node (node p2392 p2392) (node p2392 p2392)) (node (node (node p2390 p2390) (node (node (node p2391 p2391) (node p2392 p2392)) (node (node p2392 p2392) p2392))) (node (node (node (node p2391 p2391) (node p2392 p2392)) (node (node p2392 p2392) p2392)) p2390))) (node (node (node p2391 p2391) (node p2392 p2392)) (node (node p2392 p2392) p2392))) (node (node (node p2391 p2391) (node p2392 p2392)) (node (node p2392 p2392) p2392)) := by
                        intro h
                        obtain ⟨p2567, p2568, p2569, ea, eb⟩ := c1_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn296 : ¬ c2 (node (node (node (node p2392 p2392) (node p2392 p2392)) (node (node (node p2390 p2390) (node (node (node p2391 p2391) (node p2392 p2392)) (node (node p2392 p2392) p2392))) (node (node (node (node p2391 p2391) (node p2392 p2392)) (node (node p2392 p2392) p2392)) p2390))) (node (node (node p2391 p2391) (node p2392 p2392)) (node (node p2392 p2392) p2392))) (node (node (node p2391 p2391) (node p2392 p2392)) (node (node p2392 p2392) p2392)) := by
                        intro h
                        obtain ⟨p2570, p2571, p2572, ea, eb⟩ := c2_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hy297 : c3 (node (node (node (node p2392 p2392) (node p2392 p2392)) (node (node (node p2390 p2390) (node (node (node p2391 p2391) (node p2392 p2392)) (node (node p2392 p2392) p2392))) (node (node (node (node p2391 p2391) (node p2392 p2392)) (node (node p2392 p2392) p2392)) p2390))) (node (node (node p2391 p2391) (node p2392 p2392)) (node (node p2392 p2392) p2392))) (node (node (node p2391 p2391) (node p2392 p2392)) (node (node p2392 p2392) p2392)) := c3_intro (node p2392 p2392) p2390 (node (node (node p2391 p2391) (node p2392 p2392)) (node (node p2392 p2392) p2392))
                      rw [op_c3 hn295 hn296 hy297]
                      show (node (node (node p2390 p2390) (node (node (node p2391 p2391) (node p2392 p2392)) (node (node p2392 p2392) p2392))) (node (node (node (node p2391 p2391) (node p2392 p2392)) (node (node p2392 p2392) p2392)) p2390)) = (node (node (node p2390 p2390) (node (node (node p2391 p2391) (node p2392 p2392)) (node (node p2392 p2392) p2392))) (node (node (node (node p2391 p2391) (node p2392 p2392)) (node (node p2392 p2392) p2392)) p2390))
                      rfl
                    · have hn298 : ¬ c9 (node (node (node p2390 p2390) (node (node (node p2391 p2391) (node p2392 p2392)) (node (node p2392 p2392) p2392))) (node (node (node (node p2391 p2391) (node p2392 p2392)) (node (node p2392 p2392) p2392)) p2390)) v2 := by
                        intro h
                        obtain ⟨p2576, p2577, p2578, p2579, p2580, ea, eb⟩ := c9_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      rw [op_free hm284 hn288 hn289 hn290 hn291 hn292 hn293 hm294 hn298]
                      show (node (node (node p2390 p2390) (node (node (node p2391 p2391) (node p2392 p2392)) (node (node p2392 p2392) p2392))) (node (node (node (node p2391 p2391) (node p2392 p2392)) (node (node p2392 p2392) p2392)) p2390)) = (op (node (node (node (node p2392 p2392) (node p2392 p2392)) (node (node (node p2390 p2390) (node (node (node p2391 p2391) (node p2392 p2392)) (node (node p2392 p2392) p2392))) (node (node (node (node p2391 p2391) (node p2392 p2392)) (node (node p2392 p2392) p2392)) p2390))) (node (node (node p2391 p2391) (node p2392 p2392)) (node (node p2392 p2392) p2392))) (node (node (node (node p2390 p2390) (node (node (node p2391 p2391) (node p2392 p2392)) (node (node p2392 p2392) p2392))) (node (node (node (node p2391 p2391) (node p2392 p2392)) (node (node p2392 p2392) p2392)) p2390)) v2))
                      have hn299 : ¬ c1 (node (node (node (node p2392 p2392) (node p2392 p2392)) (node (node (node p2390 p2390) (node (node (node p2391 p2391) (node p2392 p2392)) (node (node p2392 p2392) p2392))) (node (node (node (node p2391 p2391) (node p2392 p2392)) (node (node p2392 p2392) p2392)) p2390))) (node (node (node p2391 p2391) (node p2392 p2392)) (node (node p2392 p2392) p2392))) (node (node (node (node p2390 p2390) (node (node (node p2391 p2391) (node p2392 p2392)) (node (node p2392 p2392) p2392))) (node (node (node (node p2391 p2391) (node p2392 p2392)) (node (node p2392 p2392) p2392)) p2390)) v2) := by
                        intro h
                        obtain ⟨p2581, p2582, p2583, ea, eb⟩ := c1_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn300 : ¬ c2 (node (node (node (node p2392 p2392) (node p2392 p2392)) (node (node (node p2390 p2390) (node (node (node p2391 p2391) (node p2392 p2392)) (node (node p2392 p2392) p2392))) (node (node (node (node p2391 p2391) (node p2392 p2392)) (node (node p2392 p2392) p2392)) p2390))) (node (node (node p2391 p2391) (node p2392 p2392)) (node (node p2392 p2392) p2392))) (node (node (node (node p2390 p2390) (node (node (node p2391 p2391) (node p2392 p2392)) (node (node p2392 p2392) p2392))) (node (node (node (node p2391 p2391) (node p2392 p2392)) (node (node p2392 p2392) p2392)) p2390)) v2) := by
                        intro h
                        obtain ⟨p2584, p2585, p2586, ea, eb⟩ := c2_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn301 : ¬ c3 (node (node (node (node p2392 p2392) (node p2392 p2392)) (node (node (node p2390 p2390) (node (node (node p2391 p2391) (node p2392 p2392)) (node (node p2392 p2392) p2392))) (node (node (node (node p2391 p2391) (node p2392 p2392)) (node (node p2392 p2392) p2392)) p2390))) (node (node (node p2391 p2391) (node p2392 p2392)) (node (node p2392 p2392) p2392))) (node (node (node (node p2390 p2390) (node (node (node p2391 p2391) (node p2392 p2392)) (node (node p2392 p2392) p2392))) (node (node (node (node p2391 p2391) (node p2392 p2392)) (node (node p2392 p2392) p2392)) p2390)) v2) := by
                        intro h
                        obtain ⟨p2587, p2588, p2589, ea, eb⟩ := c3_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hy302 : c4 (node (node (node (node p2392 p2392) (node p2392 p2392)) (node (node (node p2390 p2390) (node (node (node p2391 p2391) (node p2392 p2392)) (node (node p2392 p2392) p2392))) (node (node (node (node p2391 p2391) (node p2392 p2392)) (node (node p2392 p2392) p2392)) p2390))) (node (node (node p2391 p2391) (node p2392 p2392)) (node (node p2392 p2392) p2392))) (node (node (node (node p2390 p2390) (node (node (node p2391 p2391) (node p2392 p2392)) (node (node p2392 p2392) p2392))) (node (node (node (node p2391 p2391) (node p2392 p2392)) (node (node p2392 p2392) p2392)) p2390)) v2) := c4_intro (node p2392 p2392) p2390 (node (node (node p2391 p2391) (node p2392 p2392)) (node (node p2392 p2392) p2392)) (node (node (node (node p2391 p2391) (node p2392 p2392)) (node (node p2392 p2392) p2392)) p2390) v2
                      rw [op_c4 hn299 hn300 hn301 hy302]
                      show (node (node (node p2390 p2390) (node (node (node p2391 p2391) (node p2392 p2392)) (node (node p2392 p2392) p2392))) (node (node (node (node p2391 p2391) (node p2392 p2392)) (node (node p2392 p2392) p2392)) p2390)) = (node (node (node p2390 p2390) (node (node (node p2391 p2391) (node p2392 p2392)) (node (node p2392 p2392) p2392))) (node (node (node (node p2391 p2391) (node p2392 p2392)) (node (node p2392 p2392) p2392)) p2390))
                      rfl
                · by_cases hm303 : c9 v0 v1
                  · obtain ⟨p2595, p2596, p2597, p2598, p2599, ea303, eb303⟩ := c9_elim hm303
                    have e303_0 : (node (node (node p2595 p2595) (node (node (node p2596 p2596) (node (node (node p2597 p2597) p2598) p2599)) p2598)) (node (node (node (node p2596 p2596) (node (node (node p2597 p2597) p2598) p2599)) p2598) p2595)) = v0 := by grind
                    subst e303_0
                    have e303_1 : (node (node (node p2597 p2597) p2598) p2599) = v1 := by grind
                    subst e303_1
                    rw [op_c9 hm19 hm54 hm83 hm120 hm171 hm200 hm237 hm274 hm303]
                    show (node (node (node p2595 p2595) (node (node (node p2596 p2596) (node (node (node p2597 p2597) p2598) p2599)) p2598)) (node (node (node (node p2596 p2596) (node (node (node p2597 p2597) p2598) p2599)) p2598) p2595)) = (op (op (node (node (node (node (node p2597 p2597) p2598) p2599) (node (node (node p2597 p2597) p2598) p2599)) (node (node (node p2595 p2595) (node (node (node p2596 p2596) (node (node (node p2597 p2597) p2598) p2599)) p2598)) (node (node (node (node p2596 p2596) (node (node (node p2597 p2597) p2598) p2599)) p2598) p2595))) (node (node (node p2596 p2596) (node (node (node p2597 p2597) p2598) p2599)) p2598)) (op (node (node (node p2595 p2595) (node (node (node p2596 p2596) (node (node (node p2597 p2597) p2598) p2599)) p2598)) (node (node (node (node p2596 p2596) (node (node (node p2597 p2597) p2598) p2599)) p2598) p2595)) v2))
                    have hn304 : ¬ c1 (node (node (node (node (node p2597 p2597) p2598) p2599) (node (node (node p2597 p2597) p2598) p2599)) (node (node (node p2595 p2595) (node (node (node p2596 p2596) (node (node (node p2597 p2597) p2598) p2599)) p2598)) (node (node (node (node p2596 p2596) (node (node (node p2597 p2597) p2598) p2599)) p2598) p2595))) (node (node (node p2596 p2596) (node (node (node p2597 p2597) p2598) p2599)) p2598) := by
                      intro h
                      obtain ⟨p2633, p2634, p2635, ea, eb⟩ := c1_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn305 : ¬ c2 (node (node (node (node (node p2597 p2597) p2598) p2599) (node (node (node p2597 p2597) p2598) p2599)) (node (node (node p2595 p2595) (node (node (node p2596 p2596) (node (node (node p2597 p2597) p2598) p2599)) p2598)) (node (node (node (node p2596 p2596) (node (node (node p2597 p2597) p2598) p2599)) p2598) p2595))) (node (node (node p2596 p2596) (node (node (node p2597 p2597) p2598) p2599)) p2598) := by
                      intro h
                      obtain ⟨p2636, p2637, p2638, ea, eb⟩ := c2_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn306 : ¬ c3 (node (node (node (node (node p2597 p2597) p2598) p2599) (node (node (node p2597 p2597) p2598) p2599)) (node (node (node p2595 p2595) (node (node (node p2596 p2596) (node (node (node p2597 p2597) p2598) p2599)) p2598)) (node (node (node (node p2596 p2596) (node (node (node p2597 p2597) p2598) p2599)) p2598) p2595))) (node (node (node p2596 p2596) (node (node (node p2597 p2597) p2598) p2599)) p2598) := by
                      intro h
                      obtain ⟨p2639, p2640, p2641, ea, eb⟩ := c3_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn307 : ¬ c4 (node (node (node (node (node p2597 p2597) p2598) p2599) (node (node (node p2597 p2597) p2598) p2599)) (node (node (node p2595 p2595) (node (node (node p2596 p2596) (node (node (node p2597 p2597) p2598) p2599)) p2598)) (node (node (node (node p2596 p2596) (node (node (node p2597 p2597) p2598) p2599)) p2598) p2595))) (node (node (node p2596 p2596) (node (node (node p2597 p2597) p2598) p2599)) p2598) := by
                      intro h
                      obtain ⟨p2642, p2643, p2644, p2645, p2646, ea, eb⟩ := c4_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn308 : ¬ c5 (node (node (node (node (node p2597 p2597) p2598) p2599) (node (node (node p2597 p2597) p2598) p2599)) (node (node (node p2595 p2595) (node (node (node p2596 p2596) (node (node (node p2597 p2597) p2598) p2599)) p2598)) (node (node (node (node p2596 p2596) (node (node (node p2597 p2597) p2598) p2599)) p2598) p2595))) (node (node (node p2596 p2596) (node (node (node p2597 p2597) p2598) p2599)) p2598) := by
                      intro h
                      obtain ⟨p2647, p2648, p2649, ea, eb⟩ := c5_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn309 : ¬ c6 (node (node (node (node (node p2597 p2597) p2598) p2599) (node (node (node p2597 p2597) p2598) p2599)) (node (node (node p2595 p2595) (node (node (node p2596 p2596) (node (node (node p2597 p2597) p2598) p2599)) p2598)) (node (node (node (node p2596 p2596) (node (node (node p2597 p2597) p2598) p2599)) p2598) p2595))) (node (node (node p2596 p2596) (node (node (node p2597 p2597) p2598) p2599)) p2598) := by
                      intro h
                      obtain ⟨p2650, p2651, p2652, ea, eb⟩ := c6_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn310 : ¬ c7 (node (node (node (node (node p2597 p2597) p2598) p2599) (node (node (node p2597 p2597) p2598) p2599)) (node (node (node p2595 p2595) (node (node (node p2596 p2596) (node (node (node p2597 p2597) p2598) p2599)) p2598)) (node (node (node (node p2596 p2596) (node (node (node p2597 p2597) p2598) p2599)) p2598) p2595))) (node (node (node p2596 p2596) (node (node (node p2597 p2597) p2598) p2599)) p2598) := by
                      intro h
                      obtain ⟨p2653, p2654, p2655, p2656, p2657, ea, eb⟩ := c7_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn311 : ¬ c8 (node (node (node (node (node p2597 p2597) p2598) p2599) (node (node (node p2597 p2597) p2598) p2599)) (node (node (node p2595 p2595) (node (node (node p2596 p2596) (node (node (node p2597 p2597) p2598) p2599)) p2598)) (node (node (node (node p2596 p2596) (node (node (node p2597 p2597) p2598) p2599)) p2598) p2595))) (node (node (node p2596 p2596) (node (node (node p2597 p2597) p2598) p2599)) p2598) := by
                      intro h
                      obtain ⟨p2658, p2659, p2660, ea, eb⟩ := c8_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn312 : ¬ c9 (node (node (node (node (node p2597 p2597) p2598) p2599) (node (node (node p2597 p2597) p2598) p2599)) (node (node (node p2595 p2595) (node (node (node p2596 p2596) (node (node (node p2597 p2597) p2598) p2599)) p2598)) (node (node (node (node p2596 p2596) (node (node (node p2597 p2597) p2598) p2599)) p2598) p2595))) (node (node (node p2596 p2596) (node (node (node p2597 p2597) p2598) p2599)) p2598) := by
                      intro h
                      obtain ⟨p2661, p2662, p2663, p2664, p2665, ea, eb⟩ := c9_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    rw [op_free hn304 hn305 hn306 hn307 hn308 hn309 hn310 hn311 hn312]
                    show (node (node (node p2595 p2595) (node (node (node p2596 p2596) (node (node (node p2597 p2597) p2598) p2599)) p2598)) (node (node (node (node p2596 p2596) (node (node (node p2597 p2597) p2598) p2599)) p2598) p2595)) = (op (node (node (node (node (node (node p2597 p2597) p2598) p2599) (node (node (node p2597 p2597) p2598) p2599)) (node (node (node p2595 p2595) (node (node (node p2596 p2596) (node (node (node p2597 p2597) p2598) p2599)) p2598)) (node (node (node (node p2596 p2596) (node (node (node p2597 p2597) p2598) p2599)) p2598) p2595))) (node (node (node p2596 p2596) (node (node (node p2597 p2597) p2598) p2599)) p2598)) (op (node (node (node p2595 p2595) (node (node (node p2596 p2596) (node (node (node p2597 p2597) p2598) p2599)) p2598)) (node (node (node (node p2596 p2596) (node (node (node p2597 p2597) p2598) p2599)) p2598) p2595)) v2))
                    by_cases hm313 : c1 (node (node (node p2595 p2595) (node (node (node p2596 p2596) (node (node (node p2597 p2597) p2598) p2599)) p2598)) (node (node (node (node p2596 p2596) (node (node (node p2597 p2597) p2598) p2599)) p2598) p2595)) v2
                    · obtain ⟨p2666, p2667, p2668, ea313, eb313⟩ := c1_elim hm313
                      have e313_0 : (node (node (node (node p2596 p2596) (node (node (node p2597 p2597) p2598) p2599)) p2598) p2668) = v2 := by grind
                      subst e313_0
                      have e313_1 : p2595 = p2666 := by grind
                      subst e313_1
                      have e313_2 : (node (node (node p2596 p2596) (node (node (node p2597 p2597) p2598) p2599)) p2598) = p2667 := by grind
                      subst e313_2
                      rw [op_c1 hm313]
                      show (node (node (node p2595 p2595) (node (node (node p2596 p2596) (node (node (node p2597 p2597) p2598) p2599)) p2598)) (node (node (node (node p2596 p2596) (node (node (node p2597 p2597) p2598) p2599)) p2598) p2595)) = (op (node (node (node (node (node (node p2597 p2597) p2598) p2599) (node (node (node p2597 p2597) p2598) p2599)) (node (node (node p2595 p2595) (node (node (node p2596 p2596) (node (node (node p2597 p2597) p2598) p2599)) p2598)) (node (node (node (node p2596 p2596) (node (node (node p2597 p2597) p2598) p2599)) p2598) p2595))) (node (node (node p2596 p2596) (node (node (node p2597 p2597) p2598) p2599)) p2598)) (node (node (node p2596 p2596) (node (node (node p2597 p2597) p2598) p2599)) p2598))
                      have hn314 : ¬ c1 (node (node (node (node (node (node p2597 p2597) p2598) p2599) (node (node (node p2597 p2597) p2598) p2599)) (node (node (node p2595 p2595) (node (node (node p2596 p2596) (node (node (node p2597 p2597) p2598) p2599)) p2598)) (node (node (node (node p2596 p2596) (node (node (node p2597 p2597) p2598) p2599)) p2598) p2595))) (node (node (node p2596 p2596) (node (node (node p2597 p2597) p2598) p2599)) p2598)) (node (node (node p2596 p2596) (node (node (node p2597 p2597) p2598) p2599)) p2598) := by
                        intro h
                        obtain ⟨p2700, p2701, p2702, ea, eb⟩ := c1_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn315 : ¬ c2 (node (node (node (node (node (node p2597 p2597) p2598) p2599) (node (node (node p2597 p2597) p2598) p2599)) (node (node (node p2595 p2595) (node (node (node p2596 p2596) (node (node (node p2597 p2597) p2598) p2599)) p2598)) (node (node (node (node p2596 p2596) (node (node (node p2597 p2597) p2598) p2599)) p2598) p2595))) (node (node (node p2596 p2596) (node (node (node p2597 p2597) p2598) p2599)) p2598)) (node (node (node p2596 p2596) (node (node (node p2597 p2597) p2598) p2599)) p2598) := by
                        intro h
                        obtain ⟨p2703, p2704, p2705, ea, eb⟩ := c2_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hy316 : c3 (node (node (node (node (node (node p2597 p2597) p2598) p2599) (node (node (node p2597 p2597) p2598) p2599)) (node (node (node p2595 p2595) (node (node (node p2596 p2596) (node (node (node p2597 p2597) p2598) p2599)) p2598)) (node (node (node (node p2596 p2596) (node (node (node p2597 p2597) p2598) p2599)) p2598) p2595))) (node (node (node p2596 p2596) (node (node (node p2597 p2597) p2598) p2599)) p2598)) (node (node (node p2596 p2596) (node (node (node p2597 p2597) p2598) p2599)) p2598) := c3_intro (node (node (node p2597 p2597) p2598) p2599) p2595 (node (node (node p2596 p2596) (node (node (node p2597 p2597) p2598) p2599)) p2598)
                      rw [op_c3 hn314 hn315 hy316]
                      show (node (node (node p2595 p2595) (node (node (node p2596 p2596) (node (node (node p2597 p2597) p2598) p2599)) p2598)) (node (node (node (node p2596 p2596) (node (node (node p2597 p2597) p2598) p2599)) p2598) p2595)) = (node (node (node p2595 p2595) (node (node (node p2596 p2596) (node (node (node p2597 p2597) p2598) p2599)) p2598)) (node (node (node (node p2596 p2596) (node (node (node p2597 p2597) p2598) p2599)) p2598) p2595))
                      rfl
                    · have hn317 : ¬ c2 (node (node (node p2595 p2595) (node (node (node p2596 p2596) (node (node (node p2597 p2597) p2598) p2599)) p2598)) (node (node (node (node p2596 p2596) (node (node (node p2597 p2597) p2598) p2599)) p2598) p2595)) v2 := by
                        intro h
                        obtain ⟨p2709, p2710, p2711, ea, eb⟩ := c2_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn318 : ¬ c3 (node (node (node p2595 p2595) (node (node (node p2596 p2596) (node (node (node p2597 p2597) p2598) p2599)) p2598)) (node (node (node (node p2596 p2596) (node (node (node p2597 p2597) p2598) p2599)) p2598) p2595)) v2 := by
                        intro h
                        obtain ⟨p2712, p2713, p2714, ea, eb⟩ := c3_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn319 : ¬ c4 (node (node (node p2595 p2595) (node (node (node p2596 p2596) (node (node (node p2597 p2597) p2598) p2599)) p2598)) (node (node (node (node p2596 p2596) (node (node (node p2597 p2597) p2598) p2599)) p2598) p2595)) v2 := by
                        intro h
                        obtain ⟨p2715, p2716, p2717, p2718, p2719, ea, eb⟩ := c4_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn320 : ¬ c5 (node (node (node p2595 p2595) (node (node (node p2596 p2596) (node (node (node p2597 p2597) p2598) p2599)) p2598)) (node (node (node (node p2596 p2596) (node (node (node p2597 p2597) p2598) p2599)) p2598) p2595)) v2 := by
                        intro h
                        obtain ⟨p2720, p2721, p2722, ea, eb⟩ := c5_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn321 : ¬ c6 (node (node (node p2595 p2595) (node (node (node p2596 p2596) (node (node (node p2597 p2597) p2598) p2599)) p2598)) (node (node (node (node p2596 p2596) (node (node (node p2597 p2597) p2598) p2599)) p2598) p2595)) v2 := by
                        intro h
                        obtain ⟨p2723, p2724, p2725, ea, eb⟩ := c6_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn322 : ¬ c7 (node (node (node p2595 p2595) (node (node (node p2596 p2596) (node (node (node p2597 p2597) p2598) p2599)) p2598)) (node (node (node (node p2596 p2596) (node (node (node p2597 p2597) p2598) p2599)) p2598) p2595)) v2 := by
                        intro h
                        obtain ⟨p2726, p2727, p2728, p2729, p2730, ea, eb⟩ := c7_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn323 : ¬ c8 (node (node (node p2595 p2595) (node (node (node p2596 p2596) (node (node (node p2597 p2597) p2598) p2599)) p2598)) (node (node (node (node p2596 p2596) (node (node (node p2597 p2597) p2598) p2599)) p2598) p2595)) v2 := by
                        intro h
                        obtain ⟨p2731, p2732, p2733, ea, eb⟩ := c8_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      by_cases hm324 : c9 (node (node (node p2595 p2595) (node (node (node p2596 p2596) (node (node (node p2597 p2597) p2598) p2599)) p2598)) (node (node (node (node p2596 p2596) (node (node (node p2597 p2597) p2598) p2599)) p2598) p2595)) v2
                      · obtain ⟨p2734, p2735, p2736, p2737, p2738, ea324, eb324⟩ := c9_elim hm324
                        have e324_0 : (node (node (node p2597 p2597) p2598) p2599) = v2 := by grind
                        subst e324_0
                        have e324_1 : p2595 = p2734 := by grind
                        subst e324_1
                        have e324_2 : p2596 = p2735 := by grind
                        subst e324_2
                        have e324_3 : p2597 = p2736 := by grind
                        subst e324_3
                        have e324_4 : p2598 = p2737 := by grind
                        subst e324_4
                        have e324_5 : p2599 = p2738 := by grind
                        subst e324_5
                        rw [op_c9 hm313 hn317 hn318 hn319 hn320 hn321 hn322 hn323 hm324]
                        show (node (node (node p2595 p2595) (node (node (node p2596 p2596) (node (node (node p2597 p2597) p2598) p2599)) p2598)) (node (node (node (node p2596 p2596) (node (node (node p2597 p2597) p2598) p2599)) p2598) p2595)) = (op (node (node (node (node (node (node p2597 p2597) p2598) p2599) (node (node (node p2597 p2597) p2598) p2599)) (node (node (node p2595 p2595) (node (node (node p2596 p2596) (node (node (node p2597 p2597) p2598) p2599)) p2598)) (node (node (node (node p2596 p2596) (node (node (node p2597 p2597) p2598) p2599)) p2598) p2595))) (node (node (node p2596 p2596) (node (node (node p2597 p2597) p2598) p2599)) p2598)) (node (node (node p2596 p2596) (node (node (node p2597 p2597) p2598) p2599)) p2598))
                        have hn325 : ¬ c1 (node (node (node (node (node (node p2597 p2597) p2598) p2599) (node (node (node p2597 p2597) p2598) p2599)) (node (node (node p2595 p2595) (node (node (node p2596 p2596) (node (node (node p2597 p2597) p2598) p2599)) p2598)) (node (node (node (node p2596 p2596) (node (node (node p2597 p2597) p2598) p2599)) p2598) p2595))) (node (node (node p2596 p2596) (node (node (node p2597 p2597) p2598) p2599)) p2598)) (node (node (node p2596 p2596) (node (node (node p2597 p2597) p2598) p2599)) p2598) := by
                          intro h
                          obtain ⟨p2775, p2776, p2777, ea, eb⟩ := c1_elim h
                          have s1 := congrArg sz ea
                          have s2 := congrArg sz eb
                          first
                            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                            | grind [sz]
                        have hn326 : ¬ c2 (node (node (node (node (node (node p2597 p2597) p2598) p2599) (node (node (node p2597 p2597) p2598) p2599)) (node (node (node p2595 p2595) (node (node (node p2596 p2596) (node (node (node p2597 p2597) p2598) p2599)) p2598)) (node (node (node (node p2596 p2596) (node (node (node p2597 p2597) p2598) p2599)) p2598) p2595))) (node (node (node p2596 p2596) (node (node (node p2597 p2597) p2598) p2599)) p2598)) (node (node (node p2596 p2596) (node (node (node p2597 p2597) p2598) p2599)) p2598) := by
                          intro h
                          obtain ⟨p2778, p2779, p2780, ea, eb⟩ := c2_elim h
                          have s1 := congrArg sz ea
                          have s2 := congrArg sz eb
                          first
                            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                            | grind [sz]
                        have hy327 : c3 (node (node (node (node (node (node p2597 p2597) p2598) p2599) (node (node (node p2597 p2597) p2598) p2599)) (node (node (node p2595 p2595) (node (node (node p2596 p2596) (node (node (node p2597 p2597) p2598) p2599)) p2598)) (node (node (node (node p2596 p2596) (node (node (node p2597 p2597) p2598) p2599)) p2598) p2595))) (node (node (node p2596 p2596) (node (node (node p2597 p2597) p2598) p2599)) p2598)) (node (node (node p2596 p2596) (node (node (node p2597 p2597) p2598) p2599)) p2598) := c3_intro (node (node (node p2597 p2597) p2598) p2599) p2595 (node (node (node p2596 p2596) (node (node (node p2597 p2597) p2598) p2599)) p2598)
                        rw [op_c3 hn325 hn326 hy327]
                        show (node (node (node p2595 p2595) (node (node (node p2596 p2596) (node (node (node p2597 p2597) p2598) p2599)) p2598)) (node (node (node (node p2596 p2596) (node (node (node p2597 p2597) p2598) p2599)) p2598) p2595)) = (node (node (node p2595 p2595) (node (node (node p2596 p2596) (node (node (node p2597 p2597) p2598) p2599)) p2598)) (node (node (node (node p2596 p2596) (node (node (node p2597 p2597) p2598) p2599)) p2598) p2595))
                        rfl
                      · rw [op_free hm313 hn317 hn318 hn319 hn320 hn321 hn322 hn323 hm324]
                        show (node (node (node p2595 p2595) (node (node (node p2596 p2596) (node (node (node p2597 p2597) p2598) p2599)) p2598)) (node (node (node (node p2596 p2596) (node (node (node p2597 p2597) p2598) p2599)) p2598) p2595)) = (op (node (node (node (node (node (node p2597 p2597) p2598) p2599) (node (node (node p2597 p2597) p2598) p2599)) (node (node (node p2595 p2595) (node (node (node p2596 p2596) (node (node (node p2597 p2597) p2598) p2599)) p2598)) (node (node (node (node p2596 p2596) (node (node (node p2597 p2597) p2598) p2599)) p2598) p2595))) (node (node (node p2596 p2596) (node (node (node p2597 p2597) p2598) p2599)) p2598)) (node (node (node (node p2595 p2595) (node (node (node p2596 p2596) (node (node (node p2597 p2597) p2598) p2599)) p2598)) (node (node (node (node p2596 p2596) (node (node (node p2597 p2597) p2598) p2599)) p2598) p2595)) v2))
                        have hn328 : ¬ c1 (node (node (node (node (node (node p2597 p2597) p2598) p2599) (node (node (node p2597 p2597) p2598) p2599)) (node (node (node p2595 p2595) (node (node (node p2596 p2596) (node (node (node p2597 p2597) p2598) p2599)) p2598)) (node (node (node (node p2596 p2596) (node (node (node p2597 p2597) p2598) p2599)) p2598) p2595))) (node (node (node p2596 p2596) (node (node (node p2597 p2597) p2598) p2599)) p2598)) (node (node (node (node p2595 p2595) (node (node (node p2596 p2596) (node (node (node p2597 p2597) p2598) p2599)) p2598)) (node (node (node (node p2596 p2596) (node (node (node p2597 p2597) p2598) p2599)) p2598) p2595)) v2) := by
                          intro h
                          obtain ⟨p2784, p2785, p2786, ea, eb⟩ := c1_elim h
                          have s1 := congrArg sz ea
                          have s2 := congrArg sz eb
                          first
                            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                            | grind [sz]
                        have hn329 : ¬ c2 (node (node (node (node (node (node p2597 p2597) p2598) p2599) (node (node (node p2597 p2597) p2598) p2599)) (node (node (node p2595 p2595) (node (node (node p2596 p2596) (node (node (node p2597 p2597) p2598) p2599)) p2598)) (node (node (node (node p2596 p2596) (node (node (node p2597 p2597) p2598) p2599)) p2598) p2595))) (node (node (node p2596 p2596) (node (node (node p2597 p2597) p2598) p2599)) p2598)) (node (node (node (node p2595 p2595) (node (node (node p2596 p2596) (node (node (node p2597 p2597) p2598) p2599)) p2598)) (node (node (node (node p2596 p2596) (node (node (node p2597 p2597) p2598) p2599)) p2598) p2595)) v2) := by
                          intro h
                          obtain ⟨p2787, p2788, p2789, ea, eb⟩ := c2_elim h
                          have s1 := congrArg sz ea
                          have s2 := congrArg sz eb
                          first
                            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                            | grind [sz]
                        have hn330 : ¬ c3 (node (node (node (node (node (node p2597 p2597) p2598) p2599) (node (node (node p2597 p2597) p2598) p2599)) (node (node (node p2595 p2595) (node (node (node p2596 p2596) (node (node (node p2597 p2597) p2598) p2599)) p2598)) (node (node (node (node p2596 p2596) (node (node (node p2597 p2597) p2598) p2599)) p2598) p2595))) (node (node (node p2596 p2596) (node (node (node p2597 p2597) p2598) p2599)) p2598)) (node (node (node (node p2595 p2595) (node (node (node p2596 p2596) (node (node (node p2597 p2597) p2598) p2599)) p2598)) (node (node (node (node p2596 p2596) (node (node (node p2597 p2597) p2598) p2599)) p2598) p2595)) v2) := by
                          intro h
                          obtain ⟨p2790, p2791, p2792, ea, eb⟩ := c3_elim h
                          have s1 := congrArg sz ea
                          have s2 := congrArg sz eb
                          first
                            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                            | grind [sz]
                        have hy331 : c4 (node (node (node (node (node (node p2597 p2597) p2598) p2599) (node (node (node p2597 p2597) p2598) p2599)) (node (node (node p2595 p2595) (node (node (node p2596 p2596) (node (node (node p2597 p2597) p2598) p2599)) p2598)) (node (node (node (node p2596 p2596) (node (node (node p2597 p2597) p2598) p2599)) p2598) p2595))) (node (node (node p2596 p2596) (node (node (node p2597 p2597) p2598) p2599)) p2598)) (node (node (node (node p2595 p2595) (node (node (node p2596 p2596) (node (node (node p2597 p2597) p2598) p2599)) p2598)) (node (node (node (node p2596 p2596) (node (node (node p2597 p2597) p2598) p2599)) p2598) p2595)) v2) := c4_intro (node (node (node p2597 p2597) p2598) p2599) p2595 (node (node (node p2596 p2596) (node (node (node p2597 p2597) p2598) p2599)) p2598) (node (node (node (node p2596 p2596) (node (node (node p2597 p2597) p2598) p2599)) p2598) p2595) v2
                        rw [op_c4 hn328 hn329 hn330 hy331]
                        show (node (node (node p2595 p2595) (node (node (node p2596 p2596) (node (node (node p2597 p2597) p2598) p2599)) p2598)) (node (node (node (node p2596 p2596) (node (node (node p2597 p2597) p2598) p2599)) p2598) p2595)) = (node (node (node p2595 p2595) (node (node (node p2596 p2596) (node (node (node p2597 p2597) p2598) p2599)) p2598)) (node (node (node (node p2596 p2596) (node (node (node p2597 p2597) p2598) p2599)) p2598) p2595))
                        rfl
                  · rw [op_free hm19 hm54 hm83 hm120 hm171 hm200 hm237 hm274 hm303]
                    show v0 = (op (op (node (node v1 v1) v0) (node v0 v1)) (op v0 v2))
                    have hn332 : ¬ c1 (node (node v1 v1) v0) (node v0 v1) := by
                      intro h
                      obtain ⟨p2798, p2799, p2800, ea, eb⟩ := c1_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn333 : ¬ c2 (node (node v1 v1) v0) (node v0 v1) := by
                      intro h
                      obtain ⟨p2801, p2802, p2803, ea, eb⟩ := c2_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn334 : ¬ c3 (node (node v1 v1) v0) (node v0 v1) := by
                      intro h
                      obtain ⟨p2804, p2805, p2806, ea, eb⟩ := c3_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn335 : ¬ c4 (node (node v1 v1) v0) (node v0 v1) := by
                      intro h
                      obtain ⟨p2807, p2808, p2809, p2810, p2811, ea, eb⟩ := c4_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn336 : ¬ c5 (node (node v1 v1) v0) (node v0 v1) := by
                      intro h
                      obtain ⟨p2812, p2813, p2814, ea, eb⟩ := c5_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn337 : ¬ c6 (node (node v1 v1) v0) (node v0 v1) := by
                      intro h
                      obtain ⟨p2815, p2816, p2817, ea, eb⟩ := c6_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn338 : ¬ c7 (node (node v1 v1) v0) (node v0 v1) := by
                      intro h
                      obtain ⟨p2818, p2819, p2820, p2821, p2822, ea, eb⟩ := c7_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn339 : ¬ c8 (node (node v1 v1) v0) (node v0 v1) := by
                      intro h
                      obtain ⟨p2823, p2824, p2825, ea, eb⟩ := c8_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn340 : ¬ c9 (node (node v1 v1) v0) (node v0 v1) := by
                      intro h
                      obtain ⟨p2826, p2827, p2828, p2829, p2830, ea, eb⟩ := c9_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    rw [op_free hn332 hn333 hn334 hn335 hn336 hn337 hn338 hn339 hn340]
                    show v0 = (op (node (node (node v1 v1) v0) (node v0 v1)) (op v0 v2))
                    by_cases hm341 : c1 v0 v2
                    · obtain ⟨p2831, p2832, p2833, ea341, eb341⟩ := c1_elim hm341
                      have e341_0 : (node (node (node p2831 p2831) p2832) (node p2832 p2831)) = v0 := by grind
                      subst e341_0
                      have e341_1 : (node p2832 p2833) = v2 := by grind
                      subst e341_1
                      rw [op_c1 hm341]
                      show (node (node (node p2831 p2831) p2832) (node p2832 p2831)) = (op (node (node (node v1 v1) (node (node (node p2831 p2831) p2832) (node p2832 p2831))) (node (node (node (node p2831 p2831) p2832) (node p2832 p2831)) v1)) p2832)
                      have hn342 : ¬ c1 (node (node (node v1 v1) (node (node (node p2831 p2831) p2832) (node p2832 p2831))) (node (node (node (node p2831 p2831) p2832) (node p2832 p2831)) v1)) p2832 := by
                        intro h
                        obtain ⟨p2870, p2871, p2872, ea, eb⟩ := c1_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn343 : ¬ c2 (node (node (node v1 v1) (node (node (node p2831 p2831) p2832) (node p2832 p2831))) (node (node (node (node p2831 p2831) p2832) (node p2832 p2831)) v1)) p2832 := by
                        intro h
                        obtain ⟨p2873, p2874, p2875, ea, eb⟩ := c2_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn344 : ¬ c3 (node (node (node v1 v1) (node (node (node p2831 p2831) p2832) (node p2832 p2831))) (node (node (node (node p2831 p2831) p2832) (node p2832 p2831)) v1)) p2832 := by
                        intro h
                        obtain ⟨p2876, p2877, p2878, ea, eb⟩ := c3_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn345 : ¬ c4 (node (node (node v1 v1) (node (node (node p2831 p2831) p2832) (node p2832 p2831))) (node (node (node (node p2831 p2831) p2832) (node p2832 p2831)) v1)) p2832 := by
                        intro h
                        obtain ⟨p2879, p2880, p2881, p2882, p2883, ea, eb⟩ := c4_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hy346 : c5 (node (node (node v1 v1) (node (node (node p2831 p2831) p2832) (node p2832 p2831))) (node (node (node (node p2831 p2831) p2832) (node p2832 p2831)) v1)) p2832 := c5_intro v1 p2831 p2832
                      rw [op_c5 hn342 hn343 hn344 hn345 hy346]
                      show (node (node (node p2831 p2831) p2832) (node p2832 p2831)) = (node (node (node p2831 p2831) p2832) (node p2832 p2831))
                      rfl
                    · by_cases hm347 : c2 v0 v2
                      · obtain ⟨p2887, p2888, p2889, ea347, eb347⟩ := c2_elim hm347
                        have e347_0 : (node (node (node p2887 p2887) (node p2888 p2888)) (node (node p2888 p2888) p2888)) = v0 := by grind
                        subst e347_0
                        have e347_1 : (node (node p2888 p2888) p2889) = v2 := by grind
                        subst e347_1
                        rw [op_c2 hm341 hm347]
                        show (node (node (node p2887 p2887) (node p2888 p2888)) (node (node p2888 p2888) p2888)) = (op (node (node (node v1 v1) (node (node (node p2887 p2887) (node p2888 p2888)) (node (node p2888 p2888) p2888))) (node (node (node (node p2887 p2887) (node p2888 p2888)) (node (node p2888 p2888) p2888)) v1)) (node p2888 p2888))
                        have hn348 : ¬ c1 (node (node (node v1 v1) (node (node (node p2887 p2887) (node p2888 p2888)) (node (node p2888 p2888) p2888))) (node (node (node (node p2887 p2887) (node p2888 p2888)) (node (node p2888 p2888) p2888)) v1)) (node p2888 p2888) := by
                          intro h
                          obtain ⟨p2929, p2930, p2931, ea, eb⟩ := c1_elim h
                          have s1 := congrArg sz ea
                          have s2 := congrArg sz eb
                          first
                            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                            | grind [sz]
                        have hn349 : ¬ c2 (node (node (node v1 v1) (node (node (node p2887 p2887) (node p2888 p2888)) (node (node p2888 p2888) p2888))) (node (node (node (node p2887 p2887) (node p2888 p2888)) (node (node p2888 p2888) p2888)) v1)) (node p2888 p2888) := by
                          intro h
                          obtain ⟨p2932, p2933, p2934, ea, eb⟩ := c2_elim h
                          have s1 := congrArg sz ea
                          have s2 := congrArg sz eb
                          first
                            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                            | grind [sz]
                        have hn350 : ¬ c3 (node (node (node v1 v1) (node (node (node p2887 p2887) (node p2888 p2888)) (node (node p2888 p2888) p2888))) (node (node (node (node p2887 p2887) (node p2888 p2888)) (node (node p2888 p2888) p2888)) v1)) (node p2888 p2888) := by
                          intro h
                          obtain ⟨p2935, p2936, p2937, ea, eb⟩ := c3_elim h
                          have s1 := congrArg sz ea
                          have s2 := congrArg sz eb
                          first
                            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                            | grind [sz]
                        have hn351 : ¬ c4 (node (node (node v1 v1) (node (node (node p2887 p2887) (node p2888 p2888)) (node (node p2888 p2888) p2888))) (node (node (node (node p2887 p2887) (node p2888 p2888)) (node (node p2888 p2888) p2888)) v1)) (node p2888 p2888) := by
                          intro h
                          obtain ⟨p2938, p2939, p2940, p2941, p2942, ea, eb⟩ := c4_elim h
                          have s1 := congrArg sz ea
                          have s2 := congrArg sz eb
                          first
                            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                            | grind [sz]
                        have hn352 : ¬ c5 (node (node (node v1 v1) (node (node (node p2887 p2887) (node p2888 p2888)) (node (node p2888 p2888) p2888))) (node (node (node (node p2887 p2887) (node p2888 p2888)) (node (node p2888 p2888) p2888)) v1)) (node p2888 p2888) := by
                          intro h
                          obtain ⟨p2943, p2944, p2945, ea, eb⟩ := c5_elim h
                          have s1 := congrArg sz ea
                          have s2 := congrArg sz eb
                          have w := c1_intro p2887 (node p2887 p2887) p2889
                          first
                            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                            | grind [sz]
                        have hn353 : ¬ c6 (node (node (node v1 v1) (node (node (node p2887 p2887) (node p2888 p2888)) (node (node p2888 p2888) p2888))) (node (node (node (node p2887 p2887) (node p2888 p2888)) (node (node p2888 p2888) p2888)) v1)) (node p2888 p2888) := by
                          intro h
                          obtain ⟨p2982, p2983, p2984, ea, eb⟩ := c6_elim h
                          have s1 := congrArg sz ea
                          have s2 := congrArg sz eb
                          first
                            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                            | grind [sz]
                        have hn354 : ¬ c7 (node (node (node v1 v1) (node (node (node p2887 p2887) (node p2888 p2888)) (node (node p2888 p2888) p2888))) (node (node (node (node p2887 p2887) (node p2888 p2888)) (node (node p2888 p2888) p2888)) v1)) (node p2888 p2888) := by
                          intro h
                          obtain ⟨p2985, p2986, p2987, p2988, p2989, ea, eb⟩ := c7_elim h
                          have s1 := congrArg sz ea
                          have s2 := congrArg sz eb
                          first
                            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                            | grind [sz]
                        have hy355 : c8 (node (node (node v1 v1) (node (node (node p2887 p2887) (node p2888 p2888)) (node (node p2888 p2888) p2888))) (node (node (node (node p2887 p2887) (node p2888 p2888)) (node (node p2888 p2888) p2888)) v1)) (node p2888 p2888) := c8_intro v1 p2887 p2888
                        rw [op_c8 hn348 hn349 hn350 hn351 hn352 hn353 hn354 hy355]
                        show (node (node (node p2887 p2887) (node p2888 p2888)) (node (node p2888 p2888) p2888)) = (node (node (node p2887 p2887) (node p2888 p2888)) (node (node p2888 p2888) p2888))
                        rfl
                      · by_cases hm356 : c3 v0 v2
                        · obtain ⟨p2993, p2994, p2995, ea356, eb356⟩ := c3_elim hm356
                          have e356_0 : (node (node (node p2993 p2993) (node (node (node p2994 p2994) v2) (node v2 p2994))) v2) = v0 := by grind
                          subst e356_0
                          have e356_1 : v2 = p2995 := by grind
                          subst e356_1
                          rw [op_c3 hm341 hm347 hm356]
                          show (node (node (node p2993 p2993) (node (node (node p2994 p2994) v2) (node v2 p2994))) v2) = (op (node (node (node v1 v1) (node (node (node p2993 p2993) (node (node (node p2994 p2994) v2) (node v2 p2994))) v2)) (node (node (node (node p2993 p2993) (node (node (node p2994 p2994) v2) (node v2 p2994))) v2) v1)) (node (node (node p2994 p2994) v2) (node v2 p2994)))
                          have hn357 : ¬ c1 (node (node (node v1 v1) (node (node (node p2993 p2993) (node (node (node p2994 p2994) v2) (node v2 p2994))) v2)) (node (node (node (node p2993 p2993) (node (node (node p2994 p2994) v2) (node v2 p2994))) v2) v1)) (node (node (node p2994 p2994) v2) (node v2 p2994)) := by
                            intro h
                            obtain ⟨p3038, p3039, p3040, ea, eb⟩ := c1_elim h
                            have s1 := congrArg sz ea
                            have s2 := congrArg sz eb
                            first
                              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                              | grind [sz]
                          have hn358 : ¬ c2 (node (node (node v1 v1) (node (node (node p2993 p2993) (node (node (node p2994 p2994) v2) (node v2 p2994))) v2)) (node (node (node (node p2993 p2993) (node (node (node p2994 p2994) v2) (node v2 p2994))) v2) v1)) (node (node (node p2994 p2994) v2) (node v2 p2994)) := by
                            intro h
                            obtain ⟨p3041, p3042, p3043, ea, eb⟩ := c2_elim h
                            have s1 := congrArg sz ea
                            have s2 := congrArg sz eb
                            first
                              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                              | grind [sz]
                          have hn359 : ¬ c3 (node (node (node v1 v1) (node (node (node p2993 p2993) (node (node (node p2994 p2994) v2) (node v2 p2994))) v2)) (node (node (node (node p2993 p2993) (node (node (node p2994 p2994) v2) (node v2 p2994))) v2) v1)) (node (node (node p2994 p2994) v2) (node v2 p2994)) := by
                            intro h
                            obtain ⟨p3044, p3045, p3046, ea, eb⟩ := c3_elim h
                            have s1 := congrArg sz ea
                            have s2 := congrArg sz eb
                            first
                              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                              | grind [sz]
                          have hn360 : ¬ c4 (node (node (node v1 v1) (node (node (node p2993 p2993) (node (node (node p2994 p2994) v2) (node v2 p2994))) v2)) (node (node (node (node p2993 p2993) (node (node (node p2994 p2994) v2) (node v2 p2994))) v2) v1)) (node (node (node p2994 p2994) v2) (node v2 p2994)) := by
                            intro h
                            obtain ⟨p3047, p3048, p3049, p3050, p3051, ea, eb⟩ := c4_elim h
                            have s1 := congrArg sz ea
                            have s2 := congrArg sz eb
                            first
                              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                              | grind [sz]
                          have hn361 : ¬ c5 (node (node (node v1 v1) (node (node (node p2993 p2993) (node (node (node p2994 p2994) v2) (node v2 p2994))) v2)) (node (node (node (node p2993 p2993) (node (node (node p2994 p2994) v2) (node v2 p2994))) v2) v1)) (node (node (node p2994 p2994) v2) (node v2 p2994)) := by
                            intro h
                            obtain ⟨p3052, p3053, p3054, ea, eb⟩ := c5_elim h
                            have s1 := congrArg sz ea
                            have s2 := congrArg sz eb
                            first
                              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                              | grind [sz]
                          have hn362 : ¬ c6 (node (node (node v1 v1) (node (node (node p2993 p2993) (node (node (node p2994 p2994) v2) (node v2 p2994))) v2)) (node (node (node (node p2993 p2993) (node (node (node p2994 p2994) v2) (node v2 p2994))) v2) v1)) (node (node (node p2994 p2994) v2) (node v2 p2994)) := by
                            intro h
                            obtain ⟨p3055, p3056, p3057, ea, eb⟩ := c6_elim h
                            have s1 := congrArg sz ea
                            have s2 := congrArg sz eb
                            first
                              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                              | grind [sz]
                          have hn363 : ¬ c7 (node (node (node v1 v1) (node (node (node p2993 p2993) (node (node (node p2994 p2994) v2) (node v2 p2994))) v2)) (node (node (node (node p2993 p2993) (node (node (node p2994 p2994) v2) (node v2 p2994))) v2) v1)) (node (node (node p2994 p2994) v2) (node v2 p2994)) := by
                            intro h
                            obtain ⟨p3058, p3059, p3060, p3061, p3062, ea, eb⟩ := c7_elim h
                            have s1 := congrArg sz ea
                            have s2 := congrArg sz eb
                            first
                              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                              | grind [sz]
                          have hn364 : ¬ c8 (node (node (node v1 v1) (node (node (node p2993 p2993) (node (node (node p2994 p2994) v2) (node v2 p2994))) v2)) (node (node (node (node p2993 p2993) (node (node (node p2994 p2994) v2) (node v2 p2994))) v2) v1)) (node (node (node p2994 p2994) v2) (node v2 p2994)) := by
                            intro h
                            obtain ⟨p3063, p3064, p3065, ea, eb⟩ := c8_elim h
                            have s1 := congrArg sz ea
                            have s2 := congrArg sz eb
                            first
                              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                              | grind [sz]
                          have hy365 : c9 (node (node (node v1 v1) (node (node (node p2993 p2993) (node (node (node p2994 p2994) v2) (node v2 p2994))) v2)) (node (node (node (node p2993 p2993) (node (node (node p2994 p2994) v2) (node v2 p2994))) v2) v1)) (node (node (node p2994 p2994) v2) (node v2 p2994)) := c9_intro v1 p2993 p2994 v2 (node v2 p2994)
                          rw [op_c9 hn357 hn358 hn359 hn360 hn361 hn362 hn363 hn364 hy365]
                          show (node (node (node p2993 p2993) (node (node (node p2994 p2994) v2) (node v2 p2994))) v2) = (node (node (node p2993 p2993) (node (node (node p2994 p2994) v2) (node v2 p2994))) v2)
                          rfl
                        · by_cases hm366 : c4 v0 v2
                          · obtain ⟨p3071, p3072, p3073, p3074, p3075, ea366, eb366⟩ := c4_elim hm366
                            have e366_0 : (node (node (node p3071 p3071) (node (node (node p3072 p3072) p3073) p3074)) p3073) = v0 := by grind
                            subst e366_0
                            have e366_1 : (node (node (node (node p3072 p3072) p3073) p3074) p3075) = v2 := by grind
                            subst e366_1
                            rw [op_c4 hm341 hm347 hm356 hm366]
                            show (node (node (node p3071 p3071) (node (node (node p3072 p3072) p3073) p3074)) p3073) = (op (node (node (node v1 v1) (node (node (node p3071 p3071) (node (node (node p3072 p3072) p3073) p3074)) p3073)) (node (node (node (node p3071 p3071) (node (node (node p3072 p3072) p3073) p3074)) p3073) v1)) (node (node (node p3072 p3072) p3073) p3074))
                            have hn367 : ¬ c1 (node (node (node v1 v1) (node (node (node p3071 p3071) (node (node (node p3072 p3072) p3073) p3074)) p3073)) (node (node (node (node p3071 p3071) (node (node (node p3072 p3072) p3073) p3074)) p3073) v1)) (node (node (node p3072 p3072) p3073) p3074) := by
                              intro h
                              obtain ⟨p3123, p3124, p3125, ea, eb⟩ := c1_elim h
                              have s1 := congrArg sz ea
                              have s2 := congrArg sz eb
                              first
                                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                                | grind [sz]
                            have hn368 : ¬ c2 (node (node (node v1 v1) (node (node (node p3071 p3071) (node (node (node p3072 p3072) p3073) p3074)) p3073)) (node (node (node (node p3071 p3071) (node (node (node p3072 p3072) p3073) p3074)) p3073) v1)) (node (node (node p3072 p3072) p3073) p3074) := by
                              intro h
                              obtain ⟨p3126, p3127, p3128, ea, eb⟩ := c2_elim h
                              have s1 := congrArg sz ea
                              have s2 := congrArg sz eb
                              first
                                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                                | grind [sz]
                            have hn369 : ¬ c3 (node (node (node v1 v1) (node (node (node p3071 p3071) (node (node (node p3072 p3072) p3073) p3074)) p3073)) (node (node (node (node p3071 p3071) (node (node (node p3072 p3072) p3073) p3074)) p3073) v1)) (node (node (node p3072 p3072) p3073) p3074) := by
                              intro h
                              obtain ⟨p3129, p3130, p3131, ea, eb⟩ := c3_elim h
                              have s1 := congrArg sz ea
                              have s2 := congrArg sz eb
                              first
                                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                                | grind [sz]
                            have hn370 : ¬ c4 (node (node (node v1 v1) (node (node (node p3071 p3071) (node (node (node p3072 p3072) p3073) p3074)) p3073)) (node (node (node (node p3071 p3071) (node (node (node p3072 p3072) p3073) p3074)) p3073) v1)) (node (node (node p3072 p3072) p3073) p3074) := by
                              intro h
                              obtain ⟨p3132, p3133, p3134, p3135, p3136, ea, eb⟩ := c4_elim h
                              have s1 := congrArg sz ea
                              have s2 := congrArg sz eb
                              first
                                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                                | grind [sz]
                            have hn371 : ¬ c5 (node (node (node v1 v1) (node (node (node p3071 p3071) (node (node (node p3072 p3072) p3073) p3074)) p3073)) (node (node (node (node p3071 p3071) (node (node (node p3072 p3072) p3073) p3074)) p3073) v1)) (node (node (node p3072 p3072) p3073) p3074) := by
                              intro h
                              obtain ⟨p3137, p3138, p3139, ea, eb⟩ := c5_elim h
                              have s1 := congrArg sz ea
                              have s2 := congrArg sz eb
                              first
                                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                                | grind [sz]
                            have hn372 : ¬ c6 (node (node (node v1 v1) (node (node (node p3071 p3071) (node (node (node p3072 p3072) p3073) p3074)) p3073)) (node (node (node (node p3071 p3071) (node (node (node p3072 p3072) p3073) p3074)) p3073) v1)) (node (node (node p3072 p3072) p3073) p3074) := by
                              intro h
                              obtain ⟨p3140, p3141, p3142, ea, eb⟩ := c6_elim h
                              have s1 := congrArg sz ea
                              have s2 := congrArg sz eb
                              first
                                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                                | grind [sz]
                            have hn373 : ¬ c7 (node (node (node v1 v1) (node (node (node p3071 p3071) (node (node (node p3072 p3072) p3073) p3074)) p3073)) (node (node (node (node p3071 p3071) (node (node (node p3072 p3072) p3073) p3074)) p3073) v1)) (node (node (node p3072 p3072) p3073) p3074) := by
                              intro h
                              obtain ⟨p3143, p3144, p3145, p3146, p3147, ea, eb⟩ := c7_elim h
                              have s1 := congrArg sz ea
                              have s2 := congrArg sz eb
                              first
                                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                                | grind [sz]
                            have hn374 : ¬ c8 (node (node (node v1 v1) (node (node (node p3071 p3071) (node (node (node p3072 p3072) p3073) p3074)) p3073)) (node (node (node (node p3071 p3071) (node (node (node p3072 p3072) p3073) p3074)) p3073) v1)) (node (node (node p3072 p3072) p3073) p3074) := by
                              intro h
                              obtain ⟨p3148, p3149, p3150, ea, eb⟩ := c8_elim h
                              have s1 := congrArg sz ea
                              have s2 := congrArg sz eb
                              first
                                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                                | grind [sz]
                            have hy375 : c9 (node (node (node v1 v1) (node (node (node p3071 p3071) (node (node (node p3072 p3072) p3073) p3074)) p3073)) (node (node (node (node p3071 p3071) (node (node (node p3072 p3072) p3073) p3074)) p3073) v1)) (node (node (node p3072 p3072) p3073) p3074) := c9_intro v1 p3071 p3072 p3073 p3074
                            rw [op_c9 hn367 hn368 hn369 hn370 hn371 hn372 hn373 hn374 hy375]
                            show (node (node (node p3071 p3071) (node (node (node p3072 p3072) p3073) p3074)) p3073) = (node (node (node p3071 p3071) (node (node (node p3072 p3072) p3073) p3074)) p3073)
                            rfl
                          · by_cases hm376 : c5 v0 v2
                            · obtain ⟨p3156, p3157, p3158, ea376, eb376⟩ := c5_elim hm376
                              have e376_0 : (node (node (node p3156 p3156) (node (node (node p3157 p3157) v2) (node v2 p3157))) (node (node (node (node p3157 p3157) v2) (node v2 p3157)) p3156)) = v0 := by grind
                              subst e376_0
                              have e376_1 : v2 = p3158 := by grind
                              subst e376_1
                              rw [op_c5 hm341 hm347 hm356 hm366 hm376]
                              show (node (node (node p3156 p3156) (node (node (node p3157 p3157) v2) (node v2 p3157))) (node (node (node (node p3157 p3157) v2) (node v2 p3157)) p3156)) = (op (node (node (node v1 v1) (node (node (node p3156 p3156) (node (node (node p3157 p3157) v2) (node v2 p3157))) (node (node (node (node p3157 p3157) v2) (node v2 p3157)) p3156))) (node (node (node (node p3156 p3156) (node (node (node p3157 p3157) v2) (node v2 p3157))) (node (node (node (node p3157 p3157) v2) (node v2 p3157)) p3156)) v1)) (node (node (node p3157 p3157) v2) (node v2 p3157)))
                              have hn377 : ¬ c1 (node (node (node v1 v1) (node (node (node p3156 p3156) (node (node (node p3157 p3157) v2) (node v2 p3157))) (node (node (node (node p3157 p3157) v2) (node v2 p3157)) p3156))) (node (node (node (node p3156 p3156) (node (node (node p3157 p3157) v2) (node v2 p3157))) (node (node (node (node p3157 p3157) v2) (node v2 p3157)) p3156)) v1)) (node (node (node p3157 p3157) v2) (node v2 p3157)) := by
                                intro h
                                obtain ⟨p3209, p3210, p3211, ea, eb⟩ := c1_elim h
                                have s1 := congrArg sz ea
                                have s2 := congrArg sz eb
                                first
                                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                                  | grind [sz]
                              have hn378 : ¬ c2 (node (node (node v1 v1) (node (node (node p3156 p3156) (node (node (node p3157 p3157) v2) (node v2 p3157))) (node (node (node (node p3157 p3157) v2) (node v2 p3157)) p3156))) (node (node (node (node p3156 p3156) (node (node (node p3157 p3157) v2) (node v2 p3157))) (node (node (node (node p3157 p3157) v2) (node v2 p3157)) p3156)) v1)) (node (node (node p3157 p3157) v2) (node v2 p3157)) := by
                                intro h
                                obtain ⟨p3212, p3213, p3214, ea, eb⟩ := c2_elim h
                                have s1 := congrArg sz ea
                                have s2 := congrArg sz eb
                                first
                                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                                  | grind [sz]
                              have hn379 : ¬ c3 (node (node (node v1 v1) (node (node (node p3156 p3156) (node (node (node p3157 p3157) v2) (node v2 p3157))) (node (node (node (node p3157 p3157) v2) (node v2 p3157)) p3156))) (node (node (node (node p3156 p3156) (node (node (node p3157 p3157) v2) (node v2 p3157))) (node (node (node (node p3157 p3157) v2) (node v2 p3157)) p3156)) v1)) (node (node (node p3157 p3157) v2) (node v2 p3157)) := by
                                intro h
                                obtain ⟨p3215, p3216, p3217, ea, eb⟩ := c3_elim h
                                have s1 := congrArg sz ea
                                have s2 := congrArg sz eb
                                first
                                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                                  | grind [sz]
                              have hn380 : ¬ c4 (node (node (node v1 v1) (node (node (node p3156 p3156) (node (node (node p3157 p3157) v2) (node v2 p3157))) (node (node (node (node p3157 p3157) v2) (node v2 p3157)) p3156))) (node (node (node (node p3156 p3156) (node (node (node p3157 p3157) v2) (node v2 p3157))) (node (node (node (node p3157 p3157) v2) (node v2 p3157)) p3156)) v1)) (node (node (node p3157 p3157) v2) (node v2 p3157)) := by
                                intro h
                                obtain ⟨p3218, p3219, p3220, p3221, p3222, ea, eb⟩ := c4_elim h
                                have s1 := congrArg sz ea
                                have s2 := congrArg sz eb
                                first
                                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                                  | grind [sz]
                              have hy381 : c5 (node (node (node v1 v1) (node (node (node p3156 p3156) (node (node (node p3157 p3157) v2) (node v2 p3157))) (node (node (node (node p3157 p3157) v2) (node v2 p3157)) p3156))) (node (node (node (node p3156 p3156) (node (node (node p3157 p3157) v2) (node v2 p3157))) (node (node (node (node p3157 p3157) v2) (node v2 p3157)) p3156)) v1)) (node (node (node p3157 p3157) v2) (node v2 p3157)) := c5_intro v1 p3156 (node (node (node p3157 p3157) v2) (node v2 p3157))
                              rw [op_c5 hn377 hn378 hn379 hn380 hy381]
                              show (node (node (node p3156 p3156) (node (node (node p3157 p3157) v2) (node v2 p3157))) (node (node (node (node p3157 p3157) v2) (node v2 p3157)) p3156)) = (node (node (node p3156 p3156) (node (node (node p3157 p3157) v2) (node v2 p3157))) (node (node (node (node p3157 p3157) v2) (node v2 p3157)) p3156))
                              rfl
                            · by_cases hm382 : c6 v0 v2
                              · obtain ⟨p3226, p3227, p3228, ea382, eb382⟩ := c6_elim hm382
                                have e382_0 : (node (node (node p3226 p3226) (node (node (node p3227 p3227) (node p3228 p3228)) (node (node p3228 p3228) p3228))) (node p3228 p3228)) = v0 := by grind
                                subst e382_0
                                have e382_1 : (node p3228 p3228) = v2 := by grind
                                subst e382_1
                                rw [op_c6 hm341 hm347 hm356 hm366 hm376 hm382]
                                show (node (node (node p3226 p3226) (node (node (node p3227 p3227) (node p3228 p3228)) (node (node p3228 p3228) p3228))) (node p3228 p3228)) = (op (node (node (node v1 v1) (node (node (node p3226 p3226) (node (node (node p3227 p3227) (node p3228 p3228)) (node (node p3228 p3228) p3228))) (node p3228 p3228))) (node (node (node (node p3226 p3226) (node (node (node p3227 p3227) (node p3228 p3228)) (node (node p3228 p3228) p3228))) (node p3228 p3228)) v1)) (node (node (node p3227 p3227) (node p3228 p3228)) (node (node p3228 p3228) p3228)))
                                have hn383 : ¬ c1 (node (node (node v1 v1) (node (node (node p3226 p3226) (node (node (node p3227 p3227) (node p3228 p3228)) (node (node p3228 p3228) p3228))) (node p3228 p3228))) (node (node (node (node p3226 p3226) (node (node (node p3227 p3227) (node p3228 p3228)) (node (node p3228 p3228) p3228))) (node p3228 p3228)) v1)) (node (node (node p3227 p3227) (node p3228 p3228)) (node (node p3228 p3228) p3228)) := by
                                  intro h
                                  obtain ⟨p3282, p3283, p3284, ea, eb⟩ := c1_elim h
                                  have s1 := congrArg sz ea
                                  have s2 := congrArg sz eb
                                  first
                                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                                    | grind [sz]
                                have hn384 : ¬ c2 (node (node (node v1 v1) (node (node (node p3226 p3226) (node (node (node p3227 p3227) (node p3228 p3228)) (node (node p3228 p3228) p3228))) (node p3228 p3228))) (node (node (node (node p3226 p3226) (node (node (node p3227 p3227) (node p3228 p3228)) (node (node p3228 p3228) p3228))) (node p3228 p3228)) v1)) (node (node (node p3227 p3227) (node p3228 p3228)) (node (node p3228 p3228) p3228)) := by
                                  intro h
                                  obtain ⟨p3285, p3286, p3287, ea, eb⟩ := c2_elim h
                                  have s1 := congrArg sz ea
                                  have s2 := congrArg sz eb
                                  first
                                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                                    | grind [sz]
                                have hn385 : ¬ c3 (node (node (node v1 v1) (node (node (node p3226 p3226) (node (node (node p3227 p3227) (node p3228 p3228)) (node (node p3228 p3228) p3228))) (node p3228 p3228))) (node (node (node (node p3226 p3226) (node (node (node p3227 p3227) (node p3228 p3228)) (node (node p3228 p3228) p3228))) (node p3228 p3228)) v1)) (node (node (node p3227 p3227) (node p3228 p3228)) (node (node p3228 p3228) p3228)) := by
                                  intro h
                                  obtain ⟨p3288, p3289, p3290, ea, eb⟩ := c3_elim h
                                  have s1 := congrArg sz ea
                                  have s2 := congrArg sz eb
                                  first
                                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                                    | grind [sz]
                                have hn386 : ¬ c4 (node (node (node v1 v1) (node (node (node p3226 p3226) (node (node (node p3227 p3227) (node p3228 p3228)) (node (node p3228 p3228) p3228))) (node p3228 p3228))) (node (node (node (node p3226 p3226) (node (node (node p3227 p3227) (node p3228 p3228)) (node (node p3228 p3228) p3228))) (node p3228 p3228)) v1)) (node (node (node p3227 p3227) (node p3228 p3228)) (node (node p3228 p3228) p3228)) := by
                                  intro h
                                  obtain ⟨p3291, p3292, p3293, p3294, p3295, ea, eb⟩ := c4_elim h
                                  have s1 := congrArg sz ea
                                  have s2 := congrArg sz eb
                                  first
                                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                                    | grind [sz]
                                have hn387 : ¬ c5 (node (node (node v1 v1) (node (node (node p3226 p3226) (node (node (node p3227 p3227) (node p3228 p3228)) (node (node p3228 p3228) p3228))) (node p3228 p3228))) (node (node (node (node p3226 p3226) (node (node (node p3227 p3227) (node p3228 p3228)) (node (node p3228 p3228) p3228))) (node p3228 p3228)) v1)) (node (node (node p3227 p3227) (node p3228 p3228)) (node (node p3228 p3228) p3228)) := by
                                  intro h
                                  obtain ⟨p3296, p3297, p3298, ea, eb⟩ := c5_elim h
                                  have s1 := congrArg sz ea
                                  have s2 := congrArg sz eb
                                  first
                                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                                    | grind [sz]
                                have hn388 : ¬ c6 (node (node (node v1 v1) (node (node (node p3226 p3226) (node (node (node p3227 p3227) (node p3228 p3228)) (node (node p3228 p3228) p3228))) (node p3228 p3228))) (node (node (node (node p3226 p3226) (node (node (node p3227 p3227) (node p3228 p3228)) (node (node p3228 p3228) p3228))) (node p3228 p3228)) v1)) (node (node (node p3227 p3227) (node p3228 p3228)) (node (node p3228 p3228) p3228)) := by
                                  intro h
                                  obtain ⟨p3299, p3300, p3301, ea, eb⟩ := c6_elim h
                                  have s1 := congrArg sz ea
                                  have s2 := congrArg sz eb
                                  first
                                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                                    | grind [sz]
                                have hn389 : ¬ c7 (node (node (node v1 v1) (node (node (node p3226 p3226) (node (node (node p3227 p3227) (node p3228 p3228)) (node (node p3228 p3228) p3228))) (node p3228 p3228))) (node (node (node (node p3226 p3226) (node (node (node p3227 p3227) (node p3228 p3228)) (node (node p3228 p3228) p3228))) (node p3228 p3228)) v1)) (node (node (node p3227 p3227) (node p3228 p3228)) (node (node p3228 p3228) p3228)) := by
                                  intro h
                                  obtain ⟨p3302, p3303, p3304, p3305, p3306, ea, eb⟩ := c7_elim h
                                  have s1 := congrArg sz ea
                                  have s2 := congrArg sz eb
                                  first
                                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                                    | grind [sz]
                                have hn390 : ¬ c8 (node (node (node v1 v1) (node (node (node p3226 p3226) (node (node (node p3227 p3227) (node p3228 p3228)) (node (node p3228 p3228) p3228))) (node p3228 p3228))) (node (node (node (node p3226 p3226) (node (node (node p3227 p3227) (node p3228 p3228)) (node (node p3228 p3228) p3228))) (node p3228 p3228)) v1)) (node (node (node p3227 p3227) (node p3228 p3228)) (node (node p3228 p3228) p3228)) := by
                                  intro h
                                  obtain ⟨p3307, p3308, p3309, ea, eb⟩ := c8_elim h
                                  have s1 := congrArg sz ea
                                  have s2 := congrArg sz eb
                                  first
                                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                                    | grind [sz]
                                have hy391 : c9 (node (node (node v1 v1) (node (node (node p3226 p3226) (node (node (node p3227 p3227) (node p3228 p3228)) (node (node p3228 p3228) p3228))) (node p3228 p3228))) (node (node (node (node p3226 p3226) (node (node (node p3227 p3227) (node p3228 p3228)) (node (node p3228 p3228) p3228))) (node p3228 p3228)) v1)) (node (node (node p3227 p3227) (node p3228 p3228)) (node (node p3228 p3228) p3228)) := c9_intro v1 p3226 p3227 (node p3228 p3228) (node (node p3228 p3228) p3228)
                                rw [op_c9 hn383 hn384 hn385 hn386 hn387 hn388 hn389 hn390 hy391]
                                show (node (node (node p3226 p3226) (node (node (node p3227 p3227) (node p3228 p3228)) (node (node p3228 p3228) p3228))) (node p3228 p3228)) = (node (node (node p3226 p3226) (node (node (node p3227 p3227) (node p3228 p3228)) (node (node p3228 p3228) p3228))) (node p3228 p3228))
                                rfl
                              · by_cases hm392 : c7 v0 v2
                                · obtain ⟨p3315, p3316, p3317, p3318, p3319, ea392, eb392⟩ := c7_elim hm392
                                  have e392_0 : (node (node (node p3315 p3315) (node (node (node p3316 p3316) (node (node (node p3317 p3317) p3318) p3319)) p3318)) (node (node (node p3317 p3317) p3318) p3319)) = v0 := by grind
                                  subst e392_0
                                  have e392_1 : (node (node (node p3317 p3317) p3318) p3319) = v2 := by grind
                                  subst e392_1
                                  rw [op_c7 hm341 hm347 hm356 hm366 hm376 hm382 hm392]
                                  show (node (node (node p3315 p3315) (node (node (node p3316 p3316) (node (node (node p3317 p3317) p3318) p3319)) p3318)) (node (node (node p3317 p3317) p3318) p3319)) = (op (node (node (node v1 v1) (node (node (node p3315 p3315) (node (node (node p3316 p3316) (node (node (node p3317 p3317) p3318) p3319)) p3318)) (node (node (node p3317 p3317) p3318) p3319))) (node (node (node (node p3315 p3315) (node (node (node p3316 p3316) (node (node (node p3317 p3317) p3318) p3319)) p3318)) (node (node (node p3317 p3317) p3318) p3319)) v1)) (node (node (node p3316 p3316) (node (node (node p3317 p3317) p3318) p3319)) p3318))
                                  have hn393 : ¬ c1 (node (node (node v1 v1) (node (node (node p3315 p3315) (node (node (node p3316 p3316) (node (node (node p3317 p3317) p3318) p3319)) p3318)) (node (node (node p3317 p3317) p3318) p3319))) (node (node (node (node p3315 p3315) (node (node (node p3316 p3316) (node (node (node p3317 p3317) p3318) p3319)) p3318)) (node (node (node p3317 p3317) p3318) p3319)) v1)) (node (node (node p3316 p3316) (node (node (node p3317 p3317) p3318) p3319)) p3318) := by
                                    intro h
                                    obtain ⟨p3378, p3379, p3380, ea, eb⟩ := c1_elim h
                                    have s1 := congrArg sz ea
                                    have s2 := congrArg sz eb
                                    first
                                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                                      | grind [sz]
                                  have hn394 : ¬ c2 (node (node (node v1 v1) (node (node (node p3315 p3315) (node (node (node p3316 p3316) (node (node (node p3317 p3317) p3318) p3319)) p3318)) (node (node (node p3317 p3317) p3318) p3319))) (node (node (node (node p3315 p3315) (node (node (node p3316 p3316) (node (node (node p3317 p3317) p3318) p3319)) p3318)) (node (node (node p3317 p3317) p3318) p3319)) v1)) (node (node (node p3316 p3316) (node (node (node p3317 p3317) p3318) p3319)) p3318) := by
                                    intro h
                                    obtain ⟨p3381, p3382, p3383, ea, eb⟩ := c2_elim h
                                    have s1 := congrArg sz ea
                                    have s2 := congrArg sz eb
                                    first
                                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                                      | grind [sz]
                                  have hn395 : ¬ c3 (node (node (node v1 v1) (node (node (node p3315 p3315) (node (node (node p3316 p3316) (node (node (node p3317 p3317) p3318) p3319)) p3318)) (node (node (node p3317 p3317) p3318) p3319))) (node (node (node (node p3315 p3315) (node (node (node p3316 p3316) (node (node (node p3317 p3317) p3318) p3319)) p3318)) (node (node (node p3317 p3317) p3318) p3319)) v1)) (node (node (node p3316 p3316) (node (node (node p3317 p3317) p3318) p3319)) p3318) := by
                                    intro h
                                    obtain ⟨p3384, p3385, p3386, ea, eb⟩ := c3_elim h
                                    have s1 := congrArg sz ea
                                    have s2 := congrArg sz eb
                                    first
                                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                                      | grind [sz]
                                  have hn396 : ¬ c4 (node (node (node v1 v1) (node (node (node p3315 p3315) (node (node (node p3316 p3316) (node (node (node p3317 p3317) p3318) p3319)) p3318)) (node (node (node p3317 p3317) p3318) p3319))) (node (node (node (node p3315 p3315) (node (node (node p3316 p3316) (node (node (node p3317 p3317) p3318) p3319)) p3318)) (node (node (node p3317 p3317) p3318) p3319)) v1)) (node (node (node p3316 p3316) (node (node (node p3317 p3317) p3318) p3319)) p3318) := by
                                    intro h
                                    obtain ⟨p3387, p3388, p3389, p3390, p3391, ea, eb⟩ := c4_elim h
                                    have s1 := congrArg sz ea
                                    have s2 := congrArg sz eb
                                    first
                                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                                      | grind [sz]
                                  have hn397 : ¬ c5 (node (node (node v1 v1) (node (node (node p3315 p3315) (node (node (node p3316 p3316) (node (node (node p3317 p3317) p3318) p3319)) p3318)) (node (node (node p3317 p3317) p3318) p3319))) (node (node (node (node p3315 p3315) (node (node (node p3316 p3316) (node (node (node p3317 p3317) p3318) p3319)) p3318)) (node (node (node p3317 p3317) p3318) p3319)) v1)) (node (node (node p3316 p3316) (node (node (node p3317 p3317) p3318) p3319)) p3318) := by
                                    intro h
                                    obtain ⟨p3392, p3393, p3394, ea, eb⟩ := c5_elim h
                                    have s1 := congrArg sz ea
                                    have s2 := congrArg sz eb
                                    first
                                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                                      | grind [sz]
                                  have hn398 : ¬ c6 (node (node (node v1 v1) (node (node (node p3315 p3315) (node (node (node p3316 p3316) (node (node (node p3317 p3317) p3318) p3319)) p3318)) (node (node (node p3317 p3317) p3318) p3319))) (node (node (node (node p3315 p3315) (node (node (node p3316 p3316) (node (node (node p3317 p3317) p3318) p3319)) p3318)) (node (node (node p3317 p3317) p3318) p3319)) v1)) (node (node (node p3316 p3316) (node (node (node p3317 p3317) p3318) p3319)) p3318) := by
                                    intro h
                                    obtain ⟨p3395, p3396, p3397, ea, eb⟩ := c6_elim h
                                    have s1 := congrArg sz ea
                                    have s2 := congrArg sz eb
                                    first
                                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                                      | grind [sz]
                                  have hn399 : ¬ c7 (node (node (node v1 v1) (node (node (node p3315 p3315) (node (node (node p3316 p3316) (node (node (node p3317 p3317) p3318) p3319)) p3318)) (node (node (node p3317 p3317) p3318) p3319))) (node (node (node (node p3315 p3315) (node (node (node p3316 p3316) (node (node (node p3317 p3317) p3318) p3319)) p3318)) (node (node (node p3317 p3317) p3318) p3319)) v1)) (node (node (node p3316 p3316) (node (node (node p3317 p3317) p3318) p3319)) p3318) := by
                                    intro h
                                    obtain ⟨p3398, p3399, p3400, p3401, p3402, ea, eb⟩ := c7_elim h
                                    have s1 := congrArg sz ea
                                    have s2 := congrArg sz eb
                                    first
                                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                                      | grind [sz]
                                  have hn400 : ¬ c8 (node (node (node v1 v1) (node (node (node p3315 p3315) (node (node (node p3316 p3316) (node (node (node p3317 p3317) p3318) p3319)) p3318)) (node (node (node p3317 p3317) p3318) p3319))) (node (node (node (node p3315 p3315) (node (node (node p3316 p3316) (node (node (node p3317 p3317) p3318) p3319)) p3318)) (node (node (node p3317 p3317) p3318) p3319)) v1)) (node (node (node p3316 p3316) (node (node (node p3317 p3317) p3318) p3319)) p3318) := by
                                    intro h
                                    obtain ⟨p3403, p3404, p3405, ea, eb⟩ := c8_elim h
                                    have s1 := congrArg sz ea
                                    have s2 := congrArg sz eb
                                    first
                                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                                      | grind [sz]
                                  have hy401 : c9 (node (node (node v1 v1) (node (node (node p3315 p3315) (node (node (node p3316 p3316) (node (node (node p3317 p3317) p3318) p3319)) p3318)) (node (node (node p3317 p3317) p3318) p3319))) (node (node (node (node p3315 p3315) (node (node (node p3316 p3316) (node (node (node p3317 p3317) p3318) p3319)) p3318)) (node (node (node p3317 p3317) p3318) p3319)) v1)) (node (node (node p3316 p3316) (node (node (node p3317 p3317) p3318) p3319)) p3318) := c9_intro v1 p3315 p3316 (node (node (node p3317 p3317) p3318) p3319) p3318
                                  rw [op_c9 hn393 hn394 hn395 hn396 hn397 hn398 hn399 hn400 hy401]
                                  show (node (node (node p3315 p3315) (node (node (node p3316 p3316) (node (node (node p3317 p3317) p3318) p3319)) p3318)) (node (node (node p3317 p3317) p3318) p3319)) = (node (node (node p3315 p3315) (node (node (node p3316 p3316) (node (node (node p3317 p3317) p3318) p3319)) p3318)) (node (node (node p3317 p3317) p3318) p3319))
                                  rfl
                                · by_cases hm402 : c8 v0 v2
                                  · obtain ⟨p3411, p3412, p3413, ea402, eb402⟩ := c8_elim hm402
                                    have e402_0 : (node (node (node p3411 p3411) (node (node (node p3412 p3412) (node p3413 p3413)) (node (node p3413 p3413) p3413))) (node (node (node (node p3412 p3412) (node p3413 p3413)) (node (node p3413 p3413) p3413)) p3411)) = v0 := by grind
                                    subst e402_0
                                    have e402_1 : (node p3413 p3413) = v2 := by grind
                                    subst e402_1
                                    rw [op_c8 hm341 hm347 hm356 hm366 hm376 hm382 hm392 hm402]
                                    show (node (node (node p3411 p3411) (node (node (node p3412 p3412) (node p3413 p3413)) (node (node p3413 p3413) p3413))) (node (node (node (node p3412 p3412) (node p3413 p3413)) (node (node p3413 p3413) p3413)) p3411)) = (op (node (node (node v1 v1) (node (node (node p3411 p3411) (node (node (node p3412 p3412) (node p3413 p3413)) (node (node p3413 p3413) p3413))) (node (node (node (node p3412 p3412) (node p3413 p3413)) (node (node p3413 p3413) p3413)) p3411))) (node (node (node (node p3411 p3411) (node (node (node p3412 p3412) (node p3413 p3413)) (node (node p3413 p3413) p3413))) (node (node (node (node p3412 p3412) (node p3413 p3413)) (node (node p3413 p3413) p3413)) p3411)) v1)) (node (node (node p3412 p3412) (node p3413 p3413)) (node (node p3413 p3413) p3413)))
                                    have hn403 : ¬ c1 (node (node (node v1 v1) (node (node (node p3411 p3411) (node (node (node p3412 p3412) (node p3413 p3413)) (node (node p3413 p3413) p3413))) (node (node (node (node p3412 p3412) (node p3413 p3413)) (node (node p3413 p3413) p3413)) p3411))) (node (node (node (node p3411 p3411) (node (node (node p3412 p3412) (node p3413 p3413)) (node (node p3413 p3413) p3413))) (node (node (node (node p3412 p3412) (node p3413 p3413)) (node (node p3413 p3413) p3413)) p3411)) v1)) (node (node (node p3412 p3412) (node p3413 p3413)) (node (node p3413 p3413) p3413)) := by
                                      intro h
                                      obtain ⟨p3475, p3476, p3477, ea, eb⟩ := c1_elim h
                                      have s1 := congrArg sz ea
                                      have s2 := congrArg sz eb
                                      first
                                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                                        | grind [sz]
                                    have hn404 : ¬ c2 (node (node (node v1 v1) (node (node (node p3411 p3411) (node (node (node p3412 p3412) (node p3413 p3413)) (node (node p3413 p3413) p3413))) (node (node (node (node p3412 p3412) (node p3413 p3413)) (node (node p3413 p3413) p3413)) p3411))) (node (node (node (node p3411 p3411) (node (node (node p3412 p3412) (node p3413 p3413)) (node (node p3413 p3413) p3413))) (node (node (node (node p3412 p3412) (node p3413 p3413)) (node (node p3413 p3413) p3413)) p3411)) v1)) (node (node (node p3412 p3412) (node p3413 p3413)) (node (node p3413 p3413) p3413)) := by
                                      intro h
                                      obtain ⟨p3478, p3479, p3480, ea, eb⟩ := c2_elim h
                                      have s1 := congrArg sz ea
                                      have s2 := congrArg sz eb
                                      first
                                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                                        | grind [sz]
                                    have hn405 : ¬ c3 (node (node (node v1 v1) (node (node (node p3411 p3411) (node (node (node p3412 p3412) (node p3413 p3413)) (node (node p3413 p3413) p3413))) (node (node (node (node p3412 p3412) (node p3413 p3413)) (node (node p3413 p3413) p3413)) p3411))) (node (node (node (node p3411 p3411) (node (node (node p3412 p3412) (node p3413 p3413)) (node (node p3413 p3413) p3413))) (node (node (node (node p3412 p3412) (node p3413 p3413)) (node (node p3413 p3413) p3413)) p3411)) v1)) (node (node (node p3412 p3412) (node p3413 p3413)) (node (node p3413 p3413) p3413)) := by
                                      intro h
                                      obtain ⟨p3481, p3482, p3483, ea, eb⟩ := c3_elim h
                                      have s1 := congrArg sz ea
                                      have s2 := congrArg sz eb
                                      first
                                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                                        | grind [sz]
                                    have hn406 : ¬ c4 (node (node (node v1 v1) (node (node (node p3411 p3411) (node (node (node p3412 p3412) (node p3413 p3413)) (node (node p3413 p3413) p3413))) (node (node (node (node p3412 p3412) (node p3413 p3413)) (node (node p3413 p3413) p3413)) p3411))) (node (node (node (node p3411 p3411) (node (node (node p3412 p3412) (node p3413 p3413)) (node (node p3413 p3413) p3413))) (node (node (node (node p3412 p3412) (node p3413 p3413)) (node (node p3413 p3413) p3413)) p3411)) v1)) (node (node (node p3412 p3412) (node p3413 p3413)) (node (node p3413 p3413) p3413)) := by
                                      intro h
                                      obtain ⟨p3484, p3485, p3486, p3487, p3488, ea, eb⟩ := c4_elim h
                                      have s1 := congrArg sz ea
                                      have s2 := congrArg sz eb
                                      first
                                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                                        | grind [sz]
                                    have hy407 : c5 (node (node (node v1 v1) (node (node (node p3411 p3411) (node (node (node p3412 p3412) (node p3413 p3413)) (node (node p3413 p3413) p3413))) (node (node (node (node p3412 p3412) (node p3413 p3413)) (node (node p3413 p3413) p3413)) p3411))) (node (node (node (node p3411 p3411) (node (node (node p3412 p3412) (node p3413 p3413)) (node (node p3413 p3413) p3413))) (node (node (node (node p3412 p3412) (node p3413 p3413)) (node (node p3413 p3413) p3413)) p3411)) v1)) (node (node (node p3412 p3412) (node p3413 p3413)) (node (node p3413 p3413) p3413)) := c5_intro v1 p3411 (node (node (node p3412 p3412) (node p3413 p3413)) (node (node p3413 p3413) p3413))
                                    rw [op_c5 hn403 hn404 hn405 hn406 hy407]
                                    show (node (node (node p3411 p3411) (node (node (node p3412 p3412) (node p3413 p3413)) (node (node p3413 p3413) p3413))) (node (node (node (node p3412 p3412) (node p3413 p3413)) (node (node p3413 p3413) p3413)) p3411)) = (node (node (node p3411 p3411) (node (node (node p3412 p3412) (node p3413 p3413)) (node (node p3413 p3413) p3413))) (node (node (node (node p3412 p3412) (node p3413 p3413)) (node (node p3413 p3413) p3413)) p3411))
                                    rfl
                                  · by_cases hm408 : c9 v0 v2
                                    · obtain ⟨p3492, p3493, p3494, p3495, p3496, ea408, eb408⟩ := c9_elim hm408
                                      have e408_0 : (node (node (node p3492 p3492) (node (node (node p3493 p3493) (node (node (node p3494 p3494) p3495) p3496)) p3495)) (node (node (node (node p3493 p3493) (node (node (node p3494 p3494) p3495) p3496)) p3495) p3492)) = v0 := by grind
                                      subst e408_0
                                      have e408_1 : (node (node (node p3494 p3494) p3495) p3496) = v2 := by grind
                                      subst e408_1
                                      rw [op_c9 hm341 hm347 hm356 hm366 hm376 hm382 hm392 hm402 hm408]
                                      show (node (node (node p3492 p3492) (node (node (node p3493 p3493) (node (node (node p3494 p3494) p3495) p3496)) p3495)) (node (node (node (node p3493 p3493) (node (node (node p3494 p3494) p3495) p3496)) p3495) p3492)) = (op (node (node (node v1 v1) (node (node (node p3492 p3492) (node (node (node p3493 p3493) (node (node (node p3494 p3494) p3495) p3496)) p3495)) (node (node (node (node p3493 p3493) (node (node (node p3494 p3494) p3495) p3496)) p3495) p3492))) (node (node (node (node p3492 p3492) (node (node (node p3493 p3493) (node (node (node p3494 p3494) p3495) p3496)) p3495)) (node (node (node (node p3493 p3493) (node (node (node p3494 p3494) p3495) p3496)) p3495) p3492)) v1)) (node (node (node p3493 p3493) (node (node (node p3494 p3494) p3495) p3496)) p3495))
                                      have hn409 : ¬ c1 (node (node (node v1 v1) (node (node (node p3492 p3492) (node (node (node p3493 p3493) (node (node (node p3494 p3494) p3495) p3496)) p3495)) (node (node (node (node p3493 p3493) (node (node (node p3494 p3494) p3495) p3496)) p3495) p3492))) (node (node (node (node p3492 p3492) (node (node (node p3493 p3493) (node (node (node p3494 p3494) p3495) p3496)) p3495)) (node (node (node (node p3493 p3493) (node (node (node p3494 p3494) p3495) p3496)) p3495) p3492)) v1)) (node (node (node p3493 p3493) (node (node (node p3494 p3494) p3495) p3496)) p3495) := by
                                        intro h
                                        obtain ⟨p3563, p3564, p3565, ea, eb⟩ := c1_elim h
                                        have s1 := congrArg sz ea
                                        have s2 := congrArg sz eb
                                        first
                                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                                          | grind [sz]
                                      have hn410 : ¬ c2 (node (node (node v1 v1) (node (node (node p3492 p3492) (node (node (node p3493 p3493) (node (node (node p3494 p3494) p3495) p3496)) p3495)) (node (node (node (node p3493 p3493) (node (node (node p3494 p3494) p3495) p3496)) p3495) p3492))) (node (node (node (node p3492 p3492) (node (node (node p3493 p3493) (node (node (node p3494 p3494) p3495) p3496)) p3495)) (node (node (node (node p3493 p3493) (node (node (node p3494 p3494) p3495) p3496)) p3495) p3492)) v1)) (node (node (node p3493 p3493) (node (node (node p3494 p3494) p3495) p3496)) p3495) := by
                                        intro h
                                        obtain ⟨p3566, p3567, p3568, ea, eb⟩ := c2_elim h
                                        have s1 := congrArg sz ea
                                        have s2 := congrArg sz eb
                                        first
                                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                                          | grind [sz]
                                      have hn411 : ¬ c3 (node (node (node v1 v1) (node (node (node p3492 p3492) (node (node (node p3493 p3493) (node (node (node p3494 p3494) p3495) p3496)) p3495)) (node (node (node (node p3493 p3493) (node (node (node p3494 p3494) p3495) p3496)) p3495) p3492))) (node (node (node (node p3492 p3492) (node (node (node p3493 p3493) (node (node (node p3494 p3494) p3495) p3496)) p3495)) (node (node (node (node p3493 p3493) (node (node (node p3494 p3494) p3495) p3496)) p3495) p3492)) v1)) (node (node (node p3493 p3493) (node (node (node p3494 p3494) p3495) p3496)) p3495) := by
                                        intro h
                                        obtain ⟨p3569, p3570, p3571, ea, eb⟩ := c3_elim h
                                        have s1 := congrArg sz ea
                                        have s2 := congrArg sz eb
                                        first
                                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                                          | grind [sz]
                                      have hn412 : ¬ c4 (node (node (node v1 v1) (node (node (node p3492 p3492) (node (node (node p3493 p3493) (node (node (node p3494 p3494) p3495) p3496)) p3495)) (node (node (node (node p3493 p3493) (node (node (node p3494 p3494) p3495) p3496)) p3495) p3492))) (node (node (node (node p3492 p3492) (node (node (node p3493 p3493) (node (node (node p3494 p3494) p3495) p3496)) p3495)) (node (node (node (node p3493 p3493) (node (node (node p3494 p3494) p3495) p3496)) p3495) p3492)) v1)) (node (node (node p3493 p3493) (node (node (node p3494 p3494) p3495) p3496)) p3495) := by
                                        intro h
                                        obtain ⟨p3572, p3573, p3574, p3575, p3576, ea, eb⟩ := c4_elim h
                                        have s1 := congrArg sz ea
                                        have s2 := congrArg sz eb
                                        first
                                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                                          | grind [sz]
                                      have hy413 : c5 (node (node (node v1 v1) (node (node (node p3492 p3492) (node (node (node p3493 p3493) (node (node (node p3494 p3494) p3495) p3496)) p3495)) (node (node (node (node p3493 p3493) (node (node (node p3494 p3494) p3495) p3496)) p3495) p3492))) (node (node (node (node p3492 p3492) (node (node (node p3493 p3493) (node (node (node p3494 p3494) p3495) p3496)) p3495)) (node (node (node (node p3493 p3493) (node (node (node p3494 p3494) p3495) p3496)) p3495) p3492)) v1)) (node (node (node p3493 p3493) (node (node (node p3494 p3494) p3495) p3496)) p3495) := c5_intro v1 p3492 (node (node (node p3493 p3493) (node (node (node p3494 p3494) p3495) p3496)) p3495)
                                      rw [op_c5 hn409 hn410 hn411 hn412 hy413]
                                      show (node (node (node p3492 p3492) (node (node (node p3493 p3493) (node (node (node p3494 p3494) p3495) p3496)) p3495)) (node (node (node (node p3493 p3493) (node (node (node p3494 p3494) p3495) p3496)) p3495) p3492)) = (node (node (node p3492 p3492) (node (node (node p3493 p3493) (node (node (node p3494 p3494) p3495) p3496)) p3495)) (node (node (node (node p3493 p3493) (node (node (node p3494 p3494) p3495) p3496)) p3495) p3492))
                                      rfl
                                    · rw [op_free hm341 hm347 hm356 hm366 hm376 hm382 hm392 hm402 hm408]
                                      show v0 = (op (node (node (node v1 v1) v0) (node v0 v1)) (node v0 v2))
                                      have hy414 : c1 (node (node (node v1 v1) v0) (node v0 v1)) (node v0 v2) := c1_intro v1 v0 v2
                                      rw [op_c1 hy414]
                                      show v0 = v0
                                      rfl

end MDLab.TermModel.A598008c166

#print axioms MDLab.TermModel.A598008c166.law
