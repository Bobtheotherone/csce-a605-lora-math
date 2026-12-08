/-!
# A term model for  x = ((((y*y)*z)*((y*y)*x))*(x*y))*y  (10 rules)

Written by p8/leanmodel9.py from the exact completion (p8/kb9.py) of the law.  Carrier: all binary trees;
product: the first rule whose left side the pair matches, else the node.  Core Lean 4, no imports.
-/

namespace MDLab.TermModel.A51499b4233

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

/-- rule 1:  (node (node (node (node X0 X0) X1) (node (node X0 X0) X2)) (node X2 X0)) * X0  ->  X2 -/
def c1 (a b : Tr) : Prop := a = (node (node (node (node (l (l (l (l a)))) (l (l (l (l a))))) (r (l (l a)))) (node (node (l (l (l (l a)))) (l (l (l (l a))))) (r (r (l a))))) (node (r (r (l a))) (l (l (l (l a)))))) ∧ b = (l (l (l (l a))))

instance (a b : Tr) : Decidable (c1 a b) := by unfold c1; exact inferInstance

theorem c1_elim {a b : Tr} (h : c1 a b) : ∃ X0 X1 X2, a = (node (node (node (node X0 X0) X1) (node (node X0 X0) X2)) (node X2 X0)) ∧ b = X0 :=
  ⟨(l (l (l (l a)))), (r (l (l a))), (r (r (l a))), h.1, h.2⟩

theorem c1_intro (X0 X1 X2 : Tr) : c1 (node (node (node (node X0 X0) X1) (node (node X0 X0) X2)) (node X2 X0)) X0 := by
  simp [c1, l, r]

/-- rule 2:  (node (node (node (node X0 X0) X1) (node (node X0 X0) (node (node (node (node X0 X0) X2) (node (node X0 X0) X3)) (node X3 X0)))) X3) * X0  ->  (node (node (node (node X0 X0) X2) (node (node X0 X0) X3)) (node X3 X0)) -/
def c2 (a b : Tr) : Prop := a = (node (node (node (node (l (l (l (l a)))) (l (l (l (l a))))) (r (l (l a)))) (node (node (l (l (l (l a)))) (l (l (l (l a))))) (node (node (node (node (l (l (l (l a)))) (l (l (l (l a))))) (r (l (l (r (r (l a))))))) (node (node (l (l (l (l a)))) (l (l (l (l a))))) (r (r (l (r (r (l a)))))))) (node (r (r (l (r (r (l a)))))) (l (l (l (l a)))))))) (r (r (l (r (r (l a))))))) ∧ b = (l (l (l (l a))))

instance (a b : Tr) : Decidable (c2 a b) := by unfold c2; exact inferInstance

theorem c2_elim {a b : Tr} (h : c2 a b) : ∃ X0 X1 X2 X3, a = (node (node (node (node X0 X0) X1) (node (node X0 X0) (node (node (node (node X0 X0) X2) (node (node X0 X0) X3)) (node X3 X0)))) X3) ∧ b = X0 :=
  ⟨(l (l (l (l a)))), (r (l (l a))), (r (l (l (r (r (l a)))))), (r (r (l (r (r (l a)))))), h.1, h.2⟩

theorem c2_intro (X0 X1 X2 X3 : Tr) : c2 (node (node (node (node X0 X0) X1) (node (node X0 X0) (node (node (node (node X0 X0) X2) (node (node X0 X0) X3)) (node X3 X0)))) X3) X0 := by
  simp [c2, l, r]

/-- rule 3:  (node (node (node (node X0 X0) X1) (node (node X0 X0) (node (node (node (node X0 X0) X2) (node (node X0 X0) (node (node (node (node X0 X0) X3) (node (node X0 X0) X4)) X5))) X4))) (node (node (node (node X0 X0) X3) (node (node X0 X0) X4)) X5)) * X0  ->  (node (node (node (node X0 X0) X2) (node (node X0 X0) (node (node (node (node X0 X0) X3) (node (node X0 X0) X4)) X5))) X4) -/
def c3 (a b : Tr) : Prop := a = (node (node (node (node (l (l (l (l a)))) (l (l (l (l a))))) (r (l (l a)))) (node (node (l (l (l (l a)))) (l (l (l (l a))))) (node (node (node (node (l (l (l (l a)))) (l (l (l (l a))))) (r (l (l (r (r (l a))))))) (node (node (l (l (l (l a)))) (l (l (l (l a))))) (node (node (node (node (l (l (l (l a)))) (l (l (l (l a))))) (r (l (l (r (r (l (r (r (l a)))))))))) (node (node (l (l (l (l a)))) (l (l (l (l a))))) (r (r (l (r (r (l (r (r (l a))))))))))) (r (r (r (l (r (r (l a)))))))))) (r (r (l (r (r (l (r (r (l a)))))))))))) (node (node (node (node (l (l (l (l a)))) (l (l (l (l a))))) (r (l (l (r (r (l (r (r (l a)))))))))) (node (node (l (l (l (l a)))) (l (l (l (l a))))) (r (r (l (r (r (l (r (r (l a))))))))))) (r (r (r (l (r (r (l a))))))))) ∧ b = (l (l (l (l a))))

instance (a b : Tr) : Decidable (c3 a b) := by unfold c3; exact inferInstance

theorem c3_elim {a b : Tr} (h : c3 a b) : ∃ X0 X1 X2 X3 X4 X5, a = (node (node (node (node X0 X0) X1) (node (node X0 X0) (node (node (node (node X0 X0) X2) (node (node X0 X0) (node (node (node (node X0 X0) X3) (node (node X0 X0) X4)) X5))) X4))) (node (node (node (node X0 X0) X3) (node (node X0 X0) X4)) X5)) ∧ b = X0 :=
  ⟨(l (l (l (l a)))), (r (l (l a))), (r (l (l (r (r (l a)))))), (r (l (l (r (r (l (r (r (l a))))))))), (r (r (l (r (r (l (r (r (l a))))))))), (r (r (r (l (r (r (l a))))))), h.1, h.2⟩

theorem c3_intro (X0 X1 X2 X3 X4 X5 : Tr) : c3 (node (node (node (node X0 X0) X1) (node (node X0 X0) (node (node (node (node X0 X0) X2) (node (node X0 X0) (node (node (node (node X0 X0) X3) (node (node X0 X0) X4)) X5))) X4))) (node (node (node (node X0 X0) X3) (node (node X0 X0) X4)) X5)) X0 := by
  simp [c3, l, r]

/-- rule 4:  (node (node (node (node X0 X0) X1) (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) (node (node (node (node (node X0 X0) (node X0 X0)) X2) (node (node (node X0 X0) (node X0 X0)) X0)) (node X0 (node X0 X0)))))) (node (node (node (node X0 X0) (node X0 X0)) (node (node (node (node (node X0 X0) (node X0 X0)) X2) (node (node (node X0 X0) (node X0 X0)) X0)) (node X0 (node X0 X0)))) X0)) * (node X0 X0)  ->  (node (node (node (node (node X0 X0) (node X0 X0)) X2) (node (node (node X0 X0) (node X0 X0)) X0)) (node X0 (node X0 X0))) -/
def c4 (a b : Tr) : Prop := a = (node (node (node (node (l (l (l (l a)))) (l (l (l (l a))))) (r (l (l a)))) (node (node (l (l (l (l a)))) (l (l (l (l a))))) (node (node (node (l (l (l (l a)))) (l (l (l (l a))))) (node (l (l (l (l a)))) (l (l (l (l a)))))) (node (node (node (node (node (l (l (l (l a)))) (l (l (l (l a))))) (node (l (l (l (l a)))) (l (l (l (l a)))))) (r (l (l (r (r (r (l a)))))))) (node (node (node (l (l (l (l a)))) (l (l (l (l a))))) (node (l (l (l (l a)))) (l (l (l (l a)))))) (l (l (l (l a)))))) (node (l (l (l (l a)))) (node (l (l (l (l a)))) (l (l (l (l a)))))))))) (node (node (node (node (l (l (l (l a)))) (l (l (l (l a))))) (node (l (l (l (l a)))) (l (l (l (l a)))))) (node (node (node (node (node (l (l (l (l a)))) (l (l (l (l a))))) (node (l (l (l (l a)))) (l (l (l (l a)))))) (r (l (l (r (r (r (l a)))))))) (node (node (node (l (l (l (l a)))) (l (l (l (l a))))) (node (l (l (l (l a)))) (l (l (l (l a)))))) (l (l (l (l a)))))) (node (l (l (l (l a)))) (node (l (l (l (l a)))) (l (l (l (l a)))))))) (l (l (l (l a)))))) ∧ b = (node (l (l (l (l a)))) (l (l (l (l a)))))

instance (a b : Tr) : Decidable (c4 a b) := by unfold c4; exact inferInstance

theorem c4_elim {a b : Tr} (h : c4 a b) : ∃ X0 X1 X2, a = (node (node (node (node X0 X0) X1) (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) (node (node (node (node (node X0 X0) (node X0 X0)) X2) (node (node (node X0 X0) (node X0 X0)) X0)) (node X0 (node X0 X0)))))) (node (node (node (node X0 X0) (node X0 X0)) (node (node (node (node (node X0 X0) (node X0 X0)) X2) (node (node (node X0 X0) (node X0 X0)) X0)) (node X0 (node X0 X0)))) X0)) ∧ b = (node X0 X0) :=
  ⟨(l (l (l (l a)))), (r (l (l a))), (r (l (l (r (r (r (l a))))))), h.1, h.2⟩

theorem c4_intro (X0 X1 X2 : Tr) : c4 (node (node (node (node X0 X0) X1) (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) (node (node (node (node (node X0 X0) (node X0 X0)) X2) (node (node (node X0 X0) (node X0 X0)) X0)) (node X0 (node X0 X0)))))) (node (node (node (node X0 X0) (node X0 X0)) (node (node (node (node (node X0 X0) (node X0 X0)) X2) (node (node (node X0 X0) (node X0 X0)) X0)) (node X0 (node X0 X0)))) X0)) (node X0 X0) := by
  simp [c4, l, r]

/-- rule 5:  (node (node (node (node (node X0 X0) (node X0 X0)) X1) (node (node (node X0 X0) (node X0 X0)) (node (node (node (node (node X0 X0) (node X0 X0)) X2) (node (node (node X0 X0) (node X0 X0)) (node (node X0 X0) (node X0 X0)))) X0))) (node (node X0 X0) (node X0 X0))) * (node X0 X0)  ->  (node (node (node (node (node X0 X0) (node X0 X0)) X2) (node (node (node X0 X0) (node X0 X0)) (node (node X0 X0) (node X0 X0)))) X0) -/
def c5 (a b : Tr) : Prop := a = (node (node (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (l (l (l (l (l a))))) (l (l (l (l (l a))))))) (r (l (l a)))) (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (l (l (l (l (l a))))) (l (l (l (l (l a))))))) (node (node (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (l (l (l (l (l a))))) (l (l (l (l (l a))))))) (r (l (l (r (r (l a))))))) (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (l (l (l (l (l a))))) (l (l (l (l (l a))))))) (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (l (l (l (l (l a))))) (l (l (l (l (l a))))))))) (l (l (l (l (l a)))))))) (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))))) ∧ b = (node (l (l (l (l (l a))))) (l (l (l (l (l a))))))

instance (a b : Tr) : Decidable (c5 a b) := by unfold c5; exact inferInstance

theorem c5_elim {a b : Tr} (h : c5 a b) : ∃ X0 X1 X2, a = (node (node (node (node (node X0 X0) (node X0 X0)) X1) (node (node (node X0 X0) (node X0 X0)) (node (node (node (node (node X0 X0) (node X0 X0)) X2) (node (node (node X0 X0) (node X0 X0)) (node (node X0 X0) (node X0 X0)))) X0))) (node (node X0 X0) (node X0 X0))) ∧ b = (node X0 X0) :=
  ⟨(l (l (l (l (l a))))), (r (l (l a))), (r (l (l (r (r (l a)))))), h.1, h.2⟩

theorem c5_intro (X0 X1 X2 : Tr) : c5 (node (node (node (node (node X0 X0) (node X0 X0)) X1) (node (node (node X0 X0) (node X0 X0)) (node (node (node (node (node X0 X0) (node X0 X0)) X2) (node (node (node X0 X0) (node X0 X0)) (node (node X0 X0) (node X0 X0)))) X0))) (node (node X0 X0) (node X0 X0))) (node X0 X0) := by
  simp [c5, l, r]

/-- rule 6:  (node (node (node (node (node X0 X0) (node X0 X0)) X1) (node (node (node X0 X0) (node X0 X0)) (node (node (node (node X0 X0) X2) (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) (node (node X0 X0) (node X0 X0))))) (node (node (node (node X0 X0) (node X0 X0)) (node (node X0 X0) (node X0 X0))) X0)))) (node (node X0 X0) (node X0 X0))) * (node X0 X0)  ->  (node (node (node (node X0 X0) X2) (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) (node (node X0 X0) (node X0 X0))))) (node (node (node (node X0 X0) (node X0 X0)) (node (node X0 X0) (node X0 X0))) X0)) -/
def c6 (a b : Tr) : Prop := a = (node (node (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (l (l (l (l (l a))))) (l (l (l (l (l a))))))) (r (l (l a)))) (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (l (l (l (l (l a))))) (l (l (l (l (l a))))))) (node (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (r (l (l (r (r (l a))))))) (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (l (l (l (l (l a))))) (l (l (l (l (l a))))))) (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))))))) (node (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (l (l (l (l (l a))))) (l (l (l (l (l a))))))) (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))))) (l (l (l (l (l a))))))))) (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))))) ∧ b = (node (l (l (l (l (l a))))) (l (l (l (l (l a))))))

instance (a b : Tr) : Decidable (c6 a b) := by unfold c6; exact inferInstance

theorem c6_elim {a b : Tr} (h : c6 a b) : ∃ X0 X1 X2, a = (node (node (node (node (node X0 X0) (node X0 X0)) X1) (node (node (node X0 X0) (node X0 X0)) (node (node (node (node X0 X0) X2) (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) (node (node X0 X0) (node X0 X0))))) (node (node (node (node X0 X0) (node X0 X0)) (node (node X0 X0) (node X0 X0))) X0)))) (node (node X0 X0) (node X0 X0))) ∧ b = (node X0 X0) :=
  ⟨(l (l (l (l (l a))))), (r (l (l a))), (r (l (l (r (r (l a)))))), h.1, h.2⟩

theorem c6_intro (X0 X1 X2 : Tr) : c6 (node (node (node (node (node X0 X0) (node X0 X0)) X1) (node (node (node X0 X0) (node X0 X0)) (node (node (node (node X0 X0) X2) (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) (node (node X0 X0) (node X0 X0))))) (node (node (node (node X0 X0) (node X0 X0)) (node (node X0 X0) (node X0 X0))) X0)))) (node (node X0 X0) (node X0 X0))) (node X0 X0) := by
  simp [c6, l, r]

/-- rule 7:  (node (node (node (node (node X0 X0) (node X0 X0)) X1) (node (node (node X0 X0) (node X0 X0)) (node (node (node (node (node X0 X0) (node X0 X0)) X2) (node (node (node X0 X0) (node X0 X0)) (node (node (node (node X0 X0) X3) (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) X4))) (node (node (node (node X0 X0) (node X0 X0)) X4) X0)))) X4))) (node (node (node (node X0 X0) X3) (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) X4))) (node (node (node (node X0 X0) (node X0 X0)) X4) X0))) * (node X0 X0)  ->  (node (node (node (node (node X0 X0) (node X0 X0)) X2) (node (node (node X0 X0) (node X0 X0)) (node (node (node (node X0 X0) X3) (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) X4))) (node (node (node (node X0 X0) (node X0 X0)) X4) X0)))) X4) -/
def c7 (a b : Tr) : Prop := a = (node (node (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (l (l (l (l (l a))))) (l (l (l (l (l a))))))) (r (l (l a)))) (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (l (l (l (l (l a))))) (l (l (l (l (l a))))))) (node (node (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (l (l (l (l (l a))))) (l (l (l (l (l a))))))) (r (l (l (r (r (l a))))))) (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (l (l (l (l (l a))))) (l (l (l (l (l a))))))) (node (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (r (l (l (r (r (l (r (r (l a)))))))))) (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (l (l (l (l (l a))))) (l (l (l (l (l a))))))) (r (r (r (l (r (r (l (r (r (l a))))))))))))) (node (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (l (l (l (l (l a))))) (l (l (l (l (l a))))))) (r (r (r (l (r (r (l (r (r (l a))))))))))) (l (l (l (l (l a))))))))) (r (r (r (l (r (r (l (r (r (l a))))))))))))) (node (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (r (l (l (r (r (l (r (r (l a)))))))))) (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (l (l (l (l (l a))))) (l (l (l (l (l a))))))) (r (r (r (l (r (r (l (r (r (l a))))))))))))) (node (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (l (l (l (l (l a))))) (l (l (l (l (l a))))))) (r (r (r (l (r (r (l (r (r (l a))))))))))) (l (l (l (l (l a)))))))) ∧ b = (node (l (l (l (l (l a))))) (l (l (l (l (l a))))))

instance (a b : Tr) : Decidable (c7 a b) := by unfold c7; exact inferInstance

theorem c7_elim {a b : Tr} (h : c7 a b) : ∃ X0 X1 X2 X3 X4, a = (node (node (node (node (node X0 X0) (node X0 X0)) X1) (node (node (node X0 X0) (node X0 X0)) (node (node (node (node (node X0 X0) (node X0 X0)) X2) (node (node (node X0 X0) (node X0 X0)) (node (node (node (node X0 X0) X3) (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) X4))) (node (node (node (node X0 X0) (node X0 X0)) X4) X0)))) X4))) (node (node (node (node X0 X0) X3) (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) X4))) (node (node (node (node X0 X0) (node X0 X0)) X4) X0))) ∧ b = (node X0 X0) :=
  ⟨(l (l (l (l (l a))))), (r (l (l a))), (r (l (l (r (r (l a)))))), (r (l (l (r (r (l (r (r (l a))))))))), (r (r (r (l (r (r (l (r (r (l a)))))))))), h.1, h.2⟩

theorem c7_intro (X0 X1 X2 X3 X4 : Tr) : c7 (node (node (node (node (node X0 X0) (node X0 X0)) X1) (node (node (node X0 X0) (node X0 X0)) (node (node (node (node (node X0 X0) (node X0 X0)) X2) (node (node (node X0 X0) (node X0 X0)) (node (node (node (node X0 X0) X3) (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) X4))) (node (node (node (node X0 X0) (node X0 X0)) X4) X0)))) X4))) (node (node (node (node X0 X0) X3) (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) X4))) (node (node (node (node X0 X0) (node X0 X0)) X4) X0))) (node X0 X0) := by
  simp [c7, l, r]

/-- rule 8:  (node (node (node (node (node X0 X0) (node X0 X0)) X1) (node (node (node X0 X0) (node X0 X0)) (node (node (node (node X0 X0) X2) (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) (node (node (node (node (node X0 X0) (node X0 X0)) X3) (node (node (node X0 X0) (node X0 X0)) X0)) (node X0 (node X0 X0)))))) (node (node (node (node X0 X0) (node X0 X0)) (node (node (node (node (node X0 X0) (node X0 X0)) X3) (node (node (node X0 X0) (node X0 X0)) X0)) (node X0 (node X0 X0)))) X0)))) (node (node (node (node (node X0 X0) (node X0 X0)) X3) (node (node (node X0 X0) (node X0 X0)) X0)) (node X0 (node X0 X0)))) * (node X0 X0)  ->  (node (node (node (node X0 X0) X2) (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) (node (node (node (node (node X0 X0) (node X0 X0)) X3) (node (node (node X0 X0) (node X0 X0)) X0)) (node X0 (node X0 X0)))))) (node (node (node (node X0 X0) (node X0 X0)) (node (node (node (node (node X0 X0) (node X0 X0)) X3) (node (node (node X0 X0) (node X0 X0)) X0)) (node X0 (node X0 X0)))) X0)) -/
def c8 (a b : Tr) : Prop := a = (node (node (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (l (l (l (l (l a))))) (l (l (l (l (l a))))))) (r (l (l a)))) (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (l (l (l (l (l a))))) (l (l (l (l (l a))))))) (node (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (r (l (l (r (r (l a))))))) (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (l (l (l (l (l a))))) (l (l (l (l (l a))))))) (node (node (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (l (l (l (l (l a))))) (l (l (l (l (l a))))))) (r (l (l (r (r (r (l (r (r (l a))))))))))) (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (l (l (l (l (l a))))) (l (l (l (l (l a))))))) (l (l (l (l (l a))))))) (node (l (l (l (l (l a))))) (node (l (l (l (l (l a))))) (l (l (l (l (l a))))))))))) (node (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (l (l (l (l (l a))))) (l (l (l (l (l a))))))) (node (node (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (l (l (l (l (l a))))) (l (l (l (l (l a))))))) (r (l (l (r (r (r (l (r (r (l a))))))))))) (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (l (l (l (l (l a))))) (l (l (l (l (l a))))))) (l (l (l (l (l a))))))) (node (l (l (l (l (l a))))) (node (l (l (l (l (l a))))) (l (l (l (l (l a))))))))) (l (l (l (l (l a))))))))) (node (node (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (l (l (l (l (l a))))) (l (l (l (l (l a))))))) (r (l (l (r (r (r (l (r (r (l a))))))))))) (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (l (l (l (l (l a))))) (l (l (l (l (l a))))))) (l (l (l (l (l a))))))) (node (l (l (l (l (l a))))) (node (l (l (l (l (l a))))) (l (l (l (l (l a))))))))) ∧ b = (node (l (l (l (l (l a))))) (l (l (l (l (l a))))))

instance (a b : Tr) : Decidable (c8 a b) := by unfold c8; exact inferInstance

theorem c8_elim {a b : Tr} (h : c8 a b) : ∃ X0 X1 X2 X3, a = (node (node (node (node (node X0 X0) (node X0 X0)) X1) (node (node (node X0 X0) (node X0 X0)) (node (node (node (node X0 X0) X2) (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) (node (node (node (node (node X0 X0) (node X0 X0)) X3) (node (node (node X0 X0) (node X0 X0)) X0)) (node X0 (node X0 X0)))))) (node (node (node (node X0 X0) (node X0 X0)) (node (node (node (node (node X0 X0) (node X0 X0)) X3) (node (node (node X0 X0) (node X0 X0)) X0)) (node X0 (node X0 X0)))) X0)))) (node (node (node (node (node X0 X0) (node X0 X0)) X3) (node (node (node X0 X0) (node X0 X0)) X0)) (node X0 (node X0 X0)))) ∧ b = (node X0 X0) :=
  ⟨(l (l (l (l (l a))))), (r (l (l a))), (r (l (l (r (r (l a)))))), (r (l (l (r (r (r (l (r (r (l a)))))))))), h.1, h.2⟩

theorem c8_intro (X0 X1 X2 X3 : Tr) : c8 (node (node (node (node (node X0 X0) (node X0 X0)) X1) (node (node (node X0 X0) (node X0 X0)) (node (node (node (node X0 X0) X2) (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) (node (node (node (node (node X0 X0) (node X0 X0)) X3) (node (node (node X0 X0) (node X0 X0)) X0)) (node X0 (node X0 X0)))))) (node (node (node (node X0 X0) (node X0 X0)) (node (node (node (node (node X0 X0) (node X0 X0)) X3) (node (node (node X0 X0) (node X0 X0)) X0)) (node X0 (node X0 X0)))) X0)))) (node (node (node (node (node X0 X0) (node X0 X0)) X3) (node (node (node X0 X0) (node X0 X0)) X0)) (node X0 (node X0 X0)))) (node X0 X0) := by
  simp [c8, l, r]

/-- rule 9:  (node (node (node (node (node X0 X0) (node X0 X0)) X1) (node (node (node X0 X0) (node X0 X0)) (node (node (node (node X0 X0) X2) (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) (node (node (node (node (node X0 X0) (node X0 X0)) X3) (node (node (node X0 X0) (node X0 X0)) X0)) X4)))) (node (node (node (node X0 X0) (node X0 X0)) (node (node (node (node (node X0 X0) (node X0 X0)) X3) (node (node (node X0 X0) (node X0 X0)) X0)) X4)) X0)))) (node (node (node (node (node X0 X0) (node X0 X0)) X3) (node (node (node X0 X0) (node X0 X0)) X0)) X4)) * (node X0 X0)  ->  (node (node (node (node X0 X0) X2) (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) (node (node (node (node (node X0 X0) (node X0 X0)) X3) (node (node (node X0 X0) (node X0 X0)) X0)) X4)))) (node (node (node (node X0 X0) (node X0 X0)) (node (node (node (node (node X0 X0) (node X0 X0)) X3) (node (node (node X0 X0) (node X0 X0)) X0)) X4)) X0)) -/
def c9 (a b : Tr) : Prop := a = (node (node (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (l (l (l (l (l a))))) (l (l (l (l (l a))))))) (r (l (l a)))) (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (l (l (l (l (l a))))) (l (l (l (l (l a))))))) (node (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (r (l (l (r (r (l a))))))) (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (l (l (l (l (l a))))) (l (l (l (l (l a))))))) (node (node (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (l (l (l (l (l a))))) (l (l (l (l (l a))))))) (r (l (l (r (r (r (l (r (r (l a))))))))))) (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (l (l (l (l (l a))))) (l (l (l (l (l a))))))) (l (l (l (l (l a))))))) (r (r (r (r (l (r (r (l a)))))))))))) (node (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (l (l (l (l (l a))))) (l (l (l (l (l a))))))) (node (node (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (l (l (l (l (l a))))) (l (l (l (l (l a))))))) (r (l (l (r (r (r (l (r (r (l a))))))))))) (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (l (l (l (l (l a))))) (l (l (l (l (l a))))))) (l (l (l (l (l a))))))) (r (r (r (r (l (r (r (l a)))))))))) (l (l (l (l (l a))))))))) (node (node (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (l (l (l (l (l a))))) (l (l (l (l (l a))))))) (r (l (l (r (r (r (l (r (r (l a))))))))))) (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (l (l (l (l (l a))))) (l (l (l (l (l a))))))) (l (l (l (l (l a))))))) (r (r (r (r (l (r (r (l a)))))))))) ∧ b = (node (l (l (l (l (l a))))) (l (l (l (l (l a))))))

instance (a b : Tr) : Decidable (c9 a b) := by unfold c9; exact inferInstance

theorem c9_elim {a b : Tr} (h : c9 a b) : ∃ X0 X1 X2 X3 X4, a = (node (node (node (node (node X0 X0) (node X0 X0)) X1) (node (node (node X0 X0) (node X0 X0)) (node (node (node (node X0 X0) X2) (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) (node (node (node (node (node X0 X0) (node X0 X0)) X3) (node (node (node X0 X0) (node X0 X0)) X0)) X4)))) (node (node (node (node X0 X0) (node X0 X0)) (node (node (node (node (node X0 X0) (node X0 X0)) X3) (node (node (node X0 X0) (node X0 X0)) X0)) X4)) X0)))) (node (node (node (node (node X0 X0) (node X0 X0)) X3) (node (node (node X0 X0) (node X0 X0)) X0)) X4)) ∧ b = (node X0 X0) :=
  ⟨(l (l (l (l (l a))))), (r (l (l a))), (r (l (l (r (r (l a)))))), (r (l (l (r (r (r (l (r (r (l a)))))))))), (r (r (r (r (l (r (r (l a)))))))), h.1, h.2⟩

theorem c9_intro (X0 X1 X2 X3 X4 : Tr) : c9 (node (node (node (node (node X0 X0) (node X0 X0)) X1) (node (node (node X0 X0) (node X0 X0)) (node (node (node (node X0 X0) X2) (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) (node (node (node (node (node X0 X0) (node X0 X0)) X3) (node (node (node X0 X0) (node X0 X0)) X0)) X4)))) (node (node (node (node X0 X0) (node X0 X0)) (node (node (node (node (node X0 X0) (node X0 X0)) X3) (node (node (node X0 X0) (node X0 X0)) X0)) X4)) X0)))) (node (node (node (node (node X0 X0) (node X0 X0)) X3) (node (node (node X0 X0) (node X0 X0)) X0)) X4)) (node X0 X0) := by
  simp [c9, l, r]

/-- rule 10:  (node (node (node (node (node X0 X0) (node X0 X0)) X1) (node (node (node X0 X0) (node X0 X0)) (node (node (node (node X0 X0) X2) (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) (node (node (node (node X0 X0) X3) (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) X0))) (node (node (node (node X0 X0) (node X0 X0)) X0) X0))))) (node (node (node (node X0 X0) (node X0 X0)) (node (node (node (node X0 X0) X3) (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) X0))) (node (node (node (node X0 X0) (node X0 X0)) X0) X0))) X0)))) (node (node (node (node X0 X0) X3) (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) X0))) (node (node (node (node X0 X0) (node X0 X0)) X0) X0))) * (node X0 X0)  ->  (node (node (node (node X0 X0) X2) (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) (node (node (node (node X0 X0) X3) (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) X0))) (node (node (node (node X0 X0) (node X0 X0)) X0) X0))))) (node (node (node (node X0 X0) (node X0 X0)) (node (node (node (node X0 X0) X3) (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) X0))) (node (node (node (node X0 X0) (node X0 X0)) X0) X0))) X0)) -/
def c10 (a b : Tr) : Prop := a = (node (node (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (l (l (l (l (l a))))) (l (l (l (l (l a))))))) (r (l (l a)))) (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (l (l (l (l (l a))))) (l (l (l (l (l a))))))) (node (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (r (l (l (r (r (l a))))))) (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (l (l (l (l (l a))))) (l (l (l (l (l a))))))) (node (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (r (l (l (r (r (r (l (r (r (l a))))))))))) (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (l (l (l (l (l a))))) (l (l (l (l (l a))))))) (l (l (l (l (l a)))))))) (node (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (l (l (l (l (l a))))) (l (l (l (l (l a))))))) (l (l (l (l (l a)))))) (l (l (l (l (l a)))))))))) (node (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (l (l (l (l (l a))))) (l (l (l (l (l a))))))) (node (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (r (l (l (r (r (r (l (r (r (l a))))))))))) (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (l (l (l (l (l a))))) (l (l (l (l (l a))))))) (l (l (l (l (l a)))))))) (node (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (l (l (l (l (l a))))) (l (l (l (l (l a))))))) (l (l (l (l (l a)))))) (l (l (l (l (l a)))))))) (l (l (l (l (l a))))))))) (node (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (r (l (l (r (r (r (l (r (r (l a))))))))))) (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (l (l (l (l (l a))))) (l (l (l (l (l a))))))) (l (l (l (l (l a)))))))) (node (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (l (l (l (l (l a))))) (l (l (l (l (l a))))))) (l (l (l (l (l a)))))) (l (l (l (l (l a)))))))) ∧ b = (node (l (l (l (l (l a))))) (l (l (l (l (l a))))))

instance (a b : Tr) : Decidable (c10 a b) := by unfold c10; exact inferInstance

theorem c10_elim {a b : Tr} (h : c10 a b) : ∃ X0 X1 X2 X3, a = (node (node (node (node (node X0 X0) (node X0 X0)) X1) (node (node (node X0 X0) (node X0 X0)) (node (node (node (node X0 X0) X2) (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) (node (node (node (node X0 X0) X3) (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) X0))) (node (node (node (node X0 X0) (node X0 X0)) X0) X0))))) (node (node (node (node X0 X0) (node X0 X0)) (node (node (node (node X0 X0) X3) (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) X0))) (node (node (node (node X0 X0) (node X0 X0)) X0) X0))) X0)))) (node (node (node (node X0 X0) X3) (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) X0))) (node (node (node (node X0 X0) (node X0 X0)) X0) X0))) ∧ b = (node X0 X0) :=
  ⟨(l (l (l (l (l a))))), (r (l (l a))), (r (l (l (r (r (l a)))))), (r (l (l (r (r (r (l (r (r (l a)))))))))), h.1, h.2⟩

theorem c10_intro (X0 X1 X2 X3 : Tr) : c10 (node (node (node (node (node X0 X0) (node X0 X0)) X1) (node (node (node X0 X0) (node X0 X0)) (node (node (node (node X0 X0) X2) (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) (node (node (node (node X0 X0) X3) (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) X0))) (node (node (node (node X0 X0) (node X0 X0)) X0) X0))))) (node (node (node (node X0 X0) (node X0 X0)) (node (node (node (node X0 X0) X3) (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) X0))) (node (node (node (node X0 X0) (node X0 X0)) X0) X0))) X0)))) (node (node (node (node X0 X0) X3) (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) X0))) (node (node (node (node X0 X0) (node X0 X0)) X0) X0))) (node X0 X0) := by
  simp [c10, l, r]

def op (a b : Tr) : Tr := if c1 a b then (r (r (l a))) else if c2 a b then (node (node (node (node (l (l (l (l a)))) (l (l (l (l a))))) (r (l (l (r (r (l a))))))) (node (node (l (l (l (l a)))) (l (l (l (l a))))) (r (r (l (r (r (l a)))))))) (node (r (r (l (r (r (l a)))))) (l (l (l (l a)))))) else if c3 a b then (node (node (node (node (l (l (l (l a)))) (l (l (l (l a))))) (r (l (l (r (r (l a))))))) (node (node (l (l (l (l a)))) (l (l (l (l a))))) (node (node (node (node (l (l (l (l a)))) (l (l (l (l a))))) (r (l (l (r (r (l (r (r (l a)))))))))) (node (node (l (l (l (l a)))) (l (l (l (l a))))) (r (r (l (r (r (l (r (r (l a))))))))))) (r (r (r (l (r (r (l a)))))))))) (r (r (l (r (r (l (r (r (l a)))))))))) else if c4 a b then (node (node (node (node (node (l (l (l (l a)))) (l (l (l (l a))))) (node (l (l (l (l a)))) (l (l (l (l a)))))) (r (l (l (r (r (r (l a)))))))) (node (node (node (l (l (l (l a)))) (l (l (l (l a))))) (node (l (l (l (l a)))) (l (l (l (l a)))))) (l (l (l (l a)))))) (node (l (l (l (l a)))) (node (l (l (l (l a)))) (l (l (l (l a))))))) else if c5 a b then (node (node (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (l (l (l (l (l a))))) (l (l (l (l (l a))))))) (r (l (l (r (r (l a))))))) (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (l (l (l (l (l a))))) (l (l (l (l (l a))))))) (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (l (l (l (l (l a))))) (l (l (l (l (l a))))))))) (l (l (l (l (l a)))))) else if c6 a b then (node (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (r (l (l (r (r (l a))))))) (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (l (l (l (l (l a))))) (l (l (l (l (l a))))))) (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))))))) (node (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (l (l (l (l (l a))))) (l (l (l (l (l a))))))) (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))))) (l (l (l (l (l a))))))) else if c7 a b then (node (node (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (l (l (l (l (l a))))) (l (l (l (l (l a))))))) (r (l (l (r (r (l a))))))) (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (l (l (l (l (l a))))) (l (l (l (l (l a))))))) (node (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (r (l (l (r (r (l (r (r (l a)))))))))) (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (l (l (l (l (l a))))) (l (l (l (l (l a))))))) (r (r (r (l (r (r (l (r (r (l a))))))))))))) (node (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (l (l (l (l (l a))))) (l (l (l (l (l a))))))) (r (r (r (l (r (r (l (r (r (l a))))))))))) (l (l (l (l (l a))))))))) (r (r (r (l (r (r (l (r (r (l a))))))))))) else if c8 a b then (node (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (r (l (l (r (r (l a))))))) (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (l (l (l (l (l a))))) (l (l (l (l (l a))))))) (node (node (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (l (l (l (l (l a))))) (l (l (l (l (l a))))))) (r (l (l (r (r (r (l (r (r (l a))))))))))) (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (l (l (l (l (l a))))) (l (l (l (l (l a))))))) (l (l (l (l (l a))))))) (node (l (l (l (l (l a))))) (node (l (l (l (l (l a))))) (l (l (l (l (l a))))))))))) (node (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (l (l (l (l (l a))))) (l (l (l (l (l a))))))) (node (node (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (l (l (l (l (l a))))) (l (l (l (l (l a))))))) (r (l (l (r (r (r (l (r (r (l a))))))))))) (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (l (l (l (l (l a))))) (l (l (l (l (l a))))))) (l (l (l (l (l a))))))) (node (l (l (l (l (l a))))) (node (l (l (l (l (l a))))) (l (l (l (l (l a))))))))) (l (l (l (l (l a))))))) else if c9 a b then (node (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (r (l (l (r (r (l a))))))) (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (l (l (l (l (l a))))) (l (l (l (l (l a))))))) (node (node (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (l (l (l (l (l a))))) (l (l (l (l (l a))))))) (r (l (l (r (r (r (l (r (r (l a))))))))))) (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (l (l (l (l (l a))))) (l (l (l (l (l a))))))) (l (l (l (l (l a))))))) (r (r (r (r (l (r (r (l a)))))))))))) (node (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (l (l (l (l (l a))))) (l (l (l (l (l a))))))) (node (node (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (l (l (l (l (l a))))) (l (l (l (l (l a))))))) (r (l (l (r (r (r (l (r (r (l a))))))))))) (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (l (l (l (l (l a))))) (l (l (l (l (l a))))))) (l (l (l (l (l a))))))) (r (r (r (r (l (r (r (l a)))))))))) (l (l (l (l (l a))))))) else if c10 a b then (node (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (r (l (l (r (r (l a))))))) (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (l (l (l (l (l a))))) (l (l (l (l (l a))))))) (node (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (r (l (l (r (r (r (l (r (r (l a))))))))))) (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (l (l (l (l (l a))))) (l (l (l (l (l a))))))) (l (l (l (l (l a)))))))) (node (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (l (l (l (l (l a))))) (l (l (l (l (l a))))))) (l (l (l (l (l a)))))) (l (l (l (l (l a)))))))))) (node (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (l (l (l (l (l a))))) (l (l (l (l (l a))))))) (node (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (r (l (l (r (r (r (l (r (r (l a))))))))))) (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (l (l (l (l (l a))))) (l (l (l (l (l a))))))) (l (l (l (l (l a)))))))) (node (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (l (l (l (l (l a))))) (l (l (l (l (l a))))))) (l (l (l (l (l a)))))) (l (l (l (l (l a)))))))) (l (l (l (l (l a))))))) else node a b

theorem op_free {a b : Tr} (h1 : ¬ c1 a b) (h2 : ¬ c2 a b) (h3 : ¬ c3 a b) (h4 : ¬ c4 a b) (h5 : ¬ c5 a b) (h6 : ¬ c6 a b) (h7 : ¬ c7 a b) (h8 : ¬ c8 a b) (h9 : ¬ c9 a b) (h10 : ¬ c10 a b) : op a b = node a b := by
  simp [op, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]

theorem op_c1 {a b : Tr} (h1 : c1 a b) : op a b = (r (r (l a))) := by
  simp [op, h1]

theorem op_c2 {a b : Tr} (h1 : ¬ c1 a b) (h2 : c2 a b) : op a b = (node (node (node (node (l (l (l (l a)))) (l (l (l (l a))))) (r (l (l (r (r (l a))))))) (node (node (l (l (l (l a)))) (l (l (l (l a))))) (r (r (l (r (r (l a)))))))) (node (r (r (l (r (r (l a)))))) (l (l (l (l a)))))) := by
  simp [op, h1, h2]

theorem op_c3 {a b : Tr} (h1 : ¬ c1 a b) (h2 : ¬ c2 a b) (h3 : c3 a b) : op a b = (node (node (node (node (l (l (l (l a)))) (l (l (l (l a))))) (r (l (l (r (r (l a))))))) (node (node (l (l (l (l a)))) (l (l (l (l a))))) (node (node (node (node (l (l (l (l a)))) (l (l (l (l a))))) (r (l (l (r (r (l (r (r (l a)))))))))) (node (node (l (l (l (l a)))) (l (l (l (l a))))) (r (r (l (r (r (l (r (r (l a))))))))))) (r (r (r (l (r (r (l a)))))))))) (r (r (l (r (r (l (r (r (l a)))))))))) := by
  simp [op, h1, h2, h3]

theorem op_c4 {a b : Tr} (h1 : ¬ c1 a b) (h2 : ¬ c2 a b) (h3 : ¬ c3 a b) (h4 : c4 a b) : op a b = (node (node (node (node (node (l (l (l (l a)))) (l (l (l (l a))))) (node (l (l (l (l a)))) (l (l (l (l a)))))) (r (l (l (r (r (r (l a)))))))) (node (node (node (l (l (l (l a)))) (l (l (l (l a))))) (node (l (l (l (l a)))) (l (l (l (l a)))))) (l (l (l (l a)))))) (node (l (l (l (l a)))) (node (l (l (l (l a)))) (l (l (l (l a))))))) := by
  simp [op, h1, h2, h3, h4]

theorem op_c5 {a b : Tr} (h1 : ¬ c1 a b) (h2 : ¬ c2 a b) (h3 : ¬ c3 a b) (h4 : ¬ c4 a b) (h5 : c5 a b) : op a b = (node (node (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (l (l (l (l (l a))))) (l (l (l (l (l a))))))) (r (l (l (r (r (l a))))))) (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (l (l (l (l (l a))))) (l (l (l (l (l a))))))) (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (l (l (l (l (l a))))) (l (l (l (l (l a))))))))) (l (l (l (l (l a)))))) := by
  simp [op, h1, h2, h3, h4, h5]

theorem op_c6 {a b : Tr} (h1 : ¬ c1 a b) (h2 : ¬ c2 a b) (h3 : ¬ c3 a b) (h4 : ¬ c4 a b) (h5 : ¬ c5 a b) (h6 : c6 a b) : op a b = (node (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (r (l (l (r (r (l a))))))) (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (l (l (l (l (l a))))) (l (l (l (l (l a))))))) (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))))))) (node (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (l (l (l (l (l a))))) (l (l (l (l (l a))))))) (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))))) (l (l (l (l (l a))))))) := by
  simp [op, h1, h2, h3, h4, h5, h6]

theorem op_c7 {a b : Tr} (h1 : ¬ c1 a b) (h2 : ¬ c2 a b) (h3 : ¬ c3 a b) (h4 : ¬ c4 a b) (h5 : ¬ c5 a b) (h6 : ¬ c6 a b) (h7 : c7 a b) : op a b = (node (node (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (l (l (l (l (l a))))) (l (l (l (l (l a))))))) (r (l (l (r (r (l a))))))) (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (l (l (l (l (l a))))) (l (l (l (l (l a))))))) (node (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (r (l (l (r (r (l (r (r (l a)))))))))) (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (l (l (l (l (l a))))) (l (l (l (l (l a))))))) (r (r (r (l (r (r (l (r (r (l a))))))))))))) (node (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (l (l (l (l (l a))))) (l (l (l (l (l a))))))) (r (r (r (l (r (r (l (r (r (l a))))))))))) (l (l (l (l (l a))))))))) (r (r (r (l (r (r (l (r (r (l a))))))))))) := by
  simp [op, h1, h2, h3, h4, h5, h6, h7]

theorem op_c8 {a b : Tr} (h1 : ¬ c1 a b) (h2 : ¬ c2 a b) (h3 : ¬ c3 a b) (h4 : ¬ c4 a b) (h5 : ¬ c5 a b) (h6 : ¬ c6 a b) (h7 : ¬ c7 a b) (h8 : c8 a b) : op a b = (node (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (r (l (l (r (r (l a))))))) (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (l (l (l (l (l a))))) (l (l (l (l (l a))))))) (node (node (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (l (l (l (l (l a))))) (l (l (l (l (l a))))))) (r (l (l (r (r (r (l (r (r (l a))))))))))) (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (l (l (l (l (l a))))) (l (l (l (l (l a))))))) (l (l (l (l (l a))))))) (node (l (l (l (l (l a))))) (node (l (l (l (l (l a))))) (l (l (l (l (l a))))))))))) (node (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (l (l (l (l (l a))))) (l (l (l (l (l a))))))) (node (node (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (l (l (l (l (l a))))) (l (l (l (l (l a))))))) (r (l (l (r (r (r (l (r (r (l a))))))))))) (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (l (l (l (l (l a))))) (l (l (l (l (l a))))))) (l (l (l (l (l a))))))) (node (l (l (l (l (l a))))) (node (l (l (l (l (l a))))) (l (l (l (l (l a))))))))) (l (l (l (l (l a))))))) := by
  simp [op, h1, h2, h3, h4, h5, h6, h7, h8]

theorem op_c9 {a b : Tr} (h1 : ¬ c1 a b) (h2 : ¬ c2 a b) (h3 : ¬ c3 a b) (h4 : ¬ c4 a b) (h5 : ¬ c5 a b) (h6 : ¬ c6 a b) (h7 : ¬ c7 a b) (h8 : ¬ c8 a b) (h9 : c9 a b) : op a b = (node (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (r (l (l (r (r (l a))))))) (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (l (l (l (l (l a))))) (l (l (l (l (l a))))))) (node (node (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (l (l (l (l (l a))))) (l (l (l (l (l a))))))) (r (l (l (r (r (r (l (r (r (l a))))))))))) (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (l (l (l (l (l a))))) (l (l (l (l (l a))))))) (l (l (l (l (l a))))))) (r (r (r (r (l (r (r (l a)))))))))))) (node (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (l (l (l (l (l a))))) (l (l (l (l (l a))))))) (node (node (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (l (l (l (l (l a))))) (l (l (l (l (l a))))))) (r (l (l (r (r (r (l (r (r (l a))))))))))) (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (l (l (l (l (l a))))) (l (l (l (l (l a))))))) (l (l (l (l (l a))))))) (r (r (r (r (l (r (r (l a)))))))))) (l (l (l (l (l a))))))) := by
  simp [op, h1, h2, h3, h4, h5, h6, h7, h8, h9]

theorem op_c10 {a b : Tr} (h1 : ¬ c1 a b) (h2 : ¬ c2 a b) (h3 : ¬ c3 a b) (h4 : ¬ c4 a b) (h5 : ¬ c5 a b) (h6 : ¬ c6 a b) (h7 : ¬ c7 a b) (h8 : ¬ c8 a b) (h9 : ¬ c9 a b) (h10 : c10 a b) : op a b = (node (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (r (l (l (r (r (l a))))))) (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (l (l (l (l (l a))))) (l (l (l (l (l a))))))) (node (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (r (l (l (r (r (r (l (r (r (l a))))))))))) (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (l (l (l (l (l a))))) (l (l (l (l (l a))))))) (l (l (l (l (l a)))))))) (node (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (l (l (l (l (l a))))) (l (l (l (l (l a))))))) (l (l (l (l (l a)))))) (l (l (l (l (l a)))))))))) (node (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (l (l (l (l (l a))))) (l (l (l (l (l a))))))) (node (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (r (l (l (r (r (r (l (r (r (l a))))))))))) (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (l (l (l (l (l a))))) (l (l (l (l (l a))))))) (l (l (l (l (l a)))))))) (node (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (l (l (l (l (l a))))) (l (l (l (l (l a))))))) (l (l (l (l (l a)))))) (l (l (l (l (l a)))))))) (l (l (l (l (l a))))))) := by
  simp [op, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]

theorem law (v0 v1 v2 : Tr) : v0 = (op (op (op (op (op v1 v1) v2) (op (op v1 v1) v0)) (op v0 v1)) v1) := by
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
  have hn3 : ¬ c3 v1 v1 := by
    intro h
    obtain ⟨p1007, p1008, p1009, p1010, p1011, p1012, ea, eb⟩ := c3_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  have hn4 : ¬ c4 v1 v1 := by
    intro h
    obtain ⟨p1013, p1014, p1015, ea, eb⟩ := c4_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  have hn5 : ¬ c5 v1 v1 := by
    intro h
    obtain ⟨p1016, p1017, p1018, ea, eb⟩ := c5_elim h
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
    obtain ⟨p1022, p1023, p1024, p1025, p1026, ea, eb⟩ := c7_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  have hn8 : ¬ c8 v1 v1 := by
    intro h
    obtain ⟨p1027, p1028, p1029, p1030, ea, eb⟩ := c8_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  have hn9 : ¬ c9 v1 v1 := by
    intro h
    obtain ⟨p1031, p1032, p1033, p1034, p1035, ea, eb⟩ := c9_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  have hn10 : ¬ c10 v1 v1 := by
    intro h
    obtain ⟨p1036, p1037, p1038, p1039, ea, eb⟩ := c10_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  rw [op_free hn1 hn2 hn3 hn4 hn5 hn6 hn7 hn8 hn9 hn10]
  show v0 = (op (op (op (op (node v1 v1) v2) (op (node v1 v1) v0)) (op v0 v1)) v1)
  have hn11 : ¬ c1 (node v1 v1) v2 := by
    intro h
    obtain ⟨p1040, p1041, p1042, ea, eb⟩ := c1_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  have hn12 : ¬ c2 (node v1 v1) v2 := by
    intro h
    obtain ⟨p1043, p1044, p1045, p1046, ea, eb⟩ := c2_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  have hn13 : ¬ c3 (node v1 v1) v2 := by
    intro h
    obtain ⟨p1047, p1048, p1049, p1050, p1051, p1052, ea, eb⟩ := c3_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  have hn14 : ¬ c4 (node v1 v1) v2 := by
    intro h
    obtain ⟨p1053, p1054, p1055, ea, eb⟩ := c4_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  have hn15 : ¬ c5 (node v1 v1) v2 := by
    intro h
    obtain ⟨p1056, p1057, p1058, ea, eb⟩ := c5_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  have hn16 : ¬ c6 (node v1 v1) v2 := by
    intro h
    obtain ⟨p1059, p1060, p1061, ea, eb⟩ := c6_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  have hn17 : ¬ c7 (node v1 v1) v2 := by
    intro h
    obtain ⟨p1062, p1063, p1064, p1065, p1066, ea, eb⟩ := c7_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  have hn18 : ¬ c8 (node v1 v1) v2 := by
    intro h
    obtain ⟨p1067, p1068, p1069, p1070, ea, eb⟩ := c8_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  have hn19 : ¬ c9 (node v1 v1) v2 := by
    intro h
    obtain ⟨p1071, p1072, p1073, p1074, p1075, ea, eb⟩ := c9_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  have hn20 : ¬ c10 (node v1 v1) v2 := by
    intro h
    obtain ⟨p1076, p1077, p1078, p1079, ea, eb⟩ := c10_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  rw [op_free hn11 hn12 hn13 hn14 hn15 hn16 hn17 hn18 hn19 hn20]
  show v0 = (op (op (op (node (node v1 v1) v2) (op (node v1 v1) v0)) (op v0 v1)) v1)
  have hn21 : ¬ c1 (node v1 v1) v0 := by
    intro h
    obtain ⟨p1080, p1081, p1082, ea, eb⟩ := c1_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  have hn22 : ¬ c2 (node v1 v1) v0 := by
    intro h
    obtain ⟨p1083, p1084, p1085, p1086, ea, eb⟩ := c2_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  have hn23 : ¬ c3 (node v1 v1) v0 := by
    intro h
    obtain ⟨p1087, p1088, p1089, p1090, p1091, p1092, ea, eb⟩ := c3_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  have hn24 : ¬ c4 (node v1 v1) v0 := by
    intro h
    obtain ⟨p1093, p1094, p1095, ea, eb⟩ := c4_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  have hn25 : ¬ c5 (node v1 v1) v0 := by
    intro h
    obtain ⟨p1096, p1097, p1098, ea, eb⟩ := c5_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  have hn26 : ¬ c6 (node v1 v1) v0 := by
    intro h
    obtain ⟨p1099, p1100, p1101, ea, eb⟩ := c6_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  have hn27 : ¬ c7 (node v1 v1) v0 := by
    intro h
    obtain ⟨p1102, p1103, p1104, p1105, p1106, ea, eb⟩ := c7_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  have hn28 : ¬ c8 (node v1 v1) v0 := by
    intro h
    obtain ⟨p1107, p1108, p1109, p1110, ea, eb⟩ := c8_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  have hn29 : ¬ c9 (node v1 v1) v0 := by
    intro h
    obtain ⟨p1111, p1112, p1113, p1114, p1115, ea, eb⟩ := c9_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  have hn30 : ¬ c10 (node v1 v1) v0 := by
    intro h
    obtain ⟨p1116, p1117, p1118, p1119, ea, eb⟩ := c10_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  rw [op_free hn21 hn22 hn23 hn24 hn25 hn26 hn27 hn28 hn29 hn30]
  show v0 = (op (op (op (node (node v1 v1) v2) (node (node v1 v1) v0)) (op v0 v1)) v1)
  have hn31 : ¬ c1 (node (node v1 v1) v2) (node (node v1 v1) v0) := by
    intro h
    obtain ⟨p1120, p1121, p1122, ea, eb⟩ := c1_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  have hn32 : ¬ c2 (node (node v1 v1) v2) (node (node v1 v1) v0) := by
    intro h
    obtain ⟨p1123, p1124, p1125, p1126, ea, eb⟩ := c2_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  have hn33 : ¬ c3 (node (node v1 v1) v2) (node (node v1 v1) v0) := by
    intro h
    obtain ⟨p1127, p1128, p1129, p1130, p1131, p1132, ea, eb⟩ := c3_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  have hn34 : ¬ c4 (node (node v1 v1) v2) (node (node v1 v1) v0) := by
    intro h
    obtain ⟨p1133, p1134, p1135, ea, eb⟩ := c4_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  have hn35 : ¬ c5 (node (node v1 v1) v2) (node (node v1 v1) v0) := by
    intro h
    obtain ⟨p1136, p1137, p1138, ea, eb⟩ := c5_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  have hn36 : ¬ c6 (node (node v1 v1) v2) (node (node v1 v1) v0) := by
    intro h
    obtain ⟨p1139, p1140, p1141, ea, eb⟩ := c6_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  have hn37 : ¬ c7 (node (node v1 v1) v2) (node (node v1 v1) v0) := by
    intro h
    obtain ⟨p1142, p1143, p1144, p1145, p1146, ea, eb⟩ := c7_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  have hn38 : ¬ c8 (node (node v1 v1) v2) (node (node v1 v1) v0) := by
    intro h
    obtain ⟨p1147, p1148, p1149, p1150, ea, eb⟩ := c8_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  have hn39 : ¬ c9 (node (node v1 v1) v2) (node (node v1 v1) v0) := by
    intro h
    obtain ⟨p1151, p1152, p1153, p1154, p1155, ea, eb⟩ := c9_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  have hn40 : ¬ c10 (node (node v1 v1) v2) (node (node v1 v1) v0) := by
    intro h
    obtain ⟨p1156, p1157, p1158, p1159, ea, eb⟩ := c10_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  rw [op_free hn31 hn32 hn33 hn34 hn35 hn36 hn37 hn38 hn39 hn40]
  show v0 = (op (op (node (node (node v1 v1) v2) (node (node v1 v1) v0)) (op v0 v1)) v1)
  by_cases hm41 : c1 v0 v1
  · obtain ⟨p1160, p1161, p1162, ea41, eb41⟩ := c1_elim hm41
    have e41_0 : (node (node (node (node v1 v1) p1161) (node (node v1 v1) p1162)) (node p1162 v1)) = v0 := by grind
    subst e41_0
    have e41_1 : v1 = p1160 := by grind
    subst e41_1
    rw [op_c1 hm41]
    show (node (node (node (node v1 v1) p1161) (node (node v1 v1) p1162)) (node p1162 v1)) = (op (op (node (node (node v1 v1) v2) (node (node v1 v1) (node (node (node (node v1 v1) p1161) (node (node v1 v1) p1162)) (node p1162 v1)))) p1162) v1)
    have hn42 : ¬ c1 (node (node (node v1 v1) v2) (node (node v1 v1) (node (node (node (node v1 v1) p1161) (node (node v1 v1) p1162)) (node p1162 v1)))) p1162 := by
      intro h
      obtain ⟨p1166, p1167, p1168, ea, eb⟩ := c1_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    by_cases hm43 : c2 (node (node (node v1 v1) v2) (node (node v1 v1) (node (node (node (node v1 v1) p1161) (node (node v1 v1) p1162)) (node p1162 v1)))) p1162
    · obtain ⟨p1169, p1170, p1171, p1172, ea43, eb43⟩ := c2_elim hm43
      have e43_0 : (node p1162 p1162) = v1 := by grind
      subst e43_0
      have e43_1 : (node (node p1162 p1162) (node (node (node (node p1162 p1162) p1171) (node (node p1162 p1162) (node (node (node p1162 p1162) (node p1162 p1162)) (node (node (node (node (node p1162 p1162) (node p1162 p1162)) p1161) (node (node (node p1162 p1162) (node p1162 p1162)) p1162)) (node p1162 (node p1162 p1162)))))) (node (node (node (node p1162 p1162) (node p1162 p1162)) (node (node (node (node (node p1162 p1162) (node p1162 p1162)) p1161) (node (node (node p1162 p1162) (node p1162 p1162)) p1162)) (node p1162 (node p1162 p1162)))) p1162))) = v2 := by grind
      subst e43_1
      have e43_2 : p1162 = p1169 := by grind
      subst e43_2
      have e43_3 : (node p1162 p1162) = p1170 := by grind
      subst e43_3
      have e43_4 : (node (node (node p1162 p1162) (node p1162 p1162)) (node (node (node (node (node p1162 p1162) (node p1162 p1162)) p1161) (node (node (node p1162 p1162) (node p1162 p1162)) p1162)) (node p1162 (node p1162 p1162)))) = p1172 := by grind
      subst e43_4
      rw [op_c2 hn42 hm43]
      show (node (node (node (node (node p1162 p1162) (node p1162 p1162)) p1161) (node (node (node p1162 p1162) (node p1162 p1162)) p1162)) (node p1162 (node p1162 p1162))) = (op (node (node (node (node p1162 p1162) p1171) (node (node p1162 p1162) (node (node (node p1162 p1162) (node p1162 p1162)) (node (node (node (node (node p1162 p1162) (node p1162 p1162)) p1161) (node (node (node p1162 p1162) (node p1162 p1162)) p1162)) (node p1162 (node p1162 p1162)))))) (node (node (node (node p1162 p1162) (node p1162 p1162)) (node (node (node (node (node p1162 p1162) (node p1162 p1162)) p1161) (node (node (node p1162 p1162) (node p1162 p1162)) p1162)) (node p1162 (node p1162 p1162)))) p1162)) (node p1162 p1162))
      have hn44 : ¬ c1 (node (node (node (node p1162 p1162) p1171) (node (node p1162 p1162) (node (node (node p1162 p1162) (node p1162 p1162)) (node (node (node (node (node p1162 p1162) (node p1162 p1162)) p1161) (node (node (node p1162 p1162) (node p1162 p1162)) p1162)) (node p1162 (node p1162 p1162)))))) (node (node (node (node p1162 p1162) (node p1162 p1162)) (node (node (node (node (node p1162 p1162) (node p1162 p1162)) p1161) (node (node (node p1162 p1162) (node p1162 p1162)) p1162)) (node p1162 (node p1162 p1162)))) p1162)) (node p1162 p1162) := by
        intro h
        obtain ⟨p1177, p1178, p1179, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn45 : ¬ c2 (node (node (node (node p1162 p1162) p1171) (node (node p1162 p1162) (node (node (node p1162 p1162) (node p1162 p1162)) (node (node (node (node (node p1162 p1162) (node p1162 p1162)) p1161) (node (node (node p1162 p1162) (node p1162 p1162)) p1162)) (node p1162 (node p1162 p1162)))))) (node (node (node (node p1162 p1162) (node p1162 p1162)) (node (node (node (node (node p1162 p1162) (node p1162 p1162)) p1161) (node (node (node p1162 p1162) (node p1162 p1162)) p1162)) (node p1162 (node p1162 p1162)))) p1162)) (node p1162 p1162) := by
        intro h
        obtain ⟨p1180, p1181, p1182, p1183, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn46 : ¬ c3 (node (node (node (node p1162 p1162) p1171) (node (node p1162 p1162) (node (node (node p1162 p1162) (node p1162 p1162)) (node (node (node (node (node p1162 p1162) (node p1162 p1162)) p1161) (node (node (node p1162 p1162) (node p1162 p1162)) p1162)) (node p1162 (node p1162 p1162)))))) (node (node (node (node p1162 p1162) (node p1162 p1162)) (node (node (node (node (node p1162 p1162) (node p1162 p1162)) p1161) (node (node (node p1162 p1162) (node p1162 p1162)) p1162)) (node p1162 (node p1162 p1162)))) p1162)) (node p1162 p1162) := by
        intro h
        obtain ⟨p1184, p1185, p1186, p1187, p1188, p1189, ea, eb⟩ := c3_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hy47 : c4 (node (node (node (node p1162 p1162) p1171) (node (node p1162 p1162) (node (node (node p1162 p1162) (node p1162 p1162)) (node (node (node (node (node p1162 p1162) (node p1162 p1162)) p1161) (node (node (node p1162 p1162) (node p1162 p1162)) p1162)) (node p1162 (node p1162 p1162)))))) (node (node (node (node p1162 p1162) (node p1162 p1162)) (node (node (node (node (node p1162 p1162) (node p1162 p1162)) p1161) (node (node (node p1162 p1162) (node p1162 p1162)) p1162)) (node p1162 (node p1162 p1162)))) p1162)) (node p1162 p1162) := c4_intro p1162 p1171 p1161
      rw [op_c4 hn44 hn45 hn46 hy47]
      show (node (node (node (node (node p1162 p1162) (node p1162 p1162)) p1161) (node (node (node p1162 p1162) (node p1162 p1162)) p1162)) (node p1162 (node p1162 p1162))) = (node (node (node (node (node p1162 p1162) (node p1162 p1162)) p1161) (node (node (node p1162 p1162) (node p1162 p1162)) p1162)) (node p1162 (node p1162 p1162)))
      rfl
    · have hn48 : ¬ c3 (node (node (node v1 v1) v2) (node (node v1 v1) (node (node (node (node v1 v1) p1161) (node (node v1 v1) p1162)) (node p1162 v1)))) p1162 := by
        intro h
        obtain ⟨p1193, p1194, p1195, p1196, p1197, p1198, ea, eb⟩ := c3_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn49 : ¬ c4 (node (node (node v1 v1) v2) (node (node v1 v1) (node (node (node (node v1 v1) p1161) (node (node v1 v1) p1162)) (node p1162 v1)))) p1162 := by
        intro h
        obtain ⟨p1199, p1200, p1201, ea, eb⟩ := c4_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn50 : ¬ c5 (node (node (node v1 v1) v2) (node (node v1 v1) (node (node (node (node v1 v1) p1161) (node (node v1 v1) p1162)) (node p1162 v1)))) p1162 := by
        intro h
        obtain ⟨p1202, p1203, p1204, ea, eb⟩ := c5_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn51 : ¬ c6 (node (node (node v1 v1) v2) (node (node v1 v1) (node (node (node (node v1 v1) p1161) (node (node v1 v1) p1162)) (node p1162 v1)))) p1162 := by
        intro h
        obtain ⟨p1205, p1206, p1207, ea, eb⟩ := c6_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn52 : ¬ c7 (node (node (node v1 v1) v2) (node (node v1 v1) (node (node (node (node v1 v1) p1161) (node (node v1 v1) p1162)) (node p1162 v1)))) p1162 := by
        intro h
        obtain ⟨p1208, p1209, p1210, p1211, p1212, ea, eb⟩ := c7_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn53 : ¬ c8 (node (node (node v1 v1) v2) (node (node v1 v1) (node (node (node (node v1 v1) p1161) (node (node v1 v1) p1162)) (node p1162 v1)))) p1162 := by
        intro h
        obtain ⟨p1213, p1214, p1215, p1216, ea, eb⟩ := c8_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn54 : ¬ c9 (node (node (node v1 v1) v2) (node (node v1 v1) (node (node (node (node v1 v1) p1161) (node (node v1 v1) p1162)) (node p1162 v1)))) p1162 := by
        intro h
        obtain ⟨p1217, p1218, p1219, p1220, p1221, ea, eb⟩ := c9_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn55 : ¬ c10 (node (node (node v1 v1) v2) (node (node v1 v1) (node (node (node (node v1 v1) p1161) (node (node v1 v1) p1162)) (node p1162 v1)))) p1162 := by
        intro h
        obtain ⟨p1222, p1223, p1224, p1225, ea, eb⟩ := c10_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      rw [op_free hn42 hm43 hn48 hn49 hn50 hn51 hn52 hn53 hn54 hn55]
      show (node (node (node (node v1 v1) p1161) (node (node v1 v1) p1162)) (node p1162 v1)) = (op (node (node (node (node v1 v1) v2) (node (node v1 v1) (node (node (node (node v1 v1) p1161) (node (node v1 v1) p1162)) (node p1162 v1)))) p1162) v1)
      have hn56 : ¬ c1 (node (node (node (node v1 v1) v2) (node (node v1 v1) (node (node (node (node v1 v1) p1161) (node (node v1 v1) p1162)) (node p1162 v1)))) p1162) v1 := by
        intro h
        obtain ⟨p1226, p1227, p1228, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hy57 : c2 (node (node (node (node v1 v1) v2) (node (node v1 v1) (node (node (node (node v1 v1) p1161) (node (node v1 v1) p1162)) (node p1162 v1)))) p1162) v1 := c2_intro v1 v2 p1161 p1162
      rw [op_c2 hn56 hy57]
      show (node (node (node (node v1 v1) p1161) (node (node v1 v1) p1162)) (node p1162 v1)) = (node (node (node (node v1 v1) p1161) (node (node v1 v1) p1162)) (node p1162 v1))
      rfl
  · by_cases hm58 : c2 v0 v1
    · obtain ⟨p1233, p1234, p1235, p1236, ea58, eb58⟩ := c2_elim hm58
      have e58_0 : (node (node (node (node v1 v1) p1234) (node (node v1 v1) (node (node (node (node v1 v1) p1235) (node (node v1 v1) p1236)) (node p1236 v1)))) p1236) = v0 := by grind
      subst e58_0
      have e58_1 : v1 = p1233 := by grind
      subst e58_1
      rw [op_c2 hm41 hm58]
      show (node (node (node (node v1 v1) p1234) (node (node v1 v1) (node (node (node (node v1 v1) p1235) (node (node v1 v1) p1236)) (node p1236 v1)))) p1236) = (op (op (node (node (node v1 v1) v2) (node (node v1 v1) (node (node (node (node v1 v1) p1234) (node (node v1 v1) (node (node (node (node v1 v1) p1235) (node (node v1 v1) p1236)) (node p1236 v1)))) p1236))) (node (node (node (node v1 v1) p1235) (node (node v1 v1) p1236)) (node p1236 v1))) v1)
      have hn59 : ¬ c1 (node (node (node v1 v1) v2) (node (node v1 v1) (node (node (node (node v1 v1) p1234) (node (node v1 v1) (node (node (node (node v1 v1) p1235) (node (node v1 v1) p1236)) (node p1236 v1)))) p1236))) (node (node (node (node v1 v1) p1235) (node (node v1 v1) p1236)) (node p1236 v1)) := by
        intro h
        obtain ⟨p1244, p1245, p1246, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn60 : ¬ c2 (node (node (node v1 v1) v2) (node (node v1 v1) (node (node (node (node v1 v1) p1234) (node (node v1 v1) (node (node (node (node v1 v1) p1235) (node (node v1 v1) p1236)) (node p1236 v1)))) p1236))) (node (node (node (node v1 v1) p1235) (node (node v1 v1) p1236)) (node p1236 v1)) := by
        intro h
        obtain ⟨p1247, p1248, p1249, p1250, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn61 : ¬ c3 (node (node (node v1 v1) v2) (node (node v1 v1) (node (node (node (node v1 v1) p1234) (node (node v1 v1) (node (node (node (node v1 v1) p1235) (node (node v1 v1) p1236)) (node p1236 v1)))) p1236))) (node (node (node (node v1 v1) p1235) (node (node v1 v1) p1236)) (node p1236 v1)) := by
        intro h
        obtain ⟨p1251, p1252, p1253, p1254, p1255, p1256, ea, eb⟩ := c3_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn62 : ¬ c4 (node (node (node v1 v1) v2) (node (node v1 v1) (node (node (node (node v1 v1) p1234) (node (node v1 v1) (node (node (node (node v1 v1) p1235) (node (node v1 v1) p1236)) (node p1236 v1)))) p1236))) (node (node (node (node v1 v1) p1235) (node (node v1 v1) p1236)) (node p1236 v1)) := by
        intro h
        obtain ⟨p1257, p1258, p1259, ea, eb⟩ := c4_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn63 : ¬ c5 (node (node (node v1 v1) v2) (node (node v1 v1) (node (node (node (node v1 v1) p1234) (node (node v1 v1) (node (node (node (node v1 v1) p1235) (node (node v1 v1) p1236)) (node p1236 v1)))) p1236))) (node (node (node (node v1 v1) p1235) (node (node v1 v1) p1236)) (node p1236 v1)) := by
        intro h
        obtain ⟨p1260, p1261, p1262, ea, eb⟩ := c5_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn64 : ¬ c6 (node (node (node v1 v1) v2) (node (node v1 v1) (node (node (node (node v1 v1) p1234) (node (node v1 v1) (node (node (node (node v1 v1) p1235) (node (node v1 v1) p1236)) (node p1236 v1)))) p1236))) (node (node (node (node v1 v1) p1235) (node (node v1 v1) p1236)) (node p1236 v1)) := by
        intro h
        obtain ⟨p1263, p1264, p1265, ea, eb⟩ := c6_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn65 : ¬ c7 (node (node (node v1 v1) v2) (node (node v1 v1) (node (node (node (node v1 v1) p1234) (node (node v1 v1) (node (node (node (node v1 v1) p1235) (node (node v1 v1) p1236)) (node p1236 v1)))) p1236))) (node (node (node (node v1 v1) p1235) (node (node v1 v1) p1236)) (node p1236 v1)) := by
        intro h
        obtain ⟨p1266, p1267, p1268, p1269, p1270, ea, eb⟩ := c7_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn66 : ¬ c8 (node (node (node v1 v1) v2) (node (node v1 v1) (node (node (node (node v1 v1) p1234) (node (node v1 v1) (node (node (node (node v1 v1) p1235) (node (node v1 v1) p1236)) (node p1236 v1)))) p1236))) (node (node (node (node v1 v1) p1235) (node (node v1 v1) p1236)) (node p1236 v1)) := by
        intro h
        obtain ⟨p1271, p1272, p1273, p1274, ea, eb⟩ := c8_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn67 : ¬ c9 (node (node (node v1 v1) v2) (node (node v1 v1) (node (node (node (node v1 v1) p1234) (node (node v1 v1) (node (node (node (node v1 v1) p1235) (node (node v1 v1) p1236)) (node p1236 v1)))) p1236))) (node (node (node (node v1 v1) p1235) (node (node v1 v1) p1236)) (node p1236 v1)) := by
        intro h
        obtain ⟨p1275, p1276, p1277, p1278, p1279, ea, eb⟩ := c9_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn68 : ¬ c10 (node (node (node v1 v1) v2) (node (node v1 v1) (node (node (node (node v1 v1) p1234) (node (node v1 v1) (node (node (node (node v1 v1) p1235) (node (node v1 v1) p1236)) (node p1236 v1)))) p1236))) (node (node (node (node v1 v1) p1235) (node (node v1 v1) p1236)) (node p1236 v1)) := by
        intro h
        obtain ⟨p1280, p1281, p1282, p1283, ea, eb⟩ := c10_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      rw [op_free hn59 hn60 hn61 hn62 hn63 hn64 hn65 hn66 hn67 hn68]
      show (node (node (node (node v1 v1) p1234) (node (node v1 v1) (node (node (node (node v1 v1) p1235) (node (node v1 v1) p1236)) (node p1236 v1)))) p1236) = (op (node (node (node (node v1 v1) v2) (node (node v1 v1) (node (node (node (node v1 v1) p1234) (node (node v1 v1) (node (node (node (node v1 v1) p1235) (node (node v1 v1) p1236)) (node p1236 v1)))) p1236))) (node (node (node (node v1 v1) p1235) (node (node v1 v1) p1236)) (node p1236 v1))) v1)
      have hn69 : ¬ c1 (node (node (node (node v1 v1) v2) (node (node v1 v1) (node (node (node (node v1 v1) p1234) (node (node v1 v1) (node (node (node (node v1 v1) p1235) (node (node v1 v1) p1236)) (node p1236 v1)))) p1236))) (node (node (node (node v1 v1) p1235) (node (node v1 v1) p1236)) (node p1236 v1))) v1 := by
        intro h
        obtain ⟨p1284, p1285, p1286, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn70 : ¬ c2 (node (node (node (node v1 v1) v2) (node (node v1 v1) (node (node (node (node v1 v1) p1234) (node (node v1 v1) (node (node (node (node v1 v1) p1235) (node (node v1 v1) p1236)) (node p1236 v1)))) p1236))) (node (node (node (node v1 v1) p1235) (node (node v1 v1) p1236)) (node p1236 v1))) v1 := by
        intro h
        obtain ⟨p1287, p1288, p1289, p1290, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hy71 : c3 (node (node (node (node v1 v1) v2) (node (node v1 v1) (node (node (node (node v1 v1) p1234) (node (node v1 v1) (node (node (node (node v1 v1) p1235) (node (node v1 v1) p1236)) (node p1236 v1)))) p1236))) (node (node (node (node v1 v1) p1235) (node (node v1 v1) p1236)) (node p1236 v1))) v1 := c3_intro v1 v2 p1234 p1235 p1236 (node p1236 v1)
      rw [op_c3 hn69 hn70 hy71]
      show (node (node (node (node v1 v1) p1234) (node (node v1 v1) (node (node (node (node v1 v1) p1235) (node (node v1 v1) p1236)) (node p1236 v1)))) p1236) = (node (node (node (node v1 v1) p1234) (node (node v1 v1) (node (node (node (node v1 v1) p1235) (node (node v1 v1) p1236)) (node p1236 v1)))) p1236)
      rfl
    · by_cases hm72 : c3 v0 v1
      · obtain ⟨p1297, p1298, p1299, p1300, p1301, p1302, ea72, eb72⟩ := c3_elim hm72
        have e72_0 : (node (node (node (node v1 v1) p1298) (node (node v1 v1) (node (node (node (node v1 v1) p1299) (node (node v1 v1) (node (node (node (node v1 v1) p1300) (node (node v1 v1) p1301)) p1302))) p1301))) (node (node (node (node v1 v1) p1300) (node (node v1 v1) p1301)) p1302)) = v0 := by grind
        subst e72_0
        have e72_1 : v1 = p1297 := by grind
        subst e72_1
        rw [op_c3 hm41 hm58 hm72]
        show (node (node (node (node v1 v1) p1298) (node (node v1 v1) (node (node (node (node v1 v1) p1299) (node (node v1 v1) (node (node (node (node v1 v1) p1300) (node (node v1 v1) p1301)) p1302))) p1301))) (node (node (node (node v1 v1) p1300) (node (node v1 v1) p1301)) p1302)) = (op (op (node (node (node v1 v1) v2) (node (node v1 v1) (node (node (node (node v1 v1) p1298) (node (node v1 v1) (node (node (node (node v1 v1) p1299) (node (node v1 v1) (node (node (node (node v1 v1) p1300) (node (node v1 v1) p1301)) p1302))) p1301))) (node (node (node (node v1 v1) p1300) (node (node v1 v1) p1301)) p1302)))) (node (node (node (node v1 v1) p1299) (node (node v1 v1) (node (node (node (node v1 v1) p1300) (node (node v1 v1) p1301)) p1302))) p1301)) v1)
        have hn73 : ¬ c1 (node (node (node v1 v1) v2) (node (node v1 v1) (node (node (node (node v1 v1) p1298) (node (node v1 v1) (node (node (node (node v1 v1) p1299) (node (node v1 v1) (node (node (node (node v1 v1) p1300) (node (node v1 v1) p1301)) p1302))) p1301))) (node (node (node (node v1 v1) p1300) (node (node v1 v1) p1301)) p1302)))) (node (node (node (node v1 v1) p1299) (node (node v1 v1) (node (node (node (node v1 v1) p1300) (node (node v1 v1) p1301)) p1302))) p1301) := by
          intro h
          obtain ⟨p1316, p1317, p1318, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn74 : ¬ c2 (node (node (node v1 v1) v2) (node (node v1 v1) (node (node (node (node v1 v1) p1298) (node (node v1 v1) (node (node (node (node v1 v1) p1299) (node (node v1 v1) (node (node (node (node v1 v1) p1300) (node (node v1 v1) p1301)) p1302))) p1301))) (node (node (node (node v1 v1) p1300) (node (node v1 v1) p1301)) p1302)))) (node (node (node (node v1 v1) p1299) (node (node v1 v1) (node (node (node (node v1 v1) p1300) (node (node v1 v1) p1301)) p1302))) p1301) := by
          intro h
          obtain ⟨p1319, p1320, p1321, p1322, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn75 : ¬ c3 (node (node (node v1 v1) v2) (node (node v1 v1) (node (node (node (node v1 v1) p1298) (node (node v1 v1) (node (node (node (node v1 v1) p1299) (node (node v1 v1) (node (node (node (node v1 v1) p1300) (node (node v1 v1) p1301)) p1302))) p1301))) (node (node (node (node v1 v1) p1300) (node (node v1 v1) p1301)) p1302)))) (node (node (node (node v1 v1) p1299) (node (node v1 v1) (node (node (node (node v1 v1) p1300) (node (node v1 v1) p1301)) p1302))) p1301) := by
          intro h
          obtain ⟨p1323, p1324, p1325, p1326, p1327, p1328, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn76 : ¬ c4 (node (node (node v1 v1) v2) (node (node v1 v1) (node (node (node (node v1 v1) p1298) (node (node v1 v1) (node (node (node (node v1 v1) p1299) (node (node v1 v1) (node (node (node (node v1 v1) p1300) (node (node v1 v1) p1301)) p1302))) p1301))) (node (node (node (node v1 v1) p1300) (node (node v1 v1) p1301)) p1302)))) (node (node (node (node v1 v1) p1299) (node (node v1 v1) (node (node (node (node v1 v1) p1300) (node (node v1 v1) p1301)) p1302))) p1301) := by
          intro h
          obtain ⟨p1329, p1330, p1331, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn77 : ¬ c5 (node (node (node v1 v1) v2) (node (node v1 v1) (node (node (node (node v1 v1) p1298) (node (node v1 v1) (node (node (node (node v1 v1) p1299) (node (node v1 v1) (node (node (node (node v1 v1) p1300) (node (node v1 v1) p1301)) p1302))) p1301))) (node (node (node (node v1 v1) p1300) (node (node v1 v1) p1301)) p1302)))) (node (node (node (node v1 v1) p1299) (node (node v1 v1) (node (node (node (node v1 v1) p1300) (node (node v1 v1) p1301)) p1302))) p1301) := by
          intro h
          obtain ⟨p1332, p1333, p1334, ea, eb⟩ := c5_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn78 : ¬ c6 (node (node (node v1 v1) v2) (node (node v1 v1) (node (node (node (node v1 v1) p1298) (node (node v1 v1) (node (node (node (node v1 v1) p1299) (node (node v1 v1) (node (node (node (node v1 v1) p1300) (node (node v1 v1) p1301)) p1302))) p1301))) (node (node (node (node v1 v1) p1300) (node (node v1 v1) p1301)) p1302)))) (node (node (node (node v1 v1) p1299) (node (node v1 v1) (node (node (node (node v1 v1) p1300) (node (node v1 v1) p1301)) p1302))) p1301) := by
          intro h
          obtain ⟨p1335, p1336, p1337, ea, eb⟩ := c6_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn79 : ¬ c7 (node (node (node v1 v1) v2) (node (node v1 v1) (node (node (node (node v1 v1) p1298) (node (node v1 v1) (node (node (node (node v1 v1) p1299) (node (node v1 v1) (node (node (node (node v1 v1) p1300) (node (node v1 v1) p1301)) p1302))) p1301))) (node (node (node (node v1 v1) p1300) (node (node v1 v1) p1301)) p1302)))) (node (node (node (node v1 v1) p1299) (node (node v1 v1) (node (node (node (node v1 v1) p1300) (node (node v1 v1) p1301)) p1302))) p1301) := by
          intro h
          obtain ⟨p1338, p1339, p1340, p1341, p1342, ea, eb⟩ := c7_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn80 : ¬ c8 (node (node (node v1 v1) v2) (node (node v1 v1) (node (node (node (node v1 v1) p1298) (node (node v1 v1) (node (node (node (node v1 v1) p1299) (node (node v1 v1) (node (node (node (node v1 v1) p1300) (node (node v1 v1) p1301)) p1302))) p1301))) (node (node (node (node v1 v1) p1300) (node (node v1 v1) p1301)) p1302)))) (node (node (node (node v1 v1) p1299) (node (node v1 v1) (node (node (node (node v1 v1) p1300) (node (node v1 v1) p1301)) p1302))) p1301) := by
          intro h
          obtain ⟨p1343, p1344, p1345, p1346, ea, eb⟩ := c8_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn81 : ¬ c9 (node (node (node v1 v1) v2) (node (node v1 v1) (node (node (node (node v1 v1) p1298) (node (node v1 v1) (node (node (node (node v1 v1) p1299) (node (node v1 v1) (node (node (node (node v1 v1) p1300) (node (node v1 v1) p1301)) p1302))) p1301))) (node (node (node (node v1 v1) p1300) (node (node v1 v1) p1301)) p1302)))) (node (node (node (node v1 v1) p1299) (node (node v1 v1) (node (node (node (node v1 v1) p1300) (node (node v1 v1) p1301)) p1302))) p1301) := by
          intro h
          obtain ⟨p1347, p1348, p1349, p1350, p1351, ea, eb⟩ := c9_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn82 : ¬ c10 (node (node (node v1 v1) v2) (node (node v1 v1) (node (node (node (node v1 v1) p1298) (node (node v1 v1) (node (node (node (node v1 v1) p1299) (node (node v1 v1) (node (node (node (node v1 v1) p1300) (node (node v1 v1) p1301)) p1302))) p1301))) (node (node (node (node v1 v1) p1300) (node (node v1 v1) p1301)) p1302)))) (node (node (node (node v1 v1) p1299) (node (node v1 v1) (node (node (node (node v1 v1) p1300) (node (node v1 v1) p1301)) p1302))) p1301) := by
          intro h
          obtain ⟨p1352, p1353, p1354, p1355, ea, eb⟩ := c10_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn73 hn74 hn75 hn76 hn77 hn78 hn79 hn80 hn81 hn82]
        show (node (node (node (node v1 v1) p1298) (node (node v1 v1) (node (node (node (node v1 v1) p1299) (node (node v1 v1) (node (node (node (node v1 v1) p1300) (node (node v1 v1) p1301)) p1302))) p1301))) (node (node (node (node v1 v1) p1300) (node (node v1 v1) p1301)) p1302)) = (op (node (node (node (node v1 v1) v2) (node (node v1 v1) (node (node (node (node v1 v1) p1298) (node (node v1 v1) (node (node (node (node v1 v1) p1299) (node (node v1 v1) (node (node (node (node v1 v1) p1300) (node (node v1 v1) p1301)) p1302))) p1301))) (node (node (node (node v1 v1) p1300) (node (node v1 v1) p1301)) p1302)))) (node (node (node (node v1 v1) p1299) (node (node v1 v1) (node (node (node (node v1 v1) p1300) (node (node v1 v1) p1301)) p1302))) p1301)) v1)
        have hn83 : ¬ c1 (node (node (node (node v1 v1) v2) (node (node v1 v1) (node (node (node (node v1 v1) p1298) (node (node v1 v1) (node (node (node (node v1 v1) p1299) (node (node v1 v1) (node (node (node (node v1 v1) p1300) (node (node v1 v1) p1301)) p1302))) p1301))) (node (node (node (node v1 v1) p1300) (node (node v1 v1) p1301)) p1302)))) (node (node (node (node v1 v1) p1299) (node (node v1 v1) (node (node (node (node v1 v1) p1300) (node (node v1 v1) p1301)) p1302))) p1301)) v1 := by
          intro h
          obtain ⟨p1356, p1357, p1358, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn84 : ¬ c2 (node (node (node (node v1 v1) v2) (node (node v1 v1) (node (node (node (node v1 v1) p1298) (node (node v1 v1) (node (node (node (node v1 v1) p1299) (node (node v1 v1) (node (node (node (node v1 v1) p1300) (node (node v1 v1) p1301)) p1302))) p1301))) (node (node (node (node v1 v1) p1300) (node (node v1 v1) p1301)) p1302)))) (node (node (node (node v1 v1) p1299) (node (node v1 v1) (node (node (node (node v1 v1) p1300) (node (node v1 v1) p1301)) p1302))) p1301)) v1 := by
          intro h
          obtain ⟨p1359, p1360, p1361, p1362, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hy85 : c3 (node (node (node (node v1 v1) v2) (node (node v1 v1) (node (node (node (node v1 v1) p1298) (node (node v1 v1) (node (node (node (node v1 v1) p1299) (node (node v1 v1) (node (node (node (node v1 v1) p1300) (node (node v1 v1) p1301)) p1302))) p1301))) (node (node (node (node v1 v1) p1300) (node (node v1 v1) p1301)) p1302)))) (node (node (node (node v1 v1) p1299) (node (node v1 v1) (node (node (node (node v1 v1) p1300) (node (node v1 v1) p1301)) p1302))) p1301)) v1 := c3_intro v1 v2 p1298 p1299 (node (node (node (node v1 v1) p1300) (node (node v1 v1) p1301)) p1302) p1301
        rw [op_c3 hn83 hn84 hy85]
        show (node (node (node (node v1 v1) p1298) (node (node v1 v1) (node (node (node (node v1 v1) p1299) (node (node v1 v1) (node (node (node (node v1 v1) p1300) (node (node v1 v1) p1301)) p1302))) p1301))) (node (node (node (node v1 v1) p1300) (node (node v1 v1) p1301)) p1302)) = (node (node (node (node v1 v1) p1298) (node (node v1 v1) (node (node (node (node v1 v1) p1299) (node (node v1 v1) (node (node (node (node v1 v1) p1300) (node (node v1 v1) p1301)) p1302))) p1301))) (node (node (node (node v1 v1) p1300) (node (node v1 v1) p1301)) p1302))
        rfl
      · by_cases hm86 : c4 v0 v1
        · obtain ⟨p1369, p1370, p1371, ea86, eb86⟩ := c4_elim hm86
          have e86_0 : (node (node (node (node p1369 p1369) p1370) (node (node p1369 p1369) (node (node (node p1369 p1369) (node p1369 p1369)) (node (node (node (node (node p1369 p1369) (node p1369 p1369)) p1371) (node (node (node p1369 p1369) (node p1369 p1369)) p1369)) (node p1369 (node p1369 p1369)))))) (node (node (node (node p1369 p1369) (node p1369 p1369)) (node (node (node (node (node p1369 p1369) (node p1369 p1369)) p1371) (node (node (node p1369 p1369) (node p1369 p1369)) p1369)) (node p1369 (node p1369 p1369)))) p1369)) = v0 := by grind
          subst e86_0
          have e86_1 : (node p1369 p1369) = v1 := by grind
          subst e86_1
          rw [op_c4 hm41 hm58 hm72 hm86]
          show (node (node (node (node p1369 p1369) p1370) (node (node p1369 p1369) (node (node (node p1369 p1369) (node p1369 p1369)) (node (node (node (node (node p1369 p1369) (node p1369 p1369)) p1371) (node (node (node p1369 p1369) (node p1369 p1369)) p1369)) (node p1369 (node p1369 p1369)))))) (node (node (node (node p1369 p1369) (node p1369 p1369)) (node (node (node (node (node p1369 p1369) (node p1369 p1369)) p1371) (node (node (node p1369 p1369) (node p1369 p1369)) p1369)) (node p1369 (node p1369 p1369)))) p1369)) = (op (op (node (node (node (node p1369 p1369) (node p1369 p1369)) v2) (node (node (node p1369 p1369) (node p1369 p1369)) (node (node (node (node p1369 p1369) p1370) (node (node p1369 p1369) (node (node (node p1369 p1369) (node p1369 p1369)) (node (node (node (node (node p1369 p1369) (node p1369 p1369)) p1371) (node (node (node p1369 p1369) (node p1369 p1369)) p1369)) (node p1369 (node p1369 p1369)))))) (node (node (node (node p1369 p1369) (node p1369 p1369)) (node (node (node (node (node p1369 p1369) (node p1369 p1369)) p1371) (node (node (node p1369 p1369) (node p1369 p1369)) p1369)) (node p1369 (node p1369 p1369)))) p1369)))) (node (node (node (node (node p1369 p1369) (node p1369 p1369)) p1371) (node (node (node p1369 p1369) (node p1369 p1369)) p1369)) (node p1369 (node p1369 p1369)))) (node p1369 p1369))
          have hn87 : ¬ c1 (node (node (node (node p1369 p1369) (node p1369 p1369)) v2) (node (node (node p1369 p1369) (node p1369 p1369)) (node (node (node (node p1369 p1369) p1370) (node (node p1369 p1369) (node (node (node p1369 p1369) (node p1369 p1369)) (node (node (node (node (node p1369 p1369) (node p1369 p1369)) p1371) (node (node (node p1369 p1369) (node p1369 p1369)) p1369)) (node p1369 (node p1369 p1369)))))) (node (node (node (node p1369 p1369) (node p1369 p1369)) (node (node (node (node (node p1369 p1369) (node p1369 p1369)) p1371) (node (node (node p1369 p1369) (node p1369 p1369)) p1369)) (node p1369 (node p1369 p1369)))) p1369)))) (node (node (node (node (node p1369 p1369) (node p1369 p1369)) p1371) (node (node (node p1369 p1369) (node p1369 p1369)) p1369)) (node p1369 (node p1369 p1369))) := by
            intro h
            obtain ⟨p1388, p1389, p1390, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn88 : ¬ c2 (node (node (node (node p1369 p1369) (node p1369 p1369)) v2) (node (node (node p1369 p1369) (node p1369 p1369)) (node (node (node (node p1369 p1369) p1370) (node (node p1369 p1369) (node (node (node p1369 p1369) (node p1369 p1369)) (node (node (node (node (node p1369 p1369) (node p1369 p1369)) p1371) (node (node (node p1369 p1369) (node p1369 p1369)) p1369)) (node p1369 (node p1369 p1369)))))) (node (node (node (node p1369 p1369) (node p1369 p1369)) (node (node (node (node (node p1369 p1369) (node p1369 p1369)) p1371) (node (node (node p1369 p1369) (node p1369 p1369)) p1369)) (node p1369 (node p1369 p1369)))) p1369)))) (node (node (node (node (node p1369 p1369) (node p1369 p1369)) p1371) (node (node (node p1369 p1369) (node p1369 p1369)) p1369)) (node p1369 (node p1369 p1369))) := by
            intro h
            obtain ⟨p1391, p1392, p1393, p1394, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn89 : ¬ c3 (node (node (node (node p1369 p1369) (node p1369 p1369)) v2) (node (node (node p1369 p1369) (node p1369 p1369)) (node (node (node (node p1369 p1369) p1370) (node (node p1369 p1369) (node (node (node p1369 p1369) (node p1369 p1369)) (node (node (node (node (node p1369 p1369) (node p1369 p1369)) p1371) (node (node (node p1369 p1369) (node p1369 p1369)) p1369)) (node p1369 (node p1369 p1369)))))) (node (node (node (node p1369 p1369) (node p1369 p1369)) (node (node (node (node (node p1369 p1369) (node p1369 p1369)) p1371) (node (node (node p1369 p1369) (node p1369 p1369)) p1369)) (node p1369 (node p1369 p1369)))) p1369)))) (node (node (node (node (node p1369 p1369) (node p1369 p1369)) p1371) (node (node (node p1369 p1369) (node p1369 p1369)) p1369)) (node p1369 (node p1369 p1369))) := by
            intro h
            obtain ⟨p1395, p1396, p1397, p1398, p1399, p1400, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn90 : ¬ c4 (node (node (node (node p1369 p1369) (node p1369 p1369)) v2) (node (node (node p1369 p1369) (node p1369 p1369)) (node (node (node (node p1369 p1369) p1370) (node (node p1369 p1369) (node (node (node p1369 p1369) (node p1369 p1369)) (node (node (node (node (node p1369 p1369) (node p1369 p1369)) p1371) (node (node (node p1369 p1369) (node p1369 p1369)) p1369)) (node p1369 (node p1369 p1369)))))) (node (node (node (node p1369 p1369) (node p1369 p1369)) (node (node (node (node (node p1369 p1369) (node p1369 p1369)) p1371) (node (node (node p1369 p1369) (node p1369 p1369)) p1369)) (node p1369 (node p1369 p1369)))) p1369)))) (node (node (node (node (node p1369 p1369) (node p1369 p1369)) p1371) (node (node (node p1369 p1369) (node p1369 p1369)) p1369)) (node p1369 (node p1369 p1369))) := by
            intro h
            obtain ⟨p1401, p1402, p1403, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn91 : ¬ c5 (node (node (node (node p1369 p1369) (node p1369 p1369)) v2) (node (node (node p1369 p1369) (node p1369 p1369)) (node (node (node (node p1369 p1369) p1370) (node (node p1369 p1369) (node (node (node p1369 p1369) (node p1369 p1369)) (node (node (node (node (node p1369 p1369) (node p1369 p1369)) p1371) (node (node (node p1369 p1369) (node p1369 p1369)) p1369)) (node p1369 (node p1369 p1369)))))) (node (node (node (node p1369 p1369) (node p1369 p1369)) (node (node (node (node (node p1369 p1369) (node p1369 p1369)) p1371) (node (node (node p1369 p1369) (node p1369 p1369)) p1369)) (node p1369 (node p1369 p1369)))) p1369)))) (node (node (node (node (node p1369 p1369) (node p1369 p1369)) p1371) (node (node (node p1369 p1369) (node p1369 p1369)) p1369)) (node p1369 (node p1369 p1369))) := by
            intro h
            obtain ⟨p1404, p1405, p1406, ea, eb⟩ := c5_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn92 : ¬ c6 (node (node (node (node p1369 p1369) (node p1369 p1369)) v2) (node (node (node p1369 p1369) (node p1369 p1369)) (node (node (node (node p1369 p1369) p1370) (node (node p1369 p1369) (node (node (node p1369 p1369) (node p1369 p1369)) (node (node (node (node (node p1369 p1369) (node p1369 p1369)) p1371) (node (node (node p1369 p1369) (node p1369 p1369)) p1369)) (node p1369 (node p1369 p1369)))))) (node (node (node (node p1369 p1369) (node p1369 p1369)) (node (node (node (node (node p1369 p1369) (node p1369 p1369)) p1371) (node (node (node p1369 p1369) (node p1369 p1369)) p1369)) (node p1369 (node p1369 p1369)))) p1369)))) (node (node (node (node (node p1369 p1369) (node p1369 p1369)) p1371) (node (node (node p1369 p1369) (node p1369 p1369)) p1369)) (node p1369 (node p1369 p1369))) := by
            intro h
            obtain ⟨p1407, p1408, p1409, ea, eb⟩ := c6_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn93 : ¬ c7 (node (node (node (node p1369 p1369) (node p1369 p1369)) v2) (node (node (node p1369 p1369) (node p1369 p1369)) (node (node (node (node p1369 p1369) p1370) (node (node p1369 p1369) (node (node (node p1369 p1369) (node p1369 p1369)) (node (node (node (node (node p1369 p1369) (node p1369 p1369)) p1371) (node (node (node p1369 p1369) (node p1369 p1369)) p1369)) (node p1369 (node p1369 p1369)))))) (node (node (node (node p1369 p1369) (node p1369 p1369)) (node (node (node (node (node p1369 p1369) (node p1369 p1369)) p1371) (node (node (node p1369 p1369) (node p1369 p1369)) p1369)) (node p1369 (node p1369 p1369)))) p1369)))) (node (node (node (node (node p1369 p1369) (node p1369 p1369)) p1371) (node (node (node p1369 p1369) (node p1369 p1369)) p1369)) (node p1369 (node p1369 p1369))) := by
            intro h
            obtain ⟨p1410, p1411, p1412, p1413, p1414, ea, eb⟩ := c7_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn94 : ¬ c8 (node (node (node (node p1369 p1369) (node p1369 p1369)) v2) (node (node (node p1369 p1369) (node p1369 p1369)) (node (node (node (node p1369 p1369) p1370) (node (node p1369 p1369) (node (node (node p1369 p1369) (node p1369 p1369)) (node (node (node (node (node p1369 p1369) (node p1369 p1369)) p1371) (node (node (node p1369 p1369) (node p1369 p1369)) p1369)) (node p1369 (node p1369 p1369)))))) (node (node (node (node p1369 p1369) (node p1369 p1369)) (node (node (node (node (node p1369 p1369) (node p1369 p1369)) p1371) (node (node (node p1369 p1369) (node p1369 p1369)) p1369)) (node p1369 (node p1369 p1369)))) p1369)))) (node (node (node (node (node p1369 p1369) (node p1369 p1369)) p1371) (node (node (node p1369 p1369) (node p1369 p1369)) p1369)) (node p1369 (node p1369 p1369))) := by
            intro h
            obtain ⟨p1415, p1416, p1417, p1418, ea, eb⟩ := c8_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn95 : ¬ c9 (node (node (node (node p1369 p1369) (node p1369 p1369)) v2) (node (node (node p1369 p1369) (node p1369 p1369)) (node (node (node (node p1369 p1369) p1370) (node (node p1369 p1369) (node (node (node p1369 p1369) (node p1369 p1369)) (node (node (node (node (node p1369 p1369) (node p1369 p1369)) p1371) (node (node (node p1369 p1369) (node p1369 p1369)) p1369)) (node p1369 (node p1369 p1369)))))) (node (node (node (node p1369 p1369) (node p1369 p1369)) (node (node (node (node (node p1369 p1369) (node p1369 p1369)) p1371) (node (node (node p1369 p1369) (node p1369 p1369)) p1369)) (node p1369 (node p1369 p1369)))) p1369)))) (node (node (node (node (node p1369 p1369) (node p1369 p1369)) p1371) (node (node (node p1369 p1369) (node p1369 p1369)) p1369)) (node p1369 (node p1369 p1369))) := by
            intro h
            obtain ⟨p1419, p1420, p1421, p1422, p1423, ea, eb⟩ := c9_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn96 : ¬ c10 (node (node (node (node p1369 p1369) (node p1369 p1369)) v2) (node (node (node p1369 p1369) (node p1369 p1369)) (node (node (node (node p1369 p1369) p1370) (node (node p1369 p1369) (node (node (node p1369 p1369) (node p1369 p1369)) (node (node (node (node (node p1369 p1369) (node p1369 p1369)) p1371) (node (node (node p1369 p1369) (node p1369 p1369)) p1369)) (node p1369 (node p1369 p1369)))))) (node (node (node (node p1369 p1369) (node p1369 p1369)) (node (node (node (node (node p1369 p1369) (node p1369 p1369)) p1371) (node (node (node p1369 p1369) (node p1369 p1369)) p1369)) (node p1369 (node p1369 p1369)))) p1369)))) (node (node (node (node (node p1369 p1369) (node p1369 p1369)) p1371) (node (node (node p1369 p1369) (node p1369 p1369)) p1369)) (node p1369 (node p1369 p1369))) := by
            intro h
            obtain ⟨p1424, p1425, p1426, p1427, ea, eb⟩ := c10_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn87 hn88 hn89 hn90 hn91 hn92 hn93 hn94 hn95 hn96]
          show (node (node (node (node p1369 p1369) p1370) (node (node p1369 p1369) (node (node (node p1369 p1369) (node p1369 p1369)) (node (node (node (node (node p1369 p1369) (node p1369 p1369)) p1371) (node (node (node p1369 p1369) (node p1369 p1369)) p1369)) (node p1369 (node p1369 p1369)))))) (node (node (node (node p1369 p1369) (node p1369 p1369)) (node (node (node (node (node p1369 p1369) (node p1369 p1369)) p1371) (node (node (node p1369 p1369) (node p1369 p1369)) p1369)) (node p1369 (node p1369 p1369)))) p1369)) = (op (node (node (node (node (node p1369 p1369) (node p1369 p1369)) v2) (node (node (node p1369 p1369) (node p1369 p1369)) (node (node (node (node p1369 p1369) p1370) (node (node p1369 p1369) (node (node (node p1369 p1369) (node p1369 p1369)) (node (node (node (node (node p1369 p1369) (node p1369 p1369)) p1371) (node (node (node p1369 p1369) (node p1369 p1369)) p1369)) (node p1369 (node p1369 p1369)))))) (node (node (node (node p1369 p1369) (node p1369 p1369)) (node (node (node (node (node p1369 p1369) (node p1369 p1369)) p1371) (node (node (node p1369 p1369) (node p1369 p1369)) p1369)) (node p1369 (node p1369 p1369)))) p1369)))) (node (node (node (node (node p1369 p1369) (node p1369 p1369)) p1371) (node (node (node p1369 p1369) (node p1369 p1369)) p1369)) (node p1369 (node p1369 p1369)))) (node p1369 p1369))
          have hn97 : ¬ c1 (node (node (node (node (node p1369 p1369) (node p1369 p1369)) v2) (node (node (node p1369 p1369) (node p1369 p1369)) (node (node (node (node p1369 p1369) p1370) (node (node p1369 p1369) (node (node (node p1369 p1369) (node p1369 p1369)) (node (node (node (node (node p1369 p1369) (node p1369 p1369)) p1371) (node (node (node p1369 p1369) (node p1369 p1369)) p1369)) (node p1369 (node p1369 p1369)))))) (node (node (node (node p1369 p1369) (node p1369 p1369)) (node (node (node (node (node p1369 p1369) (node p1369 p1369)) p1371) (node (node (node p1369 p1369) (node p1369 p1369)) p1369)) (node p1369 (node p1369 p1369)))) p1369)))) (node (node (node (node (node p1369 p1369) (node p1369 p1369)) p1371) (node (node (node p1369 p1369) (node p1369 p1369)) p1369)) (node p1369 (node p1369 p1369)))) (node p1369 p1369) := by
            intro h
            obtain ⟨p1428, p1429, p1430, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn98 : ¬ c2 (node (node (node (node (node p1369 p1369) (node p1369 p1369)) v2) (node (node (node p1369 p1369) (node p1369 p1369)) (node (node (node (node p1369 p1369) p1370) (node (node p1369 p1369) (node (node (node p1369 p1369) (node p1369 p1369)) (node (node (node (node (node p1369 p1369) (node p1369 p1369)) p1371) (node (node (node p1369 p1369) (node p1369 p1369)) p1369)) (node p1369 (node p1369 p1369)))))) (node (node (node (node p1369 p1369) (node p1369 p1369)) (node (node (node (node (node p1369 p1369) (node p1369 p1369)) p1371) (node (node (node p1369 p1369) (node p1369 p1369)) p1369)) (node p1369 (node p1369 p1369)))) p1369)))) (node (node (node (node (node p1369 p1369) (node p1369 p1369)) p1371) (node (node (node p1369 p1369) (node p1369 p1369)) p1369)) (node p1369 (node p1369 p1369)))) (node p1369 p1369) := by
            intro h
            obtain ⟨p1431, p1432, p1433, p1434, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn99 : ¬ c3 (node (node (node (node (node p1369 p1369) (node p1369 p1369)) v2) (node (node (node p1369 p1369) (node p1369 p1369)) (node (node (node (node p1369 p1369) p1370) (node (node p1369 p1369) (node (node (node p1369 p1369) (node p1369 p1369)) (node (node (node (node (node p1369 p1369) (node p1369 p1369)) p1371) (node (node (node p1369 p1369) (node p1369 p1369)) p1369)) (node p1369 (node p1369 p1369)))))) (node (node (node (node p1369 p1369) (node p1369 p1369)) (node (node (node (node (node p1369 p1369) (node p1369 p1369)) p1371) (node (node (node p1369 p1369) (node p1369 p1369)) p1369)) (node p1369 (node p1369 p1369)))) p1369)))) (node (node (node (node (node p1369 p1369) (node p1369 p1369)) p1371) (node (node (node p1369 p1369) (node p1369 p1369)) p1369)) (node p1369 (node p1369 p1369)))) (node p1369 p1369) := by
            intro h
            obtain ⟨p1435, p1436, p1437, p1438, p1439, p1440, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn100 : ¬ c4 (node (node (node (node (node p1369 p1369) (node p1369 p1369)) v2) (node (node (node p1369 p1369) (node p1369 p1369)) (node (node (node (node p1369 p1369) p1370) (node (node p1369 p1369) (node (node (node p1369 p1369) (node p1369 p1369)) (node (node (node (node (node p1369 p1369) (node p1369 p1369)) p1371) (node (node (node p1369 p1369) (node p1369 p1369)) p1369)) (node p1369 (node p1369 p1369)))))) (node (node (node (node p1369 p1369) (node p1369 p1369)) (node (node (node (node (node p1369 p1369) (node p1369 p1369)) p1371) (node (node (node p1369 p1369) (node p1369 p1369)) p1369)) (node p1369 (node p1369 p1369)))) p1369)))) (node (node (node (node (node p1369 p1369) (node p1369 p1369)) p1371) (node (node (node p1369 p1369) (node p1369 p1369)) p1369)) (node p1369 (node p1369 p1369)))) (node p1369 p1369) := by
            intro h
            obtain ⟨p1441, p1442, p1443, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn101 : ¬ c5 (node (node (node (node (node p1369 p1369) (node p1369 p1369)) v2) (node (node (node p1369 p1369) (node p1369 p1369)) (node (node (node (node p1369 p1369) p1370) (node (node p1369 p1369) (node (node (node p1369 p1369) (node p1369 p1369)) (node (node (node (node (node p1369 p1369) (node p1369 p1369)) p1371) (node (node (node p1369 p1369) (node p1369 p1369)) p1369)) (node p1369 (node p1369 p1369)))))) (node (node (node (node p1369 p1369) (node p1369 p1369)) (node (node (node (node (node p1369 p1369) (node p1369 p1369)) p1371) (node (node (node p1369 p1369) (node p1369 p1369)) p1369)) (node p1369 (node p1369 p1369)))) p1369)))) (node (node (node (node (node p1369 p1369) (node p1369 p1369)) p1371) (node (node (node p1369 p1369) (node p1369 p1369)) p1369)) (node p1369 (node p1369 p1369)))) (node p1369 p1369) := by
            intro h
            obtain ⟨p1444, p1445, p1446, ea, eb⟩ := c5_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn102 : ¬ c6 (node (node (node (node (node p1369 p1369) (node p1369 p1369)) v2) (node (node (node p1369 p1369) (node p1369 p1369)) (node (node (node (node p1369 p1369) p1370) (node (node p1369 p1369) (node (node (node p1369 p1369) (node p1369 p1369)) (node (node (node (node (node p1369 p1369) (node p1369 p1369)) p1371) (node (node (node p1369 p1369) (node p1369 p1369)) p1369)) (node p1369 (node p1369 p1369)))))) (node (node (node (node p1369 p1369) (node p1369 p1369)) (node (node (node (node (node p1369 p1369) (node p1369 p1369)) p1371) (node (node (node p1369 p1369) (node p1369 p1369)) p1369)) (node p1369 (node p1369 p1369)))) p1369)))) (node (node (node (node (node p1369 p1369) (node p1369 p1369)) p1371) (node (node (node p1369 p1369) (node p1369 p1369)) p1369)) (node p1369 (node p1369 p1369)))) (node p1369 p1369) := by
            intro h
            obtain ⟨p1447, p1448, p1449, ea, eb⟩ := c6_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn103 : ¬ c7 (node (node (node (node (node p1369 p1369) (node p1369 p1369)) v2) (node (node (node p1369 p1369) (node p1369 p1369)) (node (node (node (node p1369 p1369) p1370) (node (node p1369 p1369) (node (node (node p1369 p1369) (node p1369 p1369)) (node (node (node (node (node p1369 p1369) (node p1369 p1369)) p1371) (node (node (node p1369 p1369) (node p1369 p1369)) p1369)) (node p1369 (node p1369 p1369)))))) (node (node (node (node p1369 p1369) (node p1369 p1369)) (node (node (node (node (node p1369 p1369) (node p1369 p1369)) p1371) (node (node (node p1369 p1369) (node p1369 p1369)) p1369)) (node p1369 (node p1369 p1369)))) p1369)))) (node (node (node (node (node p1369 p1369) (node p1369 p1369)) p1371) (node (node (node p1369 p1369) (node p1369 p1369)) p1369)) (node p1369 (node p1369 p1369)))) (node p1369 p1369) := by
            intro h
            obtain ⟨p1450, p1451, p1452, p1453, p1454, ea, eb⟩ := c7_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hy104 : c8 (node (node (node (node (node p1369 p1369) (node p1369 p1369)) v2) (node (node (node p1369 p1369) (node p1369 p1369)) (node (node (node (node p1369 p1369) p1370) (node (node p1369 p1369) (node (node (node p1369 p1369) (node p1369 p1369)) (node (node (node (node (node p1369 p1369) (node p1369 p1369)) p1371) (node (node (node p1369 p1369) (node p1369 p1369)) p1369)) (node p1369 (node p1369 p1369)))))) (node (node (node (node p1369 p1369) (node p1369 p1369)) (node (node (node (node (node p1369 p1369) (node p1369 p1369)) p1371) (node (node (node p1369 p1369) (node p1369 p1369)) p1369)) (node p1369 (node p1369 p1369)))) p1369)))) (node (node (node (node (node p1369 p1369) (node p1369 p1369)) p1371) (node (node (node p1369 p1369) (node p1369 p1369)) p1369)) (node p1369 (node p1369 p1369)))) (node p1369 p1369) := c8_intro p1369 v2 p1370 p1371
          rw [op_c8 hn97 hn98 hn99 hn100 hn101 hn102 hn103 hy104]
          show (node (node (node (node p1369 p1369) p1370) (node (node p1369 p1369) (node (node (node p1369 p1369) (node p1369 p1369)) (node (node (node (node (node p1369 p1369) (node p1369 p1369)) p1371) (node (node (node p1369 p1369) (node p1369 p1369)) p1369)) (node p1369 (node p1369 p1369)))))) (node (node (node (node p1369 p1369) (node p1369 p1369)) (node (node (node (node (node p1369 p1369) (node p1369 p1369)) p1371) (node (node (node p1369 p1369) (node p1369 p1369)) p1369)) (node p1369 (node p1369 p1369)))) p1369)) = (node (node (node (node p1369 p1369) p1370) (node (node p1369 p1369) (node (node (node p1369 p1369) (node p1369 p1369)) (node (node (node (node (node p1369 p1369) (node p1369 p1369)) p1371) (node (node (node p1369 p1369) (node p1369 p1369)) p1369)) (node p1369 (node p1369 p1369)))))) (node (node (node (node p1369 p1369) (node p1369 p1369)) (node (node (node (node (node p1369 p1369) (node p1369 p1369)) p1371) (node (node (node p1369 p1369) (node p1369 p1369)) p1369)) (node p1369 (node p1369 p1369)))) p1369))
          rfl
        · by_cases hm105 : c5 v0 v1
          · obtain ⟨p1459, p1460, p1461, ea105, eb105⟩ := c5_elim hm105
            have e105_0 : (node (node (node (node (node p1459 p1459) (node p1459 p1459)) p1460) (node (node (node p1459 p1459) (node p1459 p1459)) (node (node (node (node (node p1459 p1459) (node p1459 p1459)) p1461) (node (node (node p1459 p1459) (node p1459 p1459)) (node (node p1459 p1459) (node p1459 p1459)))) p1459))) (node (node p1459 p1459) (node p1459 p1459))) = v0 := by grind
            subst e105_0
            have e105_1 : (node p1459 p1459) = v1 := by grind
            subst e105_1
            rw [op_c5 hm41 hm58 hm72 hm86 hm105]
            show (node (node (node (node (node p1459 p1459) (node p1459 p1459)) p1460) (node (node (node p1459 p1459) (node p1459 p1459)) (node (node (node (node (node p1459 p1459) (node p1459 p1459)) p1461) (node (node (node p1459 p1459) (node p1459 p1459)) (node (node p1459 p1459) (node p1459 p1459)))) p1459))) (node (node p1459 p1459) (node p1459 p1459))) = (op (op (node (node (node (node p1459 p1459) (node p1459 p1459)) v2) (node (node (node p1459 p1459) (node p1459 p1459)) (node (node (node (node (node p1459 p1459) (node p1459 p1459)) p1460) (node (node (node p1459 p1459) (node p1459 p1459)) (node (node (node (node (node p1459 p1459) (node p1459 p1459)) p1461) (node (node (node p1459 p1459) (node p1459 p1459)) (node (node p1459 p1459) (node p1459 p1459)))) p1459))) (node (node p1459 p1459) (node p1459 p1459))))) (node (node (node (node (node p1459 p1459) (node p1459 p1459)) p1461) (node (node (node p1459 p1459) (node p1459 p1459)) (node (node p1459 p1459) (node p1459 p1459)))) p1459)) (node p1459 p1459))
            have hn106 : ¬ c1 (node (node (node (node p1459 p1459) (node p1459 p1459)) v2) (node (node (node p1459 p1459) (node p1459 p1459)) (node (node (node (node (node p1459 p1459) (node p1459 p1459)) p1460) (node (node (node p1459 p1459) (node p1459 p1459)) (node (node (node (node (node p1459 p1459) (node p1459 p1459)) p1461) (node (node (node p1459 p1459) (node p1459 p1459)) (node (node p1459 p1459) (node p1459 p1459)))) p1459))) (node (node p1459 p1459) (node p1459 p1459))))) (node (node (node (node (node p1459 p1459) (node p1459 p1459)) p1461) (node (node (node p1459 p1459) (node p1459 p1459)) (node (node p1459 p1459) (node p1459 p1459)))) p1459) := by
              intro h
              obtain ⟨p1481, p1482, p1483, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn107 : ¬ c2 (node (node (node (node p1459 p1459) (node p1459 p1459)) v2) (node (node (node p1459 p1459) (node p1459 p1459)) (node (node (node (node (node p1459 p1459) (node p1459 p1459)) p1460) (node (node (node p1459 p1459) (node p1459 p1459)) (node (node (node (node (node p1459 p1459) (node p1459 p1459)) p1461) (node (node (node p1459 p1459) (node p1459 p1459)) (node (node p1459 p1459) (node p1459 p1459)))) p1459))) (node (node p1459 p1459) (node p1459 p1459))))) (node (node (node (node (node p1459 p1459) (node p1459 p1459)) p1461) (node (node (node p1459 p1459) (node p1459 p1459)) (node (node p1459 p1459) (node p1459 p1459)))) p1459) := by
              intro h
              obtain ⟨p1484, p1485, p1486, p1487, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn108 : ¬ c3 (node (node (node (node p1459 p1459) (node p1459 p1459)) v2) (node (node (node p1459 p1459) (node p1459 p1459)) (node (node (node (node (node p1459 p1459) (node p1459 p1459)) p1460) (node (node (node p1459 p1459) (node p1459 p1459)) (node (node (node (node (node p1459 p1459) (node p1459 p1459)) p1461) (node (node (node p1459 p1459) (node p1459 p1459)) (node (node p1459 p1459) (node p1459 p1459)))) p1459))) (node (node p1459 p1459) (node p1459 p1459))))) (node (node (node (node (node p1459 p1459) (node p1459 p1459)) p1461) (node (node (node p1459 p1459) (node p1459 p1459)) (node (node p1459 p1459) (node p1459 p1459)))) p1459) := by
              intro h
              obtain ⟨p1488, p1489, p1490, p1491, p1492, p1493, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn109 : ¬ c4 (node (node (node (node p1459 p1459) (node p1459 p1459)) v2) (node (node (node p1459 p1459) (node p1459 p1459)) (node (node (node (node (node p1459 p1459) (node p1459 p1459)) p1460) (node (node (node p1459 p1459) (node p1459 p1459)) (node (node (node (node (node p1459 p1459) (node p1459 p1459)) p1461) (node (node (node p1459 p1459) (node p1459 p1459)) (node (node p1459 p1459) (node p1459 p1459)))) p1459))) (node (node p1459 p1459) (node p1459 p1459))))) (node (node (node (node (node p1459 p1459) (node p1459 p1459)) p1461) (node (node (node p1459 p1459) (node p1459 p1459)) (node (node p1459 p1459) (node p1459 p1459)))) p1459) := by
              intro h
              obtain ⟨p1494, p1495, p1496, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn110 : ¬ c5 (node (node (node (node p1459 p1459) (node p1459 p1459)) v2) (node (node (node p1459 p1459) (node p1459 p1459)) (node (node (node (node (node p1459 p1459) (node p1459 p1459)) p1460) (node (node (node p1459 p1459) (node p1459 p1459)) (node (node (node (node (node p1459 p1459) (node p1459 p1459)) p1461) (node (node (node p1459 p1459) (node p1459 p1459)) (node (node p1459 p1459) (node p1459 p1459)))) p1459))) (node (node p1459 p1459) (node p1459 p1459))))) (node (node (node (node (node p1459 p1459) (node p1459 p1459)) p1461) (node (node (node p1459 p1459) (node p1459 p1459)) (node (node p1459 p1459) (node p1459 p1459)))) p1459) := by
              intro h
              obtain ⟨p1497, p1498, p1499, ea, eb⟩ := c5_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn111 : ¬ c6 (node (node (node (node p1459 p1459) (node p1459 p1459)) v2) (node (node (node p1459 p1459) (node p1459 p1459)) (node (node (node (node (node p1459 p1459) (node p1459 p1459)) p1460) (node (node (node p1459 p1459) (node p1459 p1459)) (node (node (node (node (node p1459 p1459) (node p1459 p1459)) p1461) (node (node (node p1459 p1459) (node p1459 p1459)) (node (node p1459 p1459) (node p1459 p1459)))) p1459))) (node (node p1459 p1459) (node p1459 p1459))))) (node (node (node (node (node p1459 p1459) (node p1459 p1459)) p1461) (node (node (node p1459 p1459) (node p1459 p1459)) (node (node p1459 p1459) (node p1459 p1459)))) p1459) := by
              intro h
              obtain ⟨p1500, p1501, p1502, ea, eb⟩ := c6_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn112 : ¬ c7 (node (node (node (node p1459 p1459) (node p1459 p1459)) v2) (node (node (node p1459 p1459) (node p1459 p1459)) (node (node (node (node (node p1459 p1459) (node p1459 p1459)) p1460) (node (node (node p1459 p1459) (node p1459 p1459)) (node (node (node (node (node p1459 p1459) (node p1459 p1459)) p1461) (node (node (node p1459 p1459) (node p1459 p1459)) (node (node p1459 p1459) (node p1459 p1459)))) p1459))) (node (node p1459 p1459) (node p1459 p1459))))) (node (node (node (node (node p1459 p1459) (node p1459 p1459)) p1461) (node (node (node p1459 p1459) (node p1459 p1459)) (node (node p1459 p1459) (node p1459 p1459)))) p1459) := by
              intro h
              obtain ⟨p1503, p1504, p1505, p1506, p1507, ea, eb⟩ := c7_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn113 : ¬ c8 (node (node (node (node p1459 p1459) (node p1459 p1459)) v2) (node (node (node p1459 p1459) (node p1459 p1459)) (node (node (node (node (node p1459 p1459) (node p1459 p1459)) p1460) (node (node (node p1459 p1459) (node p1459 p1459)) (node (node (node (node (node p1459 p1459) (node p1459 p1459)) p1461) (node (node (node p1459 p1459) (node p1459 p1459)) (node (node p1459 p1459) (node p1459 p1459)))) p1459))) (node (node p1459 p1459) (node p1459 p1459))))) (node (node (node (node (node p1459 p1459) (node p1459 p1459)) p1461) (node (node (node p1459 p1459) (node p1459 p1459)) (node (node p1459 p1459) (node p1459 p1459)))) p1459) := by
              intro h
              obtain ⟨p1508, p1509, p1510, p1511, ea, eb⟩ := c8_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn114 : ¬ c9 (node (node (node (node p1459 p1459) (node p1459 p1459)) v2) (node (node (node p1459 p1459) (node p1459 p1459)) (node (node (node (node (node p1459 p1459) (node p1459 p1459)) p1460) (node (node (node p1459 p1459) (node p1459 p1459)) (node (node (node (node (node p1459 p1459) (node p1459 p1459)) p1461) (node (node (node p1459 p1459) (node p1459 p1459)) (node (node p1459 p1459) (node p1459 p1459)))) p1459))) (node (node p1459 p1459) (node p1459 p1459))))) (node (node (node (node (node p1459 p1459) (node p1459 p1459)) p1461) (node (node (node p1459 p1459) (node p1459 p1459)) (node (node p1459 p1459) (node p1459 p1459)))) p1459) := by
              intro h
              obtain ⟨p1512, p1513, p1514, p1515, p1516, ea, eb⟩ := c9_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn115 : ¬ c10 (node (node (node (node p1459 p1459) (node p1459 p1459)) v2) (node (node (node p1459 p1459) (node p1459 p1459)) (node (node (node (node (node p1459 p1459) (node p1459 p1459)) p1460) (node (node (node p1459 p1459) (node p1459 p1459)) (node (node (node (node (node p1459 p1459) (node p1459 p1459)) p1461) (node (node (node p1459 p1459) (node p1459 p1459)) (node (node p1459 p1459) (node p1459 p1459)))) p1459))) (node (node p1459 p1459) (node p1459 p1459))))) (node (node (node (node (node p1459 p1459) (node p1459 p1459)) p1461) (node (node (node p1459 p1459) (node p1459 p1459)) (node (node p1459 p1459) (node p1459 p1459)))) p1459) := by
              intro h
              obtain ⟨p1517, p1518, p1519, p1520, ea, eb⟩ := c10_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn106 hn107 hn108 hn109 hn110 hn111 hn112 hn113 hn114 hn115]
            show (node (node (node (node (node p1459 p1459) (node p1459 p1459)) p1460) (node (node (node p1459 p1459) (node p1459 p1459)) (node (node (node (node (node p1459 p1459) (node p1459 p1459)) p1461) (node (node (node p1459 p1459) (node p1459 p1459)) (node (node p1459 p1459) (node p1459 p1459)))) p1459))) (node (node p1459 p1459) (node p1459 p1459))) = (op (node (node (node (node (node p1459 p1459) (node p1459 p1459)) v2) (node (node (node p1459 p1459) (node p1459 p1459)) (node (node (node (node (node p1459 p1459) (node p1459 p1459)) p1460) (node (node (node p1459 p1459) (node p1459 p1459)) (node (node (node (node (node p1459 p1459) (node p1459 p1459)) p1461) (node (node (node p1459 p1459) (node p1459 p1459)) (node (node p1459 p1459) (node p1459 p1459)))) p1459))) (node (node p1459 p1459) (node p1459 p1459))))) (node (node (node (node (node p1459 p1459) (node p1459 p1459)) p1461) (node (node (node p1459 p1459) (node p1459 p1459)) (node (node p1459 p1459) (node p1459 p1459)))) p1459)) (node p1459 p1459))
            have hn116 : ¬ c1 (node (node (node (node (node p1459 p1459) (node p1459 p1459)) v2) (node (node (node p1459 p1459) (node p1459 p1459)) (node (node (node (node (node p1459 p1459) (node p1459 p1459)) p1460) (node (node (node p1459 p1459) (node p1459 p1459)) (node (node (node (node (node p1459 p1459) (node p1459 p1459)) p1461) (node (node (node p1459 p1459) (node p1459 p1459)) (node (node p1459 p1459) (node p1459 p1459)))) p1459))) (node (node p1459 p1459) (node p1459 p1459))))) (node (node (node (node (node p1459 p1459) (node p1459 p1459)) p1461) (node (node (node p1459 p1459) (node p1459 p1459)) (node (node p1459 p1459) (node p1459 p1459)))) p1459)) (node p1459 p1459) := by
              intro h
              obtain ⟨p1521, p1522, p1523, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn117 : ¬ c2 (node (node (node (node (node p1459 p1459) (node p1459 p1459)) v2) (node (node (node p1459 p1459) (node p1459 p1459)) (node (node (node (node (node p1459 p1459) (node p1459 p1459)) p1460) (node (node (node p1459 p1459) (node p1459 p1459)) (node (node (node (node (node p1459 p1459) (node p1459 p1459)) p1461) (node (node (node p1459 p1459) (node p1459 p1459)) (node (node p1459 p1459) (node p1459 p1459)))) p1459))) (node (node p1459 p1459) (node p1459 p1459))))) (node (node (node (node (node p1459 p1459) (node p1459 p1459)) p1461) (node (node (node p1459 p1459) (node p1459 p1459)) (node (node p1459 p1459) (node p1459 p1459)))) p1459)) (node p1459 p1459) := by
              intro h
              obtain ⟨p1524, p1525, p1526, p1527, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hy118 : c3 (node (node (node (node (node p1459 p1459) (node p1459 p1459)) v2) (node (node (node p1459 p1459) (node p1459 p1459)) (node (node (node (node (node p1459 p1459) (node p1459 p1459)) p1460) (node (node (node p1459 p1459) (node p1459 p1459)) (node (node (node (node (node p1459 p1459) (node p1459 p1459)) p1461) (node (node (node p1459 p1459) (node p1459 p1459)) (node (node p1459 p1459) (node p1459 p1459)))) p1459))) (node (node p1459 p1459) (node p1459 p1459))))) (node (node (node (node (node p1459 p1459) (node p1459 p1459)) p1461) (node (node (node p1459 p1459) (node p1459 p1459)) (node (node p1459 p1459) (node p1459 p1459)))) p1459)) (node p1459 p1459) := c3_intro (node p1459 p1459) v2 p1460 p1461 (node (node p1459 p1459) (node p1459 p1459)) p1459
            rw [op_c3 hn116 hn117 hy118]
            show (node (node (node (node (node p1459 p1459) (node p1459 p1459)) p1460) (node (node (node p1459 p1459) (node p1459 p1459)) (node (node (node (node (node p1459 p1459) (node p1459 p1459)) p1461) (node (node (node p1459 p1459) (node p1459 p1459)) (node (node p1459 p1459) (node p1459 p1459)))) p1459))) (node (node p1459 p1459) (node p1459 p1459))) = (node (node (node (node (node p1459 p1459) (node p1459 p1459)) p1460) (node (node (node p1459 p1459) (node p1459 p1459)) (node (node (node (node (node p1459 p1459) (node p1459 p1459)) p1461) (node (node (node p1459 p1459) (node p1459 p1459)) (node (node p1459 p1459) (node p1459 p1459)))) p1459))) (node (node p1459 p1459) (node p1459 p1459)))
            rfl
          · by_cases hm119 : c6 v0 v1
            · obtain ⟨p1534, p1535, p1536, ea119, eb119⟩ := c6_elim hm119
              have e119_0 : (node (node (node (node (node p1534 p1534) (node p1534 p1534)) p1535) (node (node (node p1534 p1534) (node p1534 p1534)) (node (node (node (node p1534 p1534) p1536) (node (node p1534 p1534) (node (node (node p1534 p1534) (node p1534 p1534)) (node (node p1534 p1534) (node p1534 p1534))))) (node (node (node (node p1534 p1534) (node p1534 p1534)) (node (node p1534 p1534) (node p1534 p1534))) p1534)))) (node (node p1534 p1534) (node p1534 p1534))) = v0 := by grind
              subst e119_0
              have e119_1 : (node p1534 p1534) = v1 := by grind
              subst e119_1
              rw [op_c6 hm41 hm58 hm72 hm86 hm105 hm119]
              show (node (node (node (node (node p1534 p1534) (node p1534 p1534)) p1535) (node (node (node p1534 p1534) (node p1534 p1534)) (node (node (node (node p1534 p1534) p1536) (node (node p1534 p1534) (node (node (node p1534 p1534) (node p1534 p1534)) (node (node p1534 p1534) (node p1534 p1534))))) (node (node (node (node p1534 p1534) (node p1534 p1534)) (node (node p1534 p1534) (node p1534 p1534))) p1534)))) (node (node p1534 p1534) (node p1534 p1534))) = (op (op (node (node (node (node p1534 p1534) (node p1534 p1534)) v2) (node (node (node p1534 p1534) (node p1534 p1534)) (node (node (node (node (node p1534 p1534) (node p1534 p1534)) p1535) (node (node (node p1534 p1534) (node p1534 p1534)) (node (node (node (node p1534 p1534) p1536) (node (node p1534 p1534) (node (node (node p1534 p1534) (node p1534 p1534)) (node (node p1534 p1534) (node p1534 p1534))))) (node (node (node (node p1534 p1534) (node p1534 p1534)) (node (node p1534 p1534) (node p1534 p1534))) p1534)))) (node (node p1534 p1534) (node p1534 p1534))))) (node (node (node (node p1534 p1534) p1536) (node (node p1534 p1534) (node (node (node p1534 p1534) (node p1534 p1534)) (node (node p1534 p1534) (node p1534 p1534))))) (node (node (node (node p1534 p1534) (node p1534 p1534)) (node (node p1534 p1534) (node p1534 p1534))) p1534))) (node p1534 p1534))
              have hn120 : ¬ c1 (node (node (node (node p1534 p1534) (node p1534 p1534)) v2) (node (node (node p1534 p1534) (node p1534 p1534)) (node (node (node (node (node p1534 p1534) (node p1534 p1534)) p1535) (node (node (node p1534 p1534) (node p1534 p1534)) (node (node (node (node p1534 p1534) p1536) (node (node p1534 p1534) (node (node (node p1534 p1534) (node p1534 p1534)) (node (node p1534 p1534) (node p1534 p1534))))) (node (node (node (node p1534 p1534) (node p1534 p1534)) (node (node p1534 p1534) (node p1534 p1534))) p1534)))) (node (node p1534 p1534) (node p1534 p1534))))) (node (node (node (node p1534 p1534) p1536) (node (node p1534 p1534) (node (node (node p1534 p1534) (node p1534 p1534)) (node (node p1534 p1534) (node p1534 p1534))))) (node (node (node (node p1534 p1534) (node p1534 p1534)) (node (node p1534 p1534) (node p1534 p1534))) p1534)) := by
                intro h
                obtain ⟨p1559, p1560, p1561, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn121 : ¬ c2 (node (node (node (node p1534 p1534) (node p1534 p1534)) v2) (node (node (node p1534 p1534) (node p1534 p1534)) (node (node (node (node (node p1534 p1534) (node p1534 p1534)) p1535) (node (node (node p1534 p1534) (node p1534 p1534)) (node (node (node (node p1534 p1534) p1536) (node (node p1534 p1534) (node (node (node p1534 p1534) (node p1534 p1534)) (node (node p1534 p1534) (node p1534 p1534))))) (node (node (node (node p1534 p1534) (node p1534 p1534)) (node (node p1534 p1534) (node p1534 p1534))) p1534)))) (node (node p1534 p1534) (node p1534 p1534))))) (node (node (node (node p1534 p1534) p1536) (node (node p1534 p1534) (node (node (node p1534 p1534) (node p1534 p1534)) (node (node p1534 p1534) (node p1534 p1534))))) (node (node (node (node p1534 p1534) (node p1534 p1534)) (node (node p1534 p1534) (node p1534 p1534))) p1534)) := by
                intro h
                obtain ⟨p1562, p1563, p1564, p1565, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn122 : ¬ c3 (node (node (node (node p1534 p1534) (node p1534 p1534)) v2) (node (node (node p1534 p1534) (node p1534 p1534)) (node (node (node (node (node p1534 p1534) (node p1534 p1534)) p1535) (node (node (node p1534 p1534) (node p1534 p1534)) (node (node (node (node p1534 p1534) p1536) (node (node p1534 p1534) (node (node (node p1534 p1534) (node p1534 p1534)) (node (node p1534 p1534) (node p1534 p1534))))) (node (node (node (node p1534 p1534) (node p1534 p1534)) (node (node p1534 p1534) (node p1534 p1534))) p1534)))) (node (node p1534 p1534) (node p1534 p1534))))) (node (node (node (node p1534 p1534) p1536) (node (node p1534 p1534) (node (node (node p1534 p1534) (node p1534 p1534)) (node (node p1534 p1534) (node p1534 p1534))))) (node (node (node (node p1534 p1534) (node p1534 p1534)) (node (node p1534 p1534) (node p1534 p1534))) p1534)) := by
                intro h
                obtain ⟨p1566, p1567, p1568, p1569, p1570, p1571, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn123 : ¬ c4 (node (node (node (node p1534 p1534) (node p1534 p1534)) v2) (node (node (node p1534 p1534) (node p1534 p1534)) (node (node (node (node (node p1534 p1534) (node p1534 p1534)) p1535) (node (node (node p1534 p1534) (node p1534 p1534)) (node (node (node (node p1534 p1534) p1536) (node (node p1534 p1534) (node (node (node p1534 p1534) (node p1534 p1534)) (node (node p1534 p1534) (node p1534 p1534))))) (node (node (node (node p1534 p1534) (node p1534 p1534)) (node (node p1534 p1534) (node p1534 p1534))) p1534)))) (node (node p1534 p1534) (node p1534 p1534))))) (node (node (node (node p1534 p1534) p1536) (node (node p1534 p1534) (node (node (node p1534 p1534) (node p1534 p1534)) (node (node p1534 p1534) (node p1534 p1534))))) (node (node (node (node p1534 p1534) (node p1534 p1534)) (node (node p1534 p1534) (node p1534 p1534))) p1534)) := by
                intro h
                obtain ⟨p1572, p1573, p1574, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn124 : ¬ c5 (node (node (node (node p1534 p1534) (node p1534 p1534)) v2) (node (node (node p1534 p1534) (node p1534 p1534)) (node (node (node (node (node p1534 p1534) (node p1534 p1534)) p1535) (node (node (node p1534 p1534) (node p1534 p1534)) (node (node (node (node p1534 p1534) p1536) (node (node p1534 p1534) (node (node (node p1534 p1534) (node p1534 p1534)) (node (node p1534 p1534) (node p1534 p1534))))) (node (node (node (node p1534 p1534) (node p1534 p1534)) (node (node p1534 p1534) (node p1534 p1534))) p1534)))) (node (node p1534 p1534) (node p1534 p1534))))) (node (node (node (node p1534 p1534) p1536) (node (node p1534 p1534) (node (node (node p1534 p1534) (node p1534 p1534)) (node (node p1534 p1534) (node p1534 p1534))))) (node (node (node (node p1534 p1534) (node p1534 p1534)) (node (node p1534 p1534) (node p1534 p1534))) p1534)) := by
                intro h
                obtain ⟨p1575, p1576, p1577, ea, eb⟩ := c5_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn125 : ¬ c6 (node (node (node (node p1534 p1534) (node p1534 p1534)) v2) (node (node (node p1534 p1534) (node p1534 p1534)) (node (node (node (node (node p1534 p1534) (node p1534 p1534)) p1535) (node (node (node p1534 p1534) (node p1534 p1534)) (node (node (node (node p1534 p1534) p1536) (node (node p1534 p1534) (node (node (node p1534 p1534) (node p1534 p1534)) (node (node p1534 p1534) (node p1534 p1534))))) (node (node (node (node p1534 p1534) (node p1534 p1534)) (node (node p1534 p1534) (node p1534 p1534))) p1534)))) (node (node p1534 p1534) (node p1534 p1534))))) (node (node (node (node p1534 p1534) p1536) (node (node p1534 p1534) (node (node (node p1534 p1534) (node p1534 p1534)) (node (node p1534 p1534) (node p1534 p1534))))) (node (node (node (node p1534 p1534) (node p1534 p1534)) (node (node p1534 p1534) (node p1534 p1534))) p1534)) := by
                intro h
                obtain ⟨p1578, p1579, p1580, ea, eb⟩ := c6_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn126 : ¬ c7 (node (node (node (node p1534 p1534) (node p1534 p1534)) v2) (node (node (node p1534 p1534) (node p1534 p1534)) (node (node (node (node (node p1534 p1534) (node p1534 p1534)) p1535) (node (node (node p1534 p1534) (node p1534 p1534)) (node (node (node (node p1534 p1534) p1536) (node (node p1534 p1534) (node (node (node p1534 p1534) (node p1534 p1534)) (node (node p1534 p1534) (node p1534 p1534))))) (node (node (node (node p1534 p1534) (node p1534 p1534)) (node (node p1534 p1534) (node p1534 p1534))) p1534)))) (node (node p1534 p1534) (node p1534 p1534))))) (node (node (node (node p1534 p1534) p1536) (node (node p1534 p1534) (node (node (node p1534 p1534) (node p1534 p1534)) (node (node p1534 p1534) (node p1534 p1534))))) (node (node (node (node p1534 p1534) (node p1534 p1534)) (node (node p1534 p1534) (node p1534 p1534))) p1534)) := by
                intro h
                obtain ⟨p1581, p1582, p1583, p1584, p1585, ea, eb⟩ := c7_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn127 : ¬ c8 (node (node (node (node p1534 p1534) (node p1534 p1534)) v2) (node (node (node p1534 p1534) (node p1534 p1534)) (node (node (node (node (node p1534 p1534) (node p1534 p1534)) p1535) (node (node (node p1534 p1534) (node p1534 p1534)) (node (node (node (node p1534 p1534) p1536) (node (node p1534 p1534) (node (node (node p1534 p1534) (node p1534 p1534)) (node (node p1534 p1534) (node p1534 p1534))))) (node (node (node (node p1534 p1534) (node p1534 p1534)) (node (node p1534 p1534) (node p1534 p1534))) p1534)))) (node (node p1534 p1534) (node p1534 p1534))))) (node (node (node (node p1534 p1534) p1536) (node (node p1534 p1534) (node (node (node p1534 p1534) (node p1534 p1534)) (node (node p1534 p1534) (node p1534 p1534))))) (node (node (node (node p1534 p1534) (node p1534 p1534)) (node (node p1534 p1534) (node p1534 p1534))) p1534)) := by
                intro h
                obtain ⟨p1586, p1587, p1588, p1589, ea, eb⟩ := c8_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn128 : ¬ c9 (node (node (node (node p1534 p1534) (node p1534 p1534)) v2) (node (node (node p1534 p1534) (node p1534 p1534)) (node (node (node (node (node p1534 p1534) (node p1534 p1534)) p1535) (node (node (node p1534 p1534) (node p1534 p1534)) (node (node (node (node p1534 p1534) p1536) (node (node p1534 p1534) (node (node (node p1534 p1534) (node p1534 p1534)) (node (node p1534 p1534) (node p1534 p1534))))) (node (node (node (node p1534 p1534) (node p1534 p1534)) (node (node p1534 p1534) (node p1534 p1534))) p1534)))) (node (node p1534 p1534) (node p1534 p1534))))) (node (node (node (node p1534 p1534) p1536) (node (node p1534 p1534) (node (node (node p1534 p1534) (node p1534 p1534)) (node (node p1534 p1534) (node p1534 p1534))))) (node (node (node (node p1534 p1534) (node p1534 p1534)) (node (node p1534 p1534) (node p1534 p1534))) p1534)) := by
                intro h
                obtain ⟨p1590, p1591, p1592, p1593, p1594, ea, eb⟩ := c9_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn129 : ¬ c10 (node (node (node (node p1534 p1534) (node p1534 p1534)) v2) (node (node (node p1534 p1534) (node p1534 p1534)) (node (node (node (node (node p1534 p1534) (node p1534 p1534)) p1535) (node (node (node p1534 p1534) (node p1534 p1534)) (node (node (node (node p1534 p1534) p1536) (node (node p1534 p1534) (node (node (node p1534 p1534) (node p1534 p1534)) (node (node p1534 p1534) (node p1534 p1534))))) (node (node (node (node p1534 p1534) (node p1534 p1534)) (node (node p1534 p1534) (node p1534 p1534))) p1534)))) (node (node p1534 p1534) (node p1534 p1534))))) (node (node (node (node p1534 p1534) p1536) (node (node p1534 p1534) (node (node (node p1534 p1534) (node p1534 p1534)) (node (node p1534 p1534) (node p1534 p1534))))) (node (node (node (node p1534 p1534) (node p1534 p1534)) (node (node p1534 p1534) (node p1534 p1534))) p1534)) := by
                intro h
                obtain ⟨p1595, p1596, p1597, p1598, ea, eb⟩ := c10_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn120 hn121 hn122 hn123 hn124 hn125 hn126 hn127 hn128 hn129]
              show (node (node (node (node (node p1534 p1534) (node p1534 p1534)) p1535) (node (node (node p1534 p1534) (node p1534 p1534)) (node (node (node (node p1534 p1534) p1536) (node (node p1534 p1534) (node (node (node p1534 p1534) (node p1534 p1534)) (node (node p1534 p1534) (node p1534 p1534))))) (node (node (node (node p1534 p1534) (node p1534 p1534)) (node (node p1534 p1534) (node p1534 p1534))) p1534)))) (node (node p1534 p1534) (node p1534 p1534))) = (op (node (node (node (node (node p1534 p1534) (node p1534 p1534)) v2) (node (node (node p1534 p1534) (node p1534 p1534)) (node (node (node (node (node p1534 p1534) (node p1534 p1534)) p1535) (node (node (node p1534 p1534) (node p1534 p1534)) (node (node (node (node p1534 p1534) p1536) (node (node p1534 p1534) (node (node (node p1534 p1534) (node p1534 p1534)) (node (node p1534 p1534) (node p1534 p1534))))) (node (node (node (node p1534 p1534) (node p1534 p1534)) (node (node p1534 p1534) (node p1534 p1534))) p1534)))) (node (node p1534 p1534) (node p1534 p1534))))) (node (node (node (node p1534 p1534) p1536) (node (node p1534 p1534) (node (node (node p1534 p1534) (node p1534 p1534)) (node (node p1534 p1534) (node p1534 p1534))))) (node (node (node (node p1534 p1534) (node p1534 p1534)) (node (node p1534 p1534) (node p1534 p1534))) p1534))) (node p1534 p1534))
              have hn130 : ¬ c1 (node (node (node (node (node p1534 p1534) (node p1534 p1534)) v2) (node (node (node p1534 p1534) (node p1534 p1534)) (node (node (node (node (node p1534 p1534) (node p1534 p1534)) p1535) (node (node (node p1534 p1534) (node p1534 p1534)) (node (node (node (node p1534 p1534) p1536) (node (node p1534 p1534) (node (node (node p1534 p1534) (node p1534 p1534)) (node (node p1534 p1534) (node p1534 p1534))))) (node (node (node (node p1534 p1534) (node p1534 p1534)) (node (node p1534 p1534) (node p1534 p1534))) p1534)))) (node (node p1534 p1534) (node p1534 p1534))))) (node (node (node (node p1534 p1534) p1536) (node (node p1534 p1534) (node (node (node p1534 p1534) (node p1534 p1534)) (node (node p1534 p1534) (node p1534 p1534))))) (node (node (node (node p1534 p1534) (node p1534 p1534)) (node (node p1534 p1534) (node p1534 p1534))) p1534))) (node p1534 p1534) := by
                intro h
                obtain ⟨p1599, p1600, p1601, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn131 : ¬ c2 (node (node (node (node (node p1534 p1534) (node p1534 p1534)) v2) (node (node (node p1534 p1534) (node p1534 p1534)) (node (node (node (node (node p1534 p1534) (node p1534 p1534)) p1535) (node (node (node p1534 p1534) (node p1534 p1534)) (node (node (node (node p1534 p1534) p1536) (node (node p1534 p1534) (node (node (node p1534 p1534) (node p1534 p1534)) (node (node p1534 p1534) (node p1534 p1534))))) (node (node (node (node p1534 p1534) (node p1534 p1534)) (node (node p1534 p1534) (node p1534 p1534))) p1534)))) (node (node p1534 p1534) (node p1534 p1534))))) (node (node (node (node p1534 p1534) p1536) (node (node p1534 p1534) (node (node (node p1534 p1534) (node p1534 p1534)) (node (node p1534 p1534) (node p1534 p1534))))) (node (node (node (node p1534 p1534) (node p1534 p1534)) (node (node p1534 p1534) (node p1534 p1534))) p1534))) (node p1534 p1534) := by
                intro h
                obtain ⟨p1602, p1603, p1604, p1605, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn132 : ¬ c3 (node (node (node (node (node p1534 p1534) (node p1534 p1534)) v2) (node (node (node p1534 p1534) (node p1534 p1534)) (node (node (node (node (node p1534 p1534) (node p1534 p1534)) p1535) (node (node (node p1534 p1534) (node p1534 p1534)) (node (node (node (node p1534 p1534) p1536) (node (node p1534 p1534) (node (node (node p1534 p1534) (node p1534 p1534)) (node (node p1534 p1534) (node p1534 p1534))))) (node (node (node (node p1534 p1534) (node p1534 p1534)) (node (node p1534 p1534) (node p1534 p1534))) p1534)))) (node (node p1534 p1534) (node p1534 p1534))))) (node (node (node (node p1534 p1534) p1536) (node (node p1534 p1534) (node (node (node p1534 p1534) (node p1534 p1534)) (node (node p1534 p1534) (node p1534 p1534))))) (node (node (node (node p1534 p1534) (node p1534 p1534)) (node (node p1534 p1534) (node p1534 p1534))) p1534))) (node p1534 p1534) := by
                intro h
                obtain ⟨p1606, p1607, p1608, p1609, p1610, p1611, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn133 : ¬ c4 (node (node (node (node (node p1534 p1534) (node p1534 p1534)) v2) (node (node (node p1534 p1534) (node p1534 p1534)) (node (node (node (node (node p1534 p1534) (node p1534 p1534)) p1535) (node (node (node p1534 p1534) (node p1534 p1534)) (node (node (node (node p1534 p1534) p1536) (node (node p1534 p1534) (node (node (node p1534 p1534) (node p1534 p1534)) (node (node p1534 p1534) (node p1534 p1534))))) (node (node (node (node p1534 p1534) (node p1534 p1534)) (node (node p1534 p1534) (node p1534 p1534))) p1534)))) (node (node p1534 p1534) (node p1534 p1534))))) (node (node (node (node p1534 p1534) p1536) (node (node p1534 p1534) (node (node (node p1534 p1534) (node p1534 p1534)) (node (node p1534 p1534) (node p1534 p1534))))) (node (node (node (node p1534 p1534) (node p1534 p1534)) (node (node p1534 p1534) (node p1534 p1534))) p1534))) (node p1534 p1534) := by
                intro h
                obtain ⟨p1612, p1613, p1614, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn134 : ¬ c5 (node (node (node (node (node p1534 p1534) (node p1534 p1534)) v2) (node (node (node p1534 p1534) (node p1534 p1534)) (node (node (node (node (node p1534 p1534) (node p1534 p1534)) p1535) (node (node (node p1534 p1534) (node p1534 p1534)) (node (node (node (node p1534 p1534) p1536) (node (node p1534 p1534) (node (node (node p1534 p1534) (node p1534 p1534)) (node (node p1534 p1534) (node p1534 p1534))))) (node (node (node (node p1534 p1534) (node p1534 p1534)) (node (node p1534 p1534) (node p1534 p1534))) p1534)))) (node (node p1534 p1534) (node p1534 p1534))))) (node (node (node (node p1534 p1534) p1536) (node (node p1534 p1534) (node (node (node p1534 p1534) (node p1534 p1534)) (node (node p1534 p1534) (node p1534 p1534))))) (node (node (node (node p1534 p1534) (node p1534 p1534)) (node (node p1534 p1534) (node p1534 p1534))) p1534))) (node p1534 p1534) := by
                intro h
                obtain ⟨p1615, p1616, p1617, ea, eb⟩ := c5_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn135 : ¬ c6 (node (node (node (node (node p1534 p1534) (node p1534 p1534)) v2) (node (node (node p1534 p1534) (node p1534 p1534)) (node (node (node (node (node p1534 p1534) (node p1534 p1534)) p1535) (node (node (node p1534 p1534) (node p1534 p1534)) (node (node (node (node p1534 p1534) p1536) (node (node p1534 p1534) (node (node (node p1534 p1534) (node p1534 p1534)) (node (node p1534 p1534) (node p1534 p1534))))) (node (node (node (node p1534 p1534) (node p1534 p1534)) (node (node p1534 p1534) (node p1534 p1534))) p1534)))) (node (node p1534 p1534) (node p1534 p1534))))) (node (node (node (node p1534 p1534) p1536) (node (node p1534 p1534) (node (node (node p1534 p1534) (node p1534 p1534)) (node (node p1534 p1534) (node p1534 p1534))))) (node (node (node (node p1534 p1534) (node p1534 p1534)) (node (node p1534 p1534) (node p1534 p1534))) p1534))) (node p1534 p1534) := by
                intro h
                obtain ⟨p1618, p1619, p1620, ea, eb⟩ := c6_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hy136 : c7 (node (node (node (node (node p1534 p1534) (node p1534 p1534)) v2) (node (node (node p1534 p1534) (node p1534 p1534)) (node (node (node (node (node p1534 p1534) (node p1534 p1534)) p1535) (node (node (node p1534 p1534) (node p1534 p1534)) (node (node (node (node p1534 p1534) p1536) (node (node p1534 p1534) (node (node (node p1534 p1534) (node p1534 p1534)) (node (node p1534 p1534) (node p1534 p1534))))) (node (node (node (node p1534 p1534) (node p1534 p1534)) (node (node p1534 p1534) (node p1534 p1534))) p1534)))) (node (node p1534 p1534) (node p1534 p1534))))) (node (node (node (node p1534 p1534) p1536) (node (node p1534 p1534) (node (node (node p1534 p1534) (node p1534 p1534)) (node (node p1534 p1534) (node p1534 p1534))))) (node (node (node (node p1534 p1534) (node p1534 p1534)) (node (node p1534 p1534) (node p1534 p1534))) p1534))) (node p1534 p1534) := c7_intro p1534 v2 p1535 p1536 (node (node p1534 p1534) (node p1534 p1534))
              rw [op_c7 hn130 hn131 hn132 hn133 hn134 hn135 hy136]
              show (node (node (node (node (node p1534 p1534) (node p1534 p1534)) p1535) (node (node (node p1534 p1534) (node p1534 p1534)) (node (node (node (node p1534 p1534) p1536) (node (node p1534 p1534) (node (node (node p1534 p1534) (node p1534 p1534)) (node (node p1534 p1534) (node p1534 p1534))))) (node (node (node (node p1534 p1534) (node p1534 p1534)) (node (node p1534 p1534) (node p1534 p1534))) p1534)))) (node (node p1534 p1534) (node p1534 p1534))) = (node (node (node (node (node p1534 p1534) (node p1534 p1534)) p1535) (node (node (node p1534 p1534) (node p1534 p1534)) (node (node (node (node p1534 p1534) p1536) (node (node p1534 p1534) (node (node (node p1534 p1534) (node p1534 p1534)) (node (node p1534 p1534) (node p1534 p1534))))) (node (node (node (node p1534 p1534) (node p1534 p1534)) (node (node p1534 p1534) (node p1534 p1534))) p1534)))) (node (node p1534 p1534) (node p1534 p1534)))
              rfl
            · by_cases hm137 : c7 v0 v1
              · obtain ⟨p1626, p1627, p1628, p1629, p1630, ea137, eb137⟩ := c7_elim hm137
                have e137_0 : (node (node (node (node (node p1626 p1626) (node p1626 p1626)) p1627) (node (node (node p1626 p1626) (node p1626 p1626)) (node (node (node (node (node p1626 p1626) (node p1626 p1626)) p1628) (node (node (node p1626 p1626) (node p1626 p1626)) (node (node (node (node p1626 p1626) p1629) (node (node p1626 p1626) (node (node (node p1626 p1626) (node p1626 p1626)) p1630))) (node (node (node (node p1626 p1626) (node p1626 p1626)) p1630) p1626)))) p1630))) (node (node (node (node p1626 p1626) p1629) (node (node p1626 p1626) (node (node (node p1626 p1626) (node p1626 p1626)) p1630))) (node (node (node (node p1626 p1626) (node p1626 p1626)) p1630) p1626))) = v0 := by grind
                subst e137_0
                have e137_1 : (node p1626 p1626) = v1 := by grind
                subst e137_1
                rw [op_c7 hm41 hm58 hm72 hm86 hm105 hm119 hm137]
                show (node (node (node (node (node p1626 p1626) (node p1626 p1626)) p1627) (node (node (node p1626 p1626) (node p1626 p1626)) (node (node (node (node (node p1626 p1626) (node p1626 p1626)) p1628) (node (node (node p1626 p1626) (node p1626 p1626)) (node (node (node (node p1626 p1626) p1629) (node (node p1626 p1626) (node (node (node p1626 p1626) (node p1626 p1626)) p1630))) (node (node (node (node p1626 p1626) (node p1626 p1626)) p1630) p1626)))) p1630))) (node (node (node (node p1626 p1626) p1629) (node (node p1626 p1626) (node (node (node p1626 p1626) (node p1626 p1626)) p1630))) (node (node (node (node p1626 p1626) (node p1626 p1626)) p1630) p1626))) = (op (op (node (node (node (node p1626 p1626) (node p1626 p1626)) v2) (node (node (node p1626 p1626) (node p1626 p1626)) (node (node (node (node (node p1626 p1626) (node p1626 p1626)) p1627) (node (node (node p1626 p1626) (node p1626 p1626)) (node (node (node (node (node p1626 p1626) (node p1626 p1626)) p1628) (node (node (node p1626 p1626) (node p1626 p1626)) (node (node (node (node p1626 p1626) p1629) (node (node p1626 p1626) (node (node (node p1626 p1626) (node p1626 p1626)) p1630))) (node (node (node (node p1626 p1626) (node p1626 p1626)) p1630) p1626)))) p1630))) (node (node (node (node p1626 p1626) p1629) (node (node p1626 p1626) (node (node (node p1626 p1626) (node p1626 p1626)) p1630))) (node (node (node (node p1626 p1626) (node p1626 p1626)) p1630) p1626))))) (node (node (node (node (node p1626 p1626) (node p1626 p1626)) p1628) (node (node (node p1626 p1626) (node p1626 p1626)) (node (node (node (node p1626 p1626) p1629) (node (node p1626 p1626) (node (node (node p1626 p1626) (node p1626 p1626)) p1630))) (node (node (node (node p1626 p1626) (node p1626 p1626)) p1630) p1626)))) p1630)) (node p1626 p1626))
                have hn138 : ¬ c1 (node (node (node (node p1626 p1626) (node p1626 p1626)) v2) (node (node (node p1626 p1626) (node p1626 p1626)) (node (node (node (node (node p1626 p1626) (node p1626 p1626)) p1627) (node (node (node p1626 p1626) (node p1626 p1626)) (node (node (node (node (node p1626 p1626) (node p1626 p1626)) p1628) (node (node (node p1626 p1626) (node p1626 p1626)) (node (node (node (node p1626 p1626) p1629) (node (node p1626 p1626) (node (node (node p1626 p1626) (node p1626 p1626)) p1630))) (node (node (node (node p1626 p1626) (node p1626 p1626)) p1630) p1626)))) p1630))) (node (node (node (node p1626 p1626) p1629) (node (node p1626 p1626) (node (node (node p1626 p1626) (node p1626 p1626)) p1630))) (node (node (node (node p1626 p1626) (node p1626 p1626)) p1630) p1626))))) (node (node (node (node (node p1626 p1626) (node p1626 p1626)) p1628) (node (node (node p1626 p1626) (node p1626 p1626)) (node (node (node (node p1626 p1626) p1629) (node (node p1626 p1626) (node (node (node p1626 p1626) (node p1626 p1626)) p1630))) (node (node (node (node p1626 p1626) (node p1626 p1626)) p1630) p1626)))) p1630) := by
                  intro h
                  obtain ⟨p1658, p1659, p1660, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn139 : ¬ c2 (node (node (node (node p1626 p1626) (node p1626 p1626)) v2) (node (node (node p1626 p1626) (node p1626 p1626)) (node (node (node (node (node p1626 p1626) (node p1626 p1626)) p1627) (node (node (node p1626 p1626) (node p1626 p1626)) (node (node (node (node (node p1626 p1626) (node p1626 p1626)) p1628) (node (node (node p1626 p1626) (node p1626 p1626)) (node (node (node (node p1626 p1626) p1629) (node (node p1626 p1626) (node (node (node p1626 p1626) (node p1626 p1626)) p1630))) (node (node (node (node p1626 p1626) (node p1626 p1626)) p1630) p1626)))) p1630))) (node (node (node (node p1626 p1626) p1629) (node (node p1626 p1626) (node (node (node p1626 p1626) (node p1626 p1626)) p1630))) (node (node (node (node p1626 p1626) (node p1626 p1626)) p1630) p1626))))) (node (node (node (node (node p1626 p1626) (node p1626 p1626)) p1628) (node (node (node p1626 p1626) (node p1626 p1626)) (node (node (node (node p1626 p1626) p1629) (node (node p1626 p1626) (node (node (node p1626 p1626) (node p1626 p1626)) p1630))) (node (node (node (node p1626 p1626) (node p1626 p1626)) p1630) p1626)))) p1630) := by
                  intro h
                  obtain ⟨p1661, p1662, p1663, p1664, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn140 : ¬ c3 (node (node (node (node p1626 p1626) (node p1626 p1626)) v2) (node (node (node p1626 p1626) (node p1626 p1626)) (node (node (node (node (node p1626 p1626) (node p1626 p1626)) p1627) (node (node (node p1626 p1626) (node p1626 p1626)) (node (node (node (node (node p1626 p1626) (node p1626 p1626)) p1628) (node (node (node p1626 p1626) (node p1626 p1626)) (node (node (node (node p1626 p1626) p1629) (node (node p1626 p1626) (node (node (node p1626 p1626) (node p1626 p1626)) p1630))) (node (node (node (node p1626 p1626) (node p1626 p1626)) p1630) p1626)))) p1630))) (node (node (node (node p1626 p1626) p1629) (node (node p1626 p1626) (node (node (node p1626 p1626) (node p1626 p1626)) p1630))) (node (node (node (node p1626 p1626) (node p1626 p1626)) p1630) p1626))))) (node (node (node (node (node p1626 p1626) (node p1626 p1626)) p1628) (node (node (node p1626 p1626) (node p1626 p1626)) (node (node (node (node p1626 p1626) p1629) (node (node p1626 p1626) (node (node (node p1626 p1626) (node p1626 p1626)) p1630))) (node (node (node (node p1626 p1626) (node p1626 p1626)) p1630) p1626)))) p1630) := by
                  intro h
                  obtain ⟨p1665, p1666, p1667, p1668, p1669, p1670, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn141 : ¬ c4 (node (node (node (node p1626 p1626) (node p1626 p1626)) v2) (node (node (node p1626 p1626) (node p1626 p1626)) (node (node (node (node (node p1626 p1626) (node p1626 p1626)) p1627) (node (node (node p1626 p1626) (node p1626 p1626)) (node (node (node (node (node p1626 p1626) (node p1626 p1626)) p1628) (node (node (node p1626 p1626) (node p1626 p1626)) (node (node (node (node p1626 p1626) p1629) (node (node p1626 p1626) (node (node (node p1626 p1626) (node p1626 p1626)) p1630))) (node (node (node (node p1626 p1626) (node p1626 p1626)) p1630) p1626)))) p1630))) (node (node (node (node p1626 p1626) p1629) (node (node p1626 p1626) (node (node (node p1626 p1626) (node p1626 p1626)) p1630))) (node (node (node (node p1626 p1626) (node p1626 p1626)) p1630) p1626))))) (node (node (node (node (node p1626 p1626) (node p1626 p1626)) p1628) (node (node (node p1626 p1626) (node p1626 p1626)) (node (node (node (node p1626 p1626) p1629) (node (node p1626 p1626) (node (node (node p1626 p1626) (node p1626 p1626)) p1630))) (node (node (node (node p1626 p1626) (node p1626 p1626)) p1630) p1626)))) p1630) := by
                  intro h
                  obtain ⟨p1671, p1672, p1673, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn142 : ¬ c5 (node (node (node (node p1626 p1626) (node p1626 p1626)) v2) (node (node (node p1626 p1626) (node p1626 p1626)) (node (node (node (node (node p1626 p1626) (node p1626 p1626)) p1627) (node (node (node p1626 p1626) (node p1626 p1626)) (node (node (node (node (node p1626 p1626) (node p1626 p1626)) p1628) (node (node (node p1626 p1626) (node p1626 p1626)) (node (node (node (node p1626 p1626) p1629) (node (node p1626 p1626) (node (node (node p1626 p1626) (node p1626 p1626)) p1630))) (node (node (node (node p1626 p1626) (node p1626 p1626)) p1630) p1626)))) p1630))) (node (node (node (node p1626 p1626) p1629) (node (node p1626 p1626) (node (node (node p1626 p1626) (node p1626 p1626)) p1630))) (node (node (node (node p1626 p1626) (node p1626 p1626)) p1630) p1626))))) (node (node (node (node (node p1626 p1626) (node p1626 p1626)) p1628) (node (node (node p1626 p1626) (node p1626 p1626)) (node (node (node (node p1626 p1626) p1629) (node (node p1626 p1626) (node (node (node p1626 p1626) (node p1626 p1626)) p1630))) (node (node (node (node p1626 p1626) (node p1626 p1626)) p1630) p1626)))) p1630) := by
                  intro h
                  obtain ⟨p1674, p1675, p1676, ea, eb⟩ := c5_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn143 : ¬ c6 (node (node (node (node p1626 p1626) (node p1626 p1626)) v2) (node (node (node p1626 p1626) (node p1626 p1626)) (node (node (node (node (node p1626 p1626) (node p1626 p1626)) p1627) (node (node (node p1626 p1626) (node p1626 p1626)) (node (node (node (node (node p1626 p1626) (node p1626 p1626)) p1628) (node (node (node p1626 p1626) (node p1626 p1626)) (node (node (node (node p1626 p1626) p1629) (node (node p1626 p1626) (node (node (node p1626 p1626) (node p1626 p1626)) p1630))) (node (node (node (node p1626 p1626) (node p1626 p1626)) p1630) p1626)))) p1630))) (node (node (node (node p1626 p1626) p1629) (node (node p1626 p1626) (node (node (node p1626 p1626) (node p1626 p1626)) p1630))) (node (node (node (node p1626 p1626) (node p1626 p1626)) p1630) p1626))))) (node (node (node (node (node p1626 p1626) (node p1626 p1626)) p1628) (node (node (node p1626 p1626) (node p1626 p1626)) (node (node (node (node p1626 p1626) p1629) (node (node p1626 p1626) (node (node (node p1626 p1626) (node p1626 p1626)) p1630))) (node (node (node (node p1626 p1626) (node p1626 p1626)) p1630) p1626)))) p1630) := by
                  intro h
                  obtain ⟨p1677, p1678, p1679, ea, eb⟩ := c6_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn144 : ¬ c7 (node (node (node (node p1626 p1626) (node p1626 p1626)) v2) (node (node (node p1626 p1626) (node p1626 p1626)) (node (node (node (node (node p1626 p1626) (node p1626 p1626)) p1627) (node (node (node p1626 p1626) (node p1626 p1626)) (node (node (node (node (node p1626 p1626) (node p1626 p1626)) p1628) (node (node (node p1626 p1626) (node p1626 p1626)) (node (node (node (node p1626 p1626) p1629) (node (node p1626 p1626) (node (node (node p1626 p1626) (node p1626 p1626)) p1630))) (node (node (node (node p1626 p1626) (node p1626 p1626)) p1630) p1626)))) p1630))) (node (node (node (node p1626 p1626) p1629) (node (node p1626 p1626) (node (node (node p1626 p1626) (node p1626 p1626)) p1630))) (node (node (node (node p1626 p1626) (node p1626 p1626)) p1630) p1626))))) (node (node (node (node (node p1626 p1626) (node p1626 p1626)) p1628) (node (node (node p1626 p1626) (node p1626 p1626)) (node (node (node (node p1626 p1626) p1629) (node (node p1626 p1626) (node (node (node p1626 p1626) (node p1626 p1626)) p1630))) (node (node (node (node p1626 p1626) (node p1626 p1626)) p1630) p1626)))) p1630) := by
                  intro h
                  obtain ⟨p1680, p1681, p1682, p1683, p1684, ea, eb⟩ := c7_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn145 : ¬ c8 (node (node (node (node p1626 p1626) (node p1626 p1626)) v2) (node (node (node p1626 p1626) (node p1626 p1626)) (node (node (node (node (node p1626 p1626) (node p1626 p1626)) p1627) (node (node (node p1626 p1626) (node p1626 p1626)) (node (node (node (node (node p1626 p1626) (node p1626 p1626)) p1628) (node (node (node p1626 p1626) (node p1626 p1626)) (node (node (node (node p1626 p1626) p1629) (node (node p1626 p1626) (node (node (node p1626 p1626) (node p1626 p1626)) p1630))) (node (node (node (node p1626 p1626) (node p1626 p1626)) p1630) p1626)))) p1630))) (node (node (node (node p1626 p1626) p1629) (node (node p1626 p1626) (node (node (node p1626 p1626) (node p1626 p1626)) p1630))) (node (node (node (node p1626 p1626) (node p1626 p1626)) p1630) p1626))))) (node (node (node (node (node p1626 p1626) (node p1626 p1626)) p1628) (node (node (node p1626 p1626) (node p1626 p1626)) (node (node (node (node p1626 p1626) p1629) (node (node p1626 p1626) (node (node (node p1626 p1626) (node p1626 p1626)) p1630))) (node (node (node (node p1626 p1626) (node p1626 p1626)) p1630) p1626)))) p1630) := by
                  intro h
                  obtain ⟨p1685, p1686, p1687, p1688, ea, eb⟩ := c8_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn146 : ¬ c9 (node (node (node (node p1626 p1626) (node p1626 p1626)) v2) (node (node (node p1626 p1626) (node p1626 p1626)) (node (node (node (node (node p1626 p1626) (node p1626 p1626)) p1627) (node (node (node p1626 p1626) (node p1626 p1626)) (node (node (node (node (node p1626 p1626) (node p1626 p1626)) p1628) (node (node (node p1626 p1626) (node p1626 p1626)) (node (node (node (node p1626 p1626) p1629) (node (node p1626 p1626) (node (node (node p1626 p1626) (node p1626 p1626)) p1630))) (node (node (node (node p1626 p1626) (node p1626 p1626)) p1630) p1626)))) p1630))) (node (node (node (node p1626 p1626) p1629) (node (node p1626 p1626) (node (node (node p1626 p1626) (node p1626 p1626)) p1630))) (node (node (node (node p1626 p1626) (node p1626 p1626)) p1630) p1626))))) (node (node (node (node (node p1626 p1626) (node p1626 p1626)) p1628) (node (node (node p1626 p1626) (node p1626 p1626)) (node (node (node (node p1626 p1626) p1629) (node (node p1626 p1626) (node (node (node p1626 p1626) (node p1626 p1626)) p1630))) (node (node (node (node p1626 p1626) (node p1626 p1626)) p1630) p1626)))) p1630) := by
                  intro h
                  obtain ⟨p1689, p1690, p1691, p1692, p1693, ea, eb⟩ := c9_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn147 : ¬ c10 (node (node (node (node p1626 p1626) (node p1626 p1626)) v2) (node (node (node p1626 p1626) (node p1626 p1626)) (node (node (node (node (node p1626 p1626) (node p1626 p1626)) p1627) (node (node (node p1626 p1626) (node p1626 p1626)) (node (node (node (node (node p1626 p1626) (node p1626 p1626)) p1628) (node (node (node p1626 p1626) (node p1626 p1626)) (node (node (node (node p1626 p1626) p1629) (node (node p1626 p1626) (node (node (node p1626 p1626) (node p1626 p1626)) p1630))) (node (node (node (node p1626 p1626) (node p1626 p1626)) p1630) p1626)))) p1630))) (node (node (node (node p1626 p1626) p1629) (node (node p1626 p1626) (node (node (node p1626 p1626) (node p1626 p1626)) p1630))) (node (node (node (node p1626 p1626) (node p1626 p1626)) p1630) p1626))))) (node (node (node (node (node p1626 p1626) (node p1626 p1626)) p1628) (node (node (node p1626 p1626) (node p1626 p1626)) (node (node (node (node p1626 p1626) p1629) (node (node p1626 p1626) (node (node (node p1626 p1626) (node p1626 p1626)) p1630))) (node (node (node (node p1626 p1626) (node p1626 p1626)) p1630) p1626)))) p1630) := by
                  intro h
                  obtain ⟨p1694, p1695, p1696, p1697, ea, eb⟩ := c10_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                rw [op_free hn138 hn139 hn140 hn141 hn142 hn143 hn144 hn145 hn146 hn147]
                show (node (node (node (node (node p1626 p1626) (node p1626 p1626)) p1627) (node (node (node p1626 p1626) (node p1626 p1626)) (node (node (node (node (node p1626 p1626) (node p1626 p1626)) p1628) (node (node (node p1626 p1626) (node p1626 p1626)) (node (node (node (node p1626 p1626) p1629) (node (node p1626 p1626) (node (node (node p1626 p1626) (node p1626 p1626)) p1630))) (node (node (node (node p1626 p1626) (node p1626 p1626)) p1630) p1626)))) p1630))) (node (node (node (node p1626 p1626) p1629) (node (node p1626 p1626) (node (node (node p1626 p1626) (node p1626 p1626)) p1630))) (node (node (node (node p1626 p1626) (node p1626 p1626)) p1630) p1626))) = (op (node (node (node (node (node p1626 p1626) (node p1626 p1626)) v2) (node (node (node p1626 p1626) (node p1626 p1626)) (node (node (node (node (node p1626 p1626) (node p1626 p1626)) p1627) (node (node (node p1626 p1626) (node p1626 p1626)) (node (node (node (node (node p1626 p1626) (node p1626 p1626)) p1628) (node (node (node p1626 p1626) (node p1626 p1626)) (node (node (node (node p1626 p1626) p1629) (node (node p1626 p1626) (node (node (node p1626 p1626) (node p1626 p1626)) p1630))) (node (node (node (node p1626 p1626) (node p1626 p1626)) p1630) p1626)))) p1630))) (node (node (node (node p1626 p1626) p1629) (node (node p1626 p1626) (node (node (node p1626 p1626) (node p1626 p1626)) p1630))) (node (node (node (node p1626 p1626) (node p1626 p1626)) p1630) p1626))))) (node (node (node (node (node p1626 p1626) (node p1626 p1626)) p1628) (node (node (node p1626 p1626) (node p1626 p1626)) (node (node (node (node p1626 p1626) p1629) (node (node p1626 p1626) (node (node (node p1626 p1626) (node p1626 p1626)) p1630))) (node (node (node (node p1626 p1626) (node p1626 p1626)) p1630) p1626)))) p1630)) (node p1626 p1626))
                have hn148 : ¬ c1 (node (node (node (node (node p1626 p1626) (node p1626 p1626)) v2) (node (node (node p1626 p1626) (node p1626 p1626)) (node (node (node (node (node p1626 p1626) (node p1626 p1626)) p1627) (node (node (node p1626 p1626) (node p1626 p1626)) (node (node (node (node (node p1626 p1626) (node p1626 p1626)) p1628) (node (node (node p1626 p1626) (node p1626 p1626)) (node (node (node (node p1626 p1626) p1629) (node (node p1626 p1626) (node (node (node p1626 p1626) (node p1626 p1626)) p1630))) (node (node (node (node p1626 p1626) (node p1626 p1626)) p1630) p1626)))) p1630))) (node (node (node (node p1626 p1626) p1629) (node (node p1626 p1626) (node (node (node p1626 p1626) (node p1626 p1626)) p1630))) (node (node (node (node p1626 p1626) (node p1626 p1626)) p1630) p1626))))) (node (node (node (node (node p1626 p1626) (node p1626 p1626)) p1628) (node (node (node p1626 p1626) (node p1626 p1626)) (node (node (node (node p1626 p1626) p1629) (node (node p1626 p1626) (node (node (node p1626 p1626) (node p1626 p1626)) p1630))) (node (node (node (node p1626 p1626) (node p1626 p1626)) p1630) p1626)))) p1630)) (node p1626 p1626) := by
                  intro h
                  obtain ⟨p1698, p1699, p1700, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn149 : ¬ c2 (node (node (node (node (node p1626 p1626) (node p1626 p1626)) v2) (node (node (node p1626 p1626) (node p1626 p1626)) (node (node (node (node (node p1626 p1626) (node p1626 p1626)) p1627) (node (node (node p1626 p1626) (node p1626 p1626)) (node (node (node (node (node p1626 p1626) (node p1626 p1626)) p1628) (node (node (node p1626 p1626) (node p1626 p1626)) (node (node (node (node p1626 p1626) p1629) (node (node p1626 p1626) (node (node (node p1626 p1626) (node p1626 p1626)) p1630))) (node (node (node (node p1626 p1626) (node p1626 p1626)) p1630) p1626)))) p1630))) (node (node (node (node p1626 p1626) p1629) (node (node p1626 p1626) (node (node (node p1626 p1626) (node p1626 p1626)) p1630))) (node (node (node (node p1626 p1626) (node p1626 p1626)) p1630) p1626))))) (node (node (node (node (node p1626 p1626) (node p1626 p1626)) p1628) (node (node (node p1626 p1626) (node p1626 p1626)) (node (node (node (node p1626 p1626) p1629) (node (node p1626 p1626) (node (node (node p1626 p1626) (node p1626 p1626)) p1630))) (node (node (node (node p1626 p1626) (node p1626 p1626)) p1630) p1626)))) p1630)) (node p1626 p1626) := by
                  intro h
                  obtain ⟨p1701, p1702, p1703, p1704, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hy150 : c3 (node (node (node (node (node p1626 p1626) (node p1626 p1626)) v2) (node (node (node p1626 p1626) (node p1626 p1626)) (node (node (node (node (node p1626 p1626) (node p1626 p1626)) p1627) (node (node (node p1626 p1626) (node p1626 p1626)) (node (node (node (node (node p1626 p1626) (node p1626 p1626)) p1628) (node (node (node p1626 p1626) (node p1626 p1626)) (node (node (node (node p1626 p1626) p1629) (node (node p1626 p1626) (node (node (node p1626 p1626) (node p1626 p1626)) p1630))) (node (node (node (node p1626 p1626) (node p1626 p1626)) p1630) p1626)))) p1630))) (node (node (node (node p1626 p1626) p1629) (node (node p1626 p1626) (node (node (node p1626 p1626) (node p1626 p1626)) p1630))) (node (node (node (node p1626 p1626) (node p1626 p1626)) p1630) p1626))))) (node (node (node (node (node p1626 p1626) (node p1626 p1626)) p1628) (node (node (node p1626 p1626) (node p1626 p1626)) (node (node (node (node p1626 p1626) p1629) (node (node p1626 p1626) (node (node (node p1626 p1626) (node p1626 p1626)) p1630))) (node (node (node (node p1626 p1626) (node p1626 p1626)) p1630) p1626)))) p1630)) (node p1626 p1626) := c3_intro (node p1626 p1626) v2 p1627 p1628 (node (node (node (node p1626 p1626) p1629) (node (node p1626 p1626) (node (node (node p1626 p1626) (node p1626 p1626)) p1630))) (node (node (node (node p1626 p1626) (node p1626 p1626)) p1630) p1626)) p1630
                rw [op_c3 hn148 hn149 hy150]
                show (node (node (node (node (node p1626 p1626) (node p1626 p1626)) p1627) (node (node (node p1626 p1626) (node p1626 p1626)) (node (node (node (node (node p1626 p1626) (node p1626 p1626)) p1628) (node (node (node p1626 p1626) (node p1626 p1626)) (node (node (node (node p1626 p1626) p1629) (node (node p1626 p1626) (node (node (node p1626 p1626) (node p1626 p1626)) p1630))) (node (node (node (node p1626 p1626) (node p1626 p1626)) p1630) p1626)))) p1630))) (node (node (node (node p1626 p1626) p1629) (node (node p1626 p1626) (node (node (node p1626 p1626) (node p1626 p1626)) p1630))) (node (node (node (node p1626 p1626) (node p1626 p1626)) p1630) p1626))) = (node (node (node (node (node p1626 p1626) (node p1626 p1626)) p1627) (node (node (node p1626 p1626) (node p1626 p1626)) (node (node (node (node (node p1626 p1626) (node p1626 p1626)) p1628) (node (node (node p1626 p1626) (node p1626 p1626)) (node (node (node (node p1626 p1626) p1629) (node (node p1626 p1626) (node (node (node p1626 p1626) (node p1626 p1626)) p1630))) (node (node (node (node p1626 p1626) (node p1626 p1626)) p1630) p1626)))) p1630))) (node (node (node (node p1626 p1626) p1629) (node (node p1626 p1626) (node (node (node p1626 p1626) (node p1626 p1626)) p1630))) (node (node (node (node p1626 p1626) (node p1626 p1626)) p1630) p1626)))
                rfl
              · by_cases hm151 : c8 v0 v1
                · obtain ⟨p1711, p1712, p1713, p1714, ea151, eb151⟩ := c8_elim hm151
                  have e151_0 : (node (node (node (node (node p1711 p1711) (node p1711 p1711)) p1712) (node (node (node p1711 p1711) (node p1711 p1711)) (node (node (node (node p1711 p1711) p1713) (node (node p1711 p1711) (node (node (node p1711 p1711) (node p1711 p1711)) (node (node (node (node (node p1711 p1711) (node p1711 p1711)) p1714) (node (node (node p1711 p1711) (node p1711 p1711)) p1711)) (node p1711 (node p1711 p1711)))))) (node (node (node (node p1711 p1711) (node p1711 p1711)) (node (node (node (node (node p1711 p1711) (node p1711 p1711)) p1714) (node (node (node p1711 p1711) (node p1711 p1711)) p1711)) (node p1711 (node p1711 p1711)))) p1711)))) (node (node (node (node (node p1711 p1711) (node p1711 p1711)) p1714) (node (node (node p1711 p1711) (node p1711 p1711)) p1711)) (node p1711 (node p1711 p1711)))) = v0 := by grind
                  subst e151_0
                  have e151_1 : (node p1711 p1711) = v1 := by grind
                  subst e151_1
                  rw [op_c8 hm41 hm58 hm72 hm86 hm105 hm119 hm137 hm151]
                  show (node (node (node (node (node p1711 p1711) (node p1711 p1711)) p1712) (node (node (node p1711 p1711) (node p1711 p1711)) (node (node (node (node p1711 p1711) p1713) (node (node p1711 p1711) (node (node (node p1711 p1711) (node p1711 p1711)) (node (node (node (node (node p1711 p1711) (node p1711 p1711)) p1714) (node (node (node p1711 p1711) (node p1711 p1711)) p1711)) (node p1711 (node p1711 p1711)))))) (node (node (node (node p1711 p1711) (node p1711 p1711)) (node (node (node (node (node p1711 p1711) (node p1711 p1711)) p1714) (node (node (node p1711 p1711) (node p1711 p1711)) p1711)) (node p1711 (node p1711 p1711)))) p1711)))) (node (node (node (node (node p1711 p1711) (node p1711 p1711)) p1714) (node (node (node p1711 p1711) (node p1711 p1711)) p1711)) (node p1711 (node p1711 p1711)))) = (op (op (node (node (node (node p1711 p1711) (node p1711 p1711)) v2) (node (node (node p1711 p1711) (node p1711 p1711)) (node (node (node (node (node p1711 p1711) (node p1711 p1711)) p1712) (node (node (node p1711 p1711) (node p1711 p1711)) (node (node (node (node p1711 p1711) p1713) (node (node p1711 p1711) (node (node (node p1711 p1711) (node p1711 p1711)) (node (node (node (node (node p1711 p1711) (node p1711 p1711)) p1714) (node (node (node p1711 p1711) (node p1711 p1711)) p1711)) (node p1711 (node p1711 p1711)))))) (node (node (node (node p1711 p1711) (node p1711 p1711)) (node (node (node (node (node p1711 p1711) (node p1711 p1711)) p1714) (node (node (node p1711 p1711) (node p1711 p1711)) p1711)) (node p1711 (node p1711 p1711)))) p1711)))) (node (node (node (node (node p1711 p1711) (node p1711 p1711)) p1714) (node (node (node p1711 p1711) (node p1711 p1711)) p1711)) (node p1711 (node p1711 p1711)))))) (node (node (node (node p1711 p1711) p1713) (node (node p1711 p1711) (node (node (node p1711 p1711) (node p1711 p1711)) (node (node (node (node (node p1711 p1711) (node p1711 p1711)) p1714) (node (node (node p1711 p1711) (node p1711 p1711)) p1711)) (node p1711 (node p1711 p1711)))))) (node (node (node (node p1711 p1711) (node p1711 p1711)) (node (node (node (node (node p1711 p1711) (node p1711 p1711)) p1714) (node (node (node p1711 p1711) (node p1711 p1711)) p1711)) (node p1711 (node p1711 p1711)))) p1711))) (node p1711 p1711))
                  have hn152 : ¬ c1 (node (node (node (node p1711 p1711) (node p1711 p1711)) v2) (node (node (node p1711 p1711) (node p1711 p1711)) (node (node (node (node (node p1711 p1711) (node p1711 p1711)) p1712) (node (node (node p1711 p1711) (node p1711 p1711)) (node (node (node (node p1711 p1711) p1713) (node (node p1711 p1711) (node (node (node p1711 p1711) (node p1711 p1711)) (node (node (node (node (node p1711 p1711) (node p1711 p1711)) p1714) (node (node (node p1711 p1711) (node p1711 p1711)) p1711)) (node p1711 (node p1711 p1711)))))) (node (node (node (node p1711 p1711) (node p1711 p1711)) (node (node (node (node (node p1711 p1711) (node p1711 p1711)) p1714) (node (node (node p1711 p1711) (node p1711 p1711)) p1711)) (node p1711 (node p1711 p1711)))) p1711)))) (node (node (node (node (node p1711 p1711) (node p1711 p1711)) p1714) (node (node (node p1711 p1711) (node p1711 p1711)) p1711)) (node p1711 (node p1711 p1711)))))) (node (node (node (node p1711 p1711) p1713) (node (node p1711 p1711) (node (node (node p1711 p1711) (node p1711 p1711)) (node (node (node (node (node p1711 p1711) (node p1711 p1711)) p1714) (node (node (node p1711 p1711) (node p1711 p1711)) p1711)) (node p1711 (node p1711 p1711)))))) (node (node (node (node p1711 p1711) (node p1711 p1711)) (node (node (node (node (node p1711 p1711) (node p1711 p1711)) p1714) (node (node (node p1711 p1711) (node p1711 p1711)) p1711)) (node p1711 (node p1711 p1711)))) p1711)) := by
                    intro h
                    obtain ⟨p1746, p1747, p1748, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn153 : ¬ c2 (node (node (node (node p1711 p1711) (node p1711 p1711)) v2) (node (node (node p1711 p1711) (node p1711 p1711)) (node (node (node (node (node p1711 p1711) (node p1711 p1711)) p1712) (node (node (node p1711 p1711) (node p1711 p1711)) (node (node (node (node p1711 p1711) p1713) (node (node p1711 p1711) (node (node (node p1711 p1711) (node p1711 p1711)) (node (node (node (node (node p1711 p1711) (node p1711 p1711)) p1714) (node (node (node p1711 p1711) (node p1711 p1711)) p1711)) (node p1711 (node p1711 p1711)))))) (node (node (node (node p1711 p1711) (node p1711 p1711)) (node (node (node (node (node p1711 p1711) (node p1711 p1711)) p1714) (node (node (node p1711 p1711) (node p1711 p1711)) p1711)) (node p1711 (node p1711 p1711)))) p1711)))) (node (node (node (node (node p1711 p1711) (node p1711 p1711)) p1714) (node (node (node p1711 p1711) (node p1711 p1711)) p1711)) (node p1711 (node p1711 p1711)))))) (node (node (node (node p1711 p1711) p1713) (node (node p1711 p1711) (node (node (node p1711 p1711) (node p1711 p1711)) (node (node (node (node (node p1711 p1711) (node p1711 p1711)) p1714) (node (node (node p1711 p1711) (node p1711 p1711)) p1711)) (node p1711 (node p1711 p1711)))))) (node (node (node (node p1711 p1711) (node p1711 p1711)) (node (node (node (node (node p1711 p1711) (node p1711 p1711)) p1714) (node (node (node p1711 p1711) (node p1711 p1711)) p1711)) (node p1711 (node p1711 p1711)))) p1711)) := by
                    intro h
                    obtain ⟨p1749, p1750, p1751, p1752, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn154 : ¬ c3 (node (node (node (node p1711 p1711) (node p1711 p1711)) v2) (node (node (node p1711 p1711) (node p1711 p1711)) (node (node (node (node (node p1711 p1711) (node p1711 p1711)) p1712) (node (node (node p1711 p1711) (node p1711 p1711)) (node (node (node (node p1711 p1711) p1713) (node (node p1711 p1711) (node (node (node p1711 p1711) (node p1711 p1711)) (node (node (node (node (node p1711 p1711) (node p1711 p1711)) p1714) (node (node (node p1711 p1711) (node p1711 p1711)) p1711)) (node p1711 (node p1711 p1711)))))) (node (node (node (node p1711 p1711) (node p1711 p1711)) (node (node (node (node (node p1711 p1711) (node p1711 p1711)) p1714) (node (node (node p1711 p1711) (node p1711 p1711)) p1711)) (node p1711 (node p1711 p1711)))) p1711)))) (node (node (node (node (node p1711 p1711) (node p1711 p1711)) p1714) (node (node (node p1711 p1711) (node p1711 p1711)) p1711)) (node p1711 (node p1711 p1711)))))) (node (node (node (node p1711 p1711) p1713) (node (node p1711 p1711) (node (node (node p1711 p1711) (node p1711 p1711)) (node (node (node (node (node p1711 p1711) (node p1711 p1711)) p1714) (node (node (node p1711 p1711) (node p1711 p1711)) p1711)) (node p1711 (node p1711 p1711)))))) (node (node (node (node p1711 p1711) (node p1711 p1711)) (node (node (node (node (node p1711 p1711) (node p1711 p1711)) p1714) (node (node (node p1711 p1711) (node p1711 p1711)) p1711)) (node p1711 (node p1711 p1711)))) p1711)) := by
                    intro h
                    obtain ⟨p1753, p1754, p1755, p1756, p1757, p1758, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn155 : ¬ c4 (node (node (node (node p1711 p1711) (node p1711 p1711)) v2) (node (node (node p1711 p1711) (node p1711 p1711)) (node (node (node (node (node p1711 p1711) (node p1711 p1711)) p1712) (node (node (node p1711 p1711) (node p1711 p1711)) (node (node (node (node p1711 p1711) p1713) (node (node p1711 p1711) (node (node (node p1711 p1711) (node p1711 p1711)) (node (node (node (node (node p1711 p1711) (node p1711 p1711)) p1714) (node (node (node p1711 p1711) (node p1711 p1711)) p1711)) (node p1711 (node p1711 p1711)))))) (node (node (node (node p1711 p1711) (node p1711 p1711)) (node (node (node (node (node p1711 p1711) (node p1711 p1711)) p1714) (node (node (node p1711 p1711) (node p1711 p1711)) p1711)) (node p1711 (node p1711 p1711)))) p1711)))) (node (node (node (node (node p1711 p1711) (node p1711 p1711)) p1714) (node (node (node p1711 p1711) (node p1711 p1711)) p1711)) (node p1711 (node p1711 p1711)))))) (node (node (node (node p1711 p1711) p1713) (node (node p1711 p1711) (node (node (node p1711 p1711) (node p1711 p1711)) (node (node (node (node (node p1711 p1711) (node p1711 p1711)) p1714) (node (node (node p1711 p1711) (node p1711 p1711)) p1711)) (node p1711 (node p1711 p1711)))))) (node (node (node (node p1711 p1711) (node p1711 p1711)) (node (node (node (node (node p1711 p1711) (node p1711 p1711)) p1714) (node (node (node p1711 p1711) (node p1711 p1711)) p1711)) (node p1711 (node p1711 p1711)))) p1711)) := by
                    intro h
                    obtain ⟨p1759, p1760, p1761, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn156 : ¬ c5 (node (node (node (node p1711 p1711) (node p1711 p1711)) v2) (node (node (node p1711 p1711) (node p1711 p1711)) (node (node (node (node (node p1711 p1711) (node p1711 p1711)) p1712) (node (node (node p1711 p1711) (node p1711 p1711)) (node (node (node (node p1711 p1711) p1713) (node (node p1711 p1711) (node (node (node p1711 p1711) (node p1711 p1711)) (node (node (node (node (node p1711 p1711) (node p1711 p1711)) p1714) (node (node (node p1711 p1711) (node p1711 p1711)) p1711)) (node p1711 (node p1711 p1711)))))) (node (node (node (node p1711 p1711) (node p1711 p1711)) (node (node (node (node (node p1711 p1711) (node p1711 p1711)) p1714) (node (node (node p1711 p1711) (node p1711 p1711)) p1711)) (node p1711 (node p1711 p1711)))) p1711)))) (node (node (node (node (node p1711 p1711) (node p1711 p1711)) p1714) (node (node (node p1711 p1711) (node p1711 p1711)) p1711)) (node p1711 (node p1711 p1711)))))) (node (node (node (node p1711 p1711) p1713) (node (node p1711 p1711) (node (node (node p1711 p1711) (node p1711 p1711)) (node (node (node (node (node p1711 p1711) (node p1711 p1711)) p1714) (node (node (node p1711 p1711) (node p1711 p1711)) p1711)) (node p1711 (node p1711 p1711)))))) (node (node (node (node p1711 p1711) (node p1711 p1711)) (node (node (node (node (node p1711 p1711) (node p1711 p1711)) p1714) (node (node (node p1711 p1711) (node p1711 p1711)) p1711)) (node p1711 (node p1711 p1711)))) p1711)) := by
                    intro h
                    obtain ⟨p1762, p1763, p1764, ea, eb⟩ := c5_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn157 : ¬ c6 (node (node (node (node p1711 p1711) (node p1711 p1711)) v2) (node (node (node p1711 p1711) (node p1711 p1711)) (node (node (node (node (node p1711 p1711) (node p1711 p1711)) p1712) (node (node (node p1711 p1711) (node p1711 p1711)) (node (node (node (node p1711 p1711) p1713) (node (node p1711 p1711) (node (node (node p1711 p1711) (node p1711 p1711)) (node (node (node (node (node p1711 p1711) (node p1711 p1711)) p1714) (node (node (node p1711 p1711) (node p1711 p1711)) p1711)) (node p1711 (node p1711 p1711)))))) (node (node (node (node p1711 p1711) (node p1711 p1711)) (node (node (node (node (node p1711 p1711) (node p1711 p1711)) p1714) (node (node (node p1711 p1711) (node p1711 p1711)) p1711)) (node p1711 (node p1711 p1711)))) p1711)))) (node (node (node (node (node p1711 p1711) (node p1711 p1711)) p1714) (node (node (node p1711 p1711) (node p1711 p1711)) p1711)) (node p1711 (node p1711 p1711)))))) (node (node (node (node p1711 p1711) p1713) (node (node p1711 p1711) (node (node (node p1711 p1711) (node p1711 p1711)) (node (node (node (node (node p1711 p1711) (node p1711 p1711)) p1714) (node (node (node p1711 p1711) (node p1711 p1711)) p1711)) (node p1711 (node p1711 p1711)))))) (node (node (node (node p1711 p1711) (node p1711 p1711)) (node (node (node (node (node p1711 p1711) (node p1711 p1711)) p1714) (node (node (node p1711 p1711) (node p1711 p1711)) p1711)) (node p1711 (node p1711 p1711)))) p1711)) := by
                    intro h
                    obtain ⟨p1765, p1766, p1767, ea, eb⟩ := c6_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn158 : ¬ c7 (node (node (node (node p1711 p1711) (node p1711 p1711)) v2) (node (node (node p1711 p1711) (node p1711 p1711)) (node (node (node (node (node p1711 p1711) (node p1711 p1711)) p1712) (node (node (node p1711 p1711) (node p1711 p1711)) (node (node (node (node p1711 p1711) p1713) (node (node p1711 p1711) (node (node (node p1711 p1711) (node p1711 p1711)) (node (node (node (node (node p1711 p1711) (node p1711 p1711)) p1714) (node (node (node p1711 p1711) (node p1711 p1711)) p1711)) (node p1711 (node p1711 p1711)))))) (node (node (node (node p1711 p1711) (node p1711 p1711)) (node (node (node (node (node p1711 p1711) (node p1711 p1711)) p1714) (node (node (node p1711 p1711) (node p1711 p1711)) p1711)) (node p1711 (node p1711 p1711)))) p1711)))) (node (node (node (node (node p1711 p1711) (node p1711 p1711)) p1714) (node (node (node p1711 p1711) (node p1711 p1711)) p1711)) (node p1711 (node p1711 p1711)))))) (node (node (node (node p1711 p1711) p1713) (node (node p1711 p1711) (node (node (node p1711 p1711) (node p1711 p1711)) (node (node (node (node (node p1711 p1711) (node p1711 p1711)) p1714) (node (node (node p1711 p1711) (node p1711 p1711)) p1711)) (node p1711 (node p1711 p1711)))))) (node (node (node (node p1711 p1711) (node p1711 p1711)) (node (node (node (node (node p1711 p1711) (node p1711 p1711)) p1714) (node (node (node p1711 p1711) (node p1711 p1711)) p1711)) (node p1711 (node p1711 p1711)))) p1711)) := by
                    intro h
                    obtain ⟨p1768, p1769, p1770, p1771, p1772, ea, eb⟩ := c7_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn159 : ¬ c8 (node (node (node (node p1711 p1711) (node p1711 p1711)) v2) (node (node (node p1711 p1711) (node p1711 p1711)) (node (node (node (node (node p1711 p1711) (node p1711 p1711)) p1712) (node (node (node p1711 p1711) (node p1711 p1711)) (node (node (node (node p1711 p1711) p1713) (node (node p1711 p1711) (node (node (node p1711 p1711) (node p1711 p1711)) (node (node (node (node (node p1711 p1711) (node p1711 p1711)) p1714) (node (node (node p1711 p1711) (node p1711 p1711)) p1711)) (node p1711 (node p1711 p1711)))))) (node (node (node (node p1711 p1711) (node p1711 p1711)) (node (node (node (node (node p1711 p1711) (node p1711 p1711)) p1714) (node (node (node p1711 p1711) (node p1711 p1711)) p1711)) (node p1711 (node p1711 p1711)))) p1711)))) (node (node (node (node (node p1711 p1711) (node p1711 p1711)) p1714) (node (node (node p1711 p1711) (node p1711 p1711)) p1711)) (node p1711 (node p1711 p1711)))))) (node (node (node (node p1711 p1711) p1713) (node (node p1711 p1711) (node (node (node p1711 p1711) (node p1711 p1711)) (node (node (node (node (node p1711 p1711) (node p1711 p1711)) p1714) (node (node (node p1711 p1711) (node p1711 p1711)) p1711)) (node p1711 (node p1711 p1711)))))) (node (node (node (node p1711 p1711) (node p1711 p1711)) (node (node (node (node (node p1711 p1711) (node p1711 p1711)) p1714) (node (node (node p1711 p1711) (node p1711 p1711)) p1711)) (node p1711 (node p1711 p1711)))) p1711)) := by
                    intro h
                    obtain ⟨p1773, p1774, p1775, p1776, ea, eb⟩ := c8_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn160 : ¬ c9 (node (node (node (node p1711 p1711) (node p1711 p1711)) v2) (node (node (node p1711 p1711) (node p1711 p1711)) (node (node (node (node (node p1711 p1711) (node p1711 p1711)) p1712) (node (node (node p1711 p1711) (node p1711 p1711)) (node (node (node (node p1711 p1711) p1713) (node (node p1711 p1711) (node (node (node p1711 p1711) (node p1711 p1711)) (node (node (node (node (node p1711 p1711) (node p1711 p1711)) p1714) (node (node (node p1711 p1711) (node p1711 p1711)) p1711)) (node p1711 (node p1711 p1711)))))) (node (node (node (node p1711 p1711) (node p1711 p1711)) (node (node (node (node (node p1711 p1711) (node p1711 p1711)) p1714) (node (node (node p1711 p1711) (node p1711 p1711)) p1711)) (node p1711 (node p1711 p1711)))) p1711)))) (node (node (node (node (node p1711 p1711) (node p1711 p1711)) p1714) (node (node (node p1711 p1711) (node p1711 p1711)) p1711)) (node p1711 (node p1711 p1711)))))) (node (node (node (node p1711 p1711) p1713) (node (node p1711 p1711) (node (node (node p1711 p1711) (node p1711 p1711)) (node (node (node (node (node p1711 p1711) (node p1711 p1711)) p1714) (node (node (node p1711 p1711) (node p1711 p1711)) p1711)) (node p1711 (node p1711 p1711)))))) (node (node (node (node p1711 p1711) (node p1711 p1711)) (node (node (node (node (node p1711 p1711) (node p1711 p1711)) p1714) (node (node (node p1711 p1711) (node p1711 p1711)) p1711)) (node p1711 (node p1711 p1711)))) p1711)) := by
                    intro h
                    obtain ⟨p1777, p1778, p1779, p1780, p1781, ea, eb⟩ := c9_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn161 : ¬ c10 (node (node (node (node p1711 p1711) (node p1711 p1711)) v2) (node (node (node p1711 p1711) (node p1711 p1711)) (node (node (node (node (node p1711 p1711) (node p1711 p1711)) p1712) (node (node (node p1711 p1711) (node p1711 p1711)) (node (node (node (node p1711 p1711) p1713) (node (node p1711 p1711) (node (node (node p1711 p1711) (node p1711 p1711)) (node (node (node (node (node p1711 p1711) (node p1711 p1711)) p1714) (node (node (node p1711 p1711) (node p1711 p1711)) p1711)) (node p1711 (node p1711 p1711)))))) (node (node (node (node p1711 p1711) (node p1711 p1711)) (node (node (node (node (node p1711 p1711) (node p1711 p1711)) p1714) (node (node (node p1711 p1711) (node p1711 p1711)) p1711)) (node p1711 (node p1711 p1711)))) p1711)))) (node (node (node (node (node p1711 p1711) (node p1711 p1711)) p1714) (node (node (node p1711 p1711) (node p1711 p1711)) p1711)) (node p1711 (node p1711 p1711)))))) (node (node (node (node p1711 p1711) p1713) (node (node p1711 p1711) (node (node (node p1711 p1711) (node p1711 p1711)) (node (node (node (node (node p1711 p1711) (node p1711 p1711)) p1714) (node (node (node p1711 p1711) (node p1711 p1711)) p1711)) (node p1711 (node p1711 p1711)))))) (node (node (node (node p1711 p1711) (node p1711 p1711)) (node (node (node (node (node p1711 p1711) (node p1711 p1711)) p1714) (node (node (node p1711 p1711) (node p1711 p1711)) p1711)) (node p1711 (node p1711 p1711)))) p1711)) := by
                    intro h
                    obtain ⟨p1782, p1783, p1784, p1785, ea, eb⟩ := c10_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  rw [op_free hn152 hn153 hn154 hn155 hn156 hn157 hn158 hn159 hn160 hn161]
                  show (node (node (node (node (node p1711 p1711) (node p1711 p1711)) p1712) (node (node (node p1711 p1711) (node p1711 p1711)) (node (node (node (node p1711 p1711) p1713) (node (node p1711 p1711) (node (node (node p1711 p1711) (node p1711 p1711)) (node (node (node (node (node p1711 p1711) (node p1711 p1711)) p1714) (node (node (node p1711 p1711) (node p1711 p1711)) p1711)) (node p1711 (node p1711 p1711)))))) (node (node (node (node p1711 p1711) (node p1711 p1711)) (node (node (node (node (node p1711 p1711) (node p1711 p1711)) p1714) (node (node (node p1711 p1711) (node p1711 p1711)) p1711)) (node p1711 (node p1711 p1711)))) p1711)))) (node (node (node (node (node p1711 p1711) (node p1711 p1711)) p1714) (node (node (node p1711 p1711) (node p1711 p1711)) p1711)) (node p1711 (node p1711 p1711)))) = (op (node (node (node (node (node p1711 p1711) (node p1711 p1711)) v2) (node (node (node p1711 p1711) (node p1711 p1711)) (node (node (node (node (node p1711 p1711) (node p1711 p1711)) p1712) (node (node (node p1711 p1711) (node p1711 p1711)) (node (node (node (node p1711 p1711) p1713) (node (node p1711 p1711) (node (node (node p1711 p1711) (node p1711 p1711)) (node (node (node (node (node p1711 p1711) (node p1711 p1711)) p1714) (node (node (node p1711 p1711) (node p1711 p1711)) p1711)) (node p1711 (node p1711 p1711)))))) (node (node (node (node p1711 p1711) (node p1711 p1711)) (node (node (node (node (node p1711 p1711) (node p1711 p1711)) p1714) (node (node (node p1711 p1711) (node p1711 p1711)) p1711)) (node p1711 (node p1711 p1711)))) p1711)))) (node (node (node (node (node p1711 p1711) (node p1711 p1711)) p1714) (node (node (node p1711 p1711) (node p1711 p1711)) p1711)) (node p1711 (node p1711 p1711)))))) (node (node (node (node p1711 p1711) p1713) (node (node p1711 p1711) (node (node (node p1711 p1711) (node p1711 p1711)) (node (node (node (node (node p1711 p1711) (node p1711 p1711)) p1714) (node (node (node p1711 p1711) (node p1711 p1711)) p1711)) (node p1711 (node p1711 p1711)))))) (node (node (node (node p1711 p1711) (node p1711 p1711)) (node (node (node (node (node p1711 p1711) (node p1711 p1711)) p1714) (node (node (node p1711 p1711) (node p1711 p1711)) p1711)) (node p1711 (node p1711 p1711)))) p1711))) (node p1711 p1711))
                  have hn162 : ¬ c1 (node (node (node (node (node p1711 p1711) (node p1711 p1711)) v2) (node (node (node p1711 p1711) (node p1711 p1711)) (node (node (node (node (node p1711 p1711) (node p1711 p1711)) p1712) (node (node (node p1711 p1711) (node p1711 p1711)) (node (node (node (node p1711 p1711) p1713) (node (node p1711 p1711) (node (node (node p1711 p1711) (node p1711 p1711)) (node (node (node (node (node p1711 p1711) (node p1711 p1711)) p1714) (node (node (node p1711 p1711) (node p1711 p1711)) p1711)) (node p1711 (node p1711 p1711)))))) (node (node (node (node p1711 p1711) (node p1711 p1711)) (node (node (node (node (node p1711 p1711) (node p1711 p1711)) p1714) (node (node (node p1711 p1711) (node p1711 p1711)) p1711)) (node p1711 (node p1711 p1711)))) p1711)))) (node (node (node (node (node p1711 p1711) (node p1711 p1711)) p1714) (node (node (node p1711 p1711) (node p1711 p1711)) p1711)) (node p1711 (node p1711 p1711)))))) (node (node (node (node p1711 p1711) p1713) (node (node p1711 p1711) (node (node (node p1711 p1711) (node p1711 p1711)) (node (node (node (node (node p1711 p1711) (node p1711 p1711)) p1714) (node (node (node p1711 p1711) (node p1711 p1711)) p1711)) (node p1711 (node p1711 p1711)))))) (node (node (node (node p1711 p1711) (node p1711 p1711)) (node (node (node (node (node p1711 p1711) (node p1711 p1711)) p1714) (node (node (node p1711 p1711) (node p1711 p1711)) p1711)) (node p1711 (node p1711 p1711)))) p1711))) (node p1711 p1711) := by
                    intro h
                    obtain ⟨p1786, p1787, p1788, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn163 : ¬ c2 (node (node (node (node (node p1711 p1711) (node p1711 p1711)) v2) (node (node (node p1711 p1711) (node p1711 p1711)) (node (node (node (node (node p1711 p1711) (node p1711 p1711)) p1712) (node (node (node p1711 p1711) (node p1711 p1711)) (node (node (node (node p1711 p1711) p1713) (node (node p1711 p1711) (node (node (node p1711 p1711) (node p1711 p1711)) (node (node (node (node (node p1711 p1711) (node p1711 p1711)) p1714) (node (node (node p1711 p1711) (node p1711 p1711)) p1711)) (node p1711 (node p1711 p1711)))))) (node (node (node (node p1711 p1711) (node p1711 p1711)) (node (node (node (node (node p1711 p1711) (node p1711 p1711)) p1714) (node (node (node p1711 p1711) (node p1711 p1711)) p1711)) (node p1711 (node p1711 p1711)))) p1711)))) (node (node (node (node (node p1711 p1711) (node p1711 p1711)) p1714) (node (node (node p1711 p1711) (node p1711 p1711)) p1711)) (node p1711 (node p1711 p1711)))))) (node (node (node (node p1711 p1711) p1713) (node (node p1711 p1711) (node (node (node p1711 p1711) (node p1711 p1711)) (node (node (node (node (node p1711 p1711) (node p1711 p1711)) p1714) (node (node (node p1711 p1711) (node p1711 p1711)) p1711)) (node p1711 (node p1711 p1711)))))) (node (node (node (node p1711 p1711) (node p1711 p1711)) (node (node (node (node (node p1711 p1711) (node p1711 p1711)) p1714) (node (node (node p1711 p1711) (node p1711 p1711)) p1711)) (node p1711 (node p1711 p1711)))) p1711))) (node p1711 p1711) := by
                    intro h
                    obtain ⟨p1789, p1790, p1791, p1792, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn164 : ¬ c3 (node (node (node (node (node p1711 p1711) (node p1711 p1711)) v2) (node (node (node p1711 p1711) (node p1711 p1711)) (node (node (node (node (node p1711 p1711) (node p1711 p1711)) p1712) (node (node (node p1711 p1711) (node p1711 p1711)) (node (node (node (node p1711 p1711) p1713) (node (node p1711 p1711) (node (node (node p1711 p1711) (node p1711 p1711)) (node (node (node (node (node p1711 p1711) (node p1711 p1711)) p1714) (node (node (node p1711 p1711) (node p1711 p1711)) p1711)) (node p1711 (node p1711 p1711)))))) (node (node (node (node p1711 p1711) (node p1711 p1711)) (node (node (node (node (node p1711 p1711) (node p1711 p1711)) p1714) (node (node (node p1711 p1711) (node p1711 p1711)) p1711)) (node p1711 (node p1711 p1711)))) p1711)))) (node (node (node (node (node p1711 p1711) (node p1711 p1711)) p1714) (node (node (node p1711 p1711) (node p1711 p1711)) p1711)) (node p1711 (node p1711 p1711)))))) (node (node (node (node p1711 p1711) p1713) (node (node p1711 p1711) (node (node (node p1711 p1711) (node p1711 p1711)) (node (node (node (node (node p1711 p1711) (node p1711 p1711)) p1714) (node (node (node p1711 p1711) (node p1711 p1711)) p1711)) (node p1711 (node p1711 p1711)))))) (node (node (node (node p1711 p1711) (node p1711 p1711)) (node (node (node (node (node p1711 p1711) (node p1711 p1711)) p1714) (node (node (node p1711 p1711) (node p1711 p1711)) p1711)) (node p1711 (node p1711 p1711)))) p1711))) (node p1711 p1711) := by
                    intro h
                    obtain ⟨p1793, p1794, p1795, p1796, p1797, p1798, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn165 : ¬ c4 (node (node (node (node (node p1711 p1711) (node p1711 p1711)) v2) (node (node (node p1711 p1711) (node p1711 p1711)) (node (node (node (node (node p1711 p1711) (node p1711 p1711)) p1712) (node (node (node p1711 p1711) (node p1711 p1711)) (node (node (node (node p1711 p1711) p1713) (node (node p1711 p1711) (node (node (node p1711 p1711) (node p1711 p1711)) (node (node (node (node (node p1711 p1711) (node p1711 p1711)) p1714) (node (node (node p1711 p1711) (node p1711 p1711)) p1711)) (node p1711 (node p1711 p1711)))))) (node (node (node (node p1711 p1711) (node p1711 p1711)) (node (node (node (node (node p1711 p1711) (node p1711 p1711)) p1714) (node (node (node p1711 p1711) (node p1711 p1711)) p1711)) (node p1711 (node p1711 p1711)))) p1711)))) (node (node (node (node (node p1711 p1711) (node p1711 p1711)) p1714) (node (node (node p1711 p1711) (node p1711 p1711)) p1711)) (node p1711 (node p1711 p1711)))))) (node (node (node (node p1711 p1711) p1713) (node (node p1711 p1711) (node (node (node p1711 p1711) (node p1711 p1711)) (node (node (node (node (node p1711 p1711) (node p1711 p1711)) p1714) (node (node (node p1711 p1711) (node p1711 p1711)) p1711)) (node p1711 (node p1711 p1711)))))) (node (node (node (node p1711 p1711) (node p1711 p1711)) (node (node (node (node (node p1711 p1711) (node p1711 p1711)) p1714) (node (node (node p1711 p1711) (node p1711 p1711)) p1711)) (node p1711 (node p1711 p1711)))) p1711))) (node p1711 p1711) := by
                    intro h
                    obtain ⟨p1799, p1800, p1801, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn166 : ¬ c5 (node (node (node (node (node p1711 p1711) (node p1711 p1711)) v2) (node (node (node p1711 p1711) (node p1711 p1711)) (node (node (node (node (node p1711 p1711) (node p1711 p1711)) p1712) (node (node (node p1711 p1711) (node p1711 p1711)) (node (node (node (node p1711 p1711) p1713) (node (node p1711 p1711) (node (node (node p1711 p1711) (node p1711 p1711)) (node (node (node (node (node p1711 p1711) (node p1711 p1711)) p1714) (node (node (node p1711 p1711) (node p1711 p1711)) p1711)) (node p1711 (node p1711 p1711)))))) (node (node (node (node p1711 p1711) (node p1711 p1711)) (node (node (node (node (node p1711 p1711) (node p1711 p1711)) p1714) (node (node (node p1711 p1711) (node p1711 p1711)) p1711)) (node p1711 (node p1711 p1711)))) p1711)))) (node (node (node (node (node p1711 p1711) (node p1711 p1711)) p1714) (node (node (node p1711 p1711) (node p1711 p1711)) p1711)) (node p1711 (node p1711 p1711)))))) (node (node (node (node p1711 p1711) p1713) (node (node p1711 p1711) (node (node (node p1711 p1711) (node p1711 p1711)) (node (node (node (node (node p1711 p1711) (node p1711 p1711)) p1714) (node (node (node p1711 p1711) (node p1711 p1711)) p1711)) (node p1711 (node p1711 p1711)))))) (node (node (node (node p1711 p1711) (node p1711 p1711)) (node (node (node (node (node p1711 p1711) (node p1711 p1711)) p1714) (node (node (node p1711 p1711) (node p1711 p1711)) p1711)) (node p1711 (node p1711 p1711)))) p1711))) (node p1711 p1711) := by
                    intro h
                    obtain ⟨p1802, p1803, p1804, ea, eb⟩ := c5_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn167 : ¬ c6 (node (node (node (node (node p1711 p1711) (node p1711 p1711)) v2) (node (node (node p1711 p1711) (node p1711 p1711)) (node (node (node (node (node p1711 p1711) (node p1711 p1711)) p1712) (node (node (node p1711 p1711) (node p1711 p1711)) (node (node (node (node p1711 p1711) p1713) (node (node p1711 p1711) (node (node (node p1711 p1711) (node p1711 p1711)) (node (node (node (node (node p1711 p1711) (node p1711 p1711)) p1714) (node (node (node p1711 p1711) (node p1711 p1711)) p1711)) (node p1711 (node p1711 p1711)))))) (node (node (node (node p1711 p1711) (node p1711 p1711)) (node (node (node (node (node p1711 p1711) (node p1711 p1711)) p1714) (node (node (node p1711 p1711) (node p1711 p1711)) p1711)) (node p1711 (node p1711 p1711)))) p1711)))) (node (node (node (node (node p1711 p1711) (node p1711 p1711)) p1714) (node (node (node p1711 p1711) (node p1711 p1711)) p1711)) (node p1711 (node p1711 p1711)))))) (node (node (node (node p1711 p1711) p1713) (node (node p1711 p1711) (node (node (node p1711 p1711) (node p1711 p1711)) (node (node (node (node (node p1711 p1711) (node p1711 p1711)) p1714) (node (node (node p1711 p1711) (node p1711 p1711)) p1711)) (node p1711 (node p1711 p1711)))))) (node (node (node (node p1711 p1711) (node p1711 p1711)) (node (node (node (node (node p1711 p1711) (node p1711 p1711)) p1714) (node (node (node p1711 p1711) (node p1711 p1711)) p1711)) (node p1711 (node p1711 p1711)))) p1711))) (node p1711 p1711) := by
                    intro h
                    obtain ⟨p1805, p1806, p1807, ea, eb⟩ := c6_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hy168 : c7 (node (node (node (node (node p1711 p1711) (node p1711 p1711)) v2) (node (node (node p1711 p1711) (node p1711 p1711)) (node (node (node (node (node p1711 p1711) (node p1711 p1711)) p1712) (node (node (node p1711 p1711) (node p1711 p1711)) (node (node (node (node p1711 p1711) p1713) (node (node p1711 p1711) (node (node (node p1711 p1711) (node p1711 p1711)) (node (node (node (node (node p1711 p1711) (node p1711 p1711)) p1714) (node (node (node p1711 p1711) (node p1711 p1711)) p1711)) (node p1711 (node p1711 p1711)))))) (node (node (node (node p1711 p1711) (node p1711 p1711)) (node (node (node (node (node p1711 p1711) (node p1711 p1711)) p1714) (node (node (node p1711 p1711) (node p1711 p1711)) p1711)) (node p1711 (node p1711 p1711)))) p1711)))) (node (node (node (node (node p1711 p1711) (node p1711 p1711)) p1714) (node (node (node p1711 p1711) (node p1711 p1711)) p1711)) (node p1711 (node p1711 p1711)))))) (node (node (node (node p1711 p1711) p1713) (node (node p1711 p1711) (node (node (node p1711 p1711) (node p1711 p1711)) (node (node (node (node (node p1711 p1711) (node p1711 p1711)) p1714) (node (node (node p1711 p1711) (node p1711 p1711)) p1711)) (node p1711 (node p1711 p1711)))))) (node (node (node (node p1711 p1711) (node p1711 p1711)) (node (node (node (node (node p1711 p1711) (node p1711 p1711)) p1714) (node (node (node p1711 p1711) (node p1711 p1711)) p1711)) (node p1711 (node p1711 p1711)))) p1711))) (node p1711 p1711) := c7_intro p1711 v2 p1712 p1713 (node (node (node (node (node p1711 p1711) (node p1711 p1711)) p1714) (node (node (node p1711 p1711) (node p1711 p1711)) p1711)) (node p1711 (node p1711 p1711)))
                  rw [op_c7 hn162 hn163 hn164 hn165 hn166 hn167 hy168]
                  show (node (node (node (node (node p1711 p1711) (node p1711 p1711)) p1712) (node (node (node p1711 p1711) (node p1711 p1711)) (node (node (node (node p1711 p1711) p1713) (node (node p1711 p1711) (node (node (node p1711 p1711) (node p1711 p1711)) (node (node (node (node (node p1711 p1711) (node p1711 p1711)) p1714) (node (node (node p1711 p1711) (node p1711 p1711)) p1711)) (node p1711 (node p1711 p1711)))))) (node (node (node (node p1711 p1711) (node p1711 p1711)) (node (node (node (node (node p1711 p1711) (node p1711 p1711)) p1714) (node (node (node p1711 p1711) (node p1711 p1711)) p1711)) (node p1711 (node p1711 p1711)))) p1711)))) (node (node (node (node (node p1711 p1711) (node p1711 p1711)) p1714) (node (node (node p1711 p1711) (node p1711 p1711)) p1711)) (node p1711 (node p1711 p1711)))) = (node (node (node (node (node p1711 p1711) (node p1711 p1711)) p1712) (node (node (node p1711 p1711) (node p1711 p1711)) (node (node (node (node p1711 p1711) p1713) (node (node p1711 p1711) (node (node (node p1711 p1711) (node p1711 p1711)) (node (node (node (node (node p1711 p1711) (node p1711 p1711)) p1714) (node (node (node p1711 p1711) (node p1711 p1711)) p1711)) (node p1711 (node p1711 p1711)))))) (node (node (node (node p1711 p1711) (node p1711 p1711)) (node (node (node (node (node p1711 p1711) (node p1711 p1711)) p1714) (node (node (node p1711 p1711) (node p1711 p1711)) p1711)) (node p1711 (node p1711 p1711)))) p1711)))) (node (node (node (node (node p1711 p1711) (node p1711 p1711)) p1714) (node (node (node p1711 p1711) (node p1711 p1711)) p1711)) (node p1711 (node p1711 p1711))))
                  rfl
                · by_cases hm169 : c9 v0 v1
                  · obtain ⟨p1813, p1814, p1815, p1816, p1817, ea169, eb169⟩ := c9_elim hm169
                    have e169_0 : (node (node (node (node (node p1813 p1813) (node p1813 p1813)) p1814) (node (node (node p1813 p1813) (node p1813 p1813)) (node (node (node (node p1813 p1813) p1815) (node (node p1813 p1813) (node (node (node p1813 p1813) (node p1813 p1813)) (node (node (node (node (node p1813 p1813) (node p1813 p1813)) p1816) (node (node (node p1813 p1813) (node p1813 p1813)) p1813)) p1817)))) (node (node (node (node p1813 p1813) (node p1813 p1813)) (node (node (node (node (node p1813 p1813) (node p1813 p1813)) p1816) (node (node (node p1813 p1813) (node p1813 p1813)) p1813)) p1817)) p1813)))) (node (node (node (node (node p1813 p1813) (node p1813 p1813)) p1816) (node (node (node p1813 p1813) (node p1813 p1813)) p1813)) p1817)) = v0 := by grind
                    subst e169_0
                    have e169_1 : (node p1813 p1813) = v1 := by grind
                    subst e169_1
                    rw [op_c9 hm41 hm58 hm72 hm86 hm105 hm119 hm137 hm151 hm169]
                    show (node (node (node (node (node p1813 p1813) (node p1813 p1813)) p1814) (node (node (node p1813 p1813) (node p1813 p1813)) (node (node (node (node p1813 p1813) p1815) (node (node p1813 p1813) (node (node (node p1813 p1813) (node p1813 p1813)) (node (node (node (node (node p1813 p1813) (node p1813 p1813)) p1816) (node (node (node p1813 p1813) (node p1813 p1813)) p1813)) p1817)))) (node (node (node (node p1813 p1813) (node p1813 p1813)) (node (node (node (node (node p1813 p1813) (node p1813 p1813)) p1816) (node (node (node p1813 p1813) (node p1813 p1813)) p1813)) p1817)) p1813)))) (node (node (node (node (node p1813 p1813) (node p1813 p1813)) p1816) (node (node (node p1813 p1813) (node p1813 p1813)) p1813)) p1817)) = (op (op (node (node (node (node p1813 p1813) (node p1813 p1813)) v2) (node (node (node p1813 p1813) (node p1813 p1813)) (node (node (node (node (node p1813 p1813) (node p1813 p1813)) p1814) (node (node (node p1813 p1813) (node p1813 p1813)) (node (node (node (node p1813 p1813) p1815) (node (node p1813 p1813) (node (node (node p1813 p1813) (node p1813 p1813)) (node (node (node (node (node p1813 p1813) (node p1813 p1813)) p1816) (node (node (node p1813 p1813) (node p1813 p1813)) p1813)) p1817)))) (node (node (node (node p1813 p1813) (node p1813 p1813)) (node (node (node (node (node p1813 p1813) (node p1813 p1813)) p1816) (node (node (node p1813 p1813) (node p1813 p1813)) p1813)) p1817)) p1813)))) (node (node (node (node (node p1813 p1813) (node p1813 p1813)) p1816) (node (node (node p1813 p1813) (node p1813 p1813)) p1813)) p1817)))) (node (node (node (node p1813 p1813) p1815) (node (node p1813 p1813) (node (node (node p1813 p1813) (node p1813 p1813)) (node (node (node (node (node p1813 p1813) (node p1813 p1813)) p1816) (node (node (node p1813 p1813) (node p1813 p1813)) p1813)) p1817)))) (node (node (node (node p1813 p1813) (node p1813 p1813)) (node (node (node (node (node p1813 p1813) (node p1813 p1813)) p1816) (node (node (node p1813 p1813) (node p1813 p1813)) p1813)) p1817)) p1813))) (node p1813 p1813))
                    have hn170 : ¬ c1 (node (node (node (node p1813 p1813) (node p1813 p1813)) v2) (node (node (node p1813 p1813) (node p1813 p1813)) (node (node (node (node (node p1813 p1813) (node p1813 p1813)) p1814) (node (node (node p1813 p1813) (node p1813 p1813)) (node (node (node (node p1813 p1813) p1815) (node (node p1813 p1813) (node (node (node p1813 p1813) (node p1813 p1813)) (node (node (node (node (node p1813 p1813) (node p1813 p1813)) p1816) (node (node (node p1813 p1813) (node p1813 p1813)) p1813)) p1817)))) (node (node (node (node p1813 p1813) (node p1813 p1813)) (node (node (node (node (node p1813 p1813) (node p1813 p1813)) p1816) (node (node (node p1813 p1813) (node p1813 p1813)) p1813)) p1817)) p1813)))) (node (node (node (node (node p1813 p1813) (node p1813 p1813)) p1816) (node (node (node p1813 p1813) (node p1813 p1813)) p1813)) p1817)))) (node (node (node (node p1813 p1813) p1815) (node (node p1813 p1813) (node (node (node p1813 p1813) (node p1813 p1813)) (node (node (node (node (node p1813 p1813) (node p1813 p1813)) p1816) (node (node (node p1813 p1813) (node p1813 p1813)) p1813)) p1817)))) (node (node (node (node p1813 p1813) (node p1813 p1813)) (node (node (node (node (node p1813 p1813) (node p1813 p1813)) p1816) (node (node (node p1813 p1813) (node p1813 p1813)) p1813)) p1817)) p1813)) := by
                      intro h
                      obtain ⟨p1854, p1855, p1856, ea, eb⟩ := c1_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn171 : ¬ c2 (node (node (node (node p1813 p1813) (node p1813 p1813)) v2) (node (node (node p1813 p1813) (node p1813 p1813)) (node (node (node (node (node p1813 p1813) (node p1813 p1813)) p1814) (node (node (node p1813 p1813) (node p1813 p1813)) (node (node (node (node p1813 p1813) p1815) (node (node p1813 p1813) (node (node (node p1813 p1813) (node p1813 p1813)) (node (node (node (node (node p1813 p1813) (node p1813 p1813)) p1816) (node (node (node p1813 p1813) (node p1813 p1813)) p1813)) p1817)))) (node (node (node (node p1813 p1813) (node p1813 p1813)) (node (node (node (node (node p1813 p1813) (node p1813 p1813)) p1816) (node (node (node p1813 p1813) (node p1813 p1813)) p1813)) p1817)) p1813)))) (node (node (node (node (node p1813 p1813) (node p1813 p1813)) p1816) (node (node (node p1813 p1813) (node p1813 p1813)) p1813)) p1817)))) (node (node (node (node p1813 p1813) p1815) (node (node p1813 p1813) (node (node (node p1813 p1813) (node p1813 p1813)) (node (node (node (node (node p1813 p1813) (node p1813 p1813)) p1816) (node (node (node p1813 p1813) (node p1813 p1813)) p1813)) p1817)))) (node (node (node (node p1813 p1813) (node p1813 p1813)) (node (node (node (node (node p1813 p1813) (node p1813 p1813)) p1816) (node (node (node p1813 p1813) (node p1813 p1813)) p1813)) p1817)) p1813)) := by
                      intro h
                      obtain ⟨p1857, p1858, p1859, p1860, ea, eb⟩ := c2_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn172 : ¬ c3 (node (node (node (node p1813 p1813) (node p1813 p1813)) v2) (node (node (node p1813 p1813) (node p1813 p1813)) (node (node (node (node (node p1813 p1813) (node p1813 p1813)) p1814) (node (node (node p1813 p1813) (node p1813 p1813)) (node (node (node (node p1813 p1813) p1815) (node (node p1813 p1813) (node (node (node p1813 p1813) (node p1813 p1813)) (node (node (node (node (node p1813 p1813) (node p1813 p1813)) p1816) (node (node (node p1813 p1813) (node p1813 p1813)) p1813)) p1817)))) (node (node (node (node p1813 p1813) (node p1813 p1813)) (node (node (node (node (node p1813 p1813) (node p1813 p1813)) p1816) (node (node (node p1813 p1813) (node p1813 p1813)) p1813)) p1817)) p1813)))) (node (node (node (node (node p1813 p1813) (node p1813 p1813)) p1816) (node (node (node p1813 p1813) (node p1813 p1813)) p1813)) p1817)))) (node (node (node (node p1813 p1813) p1815) (node (node p1813 p1813) (node (node (node p1813 p1813) (node p1813 p1813)) (node (node (node (node (node p1813 p1813) (node p1813 p1813)) p1816) (node (node (node p1813 p1813) (node p1813 p1813)) p1813)) p1817)))) (node (node (node (node p1813 p1813) (node p1813 p1813)) (node (node (node (node (node p1813 p1813) (node p1813 p1813)) p1816) (node (node (node p1813 p1813) (node p1813 p1813)) p1813)) p1817)) p1813)) := by
                      intro h
                      obtain ⟨p1861, p1862, p1863, p1864, p1865, p1866, ea, eb⟩ := c3_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn173 : ¬ c4 (node (node (node (node p1813 p1813) (node p1813 p1813)) v2) (node (node (node p1813 p1813) (node p1813 p1813)) (node (node (node (node (node p1813 p1813) (node p1813 p1813)) p1814) (node (node (node p1813 p1813) (node p1813 p1813)) (node (node (node (node p1813 p1813) p1815) (node (node p1813 p1813) (node (node (node p1813 p1813) (node p1813 p1813)) (node (node (node (node (node p1813 p1813) (node p1813 p1813)) p1816) (node (node (node p1813 p1813) (node p1813 p1813)) p1813)) p1817)))) (node (node (node (node p1813 p1813) (node p1813 p1813)) (node (node (node (node (node p1813 p1813) (node p1813 p1813)) p1816) (node (node (node p1813 p1813) (node p1813 p1813)) p1813)) p1817)) p1813)))) (node (node (node (node (node p1813 p1813) (node p1813 p1813)) p1816) (node (node (node p1813 p1813) (node p1813 p1813)) p1813)) p1817)))) (node (node (node (node p1813 p1813) p1815) (node (node p1813 p1813) (node (node (node p1813 p1813) (node p1813 p1813)) (node (node (node (node (node p1813 p1813) (node p1813 p1813)) p1816) (node (node (node p1813 p1813) (node p1813 p1813)) p1813)) p1817)))) (node (node (node (node p1813 p1813) (node p1813 p1813)) (node (node (node (node (node p1813 p1813) (node p1813 p1813)) p1816) (node (node (node p1813 p1813) (node p1813 p1813)) p1813)) p1817)) p1813)) := by
                      intro h
                      obtain ⟨p1867, p1868, p1869, ea, eb⟩ := c4_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn174 : ¬ c5 (node (node (node (node p1813 p1813) (node p1813 p1813)) v2) (node (node (node p1813 p1813) (node p1813 p1813)) (node (node (node (node (node p1813 p1813) (node p1813 p1813)) p1814) (node (node (node p1813 p1813) (node p1813 p1813)) (node (node (node (node p1813 p1813) p1815) (node (node p1813 p1813) (node (node (node p1813 p1813) (node p1813 p1813)) (node (node (node (node (node p1813 p1813) (node p1813 p1813)) p1816) (node (node (node p1813 p1813) (node p1813 p1813)) p1813)) p1817)))) (node (node (node (node p1813 p1813) (node p1813 p1813)) (node (node (node (node (node p1813 p1813) (node p1813 p1813)) p1816) (node (node (node p1813 p1813) (node p1813 p1813)) p1813)) p1817)) p1813)))) (node (node (node (node (node p1813 p1813) (node p1813 p1813)) p1816) (node (node (node p1813 p1813) (node p1813 p1813)) p1813)) p1817)))) (node (node (node (node p1813 p1813) p1815) (node (node p1813 p1813) (node (node (node p1813 p1813) (node p1813 p1813)) (node (node (node (node (node p1813 p1813) (node p1813 p1813)) p1816) (node (node (node p1813 p1813) (node p1813 p1813)) p1813)) p1817)))) (node (node (node (node p1813 p1813) (node p1813 p1813)) (node (node (node (node (node p1813 p1813) (node p1813 p1813)) p1816) (node (node (node p1813 p1813) (node p1813 p1813)) p1813)) p1817)) p1813)) := by
                      intro h
                      obtain ⟨p1870, p1871, p1872, ea, eb⟩ := c5_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn175 : ¬ c6 (node (node (node (node p1813 p1813) (node p1813 p1813)) v2) (node (node (node p1813 p1813) (node p1813 p1813)) (node (node (node (node (node p1813 p1813) (node p1813 p1813)) p1814) (node (node (node p1813 p1813) (node p1813 p1813)) (node (node (node (node p1813 p1813) p1815) (node (node p1813 p1813) (node (node (node p1813 p1813) (node p1813 p1813)) (node (node (node (node (node p1813 p1813) (node p1813 p1813)) p1816) (node (node (node p1813 p1813) (node p1813 p1813)) p1813)) p1817)))) (node (node (node (node p1813 p1813) (node p1813 p1813)) (node (node (node (node (node p1813 p1813) (node p1813 p1813)) p1816) (node (node (node p1813 p1813) (node p1813 p1813)) p1813)) p1817)) p1813)))) (node (node (node (node (node p1813 p1813) (node p1813 p1813)) p1816) (node (node (node p1813 p1813) (node p1813 p1813)) p1813)) p1817)))) (node (node (node (node p1813 p1813) p1815) (node (node p1813 p1813) (node (node (node p1813 p1813) (node p1813 p1813)) (node (node (node (node (node p1813 p1813) (node p1813 p1813)) p1816) (node (node (node p1813 p1813) (node p1813 p1813)) p1813)) p1817)))) (node (node (node (node p1813 p1813) (node p1813 p1813)) (node (node (node (node (node p1813 p1813) (node p1813 p1813)) p1816) (node (node (node p1813 p1813) (node p1813 p1813)) p1813)) p1817)) p1813)) := by
                      intro h
                      obtain ⟨p1873, p1874, p1875, ea, eb⟩ := c6_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn176 : ¬ c7 (node (node (node (node p1813 p1813) (node p1813 p1813)) v2) (node (node (node p1813 p1813) (node p1813 p1813)) (node (node (node (node (node p1813 p1813) (node p1813 p1813)) p1814) (node (node (node p1813 p1813) (node p1813 p1813)) (node (node (node (node p1813 p1813) p1815) (node (node p1813 p1813) (node (node (node p1813 p1813) (node p1813 p1813)) (node (node (node (node (node p1813 p1813) (node p1813 p1813)) p1816) (node (node (node p1813 p1813) (node p1813 p1813)) p1813)) p1817)))) (node (node (node (node p1813 p1813) (node p1813 p1813)) (node (node (node (node (node p1813 p1813) (node p1813 p1813)) p1816) (node (node (node p1813 p1813) (node p1813 p1813)) p1813)) p1817)) p1813)))) (node (node (node (node (node p1813 p1813) (node p1813 p1813)) p1816) (node (node (node p1813 p1813) (node p1813 p1813)) p1813)) p1817)))) (node (node (node (node p1813 p1813) p1815) (node (node p1813 p1813) (node (node (node p1813 p1813) (node p1813 p1813)) (node (node (node (node (node p1813 p1813) (node p1813 p1813)) p1816) (node (node (node p1813 p1813) (node p1813 p1813)) p1813)) p1817)))) (node (node (node (node p1813 p1813) (node p1813 p1813)) (node (node (node (node (node p1813 p1813) (node p1813 p1813)) p1816) (node (node (node p1813 p1813) (node p1813 p1813)) p1813)) p1817)) p1813)) := by
                      intro h
                      obtain ⟨p1876, p1877, p1878, p1879, p1880, ea, eb⟩ := c7_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn177 : ¬ c8 (node (node (node (node p1813 p1813) (node p1813 p1813)) v2) (node (node (node p1813 p1813) (node p1813 p1813)) (node (node (node (node (node p1813 p1813) (node p1813 p1813)) p1814) (node (node (node p1813 p1813) (node p1813 p1813)) (node (node (node (node p1813 p1813) p1815) (node (node p1813 p1813) (node (node (node p1813 p1813) (node p1813 p1813)) (node (node (node (node (node p1813 p1813) (node p1813 p1813)) p1816) (node (node (node p1813 p1813) (node p1813 p1813)) p1813)) p1817)))) (node (node (node (node p1813 p1813) (node p1813 p1813)) (node (node (node (node (node p1813 p1813) (node p1813 p1813)) p1816) (node (node (node p1813 p1813) (node p1813 p1813)) p1813)) p1817)) p1813)))) (node (node (node (node (node p1813 p1813) (node p1813 p1813)) p1816) (node (node (node p1813 p1813) (node p1813 p1813)) p1813)) p1817)))) (node (node (node (node p1813 p1813) p1815) (node (node p1813 p1813) (node (node (node p1813 p1813) (node p1813 p1813)) (node (node (node (node (node p1813 p1813) (node p1813 p1813)) p1816) (node (node (node p1813 p1813) (node p1813 p1813)) p1813)) p1817)))) (node (node (node (node p1813 p1813) (node p1813 p1813)) (node (node (node (node (node p1813 p1813) (node p1813 p1813)) p1816) (node (node (node p1813 p1813) (node p1813 p1813)) p1813)) p1817)) p1813)) := by
                      intro h
                      obtain ⟨p1881, p1882, p1883, p1884, ea, eb⟩ := c8_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn178 : ¬ c9 (node (node (node (node p1813 p1813) (node p1813 p1813)) v2) (node (node (node p1813 p1813) (node p1813 p1813)) (node (node (node (node (node p1813 p1813) (node p1813 p1813)) p1814) (node (node (node p1813 p1813) (node p1813 p1813)) (node (node (node (node p1813 p1813) p1815) (node (node p1813 p1813) (node (node (node p1813 p1813) (node p1813 p1813)) (node (node (node (node (node p1813 p1813) (node p1813 p1813)) p1816) (node (node (node p1813 p1813) (node p1813 p1813)) p1813)) p1817)))) (node (node (node (node p1813 p1813) (node p1813 p1813)) (node (node (node (node (node p1813 p1813) (node p1813 p1813)) p1816) (node (node (node p1813 p1813) (node p1813 p1813)) p1813)) p1817)) p1813)))) (node (node (node (node (node p1813 p1813) (node p1813 p1813)) p1816) (node (node (node p1813 p1813) (node p1813 p1813)) p1813)) p1817)))) (node (node (node (node p1813 p1813) p1815) (node (node p1813 p1813) (node (node (node p1813 p1813) (node p1813 p1813)) (node (node (node (node (node p1813 p1813) (node p1813 p1813)) p1816) (node (node (node p1813 p1813) (node p1813 p1813)) p1813)) p1817)))) (node (node (node (node p1813 p1813) (node p1813 p1813)) (node (node (node (node (node p1813 p1813) (node p1813 p1813)) p1816) (node (node (node p1813 p1813) (node p1813 p1813)) p1813)) p1817)) p1813)) := by
                      intro h
                      obtain ⟨p1885, p1886, p1887, p1888, p1889, ea, eb⟩ := c9_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn179 : ¬ c10 (node (node (node (node p1813 p1813) (node p1813 p1813)) v2) (node (node (node p1813 p1813) (node p1813 p1813)) (node (node (node (node (node p1813 p1813) (node p1813 p1813)) p1814) (node (node (node p1813 p1813) (node p1813 p1813)) (node (node (node (node p1813 p1813) p1815) (node (node p1813 p1813) (node (node (node p1813 p1813) (node p1813 p1813)) (node (node (node (node (node p1813 p1813) (node p1813 p1813)) p1816) (node (node (node p1813 p1813) (node p1813 p1813)) p1813)) p1817)))) (node (node (node (node p1813 p1813) (node p1813 p1813)) (node (node (node (node (node p1813 p1813) (node p1813 p1813)) p1816) (node (node (node p1813 p1813) (node p1813 p1813)) p1813)) p1817)) p1813)))) (node (node (node (node (node p1813 p1813) (node p1813 p1813)) p1816) (node (node (node p1813 p1813) (node p1813 p1813)) p1813)) p1817)))) (node (node (node (node p1813 p1813) p1815) (node (node p1813 p1813) (node (node (node p1813 p1813) (node p1813 p1813)) (node (node (node (node (node p1813 p1813) (node p1813 p1813)) p1816) (node (node (node p1813 p1813) (node p1813 p1813)) p1813)) p1817)))) (node (node (node (node p1813 p1813) (node p1813 p1813)) (node (node (node (node (node p1813 p1813) (node p1813 p1813)) p1816) (node (node (node p1813 p1813) (node p1813 p1813)) p1813)) p1817)) p1813)) := by
                      intro h
                      obtain ⟨p1890, p1891, p1892, p1893, ea, eb⟩ := c10_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    rw [op_free hn170 hn171 hn172 hn173 hn174 hn175 hn176 hn177 hn178 hn179]
                    show (node (node (node (node (node p1813 p1813) (node p1813 p1813)) p1814) (node (node (node p1813 p1813) (node p1813 p1813)) (node (node (node (node p1813 p1813) p1815) (node (node p1813 p1813) (node (node (node p1813 p1813) (node p1813 p1813)) (node (node (node (node (node p1813 p1813) (node p1813 p1813)) p1816) (node (node (node p1813 p1813) (node p1813 p1813)) p1813)) p1817)))) (node (node (node (node p1813 p1813) (node p1813 p1813)) (node (node (node (node (node p1813 p1813) (node p1813 p1813)) p1816) (node (node (node p1813 p1813) (node p1813 p1813)) p1813)) p1817)) p1813)))) (node (node (node (node (node p1813 p1813) (node p1813 p1813)) p1816) (node (node (node p1813 p1813) (node p1813 p1813)) p1813)) p1817)) = (op (node (node (node (node (node p1813 p1813) (node p1813 p1813)) v2) (node (node (node p1813 p1813) (node p1813 p1813)) (node (node (node (node (node p1813 p1813) (node p1813 p1813)) p1814) (node (node (node p1813 p1813) (node p1813 p1813)) (node (node (node (node p1813 p1813) p1815) (node (node p1813 p1813) (node (node (node p1813 p1813) (node p1813 p1813)) (node (node (node (node (node p1813 p1813) (node p1813 p1813)) p1816) (node (node (node p1813 p1813) (node p1813 p1813)) p1813)) p1817)))) (node (node (node (node p1813 p1813) (node p1813 p1813)) (node (node (node (node (node p1813 p1813) (node p1813 p1813)) p1816) (node (node (node p1813 p1813) (node p1813 p1813)) p1813)) p1817)) p1813)))) (node (node (node (node (node p1813 p1813) (node p1813 p1813)) p1816) (node (node (node p1813 p1813) (node p1813 p1813)) p1813)) p1817)))) (node (node (node (node p1813 p1813) p1815) (node (node p1813 p1813) (node (node (node p1813 p1813) (node p1813 p1813)) (node (node (node (node (node p1813 p1813) (node p1813 p1813)) p1816) (node (node (node p1813 p1813) (node p1813 p1813)) p1813)) p1817)))) (node (node (node (node p1813 p1813) (node p1813 p1813)) (node (node (node (node (node p1813 p1813) (node p1813 p1813)) p1816) (node (node (node p1813 p1813) (node p1813 p1813)) p1813)) p1817)) p1813))) (node p1813 p1813))
                    have hn180 : ¬ c1 (node (node (node (node (node p1813 p1813) (node p1813 p1813)) v2) (node (node (node p1813 p1813) (node p1813 p1813)) (node (node (node (node (node p1813 p1813) (node p1813 p1813)) p1814) (node (node (node p1813 p1813) (node p1813 p1813)) (node (node (node (node p1813 p1813) p1815) (node (node p1813 p1813) (node (node (node p1813 p1813) (node p1813 p1813)) (node (node (node (node (node p1813 p1813) (node p1813 p1813)) p1816) (node (node (node p1813 p1813) (node p1813 p1813)) p1813)) p1817)))) (node (node (node (node p1813 p1813) (node p1813 p1813)) (node (node (node (node (node p1813 p1813) (node p1813 p1813)) p1816) (node (node (node p1813 p1813) (node p1813 p1813)) p1813)) p1817)) p1813)))) (node (node (node (node (node p1813 p1813) (node p1813 p1813)) p1816) (node (node (node p1813 p1813) (node p1813 p1813)) p1813)) p1817)))) (node (node (node (node p1813 p1813) p1815) (node (node p1813 p1813) (node (node (node p1813 p1813) (node p1813 p1813)) (node (node (node (node (node p1813 p1813) (node p1813 p1813)) p1816) (node (node (node p1813 p1813) (node p1813 p1813)) p1813)) p1817)))) (node (node (node (node p1813 p1813) (node p1813 p1813)) (node (node (node (node (node p1813 p1813) (node p1813 p1813)) p1816) (node (node (node p1813 p1813) (node p1813 p1813)) p1813)) p1817)) p1813))) (node p1813 p1813) := by
                      intro h
                      obtain ⟨p1894, p1895, p1896, ea, eb⟩ := c1_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn181 : ¬ c2 (node (node (node (node (node p1813 p1813) (node p1813 p1813)) v2) (node (node (node p1813 p1813) (node p1813 p1813)) (node (node (node (node (node p1813 p1813) (node p1813 p1813)) p1814) (node (node (node p1813 p1813) (node p1813 p1813)) (node (node (node (node p1813 p1813) p1815) (node (node p1813 p1813) (node (node (node p1813 p1813) (node p1813 p1813)) (node (node (node (node (node p1813 p1813) (node p1813 p1813)) p1816) (node (node (node p1813 p1813) (node p1813 p1813)) p1813)) p1817)))) (node (node (node (node p1813 p1813) (node p1813 p1813)) (node (node (node (node (node p1813 p1813) (node p1813 p1813)) p1816) (node (node (node p1813 p1813) (node p1813 p1813)) p1813)) p1817)) p1813)))) (node (node (node (node (node p1813 p1813) (node p1813 p1813)) p1816) (node (node (node p1813 p1813) (node p1813 p1813)) p1813)) p1817)))) (node (node (node (node p1813 p1813) p1815) (node (node p1813 p1813) (node (node (node p1813 p1813) (node p1813 p1813)) (node (node (node (node (node p1813 p1813) (node p1813 p1813)) p1816) (node (node (node p1813 p1813) (node p1813 p1813)) p1813)) p1817)))) (node (node (node (node p1813 p1813) (node p1813 p1813)) (node (node (node (node (node p1813 p1813) (node p1813 p1813)) p1816) (node (node (node p1813 p1813) (node p1813 p1813)) p1813)) p1817)) p1813))) (node p1813 p1813) := by
                      intro h
                      obtain ⟨p1897, p1898, p1899, p1900, ea, eb⟩ := c2_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn182 : ¬ c3 (node (node (node (node (node p1813 p1813) (node p1813 p1813)) v2) (node (node (node p1813 p1813) (node p1813 p1813)) (node (node (node (node (node p1813 p1813) (node p1813 p1813)) p1814) (node (node (node p1813 p1813) (node p1813 p1813)) (node (node (node (node p1813 p1813) p1815) (node (node p1813 p1813) (node (node (node p1813 p1813) (node p1813 p1813)) (node (node (node (node (node p1813 p1813) (node p1813 p1813)) p1816) (node (node (node p1813 p1813) (node p1813 p1813)) p1813)) p1817)))) (node (node (node (node p1813 p1813) (node p1813 p1813)) (node (node (node (node (node p1813 p1813) (node p1813 p1813)) p1816) (node (node (node p1813 p1813) (node p1813 p1813)) p1813)) p1817)) p1813)))) (node (node (node (node (node p1813 p1813) (node p1813 p1813)) p1816) (node (node (node p1813 p1813) (node p1813 p1813)) p1813)) p1817)))) (node (node (node (node p1813 p1813) p1815) (node (node p1813 p1813) (node (node (node p1813 p1813) (node p1813 p1813)) (node (node (node (node (node p1813 p1813) (node p1813 p1813)) p1816) (node (node (node p1813 p1813) (node p1813 p1813)) p1813)) p1817)))) (node (node (node (node p1813 p1813) (node p1813 p1813)) (node (node (node (node (node p1813 p1813) (node p1813 p1813)) p1816) (node (node (node p1813 p1813) (node p1813 p1813)) p1813)) p1817)) p1813))) (node p1813 p1813) := by
                      intro h
                      obtain ⟨p1901, p1902, p1903, p1904, p1905, p1906, ea, eb⟩ := c3_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn183 : ¬ c4 (node (node (node (node (node p1813 p1813) (node p1813 p1813)) v2) (node (node (node p1813 p1813) (node p1813 p1813)) (node (node (node (node (node p1813 p1813) (node p1813 p1813)) p1814) (node (node (node p1813 p1813) (node p1813 p1813)) (node (node (node (node p1813 p1813) p1815) (node (node p1813 p1813) (node (node (node p1813 p1813) (node p1813 p1813)) (node (node (node (node (node p1813 p1813) (node p1813 p1813)) p1816) (node (node (node p1813 p1813) (node p1813 p1813)) p1813)) p1817)))) (node (node (node (node p1813 p1813) (node p1813 p1813)) (node (node (node (node (node p1813 p1813) (node p1813 p1813)) p1816) (node (node (node p1813 p1813) (node p1813 p1813)) p1813)) p1817)) p1813)))) (node (node (node (node (node p1813 p1813) (node p1813 p1813)) p1816) (node (node (node p1813 p1813) (node p1813 p1813)) p1813)) p1817)))) (node (node (node (node p1813 p1813) p1815) (node (node p1813 p1813) (node (node (node p1813 p1813) (node p1813 p1813)) (node (node (node (node (node p1813 p1813) (node p1813 p1813)) p1816) (node (node (node p1813 p1813) (node p1813 p1813)) p1813)) p1817)))) (node (node (node (node p1813 p1813) (node p1813 p1813)) (node (node (node (node (node p1813 p1813) (node p1813 p1813)) p1816) (node (node (node p1813 p1813) (node p1813 p1813)) p1813)) p1817)) p1813))) (node p1813 p1813) := by
                      intro h
                      obtain ⟨p1907, p1908, p1909, ea, eb⟩ := c4_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn184 : ¬ c5 (node (node (node (node (node p1813 p1813) (node p1813 p1813)) v2) (node (node (node p1813 p1813) (node p1813 p1813)) (node (node (node (node (node p1813 p1813) (node p1813 p1813)) p1814) (node (node (node p1813 p1813) (node p1813 p1813)) (node (node (node (node p1813 p1813) p1815) (node (node p1813 p1813) (node (node (node p1813 p1813) (node p1813 p1813)) (node (node (node (node (node p1813 p1813) (node p1813 p1813)) p1816) (node (node (node p1813 p1813) (node p1813 p1813)) p1813)) p1817)))) (node (node (node (node p1813 p1813) (node p1813 p1813)) (node (node (node (node (node p1813 p1813) (node p1813 p1813)) p1816) (node (node (node p1813 p1813) (node p1813 p1813)) p1813)) p1817)) p1813)))) (node (node (node (node (node p1813 p1813) (node p1813 p1813)) p1816) (node (node (node p1813 p1813) (node p1813 p1813)) p1813)) p1817)))) (node (node (node (node p1813 p1813) p1815) (node (node p1813 p1813) (node (node (node p1813 p1813) (node p1813 p1813)) (node (node (node (node (node p1813 p1813) (node p1813 p1813)) p1816) (node (node (node p1813 p1813) (node p1813 p1813)) p1813)) p1817)))) (node (node (node (node p1813 p1813) (node p1813 p1813)) (node (node (node (node (node p1813 p1813) (node p1813 p1813)) p1816) (node (node (node p1813 p1813) (node p1813 p1813)) p1813)) p1817)) p1813))) (node p1813 p1813) := by
                      intro h
                      obtain ⟨p1910, p1911, p1912, ea, eb⟩ := c5_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn185 : ¬ c6 (node (node (node (node (node p1813 p1813) (node p1813 p1813)) v2) (node (node (node p1813 p1813) (node p1813 p1813)) (node (node (node (node (node p1813 p1813) (node p1813 p1813)) p1814) (node (node (node p1813 p1813) (node p1813 p1813)) (node (node (node (node p1813 p1813) p1815) (node (node p1813 p1813) (node (node (node p1813 p1813) (node p1813 p1813)) (node (node (node (node (node p1813 p1813) (node p1813 p1813)) p1816) (node (node (node p1813 p1813) (node p1813 p1813)) p1813)) p1817)))) (node (node (node (node p1813 p1813) (node p1813 p1813)) (node (node (node (node (node p1813 p1813) (node p1813 p1813)) p1816) (node (node (node p1813 p1813) (node p1813 p1813)) p1813)) p1817)) p1813)))) (node (node (node (node (node p1813 p1813) (node p1813 p1813)) p1816) (node (node (node p1813 p1813) (node p1813 p1813)) p1813)) p1817)))) (node (node (node (node p1813 p1813) p1815) (node (node p1813 p1813) (node (node (node p1813 p1813) (node p1813 p1813)) (node (node (node (node (node p1813 p1813) (node p1813 p1813)) p1816) (node (node (node p1813 p1813) (node p1813 p1813)) p1813)) p1817)))) (node (node (node (node p1813 p1813) (node p1813 p1813)) (node (node (node (node (node p1813 p1813) (node p1813 p1813)) p1816) (node (node (node p1813 p1813) (node p1813 p1813)) p1813)) p1817)) p1813))) (node p1813 p1813) := by
                      intro h
                      obtain ⟨p1913, p1914, p1915, ea, eb⟩ := c6_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hy186 : c7 (node (node (node (node (node p1813 p1813) (node p1813 p1813)) v2) (node (node (node p1813 p1813) (node p1813 p1813)) (node (node (node (node (node p1813 p1813) (node p1813 p1813)) p1814) (node (node (node p1813 p1813) (node p1813 p1813)) (node (node (node (node p1813 p1813) p1815) (node (node p1813 p1813) (node (node (node p1813 p1813) (node p1813 p1813)) (node (node (node (node (node p1813 p1813) (node p1813 p1813)) p1816) (node (node (node p1813 p1813) (node p1813 p1813)) p1813)) p1817)))) (node (node (node (node p1813 p1813) (node p1813 p1813)) (node (node (node (node (node p1813 p1813) (node p1813 p1813)) p1816) (node (node (node p1813 p1813) (node p1813 p1813)) p1813)) p1817)) p1813)))) (node (node (node (node (node p1813 p1813) (node p1813 p1813)) p1816) (node (node (node p1813 p1813) (node p1813 p1813)) p1813)) p1817)))) (node (node (node (node p1813 p1813) p1815) (node (node p1813 p1813) (node (node (node p1813 p1813) (node p1813 p1813)) (node (node (node (node (node p1813 p1813) (node p1813 p1813)) p1816) (node (node (node p1813 p1813) (node p1813 p1813)) p1813)) p1817)))) (node (node (node (node p1813 p1813) (node p1813 p1813)) (node (node (node (node (node p1813 p1813) (node p1813 p1813)) p1816) (node (node (node p1813 p1813) (node p1813 p1813)) p1813)) p1817)) p1813))) (node p1813 p1813) := c7_intro p1813 v2 p1814 p1815 (node (node (node (node (node p1813 p1813) (node p1813 p1813)) p1816) (node (node (node p1813 p1813) (node p1813 p1813)) p1813)) p1817)
                    rw [op_c7 hn180 hn181 hn182 hn183 hn184 hn185 hy186]
                    show (node (node (node (node (node p1813 p1813) (node p1813 p1813)) p1814) (node (node (node p1813 p1813) (node p1813 p1813)) (node (node (node (node p1813 p1813) p1815) (node (node p1813 p1813) (node (node (node p1813 p1813) (node p1813 p1813)) (node (node (node (node (node p1813 p1813) (node p1813 p1813)) p1816) (node (node (node p1813 p1813) (node p1813 p1813)) p1813)) p1817)))) (node (node (node (node p1813 p1813) (node p1813 p1813)) (node (node (node (node (node p1813 p1813) (node p1813 p1813)) p1816) (node (node (node p1813 p1813) (node p1813 p1813)) p1813)) p1817)) p1813)))) (node (node (node (node (node p1813 p1813) (node p1813 p1813)) p1816) (node (node (node p1813 p1813) (node p1813 p1813)) p1813)) p1817)) = (node (node (node (node (node p1813 p1813) (node p1813 p1813)) p1814) (node (node (node p1813 p1813) (node p1813 p1813)) (node (node (node (node p1813 p1813) p1815) (node (node p1813 p1813) (node (node (node p1813 p1813) (node p1813 p1813)) (node (node (node (node (node p1813 p1813) (node p1813 p1813)) p1816) (node (node (node p1813 p1813) (node p1813 p1813)) p1813)) p1817)))) (node (node (node (node p1813 p1813) (node p1813 p1813)) (node (node (node (node (node p1813 p1813) (node p1813 p1813)) p1816) (node (node (node p1813 p1813) (node p1813 p1813)) p1813)) p1817)) p1813)))) (node (node (node (node (node p1813 p1813) (node p1813 p1813)) p1816) (node (node (node p1813 p1813) (node p1813 p1813)) p1813)) p1817))
                    rfl
                  · by_cases hm187 : c10 v0 v1
                    · obtain ⟨p1921, p1922, p1923, p1924, ea187, eb187⟩ := c10_elim hm187
                      have e187_0 : (node (node (node (node (node p1921 p1921) (node p1921 p1921)) p1922) (node (node (node p1921 p1921) (node p1921 p1921)) (node (node (node (node p1921 p1921) p1923) (node (node p1921 p1921) (node (node (node p1921 p1921) (node p1921 p1921)) (node (node (node (node p1921 p1921) p1924) (node (node p1921 p1921) (node (node (node p1921 p1921) (node p1921 p1921)) p1921))) (node (node (node (node p1921 p1921) (node p1921 p1921)) p1921) p1921))))) (node (node (node (node p1921 p1921) (node p1921 p1921)) (node (node (node (node p1921 p1921) p1924) (node (node p1921 p1921) (node (node (node p1921 p1921) (node p1921 p1921)) p1921))) (node (node (node (node p1921 p1921) (node p1921 p1921)) p1921) p1921))) p1921)))) (node (node (node (node p1921 p1921) p1924) (node (node p1921 p1921) (node (node (node p1921 p1921) (node p1921 p1921)) p1921))) (node (node (node (node p1921 p1921) (node p1921 p1921)) p1921) p1921))) = v0 := by grind
                      subst e187_0
                      have e187_1 : (node p1921 p1921) = v1 := by grind
                      subst e187_1
                      rw [op_c10 hm41 hm58 hm72 hm86 hm105 hm119 hm137 hm151 hm169 hm187]
                      show (node (node (node (node (node p1921 p1921) (node p1921 p1921)) p1922) (node (node (node p1921 p1921) (node p1921 p1921)) (node (node (node (node p1921 p1921) p1923) (node (node p1921 p1921) (node (node (node p1921 p1921) (node p1921 p1921)) (node (node (node (node p1921 p1921) p1924) (node (node p1921 p1921) (node (node (node p1921 p1921) (node p1921 p1921)) p1921))) (node (node (node (node p1921 p1921) (node p1921 p1921)) p1921) p1921))))) (node (node (node (node p1921 p1921) (node p1921 p1921)) (node (node (node (node p1921 p1921) p1924) (node (node p1921 p1921) (node (node (node p1921 p1921) (node p1921 p1921)) p1921))) (node (node (node (node p1921 p1921) (node p1921 p1921)) p1921) p1921))) p1921)))) (node (node (node (node p1921 p1921) p1924) (node (node p1921 p1921) (node (node (node p1921 p1921) (node p1921 p1921)) p1921))) (node (node (node (node p1921 p1921) (node p1921 p1921)) p1921) p1921))) = (op (op (node (node (node (node p1921 p1921) (node p1921 p1921)) v2) (node (node (node p1921 p1921) (node p1921 p1921)) (node (node (node (node (node p1921 p1921) (node p1921 p1921)) p1922) (node (node (node p1921 p1921) (node p1921 p1921)) (node (node (node (node p1921 p1921) p1923) (node (node p1921 p1921) (node (node (node p1921 p1921) (node p1921 p1921)) (node (node (node (node p1921 p1921) p1924) (node (node p1921 p1921) (node (node (node p1921 p1921) (node p1921 p1921)) p1921))) (node (node (node (node p1921 p1921) (node p1921 p1921)) p1921) p1921))))) (node (node (node (node p1921 p1921) (node p1921 p1921)) (node (node (node (node p1921 p1921) p1924) (node (node p1921 p1921) (node (node (node p1921 p1921) (node p1921 p1921)) p1921))) (node (node (node (node p1921 p1921) (node p1921 p1921)) p1921) p1921))) p1921)))) (node (node (node (node p1921 p1921) p1924) (node (node p1921 p1921) (node (node (node p1921 p1921) (node p1921 p1921)) p1921))) (node (node (node (node p1921 p1921) (node p1921 p1921)) p1921) p1921))))) (node (node (node (node p1921 p1921) p1923) (node (node p1921 p1921) (node (node (node p1921 p1921) (node p1921 p1921)) (node (node (node (node p1921 p1921) p1924) (node (node p1921 p1921) (node (node (node p1921 p1921) (node p1921 p1921)) p1921))) (node (node (node (node p1921 p1921) (node p1921 p1921)) p1921) p1921))))) (node (node (node (node p1921 p1921) (node p1921 p1921)) (node (node (node (node p1921 p1921) p1924) (node (node p1921 p1921) (node (node (node p1921 p1921) (node p1921 p1921)) p1921))) (node (node (node (node p1921 p1921) (node p1921 p1921)) p1921) p1921))) p1921))) (node p1921 p1921))
                      have hn188 : ¬ c1 (node (node (node (node p1921 p1921) (node p1921 p1921)) v2) (node (node (node p1921 p1921) (node p1921 p1921)) (node (node (node (node (node p1921 p1921) (node p1921 p1921)) p1922) (node (node (node p1921 p1921) (node p1921 p1921)) (node (node (node (node p1921 p1921) p1923) (node (node p1921 p1921) (node (node (node p1921 p1921) (node p1921 p1921)) (node (node (node (node p1921 p1921) p1924) (node (node p1921 p1921) (node (node (node p1921 p1921) (node p1921 p1921)) p1921))) (node (node (node (node p1921 p1921) (node p1921 p1921)) p1921) p1921))))) (node (node (node (node p1921 p1921) (node p1921 p1921)) (node (node (node (node p1921 p1921) p1924) (node (node p1921 p1921) (node (node (node p1921 p1921) (node p1921 p1921)) p1921))) (node (node (node (node p1921 p1921) (node p1921 p1921)) p1921) p1921))) p1921)))) (node (node (node (node p1921 p1921) p1924) (node (node p1921 p1921) (node (node (node p1921 p1921) (node p1921 p1921)) p1921))) (node (node (node (node p1921 p1921) (node p1921 p1921)) p1921) p1921))))) (node (node (node (node p1921 p1921) p1923) (node (node p1921 p1921) (node (node (node p1921 p1921) (node p1921 p1921)) (node (node (node (node p1921 p1921) p1924) (node (node p1921 p1921) (node (node (node p1921 p1921) (node p1921 p1921)) p1921))) (node (node (node (node p1921 p1921) (node p1921 p1921)) p1921) p1921))))) (node (node (node (node p1921 p1921) (node p1921 p1921)) (node (node (node (node p1921 p1921) p1924) (node (node p1921 p1921) (node (node (node p1921 p1921) (node p1921 p1921)) p1921))) (node (node (node (node p1921 p1921) (node p1921 p1921)) p1921) p1921))) p1921)) := by
                        intro h
                        obtain ⟨p1965, p1966, p1967, ea, eb⟩ := c1_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn189 : ¬ c2 (node (node (node (node p1921 p1921) (node p1921 p1921)) v2) (node (node (node p1921 p1921) (node p1921 p1921)) (node (node (node (node (node p1921 p1921) (node p1921 p1921)) p1922) (node (node (node p1921 p1921) (node p1921 p1921)) (node (node (node (node p1921 p1921) p1923) (node (node p1921 p1921) (node (node (node p1921 p1921) (node p1921 p1921)) (node (node (node (node p1921 p1921) p1924) (node (node p1921 p1921) (node (node (node p1921 p1921) (node p1921 p1921)) p1921))) (node (node (node (node p1921 p1921) (node p1921 p1921)) p1921) p1921))))) (node (node (node (node p1921 p1921) (node p1921 p1921)) (node (node (node (node p1921 p1921) p1924) (node (node p1921 p1921) (node (node (node p1921 p1921) (node p1921 p1921)) p1921))) (node (node (node (node p1921 p1921) (node p1921 p1921)) p1921) p1921))) p1921)))) (node (node (node (node p1921 p1921) p1924) (node (node p1921 p1921) (node (node (node p1921 p1921) (node p1921 p1921)) p1921))) (node (node (node (node p1921 p1921) (node p1921 p1921)) p1921) p1921))))) (node (node (node (node p1921 p1921) p1923) (node (node p1921 p1921) (node (node (node p1921 p1921) (node p1921 p1921)) (node (node (node (node p1921 p1921) p1924) (node (node p1921 p1921) (node (node (node p1921 p1921) (node p1921 p1921)) p1921))) (node (node (node (node p1921 p1921) (node p1921 p1921)) p1921) p1921))))) (node (node (node (node p1921 p1921) (node p1921 p1921)) (node (node (node (node p1921 p1921) p1924) (node (node p1921 p1921) (node (node (node p1921 p1921) (node p1921 p1921)) p1921))) (node (node (node (node p1921 p1921) (node p1921 p1921)) p1921) p1921))) p1921)) := by
                        intro h
                        obtain ⟨p1968, p1969, p1970, p1971, ea, eb⟩ := c2_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn190 : ¬ c3 (node (node (node (node p1921 p1921) (node p1921 p1921)) v2) (node (node (node p1921 p1921) (node p1921 p1921)) (node (node (node (node (node p1921 p1921) (node p1921 p1921)) p1922) (node (node (node p1921 p1921) (node p1921 p1921)) (node (node (node (node p1921 p1921) p1923) (node (node p1921 p1921) (node (node (node p1921 p1921) (node p1921 p1921)) (node (node (node (node p1921 p1921) p1924) (node (node p1921 p1921) (node (node (node p1921 p1921) (node p1921 p1921)) p1921))) (node (node (node (node p1921 p1921) (node p1921 p1921)) p1921) p1921))))) (node (node (node (node p1921 p1921) (node p1921 p1921)) (node (node (node (node p1921 p1921) p1924) (node (node p1921 p1921) (node (node (node p1921 p1921) (node p1921 p1921)) p1921))) (node (node (node (node p1921 p1921) (node p1921 p1921)) p1921) p1921))) p1921)))) (node (node (node (node p1921 p1921) p1924) (node (node p1921 p1921) (node (node (node p1921 p1921) (node p1921 p1921)) p1921))) (node (node (node (node p1921 p1921) (node p1921 p1921)) p1921) p1921))))) (node (node (node (node p1921 p1921) p1923) (node (node p1921 p1921) (node (node (node p1921 p1921) (node p1921 p1921)) (node (node (node (node p1921 p1921) p1924) (node (node p1921 p1921) (node (node (node p1921 p1921) (node p1921 p1921)) p1921))) (node (node (node (node p1921 p1921) (node p1921 p1921)) p1921) p1921))))) (node (node (node (node p1921 p1921) (node p1921 p1921)) (node (node (node (node p1921 p1921) p1924) (node (node p1921 p1921) (node (node (node p1921 p1921) (node p1921 p1921)) p1921))) (node (node (node (node p1921 p1921) (node p1921 p1921)) p1921) p1921))) p1921)) := by
                        intro h
                        obtain ⟨p1972, p1973, p1974, p1975, p1976, p1977, ea, eb⟩ := c3_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn191 : ¬ c4 (node (node (node (node p1921 p1921) (node p1921 p1921)) v2) (node (node (node p1921 p1921) (node p1921 p1921)) (node (node (node (node (node p1921 p1921) (node p1921 p1921)) p1922) (node (node (node p1921 p1921) (node p1921 p1921)) (node (node (node (node p1921 p1921) p1923) (node (node p1921 p1921) (node (node (node p1921 p1921) (node p1921 p1921)) (node (node (node (node p1921 p1921) p1924) (node (node p1921 p1921) (node (node (node p1921 p1921) (node p1921 p1921)) p1921))) (node (node (node (node p1921 p1921) (node p1921 p1921)) p1921) p1921))))) (node (node (node (node p1921 p1921) (node p1921 p1921)) (node (node (node (node p1921 p1921) p1924) (node (node p1921 p1921) (node (node (node p1921 p1921) (node p1921 p1921)) p1921))) (node (node (node (node p1921 p1921) (node p1921 p1921)) p1921) p1921))) p1921)))) (node (node (node (node p1921 p1921) p1924) (node (node p1921 p1921) (node (node (node p1921 p1921) (node p1921 p1921)) p1921))) (node (node (node (node p1921 p1921) (node p1921 p1921)) p1921) p1921))))) (node (node (node (node p1921 p1921) p1923) (node (node p1921 p1921) (node (node (node p1921 p1921) (node p1921 p1921)) (node (node (node (node p1921 p1921) p1924) (node (node p1921 p1921) (node (node (node p1921 p1921) (node p1921 p1921)) p1921))) (node (node (node (node p1921 p1921) (node p1921 p1921)) p1921) p1921))))) (node (node (node (node p1921 p1921) (node p1921 p1921)) (node (node (node (node p1921 p1921) p1924) (node (node p1921 p1921) (node (node (node p1921 p1921) (node p1921 p1921)) p1921))) (node (node (node (node p1921 p1921) (node p1921 p1921)) p1921) p1921))) p1921)) := by
                        intro h
                        obtain ⟨p1978, p1979, p1980, ea, eb⟩ := c4_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn192 : ¬ c5 (node (node (node (node p1921 p1921) (node p1921 p1921)) v2) (node (node (node p1921 p1921) (node p1921 p1921)) (node (node (node (node (node p1921 p1921) (node p1921 p1921)) p1922) (node (node (node p1921 p1921) (node p1921 p1921)) (node (node (node (node p1921 p1921) p1923) (node (node p1921 p1921) (node (node (node p1921 p1921) (node p1921 p1921)) (node (node (node (node p1921 p1921) p1924) (node (node p1921 p1921) (node (node (node p1921 p1921) (node p1921 p1921)) p1921))) (node (node (node (node p1921 p1921) (node p1921 p1921)) p1921) p1921))))) (node (node (node (node p1921 p1921) (node p1921 p1921)) (node (node (node (node p1921 p1921) p1924) (node (node p1921 p1921) (node (node (node p1921 p1921) (node p1921 p1921)) p1921))) (node (node (node (node p1921 p1921) (node p1921 p1921)) p1921) p1921))) p1921)))) (node (node (node (node p1921 p1921) p1924) (node (node p1921 p1921) (node (node (node p1921 p1921) (node p1921 p1921)) p1921))) (node (node (node (node p1921 p1921) (node p1921 p1921)) p1921) p1921))))) (node (node (node (node p1921 p1921) p1923) (node (node p1921 p1921) (node (node (node p1921 p1921) (node p1921 p1921)) (node (node (node (node p1921 p1921) p1924) (node (node p1921 p1921) (node (node (node p1921 p1921) (node p1921 p1921)) p1921))) (node (node (node (node p1921 p1921) (node p1921 p1921)) p1921) p1921))))) (node (node (node (node p1921 p1921) (node p1921 p1921)) (node (node (node (node p1921 p1921) p1924) (node (node p1921 p1921) (node (node (node p1921 p1921) (node p1921 p1921)) p1921))) (node (node (node (node p1921 p1921) (node p1921 p1921)) p1921) p1921))) p1921)) := by
                        intro h
                        obtain ⟨p1981, p1982, p1983, ea, eb⟩ := c5_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn193 : ¬ c6 (node (node (node (node p1921 p1921) (node p1921 p1921)) v2) (node (node (node p1921 p1921) (node p1921 p1921)) (node (node (node (node (node p1921 p1921) (node p1921 p1921)) p1922) (node (node (node p1921 p1921) (node p1921 p1921)) (node (node (node (node p1921 p1921) p1923) (node (node p1921 p1921) (node (node (node p1921 p1921) (node p1921 p1921)) (node (node (node (node p1921 p1921) p1924) (node (node p1921 p1921) (node (node (node p1921 p1921) (node p1921 p1921)) p1921))) (node (node (node (node p1921 p1921) (node p1921 p1921)) p1921) p1921))))) (node (node (node (node p1921 p1921) (node p1921 p1921)) (node (node (node (node p1921 p1921) p1924) (node (node p1921 p1921) (node (node (node p1921 p1921) (node p1921 p1921)) p1921))) (node (node (node (node p1921 p1921) (node p1921 p1921)) p1921) p1921))) p1921)))) (node (node (node (node p1921 p1921) p1924) (node (node p1921 p1921) (node (node (node p1921 p1921) (node p1921 p1921)) p1921))) (node (node (node (node p1921 p1921) (node p1921 p1921)) p1921) p1921))))) (node (node (node (node p1921 p1921) p1923) (node (node p1921 p1921) (node (node (node p1921 p1921) (node p1921 p1921)) (node (node (node (node p1921 p1921) p1924) (node (node p1921 p1921) (node (node (node p1921 p1921) (node p1921 p1921)) p1921))) (node (node (node (node p1921 p1921) (node p1921 p1921)) p1921) p1921))))) (node (node (node (node p1921 p1921) (node p1921 p1921)) (node (node (node (node p1921 p1921) p1924) (node (node p1921 p1921) (node (node (node p1921 p1921) (node p1921 p1921)) p1921))) (node (node (node (node p1921 p1921) (node p1921 p1921)) p1921) p1921))) p1921)) := by
                        intro h
                        obtain ⟨p1984, p1985, p1986, ea, eb⟩ := c6_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn194 : ¬ c7 (node (node (node (node p1921 p1921) (node p1921 p1921)) v2) (node (node (node p1921 p1921) (node p1921 p1921)) (node (node (node (node (node p1921 p1921) (node p1921 p1921)) p1922) (node (node (node p1921 p1921) (node p1921 p1921)) (node (node (node (node p1921 p1921) p1923) (node (node p1921 p1921) (node (node (node p1921 p1921) (node p1921 p1921)) (node (node (node (node p1921 p1921) p1924) (node (node p1921 p1921) (node (node (node p1921 p1921) (node p1921 p1921)) p1921))) (node (node (node (node p1921 p1921) (node p1921 p1921)) p1921) p1921))))) (node (node (node (node p1921 p1921) (node p1921 p1921)) (node (node (node (node p1921 p1921) p1924) (node (node p1921 p1921) (node (node (node p1921 p1921) (node p1921 p1921)) p1921))) (node (node (node (node p1921 p1921) (node p1921 p1921)) p1921) p1921))) p1921)))) (node (node (node (node p1921 p1921) p1924) (node (node p1921 p1921) (node (node (node p1921 p1921) (node p1921 p1921)) p1921))) (node (node (node (node p1921 p1921) (node p1921 p1921)) p1921) p1921))))) (node (node (node (node p1921 p1921) p1923) (node (node p1921 p1921) (node (node (node p1921 p1921) (node p1921 p1921)) (node (node (node (node p1921 p1921) p1924) (node (node p1921 p1921) (node (node (node p1921 p1921) (node p1921 p1921)) p1921))) (node (node (node (node p1921 p1921) (node p1921 p1921)) p1921) p1921))))) (node (node (node (node p1921 p1921) (node p1921 p1921)) (node (node (node (node p1921 p1921) p1924) (node (node p1921 p1921) (node (node (node p1921 p1921) (node p1921 p1921)) p1921))) (node (node (node (node p1921 p1921) (node p1921 p1921)) p1921) p1921))) p1921)) := by
                        intro h
                        obtain ⟨p1987, p1988, p1989, p1990, p1991, ea, eb⟩ := c7_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn195 : ¬ c8 (node (node (node (node p1921 p1921) (node p1921 p1921)) v2) (node (node (node p1921 p1921) (node p1921 p1921)) (node (node (node (node (node p1921 p1921) (node p1921 p1921)) p1922) (node (node (node p1921 p1921) (node p1921 p1921)) (node (node (node (node p1921 p1921) p1923) (node (node p1921 p1921) (node (node (node p1921 p1921) (node p1921 p1921)) (node (node (node (node p1921 p1921) p1924) (node (node p1921 p1921) (node (node (node p1921 p1921) (node p1921 p1921)) p1921))) (node (node (node (node p1921 p1921) (node p1921 p1921)) p1921) p1921))))) (node (node (node (node p1921 p1921) (node p1921 p1921)) (node (node (node (node p1921 p1921) p1924) (node (node p1921 p1921) (node (node (node p1921 p1921) (node p1921 p1921)) p1921))) (node (node (node (node p1921 p1921) (node p1921 p1921)) p1921) p1921))) p1921)))) (node (node (node (node p1921 p1921) p1924) (node (node p1921 p1921) (node (node (node p1921 p1921) (node p1921 p1921)) p1921))) (node (node (node (node p1921 p1921) (node p1921 p1921)) p1921) p1921))))) (node (node (node (node p1921 p1921) p1923) (node (node p1921 p1921) (node (node (node p1921 p1921) (node p1921 p1921)) (node (node (node (node p1921 p1921) p1924) (node (node p1921 p1921) (node (node (node p1921 p1921) (node p1921 p1921)) p1921))) (node (node (node (node p1921 p1921) (node p1921 p1921)) p1921) p1921))))) (node (node (node (node p1921 p1921) (node p1921 p1921)) (node (node (node (node p1921 p1921) p1924) (node (node p1921 p1921) (node (node (node p1921 p1921) (node p1921 p1921)) p1921))) (node (node (node (node p1921 p1921) (node p1921 p1921)) p1921) p1921))) p1921)) := by
                        intro h
                        obtain ⟨p1992, p1993, p1994, p1995, ea, eb⟩ := c8_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn196 : ¬ c9 (node (node (node (node p1921 p1921) (node p1921 p1921)) v2) (node (node (node p1921 p1921) (node p1921 p1921)) (node (node (node (node (node p1921 p1921) (node p1921 p1921)) p1922) (node (node (node p1921 p1921) (node p1921 p1921)) (node (node (node (node p1921 p1921) p1923) (node (node p1921 p1921) (node (node (node p1921 p1921) (node p1921 p1921)) (node (node (node (node p1921 p1921) p1924) (node (node p1921 p1921) (node (node (node p1921 p1921) (node p1921 p1921)) p1921))) (node (node (node (node p1921 p1921) (node p1921 p1921)) p1921) p1921))))) (node (node (node (node p1921 p1921) (node p1921 p1921)) (node (node (node (node p1921 p1921) p1924) (node (node p1921 p1921) (node (node (node p1921 p1921) (node p1921 p1921)) p1921))) (node (node (node (node p1921 p1921) (node p1921 p1921)) p1921) p1921))) p1921)))) (node (node (node (node p1921 p1921) p1924) (node (node p1921 p1921) (node (node (node p1921 p1921) (node p1921 p1921)) p1921))) (node (node (node (node p1921 p1921) (node p1921 p1921)) p1921) p1921))))) (node (node (node (node p1921 p1921) p1923) (node (node p1921 p1921) (node (node (node p1921 p1921) (node p1921 p1921)) (node (node (node (node p1921 p1921) p1924) (node (node p1921 p1921) (node (node (node p1921 p1921) (node p1921 p1921)) p1921))) (node (node (node (node p1921 p1921) (node p1921 p1921)) p1921) p1921))))) (node (node (node (node p1921 p1921) (node p1921 p1921)) (node (node (node (node p1921 p1921) p1924) (node (node p1921 p1921) (node (node (node p1921 p1921) (node p1921 p1921)) p1921))) (node (node (node (node p1921 p1921) (node p1921 p1921)) p1921) p1921))) p1921)) := by
                        intro h
                        obtain ⟨p1996, p1997, p1998, p1999, p2000, ea, eb⟩ := c9_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn197 : ¬ c10 (node (node (node (node p1921 p1921) (node p1921 p1921)) v2) (node (node (node p1921 p1921) (node p1921 p1921)) (node (node (node (node (node p1921 p1921) (node p1921 p1921)) p1922) (node (node (node p1921 p1921) (node p1921 p1921)) (node (node (node (node p1921 p1921) p1923) (node (node p1921 p1921) (node (node (node p1921 p1921) (node p1921 p1921)) (node (node (node (node p1921 p1921) p1924) (node (node p1921 p1921) (node (node (node p1921 p1921) (node p1921 p1921)) p1921))) (node (node (node (node p1921 p1921) (node p1921 p1921)) p1921) p1921))))) (node (node (node (node p1921 p1921) (node p1921 p1921)) (node (node (node (node p1921 p1921) p1924) (node (node p1921 p1921) (node (node (node p1921 p1921) (node p1921 p1921)) p1921))) (node (node (node (node p1921 p1921) (node p1921 p1921)) p1921) p1921))) p1921)))) (node (node (node (node p1921 p1921) p1924) (node (node p1921 p1921) (node (node (node p1921 p1921) (node p1921 p1921)) p1921))) (node (node (node (node p1921 p1921) (node p1921 p1921)) p1921) p1921))))) (node (node (node (node p1921 p1921) p1923) (node (node p1921 p1921) (node (node (node p1921 p1921) (node p1921 p1921)) (node (node (node (node p1921 p1921) p1924) (node (node p1921 p1921) (node (node (node p1921 p1921) (node p1921 p1921)) p1921))) (node (node (node (node p1921 p1921) (node p1921 p1921)) p1921) p1921))))) (node (node (node (node p1921 p1921) (node p1921 p1921)) (node (node (node (node p1921 p1921) p1924) (node (node p1921 p1921) (node (node (node p1921 p1921) (node p1921 p1921)) p1921))) (node (node (node (node p1921 p1921) (node p1921 p1921)) p1921) p1921))) p1921)) := by
                        intro h
                        obtain ⟨p2001, p2002, p2003, p2004, ea, eb⟩ := c10_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      rw [op_free hn188 hn189 hn190 hn191 hn192 hn193 hn194 hn195 hn196 hn197]
                      show (node (node (node (node (node p1921 p1921) (node p1921 p1921)) p1922) (node (node (node p1921 p1921) (node p1921 p1921)) (node (node (node (node p1921 p1921) p1923) (node (node p1921 p1921) (node (node (node p1921 p1921) (node p1921 p1921)) (node (node (node (node p1921 p1921) p1924) (node (node p1921 p1921) (node (node (node p1921 p1921) (node p1921 p1921)) p1921))) (node (node (node (node p1921 p1921) (node p1921 p1921)) p1921) p1921))))) (node (node (node (node p1921 p1921) (node p1921 p1921)) (node (node (node (node p1921 p1921) p1924) (node (node p1921 p1921) (node (node (node p1921 p1921) (node p1921 p1921)) p1921))) (node (node (node (node p1921 p1921) (node p1921 p1921)) p1921) p1921))) p1921)))) (node (node (node (node p1921 p1921) p1924) (node (node p1921 p1921) (node (node (node p1921 p1921) (node p1921 p1921)) p1921))) (node (node (node (node p1921 p1921) (node p1921 p1921)) p1921) p1921))) = (op (node (node (node (node (node p1921 p1921) (node p1921 p1921)) v2) (node (node (node p1921 p1921) (node p1921 p1921)) (node (node (node (node (node p1921 p1921) (node p1921 p1921)) p1922) (node (node (node p1921 p1921) (node p1921 p1921)) (node (node (node (node p1921 p1921) p1923) (node (node p1921 p1921) (node (node (node p1921 p1921) (node p1921 p1921)) (node (node (node (node p1921 p1921) p1924) (node (node p1921 p1921) (node (node (node p1921 p1921) (node p1921 p1921)) p1921))) (node (node (node (node p1921 p1921) (node p1921 p1921)) p1921) p1921))))) (node (node (node (node p1921 p1921) (node p1921 p1921)) (node (node (node (node p1921 p1921) p1924) (node (node p1921 p1921) (node (node (node p1921 p1921) (node p1921 p1921)) p1921))) (node (node (node (node p1921 p1921) (node p1921 p1921)) p1921) p1921))) p1921)))) (node (node (node (node p1921 p1921) p1924) (node (node p1921 p1921) (node (node (node p1921 p1921) (node p1921 p1921)) p1921))) (node (node (node (node p1921 p1921) (node p1921 p1921)) p1921) p1921))))) (node (node (node (node p1921 p1921) p1923) (node (node p1921 p1921) (node (node (node p1921 p1921) (node p1921 p1921)) (node (node (node (node p1921 p1921) p1924) (node (node p1921 p1921) (node (node (node p1921 p1921) (node p1921 p1921)) p1921))) (node (node (node (node p1921 p1921) (node p1921 p1921)) p1921) p1921))))) (node (node (node (node p1921 p1921) (node p1921 p1921)) (node (node (node (node p1921 p1921) p1924) (node (node p1921 p1921) (node (node (node p1921 p1921) (node p1921 p1921)) p1921))) (node (node (node (node p1921 p1921) (node p1921 p1921)) p1921) p1921))) p1921))) (node p1921 p1921))
                      have hn198 : ¬ c1 (node (node (node (node (node p1921 p1921) (node p1921 p1921)) v2) (node (node (node p1921 p1921) (node p1921 p1921)) (node (node (node (node (node p1921 p1921) (node p1921 p1921)) p1922) (node (node (node p1921 p1921) (node p1921 p1921)) (node (node (node (node p1921 p1921) p1923) (node (node p1921 p1921) (node (node (node p1921 p1921) (node p1921 p1921)) (node (node (node (node p1921 p1921) p1924) (node (node p1921 p1921) (node (node (node p1921 p1921) (node p1921 p1921)) p1921))) (node (node (node (node p1921 p1921) (node p1921 p1921)) p1921) p1921))))) (node (node (node (node p1921 p1921) (node p1921 p1921)) (node (node (node (node p1921 p1921) p1924) (node (node p1921 p1921) (node (node (node p1921 p1921) (node p1921 p1921)) p1921))) (node (node (node (node p1921 p1921) (node p1921 p1921)) p1921) p1921))) p1921)))) (node (node (node (node p1921 p1921) p1924) (node (node p1921 p1921) (node (node (node p1921 p1921) (node p1921 p1921)) p1921))) (node (node (node (node p1921 p1921) (node p1921 p1921)) p1921) p1921))))) (node (node (node (node p1921 p1921) p1923) (node (node p1921 p1921) (node (node (node p1921 p1921) (node p1921 p1921)) (node (node (node (node p1921 p1921) p1924) (node (node p1921 p1921) (node (node (node p1921 p1921) (node p1921 p1921)) p1921))) (node (node (node (node p1921 p1921) (node p1921 p1921)) p1921) p1921))))) (node (node (node (node p1921 p1921) (node p1921 p1921)) (node (node (node (node p1921 p1921) p1924) (node (node p1921 p1921) (node (node (node p1921 p1921) (node p1921 p1921)) p1921))) (node (node (node (node p1921 p1921) (node p1921 p1921)) p1921) p1921))) p1921))) (node p1921 p1921) := by
                        intro h
                        obtain ⟨p2005, p2006, p2007, ea, eb⟩ := c1_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn199 : ¬ c2 (node (node (node (node (node p1921 p1921) (node p1921 p1921)) v2) (node (node (node p1921 p1921) (node p1921 p1921)) (node (node (node (node (node p1921 p1921) (node p1921 p1921)) p1922) (node (node (node p1921 p1921) (node p1921 p1921)) (node (node (node (node p1921 p1921) p1923) (node (node p1921 p1921) (node (node (node p1921 p1921) (node p1921 p1921)) (node (node (node (node p1921 p1921) p1924) (node (node p1921 p1921) (node (node (node p1921 p1921) (node p1921 p1921)) p1921))) (node (node (node (node p1921 p1921) (node p1921 p1921)) p1921) p1921))))) (node (node (node (node p1921 p1921) (node p1921 p1921)) (node (node (node (node p1921 p1921) p1924) (node (node p1921 p1921) (node (node (node p1921 p1921) (node p1921 p1921)) p1921))) (node (node (node (node p1921 p1921) (node p1921 p1921)) p1921) p1921))) p1921)))) (node (node (node (node p1921 p1921) p1924) (node (node p1921 p1921) (node (node (node p1921 p1921) (node p1921 p1921)) p1921))) (node (node (node (node p1921 p1921) (node p1921 p1921)) p1921) p1921))))) (node (node (node (node p1921 p1921) p1923) (node (node p1921 p1921) (node (node (node p1921 p1921) (node p1921 p1921)) (node (node (node (node p1921 p1921) p1924) (node (node p1921 p1921) (node (node (node p1921 p1921) (node p1921 p1921)) p1921))) (node (node (node (node p1921 p1921) (node p1921 p1921)) p1921) p1921))))) (node (node (node (node p1921 p1921) (node p1921 p1921)) (node (node (node (node p1921 p1921) p1924) (node (node p1921 p1921) (node (node (node p1921 p1921) (node p1921 p1921)) p1921))) (node (node (node (node p1921 p1921) (node p1921 p1921)) p1921) p1921))) p1921))) (node p1921 p1921) := by
                        intro h
                        obtain ⟨p2008, p2009, p2010, p2011, ea, eb⟩ := c2_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn200 : ¬ c3 (node (node (node (node (node p1921 p1921) (node p1921 p1921)) v2) (node (node (node p1921 p1921) (node p1921 p1921)) (node (node (node (node (node p1921 p1921) (node p1921 p1921)) p1922) (node (node (node p1921 p1921) (node p1921 p1921)) (node (node (node (node p1921 p1921) p1923) (node (node p1921 p1921) (node (node (node p1921 p1921) (node p1921 p1921)) (node (node (node (node p1921 p1921) p1924) (node (node p1921 p1921) (node (node (node p1921 p1921) (node p1921 p1921)) p1921))) (node (node (node (node p1921 p1921) (node p1921 p1921)) p1921) p1921))))) (node (node (node (node p1921 p1921) (node p1921 p1921)) (node (node (node (node p1921 p1921) p1924) (node (node p1921 p1921) (node (node (node p1921 p1921) (node p1921 p1921)) p1921))) (node (node (node (node p1921 p1921) (node p1921 p1921)) p1921) p1921))) p1921)))) (node (node (node (node p1921 p1921) p1924) (node (node p1921 p1921) (node (node (node p1921 p1921) (node p1921 p1921)) p1921))) (node (node (node (node p1921 p1921) (node p1921 p1921)) p1921) p1921))))) (node (node (node (node p1921 p1921) p1923) (node (node p1921 p1921) (node (node (node p1921 p1921) (node p1921 p1921)) (node (node (node (node p1921 p1921) p1924) (node (node p1921 p1921) (node (node (node p1921 p1921) (node p1921 p1921)) p1921))) (node (node (node (node p1921 p1921) (node p1921 p1921)) p1921) p1921))))) (node (node (node (node p1921 p1921) (node p1921 p1921)) (node (node (node (node p1921 p1921) p1924) (node (node p1921 p1921) (node (node (node p1921 p1921) (node p1921 p1921)) p1921))) (node (node (node (node p1921 p1921) (node p1921 p1921)) p1921) p1921))) p1921))) (node p1921 p1921) := by
                        intro h
                        obtain ⟨p2012, p2013, p2014, p2015, p2016, p2017, ea, eb⟩ := c3_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn201 : ¬ c4 (node (node (node (node (node p1921 p1921) (node p1921 p1921)) v2) (node (node (node p1921 p1921) (node p1921 p1921)) (node (node (node (node (node p1921 p1921) (node p1921 p1921)) p1922) (node (node (node p1921 p1921) (node p1921 p1921)) (node (node (node (node p1921 p1921) p1923) (node (node p1921 p1921) (node (node (node p1921 p1921) (node p1921 p1921)) (node (node (node (node p1921 p1921) p1924) (node (node p1921 p1921) (node (node (node p1921 p1921) (node p1921 p1921)) p1921))) (node (node (node (node p1921 p1921) (node p1921 p1921)) p1921) p1921))))) (node (node (node (node p1921 p1921) (node p1921 p1921)) (node (node (node (node p1921 p1921) p1924) (node (node p1921 p1921) (node (node (node p1921 p1921) (node p1921 p1921)) p1921))) (node (node (node (node p1921 p1921) (node p1921 p1921)) p1921) p1921))) p1921)))) (node (node (node (node p1921 p1921) p1924) (node (node p1921 p1921) (node (node (node p1921 p1921) (node p1921 p1921)) p1921))) (node (node (node (node p1921 p1921) (node p1921 p1921)) p1921) p1921))))) (node (node (node (node p1921 p1921) p1923) (node (node p1921 p1921) (node (node (node p1921 p1921) (node p1921 p1921)) (node (node (node (node p1921 p1921) p1924) (node (node p1921 p1921) (node (node (node p1921 p1921) (node p1921 p1921)) p1921))) (node (node (node (node p1921 p1921) (node p1921 p1921)) p1921) p1921))))) (node (node (node (node p1921 p1921) (node p1921 p1921)) (node (node (node (node p1921 p1921) p1924) (node (node p1921 p1921) (node (node (node p1921 p1921) (node p1921 p1921)) p1921))) (node (node (node (node p1921 p1921) (node p1921 p1921)) p1921) p1921))) p1921))) (node p1921 p1921) := by
                        intro h
                        obtain ⟨p2018, p2019, p2020, ea, eb⟩ := c4_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn202 : ¬ c5 (node (node (node (node (node p1921 p1921) (node p1921 p1921)) v2) (node (node (node p1921 p1921) (node p1921 p1921)) (node (node (node (node (node p1921 p1921) (node p1921 p1921)) p1922) (node (node (node p1921 p1921) (node p1921 p1921)) (node (node (node (node p1921 p1921) p1923) (node (node p1921 p1921) (node (node (node p1921 p1921) (node p1921 p1921)) (node (node (node (node p1921 p1921) p1924) (node (node p1921 p1921) (node (node (node p1921 p1921) (node p1921 p1921)) p1921))) (node (node (node (node p1921 p1921) (node p1921 p1921)) p1921) p1921))))) (node (node (node (node p1921 p1921) (node p1921 p1921)) (node (node (node (node p1921 p1921) p1924) (node (node p1921 p1921) (node (node (node p1921 p1921) (node p1921 p1921)) p1921))) (node (node (node (node p1921 p1921) (node p1921 p1921)) p1921) p1921))) p1921)))) (node (node (node (node p1921 p1921) p1924) (node (node p1921 p1921) (node (node (node p1921 p1921) (node p1921 p1921)) p1921))) (node (node (node (node p1921 p1921) (node p1921 p1921)) p1921) p1921))))) (node (node (node (node p1921 p1921) p1923) (node (node p1921 p1921) (node (node (node p1921 p1921) (node p1921 p1921)) (node (node (node (node p1921 p1921) p1924) (node (node p1921 p1921) (node (node (node p1921 p1921) (node p1921 p1921)) p1921))) (node (node (node (node p1921 p1921) (node p1921 p1921)) p1921) p1921))))) (node (node (node (node p1921 p1921) (node p1921 p1921)) (node (node (node (node p1921 p1921) p1924) (node (node p1921 p1921) (node (node (node p1921 p1921) (node p1921 p1921)) p1921))) (node (node (node (node p1921 p1921) (node p1921 p1921)) p1921) p1921))) p1921))) (node p1921 p1921) := by
                        intro h
                        obtain ⟨p2021, p2022, p2023, ea, eb⟩ := c5_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn203 : ¬ c6 (node (node (node (node (node p1921 p1921) (node p1921 p1921)) v2) (node (node (node p1921 p1921) (node p1921 p1921)) (node (node (node (node (node p1921 p1921) (node p1921 p1921)) p1922) (node (node (node p1921 p1921) (node p1921 p1921)) (node (node (node (node p1921 p1921) p1923) (node (node p1921 p1921) (node (node (node p1921 p1921) (node p1921 p1921)) (node (node (node (node p1921 p1921) p1924) (node (node p1921 p1921) (node (node (node p1921 p1921) (node p1921 p1921)) p1921))) (node (node (node (node p1921 p1921) (node p1921 p1921)) p1921) p1921))))) (node (node (node (node p1921 p1921) (node p1921 p1921)) (node (node (node (node p1921 p1921) p1924) (node (node p1921 p1921) (node (node (node p1921 p1921) (node p1921 p1921)) p1921))) (node (node (node (node p1921 p1921) (node p1921 p1921)) p1921) p1921))) p1921)))) (node (node (node (node p1921 p1921) p1924) (node (node p1921 p1921) (node (node (node p1921 p1921) (node p1921 p1921)) p1921))) (node (node (node (node p1921 p1921) (node p1921 p1921)) p1921) p1921))))) (node (node (node (node p1921 p1921) p1923) (node (node p1921 p1921) (node (node (node p1921 p1921) (node p1921 p1921)) (node (node (node (node p1921 p1921) p1924) (node (node p1921 p1921) (node (node (node p1921 p1921) (node p1921 p1921)) p1921))) (node (node (node (node p1921 p1921) (node p1921 p1921)) p1921) p1921))))) (node (node (node (node p1921 p1921) (node p1921 p1921)) (node (node (node (node p1921 p1921) p1924) (node (node p1921 p1921) (node (node (node p1921 p1921) (node p1921 p1921)) p1921))) (node (node (node (node p1921 p1921) (node p1921 p1921)) p1921) p1921))) p1921))) (node p1921 p1921) := by
                        intro h
                        obtain ⟨p2024, p2025, p2026, ea, eb⟩ := c6_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hy204 : c7 (node (node (node (node (node p1921 p1921) (node p1921 p1921)) v2) (node (node (node p1921 p1921) (node p1921 p1921)) (node (node (node (node (node p1921 p1921) (node p1921 p1921)) p1922) (node (node (node p1921 p1921) (node p1921 p1921)) (node (node (node (node p1921 p1921) p1923) (node (node p1921 p1921) (node (node (node p1921 p1921) (node p1921 p1921)) (node (node (node (node p1921 p1921) p1924) (node (node p1921 p1921) (node (node (node p1921 p1921) (node p1921 p1921)) p1921))) (node (node (node (node p1921 p1921) (node p1921 p1921)) p1921) p1921))))) (node (node (node (node p1921 p1921) (node p1921 p1921)) (node (node (node (node p1921 p1921) p1924) (node (node p1921 p1921) (node (node (node p1921 p1921) (node p1921 p1921)) p1921))) (node (node (node (node p1921 p1921) (node p1921 p1921)) p1921) p1921))) p1921)))) (node (node (node (node p1921 p1921) p1924) (node (node p1921 p1921) (node (node (node p1921 p1921) (node p1921 p1921)) p1921))) (node (node (node (node p1921 p1921) (node p1921 p1921)) p1921) p1921))))) (node (node (node (node p1921 p1921) p1923) (node (node p1921 p1921) (node (node (node p1921 p1921) (node p1921 p1921)) (node (node (node (node p1921 p1921) p1924) (node (node p1921 p1921) (node (node (node p1921 p1921) (node p1921 p1921)) p1921))) (node (node (node (node p1921 p1921) (node p1921 p1921)) p1921) p1921))))) (node (node (node (node p1921 p1921) (node p1921 p1921)) (node (node (node (node p1921 p1921) p1924) (node (node p1921 p1921) (node (node (node p1921 p1921) (node p1921 p1921)) p1921))) (node (node (node (node p1921 p1921) (node p1921 p1921)) p1921) p1921))) p1921))) (node p1921 p1921) := c7_intro p1921 v2 p1922 p1923 (node (node (node (node p1921 p1921) p1924) (node (node p1921 p1921) (node (node (node p1921 p1921) (node p1921 p1921)) p1921))) (node (node (node (node p1921 p1921) (node p1921 p1921)) p1921) p1921))
                      rw [op_c7 hn198 hn199 hn200 hn201 hn202 hn203 hy204]
                      show (node (node (node (node (node p1921 p1921) (node p1921 p1921)) p1922) (node (node (node p1921 p1921) (node p1921 p1921)) (node (node (node (node p1921 p1921) p1923) (node (node p1921 p1921) (node (node (node p1921 p1921) (node p1921 p1921)) (node (node (node (node p1921 p1921) p1924) (node (node p1921 p1921) (node (node (node p1921 p1921) (node p1921 p1921)) p1921))) (node (node (node (node p1921 p1921) (node p1921 p1921)) p1921) p1921))))) (node (node (node (node p1921 p1921) (node p1921 p1921)) (node (node (node (node p1921 p1921) p1924) (node (node p1921 p1921) (node (node (node p1921 p1921) (node p1921 p1921)) p1921))) (node (node (node (node p1921 p1921) (node p1921 p1921)) p1921) p1921))) p1921)))) (node (node (node (node p1921 p1921) p1924) (node (node p1921 p1921) (node (node (node p1921 p1921) (node p1921 p1921)) p1921))) (node (node (node (node p1921 p1921) (node p1921 p1921)) p1921) p1921))) = (node (node (node (node (node p1921 p1921) (node p1921 p1921)) p1922) (node (node (node p1921 p1921) (node p1921 p1921)) (node (node (node (node p1921 p1921) p1923) (node (node p1921 p1921) (node (node (node p1921 p1921) (node p1921 p1921)) (node (node (node (node p1921 p1921) p1924) (node (node p1921 p1921) (node (node (node p1921 p1921) (node p1921 p1921)) p1921))) (node (node (node (node p1921 p1921) (node p1921 p1921)) p1921) p1921))))) (node (node (node (node p1921 p1921) (node p1921 p1921)) (node (node (node (node p1921 p1921) p1924) (node (node p1921 p1921) (node (node (node p1921 p1921) (node p1921 p1921)) p1921))) (node (node (node (node p1921 p1921) (node p1921 p1921)) p1921) p1921))) p1921)))) (node (node (node (node p1921 p1921) p1924) (node (node p1921 p1921) (node (node (node p1921 p1921) (node p1921 p1921)) p1921))) (node (node (node (node p1921 p1921) (node p1921 p1921)) p1921) p1921)))
                      rfl
                    · rw [op_free hm41 hm58 hm72 hm86 hm105 hm119 hm137 hm151 hm169 hm187]
                      show v0 = (op (op (node (node (node v1 v1) v2) (node (node v1 v1) v0)) (node v0 v1)) v1)
                      have hn205 : ¬ c1 (node (node (node v1 v1) v2) (node (node v1 v1) v0)) (node v0 v1) := by
                        intro h
                        obtain ⟨p2032, p2033, p2034, ea, eb⟩ := c1_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn206 : ¬ c2 (node (node (node v1 v1) v2) (node (node v1 v1) v0)) (node v0 v1) := by
                        intro h
                        obtain ⟨p2035, p2036, p2037, p2038, ea, eb⟩ := c2_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn207 : ¬ c3 (node (node (node v1 v1) v2) (node (node v1 v1) v0)) (node v0 v1) := by
                        intro h
                        obtain ⟨p2039, p2040, p2041, p2042, p2043, p2044, ea, eb⟩ := c3_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn208 : ¬ c4 (node (node (node v1 v1) v2) (node (node v1 v1) v0)) (node v0 v1) := by
                        intro h
                        obtain ⟨p2045, p2046, p2047, ea, eb⟩ := c4_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn209 : ¬ c5 (node (node (node v1 v1) v2) (node (node v1 v1) v0)) (node v0 v1) := by
                        intro h
                        obtain ⟨p2048, p2049, p2050, ea, eb⟩ := c5_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn210 : ¬ c6 (node (node (node v1 v1) v2) (node (node v1 v1) v0)) (node v0 v1) := by
                        intro h
                        obtain ⟨p2051, p2052, p2053, ea, eb⟩ := c6_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn211 : ¬ c7 (node (node (node v1 v1) v2) (node (node v1 v1) v0)) (node v0 v1) := by
                        intro h
                        obtain ⟨p2054, p2055, p2056, p2057, p2058, ea, eb⟩ := c7_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn212 : ¬ c8 (node (node (node v1 v1) v2) (node (node v1 v1) v0)) (node v0 v1) := by
                        intro h
                        obtain ⟨p2059, p2060, p2061, p2062, ea, eb⟩ := c8_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn213 : ¬ c9 (node (node (node v1 v1) v2) (node (node v1 v1) v0)) (node v0 v1) := by
                        intro h
                        obtain ⟨p2063, p2064, p2065, p2066, p2067, ea, eb⟩ := c9_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      have hn214 : ¬ c10 (node (node (node v1 v1) v2) (node (node v1 v1) v0)) (node v0 v1) := by
                        intro h
                        obtain ⟨p2068, p2069, p2070, p2071, ea, eb⟩ := c10_elim h
                        have s1 := congrArg sz ea
                        have s2 := congrArg sz eb
                        first
                          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                          | grind [sz]
                      rw [op_free hn205 hn206 hn207 hn208 hn209 hn210 hn211 hn212 hn213 hn214]
                      show v0 = (op (node (node (node (node v1 v1) v2) (node (node v1 v1) v0)) (node v0 v1)) v1)
                      have hy215 : c1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v0)) (node v0 v1)) v1 := c1_intro v1 v2 v0
                      rw [op_c1 hy215]
                      show v0 = v0
                      rfl

end MDLab.TermModel.A51499b4233

#print axioms MDLab.TermModel.A51499b4233.law
