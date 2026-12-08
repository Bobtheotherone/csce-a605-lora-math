/-!
# A term model for  x = ((((y*y)*z)*((y*y)*x))*(x*y))*y  (9 rules)

Written by p8/leanmodel9.py from the exact completion (p8/kb9.py) of the law.  Carrier: all binary trees;
product: the first rule whose left side the pair matches, else the node.  Core Lean 4, no imports.
-/

namespace MDLab.TermModel.A7aa70d4c41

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

/-- rule 4:  (node (node (node (node (node X0 X0) (node X0 X0)) X1) (node (node (node X0 X0) (node X0 X0)) (node (node (node (node (node X0 X0) (node X0 X0)) X2) (node (node (node X0 X0) (node X0 X0)) (node (node X0 X0) (node X0 X0)))) X0))) (node (node X0 X0) (node X0 X0))) * (node X0 X0)  ->  (node (node (node (node (node X0 X0) (node X0 X0)) X2) (node (node (node X0 X0) (node X0 X0)) (node (node X0 X0) (node X0 X0)))) X0) -/
def c4 (a b : Tr) : Prop := a = (node (node (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (l (l (l (l (l a))))) (l (l (l (l (l a))))))) (r (l (l a)))) (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (l (l (l (l (l a))))) (l (l (l (l (l a))))))) (node (node (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (l (l (l (l (l a))))) (l (l (l (l (l a))))))) (r (l (l (r (r (l a))))))) (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (l (l (l (l (l a))))) (l (l (l (l (l a))))))) (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (l (l (l (l (l a))))) (l (l (l (l (l a))))))))) (l (l (l (l (l a)))))))) (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))))) ∧ b = (node (l (l (l (l (l a))))) (l (l (l (l (l a))))))

instance (a b : Tr) : Decidable (c4 a b) := by unfold c4; exact inferInstance

theorem c4_elim {a b : Tr} (h : c4 a b) : ∃ X0 X1 X2, a = (node (node (node (node (node X0 X0) (node X0 X0)) X1) (node (node (node X0 X0) (node X0 X0)) (node (node (node (node (node X0 X0) (node X0 X0)) X2) (node (node (node X0 X0) (node X0 X0)) (node (node X0 X0) (node X0 X0)))) X0))) (node (node X0 X0) (node X0 X0))) ∧ b = (node X0 X0) :=
  ⟨(l (l (l (l (l a))))), (r (l (l a))), (r (l (l (r (r (l a)))))), h.1, h.2⟩

theorem c4_intro (X0 X1 X2 : Tr) : c4 (node (node (node (node (node X0 X0) (node X0 X0)) X1) (node (node (node X0 X0) (node X0 X0)) (node (node (node (node (node X0 X0) (node X0 X0)) X2) (node (node (node X0 X0) (node X0 X0)) (node (node X0 X0) (node X0 X0)))) X0))) (node (node X0 X0) (node X0 X0))) (node X0 X0) := by
  simp [c4, l, r]

/-- rule 5:  (node (node (node (node X0 X0) X1) (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) (node (node (node (node (node X0 X0) (node X0 X0)) X2) (node (node (node X0 X0) (node X0 X0)) X0)) (node X0 (node X0 X0)))))) (node (node (node (node X0 X0) (node X0 X0)) (node (node (node (node (node X0 X0) (node X0 X0)) X2) (node (node (node X0 X0) (node X0 X0)) X0)) (node X0 (node X0 X0)))) X0)) * (node X0 X0)  ->  (node (node (node (node (node X0 X0) (node X0 X0)) X2) (node (node (node X0 X0) (node X0 X0)) X0)) (node X0 (node X0 X0))) -/
def c5 (a b : Tr) : Prop := a = (node (node (node (node (l (l (l (l a)))) (l (l (l (l a))))) (r (l (l a)))) (node (node (l (l (l (l a)))) (l (l (l (l a))))) (node (node (node (l (l (l (l a)))) (l (l (l (l a))))) (node (l (l (l (l a)))) (l (l (l (l a)))))) (node (node (node (node (node (l (l (l (l a)))) (l (l (l (l a))))) (node (l (l (l (l a)))) (l (l (l (l a)))))) (r (l (l (r (r (r (l a)))))))) (node (node (node (l (l (l (l a)))) (l (l (l (l a))))) (node (l (l (l (l a)))) (l (l (l (l a)))))) (l (l (l (l a)))))) (node (l (l (l (l a)))) (node (l (l (l (l a)))) (l (l (l (l a)))))))))) (node (node (node (node (l (l (l (l a)))) (l (l (l (l a))))) (node (l (l (l (l a)))) (l (l (l (l a)))))) (node (node (node (node (node (l (l (l (l a)))) (l (l (l (l a))))) (node (l (l (l (l a)))) (l (l (l (l a)))))) (r (l (l (r (r (r (l a)))))))) (node (node (node (l (l (l (l a)))) (l (l (l (l a))))) (node (l (l (l (l a)))) (l (l (l (l a)))))) (l (l (l (l a)))))) (node (l (l (l (l a)))) (node (l (l (l (l a)))) (l (l (l (l a)))))))) (l (l (l (l a)))))) ∧ b = (node (l (l (l (l a)))) (l (l (l (l a)))))

instance (a b : Tr) : Decidable (c5 a b) := by unfold c5; exact inferInstance

theorem c5_elim {a b : Tr} (h : c5 a b) : ∃ X0 X1 X2, a = (node (node (node (node X0 X0) X1) (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) (node (node (node (node (node X0 X0) (node X0 X0)) X2) (node (node (node X0 X0) (node X0 X0)) X0)) (node X0 (node X0 X0)))))) (node (node (node (node X0 X0) (node X0 X0)) (node (node (node (node (node X0 X0) (node X0 X0)) X2) (node (node (node X0 X0) (node X0 X0)) X0)) (node X0 (node X0 X0)))) X0)) ∧ b = (node X0 X0) :=
  ⟨(l (l (l (l a)))), (r (l (l a))), (r (l (l (r (r (r (l a))))))), h.1, h.2⟩

theorem c5_intro (X0 X1 X2 : Tr) : c5 (node (node (node (node X0 X0) X1) (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) (node (node (node (node (node X0 X0) (node X0 X0)) X2) (node (node (node X0 X0) (node X0 X0)) X0)) (node X0 (node X0 X0)))))) (node (node (node (node X0 X0) (node X0 X0)) (node (node (node (node (node X0 X0) (node X0 X0)) X2) (node (node (node X0 X0) (node X0 X0)) X0)) (node X0 (node X0 X0)))) X0)) (node X0 X0) := by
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

/-- rule 8:  (node (node (node (node (node X0 X0) (node X0 X0)) X1) (node (node (node X0 X0) (node X0 X0)) (node (node (node (node X0 X0) X2) (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) (node (node (node (node (node X0 X0) (node X0 X0)) X3) (node (node (node X0 X0) (node X0 X0)) X0)) X4)))) (node (node (node (node X0 X0) (node X0 X0)) (node (node (node (node (node X0 X0) (node X0 X0)) X3) (node (node (node X0 X0) (node X0 X0)) X0)) X4)) X0)))) (node (node (node (node (node X0 X0) (node X0 X0)) X3) (node (node (node X0 X0) (node X0 X0)) X0)) X4)) * (node X0 X0)  ->  (node (node (node (node X0 X0) X2) (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) (node (node (node (node (node X0 X0) (node X0 X0)) X3) (node (node (node X0 X0) (node X0 X0)) X0)) X4)))) (node (node (node (node X0 X0) (node X0 X0)) (node (node (node (node (node X0 X0) (node X0 X0)) X3) (node (node (node X0 X0) (node X0 X0)) X0)) X4)) X0)) -/
def c8 (a b : Tr) : Prop := a = (node (node (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (l (l (l (l (l a))))) (l (l (l (l (l a))))))) (r (l (l a)))) (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (l (l (l (l (l a))))) (l (l (l (l (l a))))))) (node (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (r (l (l (r (r (l a))))))) (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (l (l (l (l (l a))))) (l (l (l (l (l a))))))) (node (node (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (l (l (l (l (l a))))) (l (l (l (l (l a))))))) (r (l (l (r (r (r (l (r (r (l a))))))))))) (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (l (l (l (l (l a))))) (l (l (l (l (l a))))))) (l (l (l (l (l a))))))) (r (r (r (r (l (r (r (l a)))))))))))) (node (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (l (l (l (l (l a))))) (l (l (l (l (l a))))))) (node (node (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (l (l (l (l (l a))))) (l (l (l (l (l a))))))) (r (l (l (r (r (r (l (r (r (l a))))))))))) (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (l (l (l (l (l a))))) (l (l (l (l (l a))))))) (l (l (l (l (l a))))))) (r (r (r (r (l (r (r (l a)))))))))) (l (l (l (l (l a))))))))) (node (node (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (l (l (l (l (l a))))) (l (l (l (l (l a))))))) (r (l (l (r (r (r (l (r (r (l a))))))))))) (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (l (l (l (l (l a))))) (l (l (l (l (l a))))))) (l (l (l (l (l a))))))) (r (r (r (r (l (r (r (l a)))))))))) ∧ b = (node (l (l (l (l (l a))))) (l (l (l (l (l a))))))

instance (a b : Tr) : Decidable (c8 a b) := by unfold c8; exact inferInstance

theorem c8_elim {a b : Tr} (h : c8 a b) : ∃ X0 X1 X2 X3 X4, a = (node (node (node (node (node X0 X0) (node X0 X0)) X1) (node (node (node X0 X0) (node X0 X0)) (node (node (node (node X0 X0) X2) (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) (node (node (node (node (node X0 X0) (node X0 X0)) X3) (node (node (node X0 X0) (node X0 X0)) X0)) X4)))) (node (node (node (node X0 X0) (node X0 X0)) (node (node (node (node (node X0 X0) (node X0 X0)) X3) (node (node (node X0 X0) (node X0 X0)) X0)) X4)) X0)))) (node (node (node (node (node X0 X0) (node X0 X0)) X3) (node (node (node X0 X0) (node X0 X0)) X0)) X4)) ∧ b = (node X0 X0) :=
  ⟨(l (l (l (l (l a))))), (r (l (l a))), (r (l (l (r (r (l a)))))), (r (l (l (r (r (r (l (r (r (l a)))))))))), (r (r (r (r (l (r (r (l a)))))))), h.1, h.2⟩

theorem c8_intro (X0 X1 X2 X3 X4 : Tr) : c8 (node (node (node (node (node X0 X0) (node X0 X0)) X1) (node (node (node X0 X0) (node X0 X0)) (node (node (node (node X0 X0) X2) (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) (node (node (node (node (node X0 X0) (node X0 X0)) X3) (node (node (node X0 X0) (node X0 X0)) X0)) X4)))) (node (node (node (node X0 X0) (node X0 X0)) (node (node (node (node (node X0 X0) (node X0 X0)) X3) (node (node (node X0 X0) (node X0 X0)) X0)) X4)) X0)))) (node (node (node (node (node X0 X0) (node X0 X0)) X3) (node (node (node X0 X0) (node X0 X0)) X0)) X4)) (node X0 X0) := by
  simp [c8, l, r]

/-- rule 9:  (node (node (node (node (node X0 X0) (node X0 X0)) X1) (node (node (node X0 X0) (node X0 X0)) (node (node (node (node X0 X0) X2) (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) (node (node (node (node X0 X0) X3) (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) X0))) (node (node (node (node X0 X0) (node X0 X0)) X0) X0))))) (node (node (node (node X0 X0) (node X0 X0)) (node (node (node (node X0 X0) X3) (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) X0))) (node (node (node (node X0 X0) (node X0 X0)) X0) X0))) X0)))) (node (node (node (node X0 X0) X3) (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) X0))) (node (node (node (node X0 X0) (node X0 X0)) X0) X0))) * (node X0 X0)  ->  (node (node (node (node X0 X0) X2) (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) (node (node (node (node X0 X0) X3) (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) X0))) (node (node (node (node X0 X0) (node X0 X0)) X0) X0))))) (node (node (node (node X0 X0) (node X0 X0)) (node (node (node (node X0 X0) X3) (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) X0))) (node (node (node (node X0 X0) (node X0 X0)) X0) X0))) X0)) -/
def c9 (a b : Tr) : Prop := a = (node (node (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (l (l (l (l (l a))))) (l (l (l (l (l a))))))) (r (l (l a)))) (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (l (l (l (l (l a))))) (l (l (l (l (l a))))))) (node (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (r (l (l (r (r (l a))))))) (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (l (l (l (l (l a))))) (l (l (l (l (l a))))))) (node (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (r (l (l (r (r (r (l (r (r (l a))))))))))) (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (l (l (l (l (l a))))) (l (l (l (l (l a))))))) (l (l (l (l (l a)))))))) (node (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (l (l (l (l (l a))))) (l (l (l (l (l a))))))) (l (l (l (l (l a)))))) (l (l (l (l (l a)))))))))) (node (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (l (l (l (l (l a))))) (l (l (l (l (l a))))))) (node (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (r (l (l (r (r (r (l (r (r (l a))))))))))) (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (l (l (l (l (l a))))) (l (l (l (l (l a))))))) (l (l (l (l (l a)))))))) (node (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (l (l (l (l (l a))))) (l (l (l (l (l a))))))) (l (l (l (l (l a)))))) (l (l (l (l (l a)))))))) (l (l (l (l (l a))))))))) (node (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (r (l (l (r (r (r (l (r (r (l a))))))))))) (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (l (l (l (l (l a))))) (l (l (l (l (l a))))))) (l (l (l (l (l a)))))))) (node (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (l (l (l (l (l a))))) (l (l (l (l (l a))))))) (l (l (l (l (l a)))))) (l (l (l (l (l a)))))))) ∧ b = (node (l (l (l (l (l a))))) (l (l (l (l (l a))))))

instance (a b : Tr) : Decidable (c9 a b) := by unfold c9; exact inferInstance

theorem c9_elim {a b : Tr} (h : c9 a b) : ∃ X0 X1 X2 X3, a = (node (node (node (node (node X0 X0) (node X0 X0)) X1) (node (node (node X0 X0) (node X0 X0)) (node (node (node (node X0 X0) X2) (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) (node (node (node (node X0 X0) X3) (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) X0))) (node (node (node (node X0 X0) (node X0 X0)) X0) X0))))) (node (node (node (node X0 X0) (node X0 X0)) (node (node (node (node X0 X0) X3) (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) X0))) (node (node (node (node X0 X0) (node X0 X0)) X0) X0))) X0)))) (node (node (node (node X0 X0) X3) (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) X0))) (node (node (node (node X0 X0) (node X0 X0)) X0) X0))) ∧ b = (node X0 X0) :=
  ⟨(l (l (l (l (l a))))), (r (l (l a))), (r (l (l (r (r (l a)))))), (r (l (l (r (r (r (l (r (r (l a)))))))))), h.1, h.2⟩

theorem c9_intro (X0 X1 X2 X3 : Tr) : c9 (node (node (node (node (node X0 X0) (node X0 X0)) X1) (node (node (node X0 X0) (node X0 X0)) (node (node (node (node X0 X0) X2) (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) (node (node (node (node X0 X0) X3) (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) X0))) (node (node (node (node X0 X0) (node X0 X0)) X0) X0))))) (node (node (node (node X0 X0) (node X0 X0)) (node (node (node (node X0 X0) X3) (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) X0))) (node (node (node (node X0 X0) (node X0 X0)) X0) X0))) X0)))) (node (node (node (node X0 X0) X3) (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) X0))) (node (node (node (node X0 X0) (node X0 X0)) X0) X0))) (node X0 X0) := by
  simp [c9, l, r]

def op (a b : Tr) : Tr := if c1 a b then (r (r (l a))) else if c2 a b then (node (node (node (node (l (l (l (l a)))) (l (l (l (l a))))) (r (l (l (r (r (l a))))))) (node (node (l (l (l (l a)))) (l (l (l (l a))))) (r (r (l (r (r (l a)))))))) (node (r (r (l (r (r (l a)))))) (l (l (l (l a)))))) else if c3 a b then (node (node (node (node (l (l (l (l a)))) (l (l (l (l a))))) (r (l (l (r (r (l a))))))) (node (node (l (l (l (l a)))) (l (l (l (l a))))) (node (node (node (node (l (l (l (l a)))) (l (l (l (l a))))) (r (l (l (r (r (l (r (r (l a)))))))))) (node (node (l (l (l (l a)))) (l (l (l (l a))))) (r (r (l (r (r (l (r (r (l a))))))))))) (r (r (r (l (r (r (l a)))))))))) (r (r (l (r (r (l (r (r (l a)))))))))) else if c4 a b then (node (node (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (l (l (l (l (l a))))) (l (l (l (l (l a))))))) (r (l (l (r (r (l a))))))) (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (l (l (l (l (l a))))) (l (l (l (l (l a))))))) (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (l (l (l (l (l a))))) (l (l (l (l (l a))))))))) (l (l (l (l (l a)))))) else if c5 a b then (node (node (node (node (node (l (l (l (l a)))) (l (l (l (l a))))) (node (l (l (l (l a)))) (l (l (l (l a)))))) (r (l (l (r (r (r (l a)))))))) (node (node (node (l (l (l (l a)))) (l (l (l (l a))))) (node (l (l (l (l a)))) (l (l (l (l a)))))) (l (l (l (l a)))))) (node (l (l (l (l a)))) (node (l (l (l (l a)))) (l (l (l (l a))))))) else if c6 a b then (node (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (r (l (l (r (r (l a))))))) (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (l (l (l (l (l a))))) (l (l (l (l (l a))))))) (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))))))) (node (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (l (l (l (l (l a))))) (l (l (l (l (l a))))))) (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))))) (l (l (l (l (l a))))))) else if c7 a b then (node (node (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (l (l (l (l (l a))))) (l (l (l (l (l a))))))) (r (l (l (r (r (l a))))))) (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (l (l (l (l (l a))))) (l (l (l (l (l a))))))) (node (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (r (l (l (r (r (l (r (r (l a)))))))))) (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (l (l (l (l (l a))))) (l (l (l (l (l a))))))) (r (r (r (l (r (r (l (r (r (l a))))))))))))) (node (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (l (l (l (l (l a))))) (l (l (l (l (l a))))))) (r (r (r (l (r (r (l (r (r (l a))))))))))) (l (l (l (l (l a))))))))) (r (r (r (l (r (r (l (r (r (l a))))))))))) else if c8 a b then (node (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (r (l (l (r (r (l a))))))) (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (l (l (l (l (l a))))) (l (l (l (l (l a))))))) (node (node (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (l (l (l (l (l a))))) (l (l (l (l (l a))))))) (r (l (l (r (r (r (l (r (r (l a))))))))))) (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (l (l (l (l (l a))))) (l (l (l (l (l a))))))) (l (l (l (l (l a))))))) (r (r (r (r (l (r (r (l a)))))))))))) (node (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (l (l (l (l (l a))))) (l (l (l (l (l a))))))) (node (node (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (l (l (l (l (l a))))) (l (l (l (l (l a))))))) (r (l (l (r (r (r (l (r (r (l a))))))))))) (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (l (l (l (l (l a))))) (l (l (l (l (l a))))))) (l (l (l (l (l a))))))) (r (r (r (r (l (r (r (l a)))))))))) (l (l (l (l (l a))))))) else if c9 a b then (node (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (r (l (l (r (r (l a))))))) (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (l (l (l (l (l a))))) (l (l (l (l (l a))))))) (node (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (r (l (l (r (r (r (l (r (r (l a))))))))))) (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (l (l (l (l (l a))))) (l (l (l (l (l a))))))) (l (l (l (l (l a)))))))) (node (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (l (l (l (l (l a))))) (l (l (l (l (l a))))))) (l (l (l (l (l a)))))) (l (l (l (l (l a)))))))))) (node (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (l (l (l (l (l a))))) (l (l (l (l (l a))))))) (node (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (r (l (l (r (r (r (l (r (r (l a))))))))))) (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (l (l (l (l (l a))))) (l (l (l (l (l a))))))) (l (l (l (l (l a)))))))) (node (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (l (l (l (l (l a))))) (l (l (l (l (l a))))))) (l (l (l (l (l a)))))) (l (l (l (l (l a)))))))) (l (l (l (l (l a))))))) else node a b

theorem op_free {a b : Tr} (h1 : ¬ c1 a b) (h2 : ¬ c2 a b) (h3 : ¬ c3 a b) (h4 : ¬ c4 a b) (h5 : ¬ c5 a b) (h6 : ¬ c6 a b) (h7 : ¬ c7 a b) (h8 : ¬ c8 a b) (h9 : ¬ c9 a b) : op a b = node a b := by
  simp [op, h1, h2, h3, h4, h5, h6, h7, h8, h9]

theorem op_c1 {a b : Tr} (h1 : c1 a b) : op a b = (r (r (l a))) := by
  simp [op, h1]

theorem op_c2 {a b : Tr} (h1 : ¬ c1 a b) (h2 : c2 a b) : op a b = (node (node (node (node (l (l (l (l a)))) (l (l (l (l a))))) (r (l (l (r (r (l a))))))) (node (node (l (l (l (l a)))) (l (l (l (l a))))) (r (r (l (r (r (l a)))))))) (node (r (r (l (r (r (l a)))))) (l (l (l (l a)))))) := by
  simp [op, h1, h2]

theorem op_c3 {a b : Tr} (h1 : ¬ c1 a b) (h2 : ¬ c2 a b) (h3 : c3 a b) : op a b = (node (node (node (node (l (l (l (l a)))) (l (l (l (l a))))) (r (l (l (r (r (l a))))))) (node (node (l (l (l (l a)))) (l (l (l (l a))))) (node (node (node (node (l (l (l (l a)))) (l (l (l (l a))))) (r (l (l (r (r (l (r (r (l a)))))))))) (node (node (l (l (l (l a)))) (l (l (l (l a))))) (r (r (l (r (r (l (r (r (l a))))))))))) (r (r (r (l (r (r (l a)))))))))) (r (r (l (r (r (l (r (r (l a)))))))))) := by
  simp [op, h1, h2, h3]

theorem op_c4 {a b : Tr} (h1 : ¬ c1 a b) (h2 : ¬ c2 a b) (h3 : ¬ c3 a b) (h4 : c4 a b) : op a b = (node (node (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (l (l (l (l (l a))))) (l (l (l (l (l a))))))) (r (l (l (r (r (l a))))))) (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (l (l (l (l (l a))))) (l (l (l (l (l a))))))) (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (l (l (l (l (l a))))) (l (l (l (l (l a))))))))) (l (l (l (l (l a)))))) := by
  simp [op, h1, h2, h3, h4]

theorem op_c5 {a b : Tr} (h1 : ¬ c1 a b) (h2 : ¬ c2 a b) (h3 : ¬ c3 a b) (h4 : ¬ c4 a b) (h5 : c5 a b) : op a b = (node (node (node (node (node (l (l (l (l a)))) (l (l (l (l a))))) (node (l (l (l (l a)))) (l (l (l (l a)))))) (r (l (l (r (r (r (l a)))))))) (node (node (node (l (l (l (l a)))) (l (l (l (l a))))) (node (l (l (l (l a)))) (l (l (l (l a)))))) (l (l (l (l a)))))) (node (l (l (l (l a)))) (node (l (l (l (l a)))) (l (l (l (l a))))))) := by
  simp [op, h1, h2, h3, h4, h5]

theorem op_c6 {a b : Tr} (h1 : ¬ c1 a b) (h2 : ¬ c2 a b) (h3 : ¬ c3 a b) (h4 : ¬ c4 a b) (h5 : ¬ c5 a b) (h6 : c6 a b) : op a b = (node (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (r (l (l (r (r (l a))))))) (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (l (l (l (l (l a))))) (l (l (l (l (l a))))))) (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))))))) (node (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (l (l (l (l (l a))))) (l (l (l (l (l a))))))) (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))))) (l (l (l (l (l a))))))) := by
  simp [op, h1, h2, h3, h4, h5, h6]

theorem op_c7 {a b : Tr} (h1 : ¬ c1 a b) (h2 : ¬ c2 a b) (h3 : ¬ c3 a b) (h4 : ¬ c4 a b) (h5 : ¬ c5 a b) (h6 : ¬ c6 a b) (h7 : c7 a b) : op a b = (node (node (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (l (l (l (l (l a))))) (l (l (l (l (l a))))))) (r (l (l (r (r (l a))))))) (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (l (l (l (l (l a))))) (l (l (l (l (l a))))))) (node (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (r (l (l (r (r (l (r (r (l a)))))))))) (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (l (l (l (l (l a))))) (l (l (l (l (l a))))))) (r (r (r (l (r (r (l (r (r (l a))))))))))))) (node (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (l (l (l (l (l a))))) (l (l (l (l (l a))))))) (r (r (r (l (r (r (l (r (r (l a))))))))))) (l (l (l (l (l a))))))))) (r (r (r (l (r (r (l (r (r (l a))))))))))) := by
  simp [op, h1, h2, h3, h4, h5, h6, h7]

theorem op_c8 {a b : Tr} (h1 : ¬ c1 a b) (h2 : ¬ c2 a b) (h3 : ¬ c3 a b) (h4 : ¬ c4 a b) (h5 : ¬ c5 a b) (h6 : ¬ c6 a b) (h7 : ¬ c7 a b) (h8 : c8 a b) : op a b = (node (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (r (l (l (r (r (l a))))))) (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (l (l (l (l (l a))))) (l (l (l (l (l a))))))) (node (node (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (l (l (l (l (l a))))) (l (l (l (l (l a))))))) (r (l (l (r (r (r (l (r (r (l a))))))))))) (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (l (l (l (l (l a))))) (l (l (l (l (l a))))))) (l (l (l (l (l a))))))) (r (r (r (r (l (r (r (l a)))))))))))) (node (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (l (l (l (l (l a))))) (l (l (l (l (l a))))))) (node (node (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (l (l (l (l (l a))))) (l (l (l (l (l a))))))) (r (l (l (r (r (r (l (r (r (l a))))))))))) (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (l (l (l (l (l a))))) (l (l (l (l (l a))))))) (l (l (l (l (l a))))))) (r (r (r (r (l (r (r (l a)))))))))) (l (l (l (l (l a))))))) := by
  simp [op, h1, h2, h3, h4, h5, h6, h7, h8]

theorem op_c9 {a b : Tr} (h1 : ¬ c1 a b) (h2 : ¬ c2 a b) (h3 : ¬ c3 a b) (h4 : ¬ c4 a b) (h5 : ¬ c5 a b) (h6 : ¬ c6 a b) (h7 : ¬ c7 a b) (h8 : ¬ c8 a b) (h9 : c9 a b) : op a b = (node (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (r (l (l (r (r (l a))))))) (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (l (l (l (l (l a))))) (l (l (l (l (l a))))))) (node (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (r (l (l (r (r (r (l (r (r (l a))))))))))) (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (l (l (l (l (l a))))) (l (l (l (l (l a))))))) (l (l (l (l (l a)))))))) (node (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (l (l (l (l (l a))))) (l (l (l (l (l a))))))) (l (l (l (l (l a)))))) (l (l (l (l (l a)))))))))) (node (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (l (l (l (l (l a))))) (l (l (l (l (l a))))))) (node (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (r (l (l (r (r (r (l (r (r (l a))))))))))) (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (l (l (l (l (l a))))) (l (l (l (l (l a))))))) (l (l (l (l (l a)))))))) (node (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (l (l (l (l (l a))))) (l (l (l (l (l a))))))) (l (l (l (l (l a)))))) (l (l (l (l (l a)))))))) (l (l (l (l (l a))))))) := by
  simp [op, h1, h2, h3, h4, h5, h6, h7, h8, h9]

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
    obtain ⟨p1027, p1028, p1029, p1030, p1031, ea, eb⟩ := c8_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  have hn9 : ¬ c9 v1 v1 := by
    intro h
    obtain ⟨p1032, p1033, p1034, p1035, ea, eb⟩ := c9_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  rw [op_free hn1 hn2 hn3 hn4 hn5 hn6 hn7 hn8 hn9]
  show v0 = (op (op (op (op (node v1 v1) v2) (op (node v1 v1) v0)) (op v0 v1)) v1)
  have hn10 : ¬ c1 (node v1 v1) v2 := by
    intro h
    obtain ⟨p1036, p1037, p1038, ea, eb⟩ := c1_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  have hn11 : ¬ c2 (node v1 v1) v2 := by
    intro h
    obtain ⟨p1039, p1040, p1041, p1042, ea, eb⟩ := c2_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  have hn12 : ¬ c3 (node v1 v1) v2 := by
    intro h
    obtain ⟨p1043, p1044, p1045, p1046, p1047, p1048, ea, eb⟩ := c3_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  have hn13 : ¬ c4 (node v1 v1) v2 := by
    intro h
    obtain ⟨p1049, p1050, p1051, ea, eb⟩ := c4_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  have hn14 : ¬ c5 (node v1 v1) v2 := by
    intro h
    obtain ⟨p1052, p1053, p1054, ea, eb⟩ := c5_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  have hn15 : ¬ c6 (node v1 v1) v2 := by
    intro h
    obtain ⟨p1055, p1056, p1057, ea, eb⟩ := c6_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  have hn16 : ¬ c7 (node v1 v1) v2 := by
    intro h
    obtain ⟨p1058, p1059, p1060, p1061, p1062, ea, eb⟩ := c7_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  have hn17 : ¬ c8 (node v1 v1) v2 := by
    intro h
    obtain ⟨p1063, p1064, p1065, p1066, p1067, ea, eb⟩ := c8_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  have hn18 : ¬ c9 (node v1 v1) v2 := by
    intro h
    obtain ⟨p1068, p1069, p1070, p1071, ea, eb⟩ := c9_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  rw [op_free hn10 hn11 hn12 hn13 hn14 hn15 hn16 hn17 hn18]
  show v0 = (op (op (op (node (node v1 v1) v2) (op (node v1 v1) v0)) (op v0 v1)) v1)
  have hn19 : ¬ c1 (node v1 v1) v0 := by
    intro h
    obtain ⟨p1072, p1073, p1074, ea, eb⟩ := c1_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  have hn20 : ¬ c2 (node v1 v1) v0 := by
    intro h
    obtain ⟨p1075, p1076, p1077, p1078, ea, eb⟩ := c2_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  have hn21 : ¬ c3 (node v1 v1) v0 := by
    intro h
    obtain ⟨p1079, p1080, p1081, p1082, p1083, p1084, ea, eb⟩ := c3_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  have hn22 : ¬ c4 (node v1 v1) v0 := by
    intro h
    obtain ⟨p1085, p1086, p1087, ea, eb⟩ := c4_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  have hn23 : ¬ c5 (node v1 v1) v0 := by
    intro h
    obtain ⟨p1088, p1089, p1090, ea, eb⟩ := c5_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  have hn24 : ¬ c6 (node v1 v1) v0 := by
    intro h
    obtain ⟨p1091, p1092, p1093, ea, eb⟩ := c6_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  have hn25 : ¬ c7 (node v1 v1) v0 := by
    intro h
    obtain ⟨p1094, p1095, p1096, p1097, p1098, ea, eb⟩ := c7_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  have hn26 : ¬ c8 (node v1 v1) v0 := by
    intro h
    obtain ⟨p1099, p1100, p1101, p1102, p1103, ea, eb⟩ := c8_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  have hn27 : ¬ c9 (node v1 v1) v0 := by
    intro h
    obtain ⟨p1104, p1105, p1106, p1107, ea, eb⟩ := c9_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  rw [op_free hn19 hn20 hn21 hn22 hn23 hn24 hn25 hn26 hn27]
  show v0 = (op (op (op (node (node v1 v1) v2) (node (node v1 v1) v0)) (op v0 v1)) v1)
  have hn28 : ¬ c1 (node (node v1 v1) v2) (node (node v1 v1) v0) := by
    intro h
    obtain ⟨p1108, p1109, p1110, ea, eb⟩ := c1_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  have hn29 : ¬ c2 (node (node v1 v1) v2) (node (node v1 v1) v0) := by
    intro h
    obtain ⟨p1111, p1112, p1113, p1114, ea, eb⟩ := c2_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  have hn30 : ¬ c3 (node (node v1 v1) v2) (node (node v1 v1) v0) := by
    intro h
    obtain ⟨p1115, p1116, p1117, p1118, p1119, p1120, ea, eb⟩ := c3_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  have hn31 : ¬ c4 (node (node v1 v1) v2) (node (node v1 v1) v0) := by
    intro h
    obtain ⟨p1121, p1122, p1123, ea, eb⟩ := c4_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  have hn32 : ¬ c5 (node (node v1 v1) v2) (node (node v1 v1) v0) := by
    intro h
    obtain ⟨p1124, p1125, p1126, ea, eb⟩ := c5_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  have hn33 : ¬ c6 (node (node v1 v1) v2) (node (node v1 v1) v0) := by
    intro h
    obtain ⟨p1127, p1128, p1129, ea, eb⟩ := c6_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  have hn34 : ¬ c7 (node (node v1 v1) v2) (node (node v1 v1) v0) := by
    intro h
    obtain ⟨p1130, p1131, p1132, p1133, p1134, ea, eb⟩ := c7_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  have hn35 : ¬ c8 (node (node v1 v1) v2) (node (node v1 v1) v0) := by
    intro h
    obtain ⟨p1135, p1136, p1137, p1138, p1139, ea, eb⟩ := c8_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  have hn36 : ¬ c9 (node (node v1 v1) v2) (node (node v1 v1) v0) := by
    intro h
    obtain ⟨p1140, p1141, p1142, p1143, ea, eb⟩ := c9_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  rw [op_free hn28 hn29 hn30 hn31 hn32 hn33 hn34 hn35 hn36]
  show v0 = (op (op (node (node (node v1 v1) v2) (node (node v1 v1) v0)) (op v0 v1)) v1)
  by_cases hm37 : c1 v0 v1
  · obtain ⟨p1144, p1145, p1146, ea37, eb37⟩ := c1_elim hm37
    have e37_0 : (node (node (node (node v1 v1) p1145) (node (node v1 v1) p1146)) (node p1146 v1)) = v0 := by grind
    subst e37_0
    have e37_1 : v1 = p1144 := by grind
    subst e37_1
    rw [op_c1 hm37]
    show (node (node (node (node v1 v1) p1145) (node (node v1 v1) p1146)) (node p1146 v1)) = (op (op (node (node (node v1 v1) v2) (node (node v1 v1) (node (node (node (node v1 v1) p1145) (node (node v1 v1) p1146)) (node p1146 v1)))) p1146) v1)
    have hn38 : ¬ c1 (node (node (node v1 v1) v2) (node (node v1 v1) (node (node (node (node v1 v1) p1145) (node (node v1 v1) p1146)) (node p1146 v1)))) p1146 := by
      intro h
      obtain ⟨p1150, p1151, p1152, ea, eb⟩ := c1_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    by_cases hm39 : c2 (node (node (node v1 v1) v2) (node (node v1 v1) (node (node (node (node v1 v1) p1145) (node (node v1 v1) p1146)) (node p1146 v1)))) p1146
    · obtain ⟨p1153, p1154, p1155, p1156, ea39, eb39⟩ := c2_elim hm39
      have e39_0 : (node p1146 p1146) = v1 := by grind
      subst e39_0
      have e39_1 : (node (node p1146 p1146) (node (node (node (node p1146 p1146) p1155) (node (node p1146 p1146) (node (node (node p1146 p1146) (node p1146 p1146)) (node (node (node (node (node p1146 p1146) (node p1146 p1146)) p1145) (node (node (node p1146 p1146) (node p1146 p1146)) p1146)) (node p1146 (node p1146 p1146)))))) (node (node (node (node p1146 p1146) (node p1146 p1146)) (node (node (node (node (node p1146 p1146) (node p1146 p1146)) p1145) (node (node (node p1146 p1146) (node p1146 p1146)) p1146)) (node p1146 (node p1146 p1146)))) p1146))) = v2 := by grind
      subst e39_1
      have e39_2 : p1146 = p1153 := by grind
      subst e39_2
      have e39_3 : (node p1146 p1146) = p1154 := by grind
      subst e39_3
      have e39_4 : (node (node (node p1146 p1146) (node p1146 p1146)) (node (node (node (node (node p1146 p1146) (node p1146 p1146)) p1145) (node (node (node p1146 p1146) (node p1146 p1146)) p1146)) (node p1146 (node p1146 p1146)))) = p1156 := by grind
      subst e39_4
      rw [op_c2 hn38 hm39]
      show (node (node (node (node (node p1146 p1146) (node p1146 p1146)) p1145) (node (node (node p1146 p1146) (node p1146 p1146)) p1146)) (node p1146 (node p1146 p1146))) = (op (node (node (node (node p1146 p1146) p1155) (node (node p1146 p1146) (node (node (node p1146 p1146) (node p1146 p1146)) (node (node (node (node (node p1146 p1146) (node p1146 p1146)) p1145) (node (node (node p1146 p1146) (node p1146 p1146)) p1146)) (node p1146 (node p1146 p1146)))))) (node (node (node (node p1146 p1146) (node p1146 p1146)) (node (node (node (node (node p1146 p1146) (node p1146 p1146)) p1145) (node (node (node p1146 p1146) (node p1146 p1146)) p1146)) (node p1146 (node p1146 p1146)))) p1146)) (node p1146 p1146))
      have hn40 : ¬ c1 (node (node (node (node p1146 p1146) p1155) (node (node p1146 p1146) (node (node (node p1146 p1146) (node p1146 p1146)) (node (node (node (node (node p1146 p1146) (node p1146 p1146)) p1145) (node (node (node p1146 p1146) (node p1146 p1146)) p1146)) (node p1146 (node p1146 p1146)))))) (node (node (node (node p1146 p1146) (node p1146 p1146)) (node (node (node (node (node p1146 p1146) (node p1146 p1146)) p1145) (node (node (node p1146 p1146) (node p1146 p1146)) p1146)) (node p1146 (node p1146 p1146)))) p1146)) (node p1146 p1146) := by
        intro h
        obtain ⟨p1161, p1162, p1163, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn41 : ¬ c2 (node (node (node (node p1146 p1146) p1155) (node (node p1146 p1146) (node (node (node p1146 p1146) (node p1146 p1146)) (node (node (node (node (node p1146 p1146) (node p1146 p1146)) p1145) (node (node (node p1146 p1146) (node p1146 p1146)) p1146)) (node p1146 (node p1146 p1146)))))) (node (node (node (node p1146 p1146) (node p1146 p1146)) (node (node (node (node (node p1146 p1146) (node p1146 p1146)) p1145) (node (node (node p1146 p1146) (node p1146 p1146)) p1146)) (node p1146 (node p1146 p1146)))) p1146)) (node p1146 p1146) := by
        intro h
        obtain ⟨p1164, p1165, p1166, p1167, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn42 : ¬ c3 (node (node (node (node p1146 p1146) p1155) (node (node p1146 p1146) (node (node (node p1146 p1146) (node p1146 p1146)) (node (node (node (node (node p1146 p1146) (node p1146 p1146)) p1145) (node (node (node p1146 p1146) (node p1146 p1146)) p1146)) (node p1146 (node p1146 p1146)))))) (node (node (node (node p1146 p1146) (node p1146 p1146)) (node (node (node (node (node p1146 p1146) (node p1146 p1146)) p1145) (node (node (node p1146 p1146) (node p1146 p1146)) p1146)) (node p1146 (node p1146 p1146)))) p1146)) (node p1146 p1146) := by
        intro h
        obtain ⟨p1168, p1169, p1170, p1171, p1172, p1173, ea, eb⟩ := c3_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn43 : ¬ c4 (node (node (node (node p1146 p1146) p1155) (node (node p1146 p1146) (node (node (node p1146 p1146) (node p1146 p1146)) (node (node (node (node (node p1146 p1146) (node p1146 p1146)) p1145) (node (node (node p1146 p1146) (node p1146 p1146)) p1146)) (node p1146 (node p1146 p1146)))))) (node (node (node (node p1146 p1146) (node p1146 p1146)) (node (node (node (node (node p1146 p1146) (node p1146 p1146)) p1145) (node (node (node p1146 p1146) (node p1146 p1146)) p1146)) (node p1146 (node p1146 p1146)))) p1146)) (node p1146 p1146) := by
        intro h
        obtain ⟨p1174, p1175, p1176, ea, eb⟩ := c4_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hy44 : c5 (node (node (node (node p1146 p1146) p1155) (node (node p1146 p1146) (node (node (node p1146 p1146) (node p1146 p1146)) (node (node (node (node (node p1146 p1146) (node p1146 p1146)) p1145) (node (node (node p1146 p1146) (node p1146 p1146)) p1146)) (node p1146 (node p1146 p1146)))))) (node (node (node (node p1146 p1146) (node p1146 p1146)) (node (node (node (node (node p1146 p1146) (node p1146 p1146)) p1145) (node (node (node p1146 p1146) (node p1146 p1146)) p1146)) (node p1146 (node p1146 p1146)))) p1146)) (node p1146 p1146) := c5_intro p1146 p1155 p1145
      rw [op_c5 hn40 hn41 hn42 hn43 hy44]
      show (node (node (node (node (node p1146 p1146) (node p1146 p1146)) p1145) (node (node (node p1146 p1146) (node p1146 p1146)) p1146)) (node p1146 (node p1146 p1146))) = (node (node (node (node (node p1146 p1146) (node p1146 p1146)) p1145) (node (node (node p1146 p1146) (node p1146 p1146)) p1146)) (node p1146 (node p1146 p1146)))
      rfl
    · have hn45 : ¬ c3 (node (node (node v1 v1) v2) (node (node v1 v1) (node (node (node (node v1 v1) p1145) (node (node v1 v1) p1146)) (node p1146 v1)))) p1146 := by
        intro h
        obtain ⟨p1180, p1181, p1182, p1183, p1184, p1185, ea, eb⟩ := c3_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn46 : ¬ c4 (node (node (node v1 v1) v2) (node (node v1 v1) (node (node (node (node v1 v1) p1145) (node (node v1 v1) p1146)) (node p1146 v1)))) p1146 := by
        intro h
        obtain ⟨p1186, p1187, p1188, ea, eb⟩ := c4_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn47 : ¬ c5 (node (node (node v1 v1) v2) (node (node v1 v1) (node (node (node (node v1 v1) p1145) (node (node v1 v1) p1146)) (node p1146 v1)))) p1146 := by
        intro h
        obtain ⟨p1189, p1190, p1191, ea, eb⟩ := c5_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn48 : ¬ c6 (node (node (node v1 v1) v2) (node (node v1 v1) (node (node (node (node v1 v1) p1145) (node (node v1 v1) p1146)) (node p1146 v1)))) p1146 := by
        intro h
        obtain ⟨p1192, p1193, p1194, ea, eb⟩ := c6_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn49 : ¬ c7 (node (node (node v1 v1) v2) (node (node v1 v1) (node (node (node (node v1 v1) p1145) (node (node v1 v1) p1146)) (node p1146 v1)))) p1146 := by
        intro h
        obtain ⟨p1195, p1196, p1197, p1198, p1199, ea, eb⟩ := c7_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn50 : ¬ c8 (node (node (node v1 v1) v2) (node (node v1 v1) (node (node (node (node v1 v1) p1145) (node (node v1 v1) p1146)) (node p1146 v1)))) p1146 := by
        intro h
        obtain ⟨p1200, p1201, p1202, p1203, p1204, ea, eb⟩ := c8_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn51 : ¬ c9 (node (node (node v1 v1) v2) (node (node v1 v1) (node (node (node (node v1 v1) p1145) (node (node v1 v1) p1146)) (node p1146 v1)))) p1146 := by
        intro h
        obtain ⟨p1205, p1206, p1207, p1208, ea, eb⟩ := c9_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      rw [op_free hn38 hm39 hn45 hn46 hn47 hn48 hn49 hn50 hn51]
      show (node (node (node (node v1 v1) p1145) (node (node v1 v1) p1146)) (node p1146 v1)) = (op (node (node (node (node v1 v1) v2) (node (node v1 v1) (node (node (node (node v1 v1) p1145) (node (node v1 v1) p1146)) (node p1146 v1)))) p1146) v1)
      have hn52 : ¬ c1 (node (node (node (node v1 v1) v2) (node (node v1 v1) (node (node (node (node v1 v1) p1145) (node (node v1 v1) p1146)) (node p1146 v1)))) p1146) v1 := by
        intro h
        obtain ⟨p1209, p1210, p1211, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hy53 : c2 (node (node (node (node v1 v1) v2) (node (node v1 v1) (node (node (node (node v1 v1) p1145) (node (node v1 v1) p1146)) (node p1146 v1)))) p1146) v1 := c2_intro v1 v2 p1145 p1146
      rw [op_c2 hn52 hy53]
      show (node (node (node (node v1 v1) p1145) (node (node v1 v1) p1146)) (node p1146 v1)) = (node (node (node (node v1 v1) p1145) (node (node v1 v1) p1146)) (node p1146 v1))
      rfl
  · by_cases hm54 : c2 v0 v1
    · obtain ⟨p1216, p1217, p1218, p1219, ea54, eb54⟩ := c2_elim hm54
      have e54_0 : (node (node (node (node v1 v1) p1217) (node (node v1 v1) (node (node (node (node v1 v1) p1218) (node (node v1 v1) p1219)) (node p1219 v1)))) p1219) = v0 := by grind
      subst e54_0
      have e54_1 : v1 = p1216 := by grind
      subst e54_1
      rw [op_c2 hm37 hm54]
      show (node (node (node (node v1 v1) p1217) (node (node v1 v1) (node (node (node (node v1 v1) p1218) (node (node v1 v1) p1219)) (node p1219 v1)))) p1219) = (op (op (node (node (node v1 v1) v2) (node (node v1 v1) (node (node (node (node v1 v1) p1217) (node (node v1 v1) (node (node (node (node v1 v1) p1218) (node (node v1 v1) p1219)) (node p1219 v1)))) p1219))) (node (node (node (node v1 v1) p1218) (node (node v1 v1) p1219)) (node p1219 v1))) v1)
      have hn55 : ¬ c1 (node (node (node v1 v1) v2) (node (node v1 v1) (node (node (node (node v1 v1) p1217) (node (node v1 v1) (node (node (node (node v1 v1) p1218) (node (node v1 v1) p1219)) (node p1219 v1)))) p1219))) (node (node (node (node v1 v1) p1218) (node (node v1 v1) p1219)) (node p1219 v1)) := by
        intro h
        obtain ⟨p1227, p1228, p1229, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn56 : ¬ c2 (node (node (node v1 v1) v2) (node (node v1 v1) (node (node (node (node v1 v1) p1217) (node (node v1 v1) (node (node (node (node v1 v1) p1218) (node (node v1 v1) p1219)) (node p1219 v1)))) p1219))) (node (node (node (node v1 v1) p1218) (node (node v1 v1) p1219)) (node p1219 v1)) := by
        intro h
        obtain ⟨p1230, p1231, p1232, p1233, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn57 : ¬ c3 (node (node (node v1 v1) v2) (node (node v1 v1) (node (node (node (node v1 v1) p1217) (node (node v1 v1) (node (node (node (node v1 v1) p1218) (node (node v1 v1) p1219)) (node p1219 v1)))) p1219))) (node (node (node (node v1 v1) p1218) (node (node v1 v1) p1219)) (node p1219 v1)) := by
        intro h
        obtain ⟨p1234, p1235, p1236, p1237, p1238, p1239, ea, eb⟩ := c3_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn58 : ¬ c4 (node (node (node v1 v1) v2) (node (node v1 v1) (node (node (node (node v1 v1) p1217) (node (node v1 v1) (node (node (node (node v1 v1) p1218) (node (node v1 v1) p1219)) (node p1219 v1)))) p1219))) (node (node (node (node v1 v1) p1218) (node (node v1 v1) p1219)) (node p1219 v1)) := by
        intro h
        obtain ⟨p1240, p1241, p1242, ea, eb⟩ := c4_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn59 : ¬ c5 (node (node (node v1 v1) v2) (node (node v1 v1) (node (node (node (node v1 v1) p1217) (node (node v1 v1) (node (node (node (node v1 v1) p1218) (node (node v1 v1) p1219)) (node p1219 v1)))) p1219))) (node (node (node (node v1 v1) p1218) (node (node v1 v1) p1219)) (node p1219 v1)) := by
        intro h
        obtain ⟨p1243, p1244, p1245, ea, eb⟩ := c5_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn60 : ¬ c6 (node (node (node v1 v1) v2) (node (node v1 v1) (node (node (node (node v1 v1) p1217) (node (node v1 v1) (node (node (node (node v1 v1) p1218) (node (node v1 v1) p1219)) (node p1219 v1)))) p1219))) (node (node (node (node v1 v1) p1218) (node (node v1 v1) p1219)) (node p1219 v1)) := by
        intro h
        obtain ⟨p1246, p1247, p1248, ea, eb⟩ := c6_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn61 : ¬ c7 (node (node (node v1 v1) v2) (node (node v1 v1) (node (node (node (node v1 v1) p1217) (node (node v1 v1) (node (node (node (node v1 v1) p1218) (node (node v1 v1) p1219)) (node p1219 v1)))) p1219))) (node (node (node (node v1 v1) p1218) (node (node v1 v1) p1219)) (node p1219 v1)) := by
        intro h
        obtain ⟨p1249, p1250, p1251, p1252, p1253, ea, eb⟩ := c7_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn62 : ¬ c8 (node (node (node v1 v1) v2) (node (node v1 v1) (node (node (node (node v1 v1) p1217) (node (node v1 v1) (node (node (node (node v1 v1) p1218) (node (node v1 v1) p1219)) (node p1219 v1)))) p1219))) (node (node (node (node v1 v1) p1218) (node (node v1 v1) p1219)) (node p1219 v1)) := by
        intro h
        obtain ⟨p1254, p1255, p1256, p1257, p1258, ea, eb⟩ := c8_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn63 : ¬ c9 (node (node (node v1 v1) v2) (node (node v1 v1) (node (node (node (node v1 v1) p1217) (node (node v1 v1) (node (node (node (node v1 v1) p1218) (node (node v1 v1) p1219)) (node p1219 v1)))) p1219))) (node (node (node (node v1 v1) p1218) (node (node v1 v1) p1219)) (node p1219 v1)) := by
        intro h
        obtain ⟨p1259, p1260, p1261, p1262, ea, eb⟩ := c9_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      rw [op_free hn55 hn56 hn57 hn58 hn59 hn60 hn61 hn62 hn63]
      show (node (node (node (node v1 v1) p1217) (node (node v1 v1) (node (node (node (node v1 v1) p1218) (node (node v1 v1) p1219)) (node p1219 v1)))) p1219) = (op (node (node (node (node v1 v1) v2) (node (node v1 v1) (node (node (node (node v1 v1) p1217) (node (node v1 v1) (node (node (node (node v1 v1) p1218) (node (node v1 v1) p1219)) (node p1219 v1)))) p1219))) (node (node (node (node v1 v1) p1218) (node (node v1 v1) p1219)) (node p1219 v1))) v1)
      have hn64 : ¬ c1 (node (node (node (node v1 v1) v2) (node (node v1 v1) (node (node (node (node v1 v1) p1217) (node (node v1 v1) (node (node (node (node v1 v1) p1218) (node (node v1 v1) p1219)) (node p1219 v1)))) p1219))) (node (node (node (node v1 v1) p1218) (node (node v1 v1) p1219)) (node p1219 v1))) v1 := by
        intro h
        obtain ⟨p1263, p1264, p1265, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn65 : ¬ c2 (node (node (node (node v1 v1) v2) (node (node v1 v1) (node (node (node (node v1 v1) p1217) (node (node v1 v1) (node (node (node (node v1 v1) p1218) (node (node v1 v1) p1219)) (node p1219 v1)))) p1219))) (node (node (node (node v1 v1) p1218) (node (node v1 v1) p1219)) (node p1219 v1))) v1 := by
        intro h
        obtain ⟨p1266, p1267, p1268, p1269, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hy66 : c3 (node (node (node (node v1 v1) v2) (node (node v1 v1) (node (node (node (node v1 v1) p1217) (node (node v1 v1) (node (node (node (node v1 v1) p1218) (node (node v1 v1) p1219)) (node p1219 v1)))) p1219))) (node (node (node (node v1 v1) p1218) (node (node v1 v1) p1219)) (node p1219 v1))) v1 := c3_intro v1 v2 p1217 p1218 p1219 (node p1219 v1)
      rw [op_c3 hn64 hn65 hy66]
      show (node (node (node (node v1 v1) p1217) (node (node v1 v1) (node (node (node (node v1 v1) p1218) (node (node v1 v1) p1219)) (node p1219 v1)))) p1219) = (node (node (node (node v1 v1) p1217) (node (node v1 v1) (node (node (node (node v1 v1) p1218) (node (node v1 v1) p1219)) (node p1219 v1)))) p1219)
      rfl
    · by_cases hm67 : c3 v0 v1
      · obtain ⟨p1276, p1277, p1278, p1279, p1280, p1281, ea67, eb67⟩ := c3_elim hm67
        have e67_0 : (node (node (node (node v1 v1) p1277) (node (node v1 v1) (node (node (node (node v1 v1) p1278) (node (node v1 v1) (node (node (node (node v1 v1) p1279) (node (node v1 v1) p1280)) p1281))) p1280))) (node (node (node (node v1 v1) p1279) (node (node v1 v1) p1280)) p1281)) = v0 := by grind
        subst e67_0
        have e67_1 : v1 = p1276 := by grind
        subst e67_1
        rw [op_c3 hm37 hm54 hm67]
        show (node (node (node (node v1 v1) p1277) (node (node v1 v1) (node (node (node (node v1 v1) p1278) (node (node v1 v1) (node (node (node (node v1 v1) p1279) (node (node v1 v1) p1280)) p1281))) p1280))) (node (node (node (node v1 v1) p1279) (node (node v1 v1) p1280)) p1281)) = (op (op (node (node (node v1 v1) v2) (node (node v1 v1) (node (node (node (node v1 v1) p1277) (node (node v1 v1) (node (node (node (node v1 v1) p1278) (node (node v1 v1) (node (node (node (node v1 v1) p1279) (node (node v1 v1) p1280)) p1281))) p1280))) (node (node (node (node v1 v1) p1279) (node (node v1 v1) p1280)) p1281)))) (node (node (node (node v1 v1) p1278) (node (node v1 v1) (node (node (node (node v1 v1) p1279) (node (node v1 v1) p1280)) p1281))) p1280)) v1)
        have hn68 : ¬ c1 (node (node (node v1 v1) v2) (node (node v1 v1) (node (node (node (node v1 v1) p1277) (node (node v1 v1) (node (node (node (node v1 v1) p1278) (node (node v1 v1) (node (node (node (node v1 v1) p1279) (node (node v1 v1) p1280)) p1281))) p1280))) (node (node (node (node v1 v1) p1279) (node (node v1 v1) p1280)) p1281)))) (node (node (node (node v1 v1) p1278) (node (node v1 v1) (node (node (node (node v1 v1) p1279) (node (node v1 v1) p1280)) p1281))) p1280) := by
          intro h
          obtain ⟨p1295, p1296, p1297, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn69 : ¬ c2 (node (node (node v1 v1) v2) (node (node v1 v1) (node (node (node (node v1 v1) p1277) (node (node v1 v1) (node (node (node (node v1 v1) p1278) (node (node v1 v1) (node (node (node (node v1 v1) p1279) (node (node v1 v1) p1280)) p1281))) p1280))) (node (node (node (node v1 v1) p1279) (node (node v1 v1) p1280)) p1281)))) (node (node (node (node v1 v1) p1278) (node (node v1 v1) (node (node (node (node v1 v1) p1279) (node (node v1 v1) p1280)) p1281))) p1280) := by
          intro h
          obtain ⟨p1298, p1299, p1300, p1301, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn70 : ¬ c3 (node (node (node v1 v1) v2) (node (node v1 v1) (node (node (node (node v1 v1) p1277) (node (node v1 v1) (node (node (node (node v1 v1) p1278) (node (node v1 v1) (node (node (node (node v1 v1) p1279) (node (node v1 v1) p1280)) p1281))) p1280))) (node (node (node (node v1 v1) p1279) (node (node v1 v1) p1280)) p1281)))) (node (node (node (node v1 v1) p1278) (node (node v1 v1) (node (node (node (node v1 v1) p1279) (node (node v1 v1) p1280)) p1281))) p1280) := by
          intro h
          obtain ⟨p1302, p1303, p1304, p1305, p1306, p1307, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn71 : ¬ c4 (node (node (node v1 v1) v2) (node (node v1 v1) (node (node (node (node v1 v1) p1277) (node (node v1 v1) (node (node (node (node v1 v1) p1278) (node (node v1 v1) (node (node (node (node v1 v1) p1279) (node (node v1 v1) p1280)) p1281))) p1280))) (node (node (node (node v1 v1) p1279) (node (node v1 v1) p1280)) p1281)))) (node (node (node (node v1 v1) p1278) (node (node v1 v1) (node (node (node (node v1 v1) p1279) (node (node v1 v1) p1280)) p1281))) p1280) := by
          intro h
          obtain ⟨p1308, p1309, p1310, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn72 : ¬ c5 (node (node (node v1 v1) v2) (node (node v1 v1) (node (node (node (node v1 v1) p1277) (node (node v1 v1) (node (node (node (node v1 v1) p1278) (node (node v1 v1) (node (node (node (node v1 v1) p1279) (node (node v1 v1) p1280)) p1281))) p1280))) (node (node (node (node v1 v1) p1279) (node (node v1 v1) p1280)) p1281)))) (node (node (node (node v1 v1) p1278) (node (node v1 v1) (node (node (node (node v1 v1) p1279) (node (node v1 v1) p1280)) p1281))) p1280) := by
          intro h
          obtain ⟨p1311, p1312, p1313, ea, eb⟩ := c5_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn73 : ¬ c6 (node (node (node v1 v1) v2) (node (node v1 v1) (node (node (node (node v1 v1) p1277) (node (node v1 v1) (node (node (node (node v1 v1) p1278) (node (node v1 v1) (node (node (node (node v1 v1) p1279) (node (node v1 v1) p1280)) p1281))) p1280))) (node (node (node (node v1 v1) p1279) (node (node v1 v1) p1280)) p1281)))) (node (node (node (node v1 v1) p1278) (node (node v1 v1) (node (node (node (node v1 v1) p1279) (node (node v1 v1) p1280)) p1281))) p1280) := by
          intro h
          obtain ⟨p1314, p1315, p1316, ea, eb⟩ := c6_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn74 : ¬ c7 (node (node (node v1 v1) v2) (node (node v1 v1) (node (node (node (node v1 v1) p1277) (node (node v1 v1) (node (node (node (node v1 v1) p1278) (node (node v1 v1) (node (node (node (node v1 v1) p1279) (node (node v1 v1) p1280)) p1281))) p1280))) (node (node (node (node v1 v1) p1279) (node (node v1 v1) p1280)) p1281)))) (node (node (node (node v1 v1) p1278) (node (node v1 v1) (node (node (node (node v1 v1) p1279) (node (node v1 v1) p1280)) p1281))) p1280) := by
          intro h
          obtain ⟨p1317, p1318, p1319, p1320, p1321, ea, eb⟩ := c7_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn75 : ¬ c8 (node (node (node v1 v1) v2) (node (node v1 v1) (node (node (node (node v1 v1) p1277) (node (node v1 v1) (node (node (node (node v1 v1) p1278) (node (node v1 v1) (node (node (node (node v1 v1) p1279) (node (node v1 v1) p1280)) p1281))) p1280))) (node (node (node (node v1 v1) p1279) (node (node v1 v1) p1280)) p1281)))) (node (node (node (node v1 v1) p1278) (node (node v1 v1) (node (node (node (node v1 v1) p1279) (node (node v1 v1) p1280)) p1281))) p1280) := by
          intro h
          obtain ⟨p1322, p1323, p1324, p1325, p1326, ea, eb⟩ := c8_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn76 : ¬ c9 (node (node (node v1 v1) v2) (node (node v1 v1) (node (node (node (node v1 v1) p1277) (node (node v1 v1) (node (node (node (node v1 v1) p1278) (node (node v1 v1) (node (node (node (node v1 v1) p1279) (node (node v1 v1) p1280)) p1281))) p1280))) (node (node (node (node v1 v1) p1279) (node (node v1 v1) p1280)) p1281)))) (node (node (node (node v1 v1) p1278) (node (node v1 v1) (node (node (node (node v1 v1) p1279) (node (node v1 v1) p1280)) p1281))) p1280) := by
          intro h
          obtain ⟨p1327, p1328, p1329, p1330, ea, eb⟩ := c9_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn68 hn69 hn70 hn71 hn72 hn73 hn74 hn75 hn76]
        show (node (node (node (node v1 v1) p1277) (node (node v1 v1) (node (node (node (node v1 v1) p1278) (node (node v1 v1) (node (node (node (node v1 v1) p1279) (node (node v1 v1) p1280)) p1281))) p1280))) (node (node (node (node v1 v1) p1279) (node (node v1 v1) p1280)) p1281)) = (op (node (node (node (node v1 v1) v2) (node (node v1 v1) (node (node (node (node v1 v1) p1277) (node (node v1 v1) (node (node (node (node v1 v1) p1278) (node (node v1 v1) (node (node (node (node v1 v1) p1279) (node (node v1 v1) p1280)) p1281))) p1280))) (node (node (node (node v1 v1) p1279) (node (node v1 v1) p1280)) p1281)))) (node (node (node (node v1 v1) p1278) (node (node v1 v1) (node (node (node (node v1 v1) p1279) (node (node v1 v1) p1280)) p1281))) p1280)) v1)
        have hn77 : ¬ c1 (node (node (node (node v1 v1) v2) (node (node v1 v1) (node (node (node (node v1 v1) p1277) (node (node v1 v1) (node (node (node (node v1 v1) p1278) (node (node v1 v1) (node (node (node (node v1 v1) p1279) (node (node v1 v1) p1280)) p1281))) p1280))) (node (node (node (node v1 v1) p1279) (node (node v1 v1) p1280)) p1281)))) (node (node (node (node v1 v1) p1278) (node (node v1 v1) (node (node (node (node v1 v1) p1279) (node (node v1 v1) p1280)) p1281))) p1280)) v1 := by
          intro h
          obtain ⟨p1331, p1332, p1333, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn78 : ¬ c2 (node (node (node (node v1 v1) v2) (node (node v1 v1) (node (node (node (node v1 v1) p1277) (node (node v1 v1) (node (node (node (node v1 v1) p1278) (node (node v1 v1) (node (node (node (node v1 v1) p1279) (node (node v1 v1) p1280)) p1281))) p1280))) (node (node (node (node v1 v1) p1279) (node (node v1 v1) p1280)) p1281)))) (node (node (node (node v1 v1) p1278) (node (node v1 v1) (node (node (node (node v1 v1) p1279) (node (node v1 v1) p1280)) p1281))) p1280)) v1 := by
          intro h
          obtain ⟨p1334, p1335, p1336, p1337, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hy79 : c3 (node (node (node (node v1 v1) v2) (node (node v1 v1) (node (node (node (node v1 v1) p1277) (node (node v1 v1) (node (node (node (node v1 v1) p1278) (node (node v1 v1) (node (node (node (node v1 v1) p1279) (node (node v1 v1) p1280)) p1281))) p1280))) (node (node (node (node v1 v1) p1279) (node (node v1 v1) p1280)) p1281)))) (node (node (node (node v1 v1) p1278) (node (node v1 v1) (node (node (node (node v1 v1) p1279) (node (node v1 v1) p1280)) p1281))) p1280)) v1 := c3_intro v1 v2 p1277 p1278 (node (node (node (node v1 v1) p1279) (node (node v1 v1) p1280)) p1281) p1280
        rw [op_c3 hn77 hn78 hy79]
        show (node (node (node (node v1 v1) p1277) (node (node v1 v1) (node (node (node (node v1 v1) p1278) (node (node v1 v1) (node (node (node (node v1 v1) p1279) (node (node v1 v1) p1280)) p1281))) p1280))) (node (node (node (node v1 v1) p1279) (node (node v1 v1) p1280)) p1281)) = (node (node (node (node v1 v1) p1277) (node (node v1 v1) (node (node (node (node v1 v1) p1278) (node (node v1 v1) (node (node (node (node v1 v1) p1279) (node (node v1 v1) p1280)) p1281))) p1280))) (node (node (node (node v1 v1) p1279) (node (node v1 v1) p1280)) p1281))
        rfl
      · by_cases hm80 : c4 v0 v1
        · obtain ⟨p1344, p1345, p1346, ea80, eb80⟩ := c4_elim hm80
          have e80_0 : (node (node (node (node (node p1344 p1344) (node p1344 p1344)) p1345) (node (node (node p1344 p1344) (node p1344 p1344)) (node (node (node (node (node p1344 p1344) (node p1344 p1344)) p1346) (node (node (node p1344 p1344) (node p1344 p1344)) (node (node p1344 p1344) (node p1344 p1344)))) p1344))) (node (node p1344 p1344) (node p1344 p1344))) = v0 := by grind
          subst e80_0
          have e80_1 : (node p1344 p1344) = v1 := by grind
          subst e80_1
          rw [op_c4 hm37 hm54 hm67 hm80]
          show (node (node (node (node (node p1344 p1344) (node p1344 p1344)) p1345) (node (node (node p1344 p1344) (node p1344 p1344)) (node (node (node (node (node p1344 p1344) (node p1344 p1344)) p1346) (node (node (node p1344 p1344) (node p1344 p1344)) (node (node p1344 p1344) (node p1344 p1344)))) p1344))) (node (node p1344 p1344) (node p1344 p1344))) = (op (op (node (node (node (node p1344 p1344) (node p1344 p1344)) v2) (node (node (node p1344 p1344) (node p1344 p1344)) (node (node (node (node (node p1344 p1344) (node p1344 p1344)) p1345) (node (node (node p1344 p1344) (node p1344 p1344)) (node (node (node (node (node p1344 p1344) (node p1344 p1344)) p1346) (node (node (node p1344 p1344) (node p1344 p1344)) (node (node p1344 p1344) (node p1344 p1344)))) p1344))) (node (node p1344 p1344) (node p1344 p1344))))) (node (node (node (node (node p1344 p1344) (node p1344 p1344)) p1346) (node (node (node p1344 p1344) (node p1344 p1344)) (node (node p1344 p1344) (node p1344 p1344)))) p1344)) (node p1344 p1344))
          have hn81 : ¬ c1 (node (node (node (node p1344 p1344) (node p1344 p1344)) v2) (node (node (node p1344 p1344) (node p1344 p1344)) (node (node (node (node (node p1344 p1344) (node p1344 p1344)) p1345) (node (node (node p1344 p1344) (node p1344 p1344)) (node (node (node (node (node p1344 p1344) (node p1344 p1344)) p1346) (node (node (node p1344 p1344) (node p1344 p1344)) (node (node p1344 p1344) (node p1344 p1344)))) p1344))) (node (node p1344 p1344) (node p1344 p1344))))) (node (node (node (node (node p1344 p1344) (node p1344 p1344)) p1346) (node (node (node p1344 p1344) (node p1344 p1344)) (node (node p1344 p1344) (node p1344 p1344)))) p1344) := by
            intro h
            obtain ⟨p1363, p1364, p1365, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn82 : ¬ c2 (node (node (node (node p1344 p1344) (node p1344 p1344)) v2) (node (node (node p1344 p1344) (node p1344 p1344)) (node (node (node (node (node p1344 p1344) (node p1344 p1344)) p1345) (node (node (node p1344 p1344) (node p1344 p1344)) (node (node (node (node (node p1344 p1344) (node p1344 p1344)) p1346) (node (node (node p1344 p1344) (node p1344 p1344)) (node (node p1344 p1344) (node p1344 p1344)))) p1344))) (node (node p1344 p1344) (node p1344 p1344))))) (node (node (node (node (node p1344 p1344) (node p1344 p1344)) p1346) (node (node (node p1344 p1344) (node p1344 p1344)) (node (node p1344 p1344) (node p1344 p1344)))) p1344) := by
            intro h
            obtain ⟨p1366, p1367, p1368, p1369, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn83 : ¬ c3 (node (node (node (node p1344 p1344) (node p1344 p1344)) v2) (node (node (node p1344 p1344) (node p1344 p1344)) (node (node (node (node (node p1344 p1344) (node p1344 p1344)) p1345) (node (node (node p1344 p1344) (node p1344 p1344)) (node (node (node (node (node p1344 p1344) (node p1344 p1344)) p1346) (node (node (node p1344 p1344) (node p1344 p1344)) (node (node p1344 p1344) (node p1344 p1344)))) p1344))) (node (node p1344 p1344) (node p1344 p1344))))) (node (node (node (node (node p1344 p1344) (node p1344 p1344)) p1346) (node (node (node p1344 p1344) (node p1344 p1344)) (node (node p1344 p1344) (node p1344 p1344)))) p1344) := by
            intro h
            obtain ⟨p1370, p1371, p1372, p1373, p1374, p1375, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn84 : ¬ c4 (node (node (node (node p1344 p1344) (node p1344 p1344)) v2) (node (node (node p1344 p1344) (node p1344 p1344)) (node (node (node (node (node p1344 p1344) (node p1344 p1344)) p1345) (node (node (node p1344 p1344) (node p1344 p1344)) (node (node (node (node (node p1344 p1344) (node p1344 p1344)) p1346) (node (node (node p1344 p1344) (node p1344 p1344)) (node (node p1344 p1344) (node p1344 p1344)))) p1344))) (node (node p1344 p1344) (node p1344 p1344))))) (node (node (node (node (node p1344 p1344) (node p1344 p1344)) p1346) (node (node (node p1344 p1344) (node p1344 p1344)) (node (node p1344 p1344) (node p1344 p1344)))) p1344) := by
            intro h
            obtain ⟨p1376, p1377, p1378, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn85 : ¬ c5 (node (node (node (node p1344 p1344) (node p1344 p1344)) v2) (node (node (node p1344 p1344) (node p1344 p1344)) (node (node (node (node (node p1344 p1344) (node p1344 p1344)) p1345) (node (node (node p1344 p1344) (node p1344 p1344)) (node (node (node (node (node p1344 p1344) (node p1344 p1344)) p1346) (node (node (node p1344 p1344) (node p1344 p1344)) (node (node p1344 p1344) (node p1344 p1344)))) p1344))) (node (node p1344 p1344) (node p1344 p1344))))) (node (node (node (node (node p1344 p1344) (node p1344 p1344)) p1346) (node (node (node p1344 p1344) (node p1344 p1344)) (node (node p1344 p1344) (node p1344 p1344)))) p1344) := by
            intro h
            obtain ⟨p1379, p1380, p1381, ea, eb⟩ := c5_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn86 : ¬ c6 (node (node (node (node p1344 p1344) (node p1344 p1344)) v2) (node (node (node p1344 p1344) (node p1344 p1344)) (node (node (node (node (node p1344 p1344) (node p1344 p1344)) p1345) (node (node (node p1344 p1344) (node p1344 p1344)) (node (node (node (node (node p1344 p1344) (node p1344 p1344)) p1346) (node (node (node p1344 p1344) (node p1344 p1344)) (node (node p1344 p1344) (node p1344 p1344)))) p1344))) (node (node p1344 p1344) (node p1344 p1344))))) (node (node (node (node (node p1344 p1344) (node p1344 p1344)) p1346) (node (node (node p1344 p1344) (node p1344 p1344)) (node (node p1344 p1344) (node p1344 p1344)))) p1344) := by
            intro h
            obtain ⟨p1382, p1383, p1384, ea, eb⟩ := c6_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn87 : ¬ c7 (node (node (node (node p1344 p1344) (node p1344 p1344)) v2) (node (node (node p1344 p1344) (node p1344 p1344)) (node (node (node (node (node p1344 p1344) (node p1344 p1344)) p1345) (node (node (node p1344 p1344) (node p1344 p1344)) (node (node (node (node (node p1344 p1344) (node p1344 p1344)) p1346) (node (node (node p1344 p1344) (node p1344 p1344)) (node (node p1344 p1344) (node p1344 p1344)))) p1344))) (node (node p1344 p1344) (node p1344 p1344))))) (node (node (node (node (node p1344 p1344) (node p1344 p1344)) p1346) (node (node (node p1344 p1344) (node p1344 p1344)) (node (node p1344 p1344) (node p1344 p1344)))) p1344) := by
            intro h
            obtain ⟨p1385, p1386, p1387, p1388, p1389, ea, eb⟩ := c7_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn88 : ¬ c8 (node (node (node (node p1344 p1344) (node p1344 p1344)) v2) (node (node (node p1344 p1344) (node p1344 p1344)) (node (node (node (node (node p1344 p1344) (node p1344 p1344)) p1345) (node (node (node p1344 p1344) (node p1344 p1344)) (node (node (node (node (node p1344 p1344) (node p1344 p1344)) p1346) (node (node (node p1344 p1344) (node p1344 p1344)) (node (node p1344 p1344) (node p1344 p1344)))) p1344))) (node (node p1344 p1344) (node p1344 p1344))))) (node (node (node (node (node p1344 p1344) (node p1344 p1344)) p1346) (node (node (node p1344 p1344) (node p1344 p1344)) (node (node p1344 p1344) (node p1344 p1344)))) p1344) := by
            intro h
            obtain ⟨p1390, p1391, p1392, p1393, p1394, ea, eb⟩ := c8_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn89 : ¬ c9 (node (node (node (node p1344 p1344) (node p1344 p1344)) v2) (node (node (node p1344 p1344) (node p1344 p1344)) (node (node (node (node (node p1344 p1344) (node p1344 p1344)) p1345) (node (node (node p1344 p1344) (node p1344 p1344)) (node (node (node (node (node p1344 p1344) (node p1344 p1344)) p1346) (node (node (node p1344 p1344) (node p1344 p1344)) (node (node p1344 p1344) (node p1344 p1344)))) p1344))) (node (node p1344 p1344) (node p1344 p1344))))) (node (node (node (node (node p1344 p1344) (node p1344 p1344)) p1346) (node (node (node p1344 p1344) (node p1344 p1344)) (node (node p1344 p1344) (node p1344 p1344)))) p1344) := by
            intro h
            obtain ⟨p1395, p1396, p1397, p1398, ea, eb⟩ := c9_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn81 hn82 hn83 hn84 hn85 hn86 hn87 hn88 hn89]
          show (node (node (node (node (node p1344 p1344) (node p1344 p1344)) p1345) (node (node (node p1344 p1344) (node p1344 p1344)) (node (node (node (node (node p1344 p1344) (node p1344 p1344)) p1346) (node (node (node p1344 p1344) (node p1344 p1344)) (node (node p1344 p1344) (node p1344 p1344)))) p1344))) (node (node p1344 p1344) (node p1344 p1344))) = (op (node (node (node (node (node p1344 p1344) (node p1344 p1344)) v2) (node (node (node p1344 p1344) (node p1344 p1344)) (node (node (node (node (node p1344 p1344) (node p1344 p1344)) p1345) (node (node (node p1344 p1344) (node p1344 p1344)) (node (node (node (node (node p1344 p1344) (node p1344 p1344)) p1346) (node (node (node p1344 p1344) (node p1344 p1344)) (node (node p1344 p1344) (node p1344 p1344)))) p1344))) (node (node p1344 p1344) (node p1344 p1344))))) (node (node (node (node (node p1344 p1344) (node p1344 p1344)) p1346) (node (node (node p1344 p1344) (node p1344 p1344)) (node (node p1344 p1344) (node p1344 p1344)))) p1344)) (node p1344 p1344))
          have hn90 : ¬ c1 (node (node (node (node (node p1344 p1344) (node p1344 p1344)) v2) (node (node (node p1344 p1344) (node p1344 p1344)) (node (node (node (node (node p1344 p1344) (node p1344 p1344)) p1345) (node (node (node p1344 p1344) (node p1344 p1344)) (node (node (node (node (node p1344 p1344) (node p1344 p1344)) p1346) (node (node (node p1344 p1344) (node p1344 p1344)) (node (node p1344 p1344) (node p1344 p1344)))) p1344))) (node (node p1344 p1344) (node p1344 p1344))))) (node (node (node (node (node p1344 p1344) (node p1344 p1344)) p1346) (node (node (node p1344 p1344) (node p1344 p1344)) (node (node p1344 p1344) (node p1344 p1344)))) p1344)) (node p1344 p1344) := by
            intro h
            obtain ⟨p1399, p1400, p1401, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn91 : ¬ c2 (node (node (node (node (node p1344 p1344) (node p1344 p1344)) v2) (node (node (node p1344 p1344) (node p1344 p1344)) (node (node (node (node (node p1344 p1344) (node p1344 p1344)) p1345) (node (node (node p1344 p1344) (node p1344 p1344)) (node (node (node (node (node p1344 p1344) (node p1344 p1344)) p1346) (node (node (node p1344 p1344) (node p1344 p1344)) (node (node p1344 p1344) (node p1344 p1344)))) p1344))) (node (node p1344 p1344) (node p1344 p1344))))) (node (node (node (node (node p1344 p1344) (node p1344 p1344)) p1346) (node (node (node p1344 p1344) (node p1344 p1344)) (node (node p1344 p1344) (node p1344 p1344)))) p1344)) (node p1344 p1344) := by
            intro h
            obtain ⟨p1402, p1403, p1404, p1405, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hy92 : c3 (node (node (node (node (node p1344 p1344) (node p1344 p1344)) v2) (node (node (node p1344 p1344) (node p1344 p1344)) (node (node (node (node (node p1344 p1344) (node p1344 p1344)) p1345) (node (node (node p1344 p1344) (node p1344 p1344)) (node (node (node (node (node p1344 p1344) (node p1344 p1344)) p1346) (node (node (node p1344 p1344) (node p1344 p1344)) (node (node p1344 p1344) (node p1344 p1344)))) p1344))) (node (node p1344 p1344) (node p1344 p1344))))) (node (node (node (node (node p1344 p1344) (node p1344 p1344)) p1346) (node (node (node p1344 p1344) (node p1344 p1344)) (node (node p1344 p1344) (node p1344 p1344)))) p1344)) (node p1344 p1344) := c3_intro (node p1344 p1344) v2 p1345 p1346 (node (node p1344 p1344) (node p1344 p1344)) p1344
          rw [op_c3 hn90 hn91 hy92]
          show (node (node (node (node (node p1344 p1344) (node p1344 p1344)) p1345) (node (node (node p1344 p1344) (node p1344 p1344)) (node (node (node (node (node p1344 p1344) (node p1344 p1344)) p1346) (node (node (node p1344 p1344) (node p1344 p1344)) (node (node p1344 p1344) (node p1344 p1344)))) p1344))) (node (node p1344 p1344) (node p1344 p1344))) = (node (node (node (node (node p1344 p1344) (node p1344 p1344)) p1345) (node (node (node p1344 p1344) (node p1344 p1344)) (node (node (node (node (node p1344 p1344) (node p1344 p1344)) p1346) (node (node (node p1344 p1344) (node p1344 p1344)) (node (node p1344 p1344) (node p1344 p1344)))) p1344))) (node (node p1344 p1344) (node p1344 p1344)))
          rfl
        · by_cases hm93 : c5 v0 v1
          · obtain ⟨p1412, p1413, p1414, ea93, eb93⟩ := c5_elim hm93
            have e93_0 : (node (node (node (node p1412 p1412) p1413) (node (node p1412 p1412) (node (node (node p1412 p1412) (node p1412 p1412)) (node (node (node (node (node p1412 p1412) (node p1412 p1412)) p1414) (node (node (node p1412 p1412) (node p1412 p1412)) p1412)) (node p1412 (node p1412 p1412)))))) (node (node (node (node p1412 p1412) (node p1412 p1412)) (node (node (node (node (node p1412 p1412) (node p1412 p1412)) p1414) (node (node (node p1412 p1412) (node p1412 p1412)) p1412)) (node p1412 (node p1412 p1412)))) p1412)) = v0 := by grind
            subst e93_0
            have e93_1 : (node p1412 p1412) = v1 := by grind
            subst e93_1
            rw [op_c5 hm37 hm54 hm67 hm80 hm93]
            show (node (node (node (node p1412 p1412) p1413) (node (node p1412 p1412) (node (node (node p1412 p1412) (node p1412 p1412)) (node (node (node (node (node p1412 p1412) (node p1412 p1412)) p1414) (node (node (node p1412 p1412) (node p1412 p1412)) p1412)) (node p1412 (node p1412 p1412)))))) (node (node (node (node p1412 p1412) (node p1412 p1412)) (node (node (node (node (node p1412 p1412) (node p1412 p1412)) p1414) (node (node (node p1412 p1412) (node p1412 p1412)) p1412)) (node p1412 (node p1412 p1412)))) p1412)) = (op (op (node (node (node (node p1412 p1412) (node p1412 p1412)) v2) (node (node (node p1412 p1412) (node p1412 p1412)) (node (node (node (node p1412 p1412) p1413) (node (node p1412 p1412) (node (node (node p1412 p1412) (node p1412 p1412)) (node (node (node (node (node p1412 p1412) (node p1412 p1412)) p1414) (node (node (node p1412 p1412) (node p1412 p1412)) p1412)) (node p1412 (node p1412 p1412)))))) (node (node (node (node p1412 p1412) (node p1412 p1412)) (node (node (node (node (node p1412 p1412) (node p1412 p1412)) p1414) (node (node (node p1412 p1412) (node p1412 p1412)) p1412)) (node p1412 (node p1412 p1412)))) p1412)))) (node (node (node (node (node p1412 p1412) (node p1412 p1412)) p1414) (node (node (node p1412 p1412) (node p1412 p1412)) p1412)) (node p1412 (node p1412 p1412)))) (node p1412 p1412))
            have hn94 : ¬ c1 (node (node (node (node p1412 p1412) (node p1412 p1412)) v2) (node (node (node p1412 p1412) (node p1412 p1412)) (node (node (node (node p1412 p1412) p1413) (node (node p1412 p1412) (node (node (node p1412 p1412) (node p1412 p1412)) (node (node (node (node (node p1412 p1412) (node p1412 p1412)) p1414) (node (node (node p1412 p1412) (node p1412 p1412)) p1412)) (node p1412 (node p1412 p1412)))))) (node (node (node (node p1412 p1412) (node p1412 p1412)) (node (node (node (node (node p1412 p1412) (node p1412 p1412)) p1414) (node (node (node p1412 p1412) (node p1412 p1412)) p1412)) (node p1412 (node p1412 p1412)))) p1412)))) (node (node (node (node (node p1412 p1412) (node p1412 p1412)) p1414) (node (node (node p1412 p1412) (node p1412 p1412)) p1412)) (node p1412 (node p1412 p1412))) := by
              intro h
              obtain ⟨p1434, p1435, p1436, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn95 : ¬ c2 (node (node (node (node p1412 p1412) (node p1412 p1412)) v2) (node (node (node p1412 p1412) (node p1412 p1412)) (node (node (node (node p1412 p1412) p1413) (node (node p1412 p1412) (node (node (node p1412 p1412) (node p1412 p1412)) (node (node (node (node (node p1412 p1412) (node p1412 p1412)) p1414) (node (node (node p1412 p1412) (node p1412 p1412)) p1412)) (node p1412 (node p1412 p1412)))))) (node (node (node (node p1412 p1412) (node p1412 p1412)) (node (node (node (node (node p1412 p1412) (node p1412 p1412)) p1414) (node (node (node p1412 p1412) (node p1412 p1412)) p1412)) (node p1412 (node p1412 p1412)))) p1412)))) (node (node (node (node (node p1412 p1412) (node p1412 p1412)) p1414) (node (node (node p1412 p1412) (node p1412 p1412)) p1412)) (node p1412 (node p1412 p1412))) := by
              intro h
              obtain ⟨p1437, p1438, p1439, p1440, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn96 : ¬ c3 (node (node (node (node p1412 p1412) (node p1412 p1412)) v2) (node (node (node p1412 p1412) (node p1412 p1412)) (node (node (node (node p1412 p1412) p1413) (node (node p1412 p1412) (node (node (node p1412 p1412) (node p1412 p1412)) (node (node (node (node (node p1412 p1412) (node p1412 p1412)) p1414) (node (node (node p1412 p1412) (node p1412 p1412)) p1412)) (node p1412 (node p1412 p1412)))))) (node (node (node (node p1412 p1412) (node p1412 p1412)) (node (node (node (node (node p1412 p1412) (node p1412 p1412)) p1414) (node (node (node p1412 p1412) (node p1412 p1412)) p1412)) (node p1412 (node p1412 p1412)))) p1412)))) (node (node (node (node (node p1412 p1412) (node p1412 p1412)) p1414) (node (node (node p1412 p1412) (node p1412 p1412)) p1412)) (node p1412 (node p1412 p1412))) := by
              intro h
              obtain ⟨p1441, p1442, p1443, p1444, p1445, p1446, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn97 : ¬ c4 (node (node (node (node p1412 p1412) (node p1412 p1412)) v2) (node (node (node p1412 p1412) (node p1412 p1412)) (node (node (node (node p1412 p1412) p1413) (node (node p1412 p1412) (node (node (node p1412 p1412) (node p1412 p1412)) (node (node (node (node (node p1412 p1412) (node p1412 p1412)) p1414) (node (node (node p1412 p1412) (node p1412 p1412)) p1412)) (node p1412 (node p1412 p1412)))))) (node (node (node (node p1412 p1412) (node p1412 p1412)) (node (node (node (node (node p1412 p1412) (node p1412 p1412)) p1414) (node (node (node p1412 p1412) (node p1412 p1412)) p1412)) (node p1412 (node p1412 p1412)))) p1412)))) (node (node (node (node (node p1412 p1412) (node p1412 p1412)) p1414) (node (node (node p1412 p1412) (node p1412 p1412)) p1412)) (node p1412 (node p1412 p1412))) := by
              intro h
              obtain ⟨p1447, p1448, p1449, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn98 : ¬ c5 (node (node (node (node p1412 p1412) (node p1412 p1412)) v2) (node (node (node p1412 p1412) (node p1412 p1412)) (node (node (node (node p1412 p1412) p1413) (node (node p1412 p1412) (node (node (node p1412 p1412) (node p1412 p1412)) (node (node (node (node (node p1412 p1412) (node p1412 p1412)) p1414) (node (node (node p1412 p1412) (node p1412 p1412)) p1412)) (node p1412 (node p1412 p1412)))))) (node (node (node (node p1412 p1412) (node p1412 p1412)) (node (node (node (node (node p1412 p1412) (node p1412 p1412)) p1414) (node (node (node p1412 p1412) (node p1412 p1412)) p1412)) (node p1412 (node p1412 p1412)))) p1412)))) (node (node (node (node (node p1412 p1412) (node p1412 p1412)) p1414) (node (node (node p1412 p1412) (node p1412 p1412)) p1412)) (node p1412 (node p1412 p1412))) := by
              intro h
              obtain ⟨p1450, p1451, p1452, ea, eb⟩ := c5_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn99 : ¬ c6 (node (node (node (node p1412 p1412) (node p1412 p1412)) v2) (node (node (node p1412 p1412) (node p1412 p1412)) (node (node (node (node p1412 p1412) p1413) (node (node p1412 p1412) (node (node (node p1412 p1412) (node p1412 p1412)) (node (node (node (node (node p1412 p1412) (node p1412 p1412)) p1414) (node (node (node p1412 p1412) (node p1412 p1412)) p1412)) (node p1412 (node p1412 p1412)))))) (node (node (node (node p1412 p1412) (node p1412 p1412)) (node (node (node (node (node p1412 p1412) (node p1412 p1412)) p1414) (node (node (node p1412 p1412) (node p1412 p1412)) p1412)) (node p1412 (node p1412 p1412)))) p1412)))) (node (node (node (node (node p1412 p1412) (node p1412 p1412)) p1414) (node (node (node p1412 p1412) (node p1412 p1412)) p1412)) (node p1412 (node p1412 p1412))) := by
              intro h
              obtain ⟨p1453, p1454, p1455, ea, eb⟩ := c6_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn100 : ¬ c7 (node (node (node (node p1412 p1412) (node p1412 p1412)) v2) (node (node (node p1412 p1412) (node p1412 p1412)) (node (node (node (node p1412 p1412) p1413) (node (node p1412 p1412) (node (node (node p1412 p1412) (node p1412 p1412)) (node (node (node (node (node p1412 p1412) (node p1412 p1412)) p1414) (node (node (node p1412 p1412) (node p1412 p1412)) p1412)) (node p1412 (node p1412 p1412)))))) (node (node (node (node p1412 p1412) (node p1412 p1412)) (node (node (node (node (node p1412 p1412) (node p1412 p1412)) p1414) (node (node (node p1412 p1412) (node p1412 p1412)) p1412)) (node p1412 (node p1412 p1412)))) p1412)))) (node (node (node (node (node p1412 p1412) (node p1412 p1412)) p1414) (node (node (node p1412 p1412) (node p1412 p1412)) p1412)) (node p1412 (node p1412 p1412))) := by
              intro h
              obtain ⟨p1456, p1457, p1458, p1459, p1460, ea, eb⟩ := c7_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn101 : ¬ c8 (node (node (node (node p1412 p1412) (node p1412 p1412)) v2) (node (node (node p1412 p1412) (node p1412 p1412)) (node (node (node (node p1412 p1412) p1413) (node (node p1412 p1412) (node (node (node p1412 p1412) (node p1412 p1412)) (node (node (node (node (node p1412 p1412) (node p1412 p1412)) p1414) (node (node (node p1412 p1412) (node p1412 p1412)) p1412)) (node p1412 (node p1412 p1412)))))) (node (node (node (node p1412 p1412) (node p1412 p1412)) (node (node (node (node (node p1412 p1412) (node p1412 p1412)) p1414) (node (node (node p1412 p1412) (node p1412 p1412)) p1412)) (node p1412 (node p1412 p1412)))) p1412)))) (node (node (node (node (node p1412 p1412) (node p1412 p1412)) p1414) (node (node (node p1412 p1412) (node p1412 p1412)) p1412)) (node p1412 (node p1412 p1412))) := by
              intro h
              obtain ⟨p1461, p1462, p1463, p1464, p1465, ea, eb⟩ := c8_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn102 : ¬ c9 (node (node (node (node p1412 p1412) (node p1412 p1412)) v2) (node (node (node p1412 p1412) (node p1412 p1412)) (node (node (node (node p1412 p1412) p1413) (node (node p1412 p1412) (node (node (node p1412 p1412) (node p1412 p1412)) (node (node (node (node (node p1412 p1412) (node p1412 p1412)) p1414) (node (node (node p1412 p1412) (node p1412 p1412)) p1412)) (node p1412 (node p1412 p1412)))))) (node (node (node (node p1412 p1412) (node p1412 p1412)) (node (node (node (node (node p1412 p1412) (node p1412 p1412)) p1414) (node (node (node p1412 p1412) (node p1412 p1412)) p1412)) (node p1412 (node p1412 p1412)))) p1412)))) (node (node (node (node (node p1412 p1412) (node p1412 p1412)) p1414) (node (node (node p1412 p1412) (node p1412 p1412)) p1412)) (node p1412 (node p1412 p1412))) := by
              intro h
              obtain ⟨p1466, p1467, p1468, p1469, ea, eb⟩ := c9_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn94 hn95 hn96 hn97 hn98 hn99 hn100 hn101 hn102]
            show (node (node (node (node p1412 p1412) p1413) (node (node p1412 p1412) (node (node (node p1412 p1412) (node p1412 p1412)) (node (node (node (node (node p1412 p1412) (node p1412 p1412)) p1414) (node (node (node p1412 p1412) (node p1412 p1412)) p1412)) (node p1412 (node p1412 p1412)))))) (node (node (node (node p1412 p1412) (node p1412 p1412)) (node (node (node (node (node p1412 p1412) (node p1412 p1412)) p1414) (node (node (node p1412 p1412) (node p1412 p1412)) p1412)) (node p1412 (node p1412 p1412)))) p1412)) = (op (node (node (node (node (node p1412 p1412) (node p1412 p1412)) v2) (node (node (node p1412 p1412) (node p1412 p1412)) (node (node (node (node p1412 p1412) p1413) (node (node p1412 p1412) (node (node (node p1412 p1412) (node p1412 p1412)) (node (node (node (node (node p1412 p1412) (node p1412 p1412)) p1414) (node (node (node p1412 p1412) (node p1412 p1412)) p1412)) (node p1412 (node p1412 p1412)))))) (node (node (node (node p1412 p1412) (node p1412 p1412)) (node (node (node (node (node p1412 p1412) (node p1412 p1412)) p1414) (node (node (node p1412 p1412) (node p1412 p1412)) p1412)) (node p1412 (node p1412 p1412)))) p1412)))) (node (node (node (node (node p1412 p1412) (node p1412 p1412)) p1414) (node (node (node p1412 p1412) (node p1412 p1412)) p1412)) (node p1412 (node p1412 p1412)))) (node p1412 p1412))
            have hn103 : ¬ c1 (node (node (node (node (node p1412 p1412) (node p1412 p1412)) v2) (node (node (node p1412 p1412) (node p1412 p1412)) (node (node (node (node p1412 p1412) p1413) (node (node p1412 p1412) (node (node (node p1412 p1412) (node p1412 p1412)) (node (node (node (node (node p1412 p1412) (node p1412 p1412)) p1414) (node (node (node p1412 p1412) (node p1412 p1412)) p1412)) (node p1412 (node p1412 p1412)))))) (node (node (node (node p1412 p1412) (node p1412 p1412)) (node (node (node (node (node p1412 p1412) (node p1412 p1412)) p1414) (node (node (node p1412 p1412) (node p1412 p1412)) p1412)) (node p1412 (node p1412 p1412)))) p1412)))) (node (node (node (node (node p1412 p1412) (node p1412 p1412)) p1414) (node (node (node p1412 p1412) (node p1412 p1412)) p1412)) (node p1412 (node p1412 p1412)))) (node p1412 p1412) := by
              intro h
              obtain ⟨p1470, p1471, p1472, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn104 : ¬ c2 (node (node (node (node (node p1412 p1412) (node p1412 p1412)) v2) (node (node (node p1412 p1412) (node p1412 p1412)) (node (node (node (node p1412 p1412) p1413) (node (node p1412 p1412) (node (node (node p1412 p1412) (node p1412 p1412)) (node (node (node (node (node p1412 p1412) (node p1412 p1412)) p1414) (node (node (node p1412 p1412) (node p1412 p1412)) p1412)) (node p1412 (node p1412 p1412)))))) (node (node (node (node p1412 p1412) (node p1412 p1412)) (node (node (node (node (node p1412 p1412) (node p1412 p1412)) p1414) (node (node (node p1412 p1412) (node p1412 p1412)) p1412)) (node p1412 (node p1412 p1412)))) p1412)))) (node (node (node (node (node p1412 p1412) (node p1412 p1412)) p1414) (node (node (node p1412 p1412) (node p1412 p1412)) p1412)) (node p1412 (node p1412 p1412)))) (node p1412 p1412) := by
              intro h
              obtain ⟨p1473, p1474, p1475, p1476, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn105 : ¬ c3 (node (node (node (node (node p1412 p1412) (node p1412 p1412)) v2) (node (node (node p1412 p1412) (node p1412 p1412)) (node (node (node (node p1412 p1412) p1413) (node (node p1412 p1412) (node (node (node p1412 p1412) (node p1412 p1412)) (node (node (node (node (node p1412 p1412) (node p1412 p1412)) p1414) (node (node (node p1412 p1412) (node p1412 p1412)) p1412)) (node p1412 (node p1412 p1412)))))) (node (node (node (node p1412 p1412) (node p1412 p1412)) (node (node (node (node (node p1412 p1412) (node p1412 p1412)) p1414) (node (node (node p1412 p1412) (node p1412 p1412)) p1412)) (node p1412 (node p1412 p1412)))) p1412)))) (node (node (node (node (node p1412 p1412) (node p1412 p1412)) p1414) (node (node (node p1412 p1412) (node p1412 p1412)) p1412)) (node p1412 (node p1412 p1412)))) (node p1412 p1412) := by
              intro h
              obtain ⟨p1477, p1478, p1479, p1480, p1481, p1482, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn106 : ¬ c4 (node (node (node (node (node p1412 p1412) (node p1412 p1412)) v2) (node (node (node p1412 p1412) (node p1412 p1412)) (node (node (node (node p1412 p1412) p1413) (node (node p1412 p1412) (node (node (node p1412 p1412) (node p1412 p1412)) (node (node (node (node (node p1412 p1412) (node p1412 p1412)) p1414) (node (node (node p1412 p1412) (node p1412 p1412)) p1412)) (node p1412 (node p1412 p1412)))))) (node (node (node (node p1412 p1412) (node p1412 p1412)) (node (node (node (node (node p1412 p1412) (node p1412 p1412)) p1414) (node (node (node p1412 p1412) (node p1412 p1412)) p1412)) (node p1412 (node p1412 p1412)))) p1412)))) (node (node (node (node (node p1412 p1412) (node p1412 p1412)) p1414) (node (node (node p1412 p1412) (node p1412 p1412)) p1412)) (node p1412 (node p1412 p1412)))) (node p1412 p1412) := by
              intro h
              obtain ⟨p1483, p1484, p1485, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn107 : ¬ c5 (node (node (node (node (node p1412 p1412) (node p1412 p1412)) v2) (node (node (node p1412 p1412) (node p1412 p1412)) (node (node (node (node p1412 p1412) p1413) (node (node p1412 p1412) (node (node (node p1412 p1412) (node p1412 p1412)) (node (node (node (node (node p1412 p1412) (node p1412 p1412)) p1414) (node (node (node p1412 p1412) (node p1412 p1412)) p1412)) (node p1412 (node p1412 p1412)))))) (node (node (node (node p1412 p1412) (node p1412 p1412)) (node (node (node (node (node p1412 p1412) (node p1412 p1412)) p1414) (node (node (node p1412 p1412) (node p1412 p1412)) p1412)) (node p1412 (node p1412 p1412)))) p1412)))) (node (node (node (node (node p1412 p1412) (node p1412 p1412)) p1414) (node (node (node p1412 p1412) (node p1412 p1412)) p1412)) (node p1412 (node p1412 p1412)))) (node p1412 p1412) := by
              intro h
              obtain ⟨p1486, p1487, p1488, ea, eb⟩ := c5_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn108 : ¬ c6 (node (node (node (node (node p1412 p1412) (node p1412 p1412)) v2) (node (node (node p1412 p1412) (node p1412 p1412)) (node (node (node (node p1412 p1412) p1413) (node (node p1412 p1412) (node (node (node p1412 p1412) (node p1412 p1412)) (node (node (node (node (node p1412 p1412) (node p1412 p1412)) p1414) (node (node (node p1412 p1412) (node p1412 p1412)) p1412)) (node p1412 (node p1412 p1412)))))) (node (node (node (node p1412 p1412) (node p1412 p1412)) (node (node (node (node (node p1412 p1412) (node p1412 p1412)) p1414) (node (node (node p1412 p1412) (node p1412 p1412)) p1412)) (node p1412 (node p1412 p1412)))) p1412)))) (node (node (node (node (node p1412 p1412) (node p1412 p1412)) p1414) (node (node (node p1412 p1412) (node p1412 p1412)) p1412)) (node p1412 (node p1412 p1412)))) (node p1412 p1412) := by
              intro h
              obtain ⟨p1489, p1490, p1491, ea, eb⟩ := c6_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn109 : ¬ c7 (node (node (node (node (node p1412 p1412) (node p1412 p1412)) v2) (node (node (node p1412 p1412) (node p1412 p1412)) (node (node (node (node p1412 p1412) p1413) (node (node p1412 p1412) (node (node (node p1412 p1412) (node p1412 p1412)) (node (node (node (node (node p1412 p1412) (node p1412 p1412)) p1414) (node (node (node p1412 p1412) (node p1412 p1412)) p1412)) (node p1412 (node p1412 p1412)))))) (node (node (node (node p1412 p1412) (node p1412 p1412)) (node (node (node (node (node p1412 p1412) (node p1412 p1412)) p1414) (node (node (node p1412 p1412) (node p1412 p1412)) p1412)) (node p1412 (node p1412 p1412)))) p1412)))) (node (node (node (node (node p1412 p1412) (node p1412 p1412)) p1414) (node (node (node p1412 p1412) (node p1412 p1412)) p1412)) (node p1412 (node p1412 p1412)))) (node p1412 p1412) := by
              intro h
              obtain ⟨p1492, p1493, p1494, p1495, p1496, ea, eb⟩ := c7_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hy110 : c8 (node (node (node (node (node p1412 p1412) (node p1412 p1412)) v2) (node (node (node p1412 p1412) (node p1412 p1412)) (node (node (node (node p1412 p1412) p1413) (node (node p1412 p1412) (node (node (node p1412 p1412) (node p1412 p1412)) (node (node (node (node (node p1412 p1412) (node p1412 p1412)) p1414) (node (node (node p1412 p1412) (node p1412 p1412)) p1412)) (node p1412 (node p1412 p1412)))))) (node (node (node (node p1412 p1412) (node p1412 p1412)) (node (node (node (node (node p1412 p1412) (node p1412 p1412)) p1414) (node (node (node p1412 p1412) (node p1412 p1412)) p1412)) (node p1412 (node p1412 p1412)))) p1412)))) (node (node (node (node (node p1412 p1412) (node p1412 p1412)) p1414) (node (node (node p1412 p1412) (node p1412 p1412)) p1412)) (node p1412 (node p1412 p1412)))) (node p1412 p1412) := c8_intro p1412 v2 p1413 p1414 (node p1412 (node p1412 p1412))
            rw [op_c8 hn103 hn104 hn105 hn106 hn107 hn108 hn109 hy110]
            show (node (node (node (node p1412 p1412) p1413) (node (node p1412 p1412) (node (node (node p1412 p1412) (node p1412 p1412)) (node (node (node (node (node p1412 p1412) (node p1412 p1412)) p1414) (node (node (node p1412 p1412) (node p1412 p1412)) p1412)) (node p1412 (node p1412 p1412)))))) (node (node (node (node p1412 p1412) (node p1412 p1412)) (node (node (node (node (node p1412 p1412) (node p1412 p1412)) p1414) (node (node (node p1412 p1412) (node p1412 p1412)) p1412)) (node p1412 (node p1412 p1412)))) p1412)) = (node (node (node (node p1412 p1412) p1413) (node (node p1412 p1412) (node (node (node p1412 p1412) (node p1412 p1412)) (node (node (node (node (node p1412 p1412) (node p1412 p1412)) p1414) (node (node (node p1412 p1412) (node p1412 p1412)) p1412)) (node p1412 (node p1412 p1412)))))) (node (node (node (node p1412 p1412) (node p1412 p1412)) (node (node (node (node (node p1412 p1412) (node p1412 p1412)) p1414) (node (node (node p1412 p1412) (node p1412 p1412)) p1412)) (node p1412 (node p1412 p1412)))) p1412))
            rfl
          · by_cases hm111 : c6 v0 v1
            · obtain ⟨p1502, p1503, p1504, ea111, eb111⟩ := c6_elim hm111
              have e111_0 : (node (node (node (node (node p1502 p1502) (node p1502 p1502)) p1503) (node (node (node p1502 p1502) (node p1502 p1502)) (node (node (node (node p1502 p1502) p1504) (node (node p1502 p1502) (node (node (node p1502 p1502) (node p1502 p1502)) (node (node p1502 p1502) (node p1502 p1502))))) (node (node (node (node p1502 p1502) (node p1502 p1502)) (node (node p1502 p1502) (node p1502 p1502))) p1502)))) (node (node p1502 p1502) (node p1502 p1502))) = v0 := by grind
              subst e111_0
              have e111_1 : (node p1502 p1502) = v1 := by grind
              subst e111_1
              rw [op_c6 hm37 hm54 hm67 hm80 hm93 hm111]
              show (node (node (node (node (node p1502 p1502) (node p1502 p1502)) p1503) (node (node (node p1502 p1502) (node p1502 p1502)) (node (node (node (node p1502 p1502) p1504) (node (node p1502 p1502) (node (node (node p1502 p1502) (node p1502 p1502)) (node (node p1502 p1502) (node p1502 p1502))))) (node (node (node (node p1502 p1502) (node p1502 p1502)) (node (node p1502 p1502) (node p1502 p1502))) p1502)))) (node (node p1502 p1502) (node p1502 p1502))) = (op (op (node (node (node (node p1502 p1502) (node p1502 p1502)) v2) (node (node (node p1502 p1502) (node p1502 p1502)) (node (node (node (node (node p1502 p1502) (node p1502 p1502)) p1503) (node (node (node p1502 p1502) (node p1502 p1502)) (node (node (node (node p1502 p1502) p1504) (node (node p1502 p1502) (node (node (node p1502 p1502) (node p1502 p1502)) (node (node p1502 p1502) (node p1502 p1502))))) (node (node (node (node p1502 p1502) (node p1502 p1502)) (node (node p1502 p1502) (node p1502 p1502))) p1502)))) (node (node p1502 p1502) (node p1502 p1502))))) (node (node (node (node p1502 p1502) p1504) (node (node p1502 p1502) (node (node (node p1502 p1502) (node p1502 p1502)) (node (node p1502 p1502) (node p1502 p1502))))) (node (node (node (node p1502 p1502) (node p1502 p1502)) (node (node p1502 p1502) (node p1502 p1502))) p1502))) (node p1502 p1502))
              have hn112 : ¬ c1 (node (node (node (node p1502 p1502) (node p1502 p1502)) v2) (node (node (node p1502 p1502) (node p1502 p1502)) (node (node (node (node (node p1502 p1502) (node p1502 p1502)) p1503) (node (node (node p1502 p1502) (node p1502 p1502)) (node (node (node (node p1502 p1502) p1504) (node (node p1502 p1502) (node (node (node p1502 p1502) (node p1502 p1502)) (node (node p1502 p1502) (node p1502 p1502))))) (node (node (node (node p1502 p1502) (node p1502 p1502)) (node (node p1502 p1502) (node p1502 p1502))) p1502)))) (node (node p1502 p1502) (node p1502 p1502))))) (node (node (node (node p1502 p1502) p1504) (node (node p1502 p1502) (node (node (node p1502 p1502) (node p1502 p1502)) (node (node p1502 p1502) (node p1502 p1502))))) (node (node (node (node p1502 p1502) (node p1502 p1502)) (node (node p1502 p1502) (node p1502 p1502))) p1502)) := by
                intro h
                obtain ⟨p1527, p1528, p1529, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn113 : ¬ c2 (node (node (node (node p1502 p1502) (node p1502 p1502)) v2) (node (node (node p1502 p1502) (node p1502 p1502)) (node (node (node (node (node p1502 p1502) (node p1502 p1502)) p1503) (node (node (node p1502 p1502) (node p1502 p1502)) (node (node (node (node p1502 p1502) p1504) (node (node p1502 p1502) (node (node (node p1502 p1502) (node p1502 p1502)) (node (node p1502 p1502) (node p1502 p1502))))) (node (node (node (node p1502 p1502) (node p1502 p1502)) (node (node p1502 p1502) (node p1502 p1502))) p1502)))) (node (node p1502 p1502) (node p1502 p1502))))) (node (node (node (node p1502 p1502) p1504) (node (node p1502 p1502) (node (node (node p1502 p1502) (node p1502 p1502)) (node (node p1502 p1502) (node p1502 p1502))))) (node (node (node (node p1502 p1502) (node p1502 p1502)) (node (node p1502 p1502) (node p1502 p1502))) p1502)) := by
                intro h
                obtain ⟨p1530, p1531, p1532, p1533, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn114 : ¬ c3 (node (node (node (node p1502 p1502) (node p1502 p1502)) v2) (node (node (node p1502 p1502) (node p1502 p1502)) (node (node (node (node (node p1502 p1502) (node p1502 p1502)) p1503) (node (node (node p1502 p1502) (node p1502 p1502)) (node (node (node (node p1502 p1502) p1504) (node (node p1502 p1502) (node (node (node p1502 p1502) (node p1502 p1502)) (node (node p1502 p1502) (node p1502 p1502))))) (node (node (node (node p1502 p1502) (node p1502 p1502)) (node (node p1502 p1502) (node p1502 p1502))) p1502)))) (node (node p1502 p1502) (node p1502 p1502))))) (node (node (node (node p1502 p1502) p1504) (node (node p1502 p1502) (node (node (node p1502 p1502) (node p1502 p1502)) (node (node p1502 p1502) (node p1502 p1502))))) (node (node (node (node p1502 p1502) (node p1502 p1502)) (node (node p1502 p1502) (node p1502 p1502))) p1502)) := by
                intro h
                obtain ⟨p1534, p1535, p1536, p1537, p1538, p1539, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn115 : ¬ c4 (node (node (node (node p1502 p1502) (node p1502 p1502)) v2) (node (node (node p1502 p1502) (node p1502 p1502)) (node (node (node (node (node p1502 p1502) (node p1502 p1502)) p1503) (node (node (node p1502 p1502) (node p1502 p1502)) (node (node (node (node p1502 p1502) p1504) (node (node p1502 p1502) (node (node (node p1502 p1502) (node p1502 p1502)) (node (node p1502 p1502) (node p1502 p1502))))) (node (node (node (node p1502 p1502) (node p1502 p1502)) (node (node p1502 p1502) (node p1502 p1502))) p1502)))) (node (node p1502 p1502) (node p1502 p1502))))) (node (node (node (node p1502 p1502) p1504) (node (node p1502 p1502) (node (node (node p1502 p1502) (node p1502 p1502)) (node (node p1502 p1502) (node p1502 p1502))))) (node (node (node (node p1502 p1502) (node p1502 p1502)) (node (node p1502 p1502) (node p1502 p1502))) p1502)) := by
                intro h
                obtain ⟨p1540, p1541, p1542, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn116 : ¬ c5 (node (node (node (node p1502 p1502) (node p1502 p1502)) v2) (node (node (node p1502 p1502) (node p1502 p1502)) (node (node (node (node (node p1502 p1502) (node p1502 p1502)) p1503) (node (node (node p1502 p1502) (node p1502 p1502)) (node (node (node (node p1502 p1502) p1504) (node (node p1502 p1502) (node (node (node p1502 p1502) (node p1502 p1502)) (node (node p1502 p1502) (node p1502 p1502))))) (node (node (node (node p1502 p1502) (node p1502 p1502)) (node (node p1502 p1502) (node p1502 p1502))) p1502)))) (node (node p1502 p1502) (node p1502 p1502))))) (node (node (node (node p1502 p1502) p1504) (node (node p1502 p1502) (node (node (node p1502 p1502) (node p1502 p1502)) (node (node p1502 p1502) (node p1502 p1502))))) (node (node (node (node p1502 p1502) (node p1502 p1502)) (node (node p1502 p1502) (node p1502 p1502))) p1502)) := by
                intro h
                obtain ⟨p1543, p1544, p1545, ea, eb⟩ := c5_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn117 : ¬ c6 (node (node (node (node p1502 p1502) (node p1502 p1502)) v2) (node (node (node p1502 p1502) (node p1502 p1502)) (node (node (node (node (node p1502 p1502) (node p1502 p1502)) p1503) (node (node (node p1502 p1502) (node p1502 p1502)) (node (node (node (node p1502 p1502) p1504) (node (node p1502 p1502) (node (node (node p1502 p1502) (node p1502 p1502)) (node (node p1502 p1502) (node p1502 p1502))))) (node (node (node (node p1502 p1502) (node p1502 p1502)) (node (node p1502 p1502) (node p1502 p1502))) p1502)))) (node (node p1502 p1502) (node p1502 p1502))))) (node (node (node (node p1502 p1502) p1504) (node (node p1502 p1502) (node (node (node p1502 p1502) (node p1502 p1502)) (node (node p1502 p1502) (node p1502 p1502))))) (node (node (node (node p1502 p1502) (node p1502 p1502)) (node (node p1502 p1502) (node p1502 p1502))) p1502)) := by
                intro h
                obtain ⟨p1546, p1547, p1548, ea, eb⟩ := c6_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn118 : ¬ c7 (node (node (node (node p1502 p1502) (node p1502 p1502)) v2) (node (node (node p1502 p1502) (node p1502 p1502)) (node (node (node (node (node p1502 p1502) (node p1502 p1502)) p1503) (node (node (node p1502 p1502) (node p1502 p1502)) (node (node (node (node p1502 p1502) p1504) (node (node p1502 p1502) (node (node (node p1502 p1502) (node p1502 p1502)) (node (node p1502 p1502) (node p1502 p1502))))) (node (node (node (node p1502 p1502) (node p1502 p1502)) (node (node p1502 p1502) (node p1502 p1502))) p1502)))) (node (node p1502 p1502) (node p1502 p1502))))) (node (node (node (node p1502 p1502) p1504) (node (node p1502 p1502) (node (node (node p1502 p1502) (node p1502 p1502)) (node (node p1502 p1502) (node p1502 p1502))))) (node (node (node (node p1502 p1502) (node p1502 p1502)) (node (node p1502 p1502) (node p1502 p1502))) p1502)) := by
                intro h
                obtain ⟨p1549, p1550, p1551, p1552, p1553, ea, eb⟩ := c7_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn119 : ¬ c8 (node (node (node (node p1502 p1502) (node p1502 p1502)) v2) (node (node (node p1502 p1502) (node p1502 p1502)) (node (node (node (node (node p1502 p1502) (node p1502 p1502)) p1503) (node (node (node p1502 p1502) (node p1502 p1502)) (node (node (node (node p1502 p1502) p1504) (node (node p1502 p1502) (node (node (node p1502 p1502) (node p1502 p1502)) (node (node p1502 p1502) (node p1502 p1502))))) (node (node (node (node p1502 p1502) (node p1502 p1502)) (node (node p1502 p1502) (node p1502 p1502))) p1502)))) (node (node p1502 p1502) (node p1502 p1502))))) (node (node (node (node p1502 p1502) p1504) (node (node p1502 p1502) (node (node (node p1502 p1502) (node p1502 p1502)) (node (node p1502 p1502) (node p1502 p1502))))) (node (node (node (node p1502 p1502) (node p1502 p1502)) (node (node p1502 p1502) (node p1502 p1502))) p1502)) := by
                intro h
                obtain ⟨p1554, p1555, p1556, p1557, p1558, ea, eb⟩ := c8_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn120 : ¬ c9 (node (node (node (node p1502 p1502) (node p1502 p1502)) v2) (node (node (node p1502 p1502) (node p1502 p1502)) (node (node (node (node (node p1502 p1502) (node p1502 p1502)) p1503) (node (node (node p1502 p1502) (node p1502 p1502)) (node (node (node (node p1502 p1502) p1504) (node (node p1502 p1502) (node (node (node p1502 p1502) (node p1502 p1502)) (node (node p1502 p1502) (node p1502 p1502))))) (node (node (node (node p1502 p1502) (node p1502 p1502)) (node (node p1502 p1502) (node p1502 p1502))) p1502)))) (node (node p1502 p1502) (node p1502 p1502))))) (node (node (node (node p1502 p1502) p1504) (node (node p1502 p1502) (node (node (node p1502 p1502) (node p1502 p1502)) (node (node p1502 p1502) (node p1502 p1502))))) (node (node (node (node p1502 p1502) (node p1502 p1502)) (node (node p1502 p1502) (node p1502 p1502))) p1502)) := by
                intro h
                obtain ⟨p1559, p1560, p1561, p1562, ea, eb⟩ := c9_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn112 hn113 hn114 hn115 hn116 hn117 hn118 hn119 hn120]
              show (node (node (node (node (node p1502 p1502) (node p1502 p1502)) p1503) (node (node (node p1502 p1502) (node p1502 p1502)) (node (node (node (node p1502 p1502) p1504) (node (node p1502 p1502) (node (node (node p1502 p1502) (node p1502 p1502)) (node (node p1502 p1502) (node p1502 p1502))))) (node (node (node (node p1502 p1502) (node p1502 p1502)) (node (node p1502 p1502) (node p1502 p1502))) p1502)))) (node (node p1502 p1502) (node p1502 p1502))) = (op (node (node (node (node (node p1502 p1502) (node p1502 p1502)) v2) (node (node (node p1502 p1502) (node p1502 p1502)) (node (node (node (node (node p1502 p1502) (node p1502 p1502)) p1503) (node (node (node p1502 p1502) (node p1502 p1502)) (node (node (node (node p1502 p1502) p1504) (node (node p1502 p1502) (node (node (node p1502 p1502) (node p1502 p1502)) (node (node p1502 p1502) (node p1502 p1502))))) (node (node (node (node p1502 p1502) (node p1502 p1502)) (node (node p1502 p1502) (node p1502 p1502))) p1502)))) (node (node p1502 p1502) (node p1502 p1502))))) (node (node (node (node p1502 p1502) p1504) (node (node p1502 p1502) (node (node (node p1502 p1502) (node p1502 p1502)) (node (node p1502 p1502) (node p1502 p1502))))) (node (node (node (node p1502 p1502) (node p1502 p1502)) (node (node p1502 p1502) (node p1502 p1502))) p1502))) (node p1502 p1502))
              have hn121 : ¬ c1 (node (node (node (node (node p1502 p1502) (node p1502 p1502)) v2) (node (node (node p1502 p1502) (node p1502 p1502)) (node (node (node (node (node p1502 p1502) (node p1502 p1502)) p1503) (node (node (node p1502 p1502) (node p1502 p1502)) (node (node (node (node p1502 p1502) p1504) (node (node p1502 p1502) (node (node (node p1502 p1502) (node p1502 p1502)) (node (node p1502 p1502) (node p1502 p1502))))) (node (node (node (node p1502 p1502) (node p1502 p1502)) (node (node p1502 p1502) (node p1502 p1502))) p1502)))) (node (node p1502 p1502) (node p1502 p1502))))) (node (node (node (node p1502 p1502) p1504) (node (node p1502 p1502) (node (node (node p1502 p1502) (node p1502 p1502)) (node (node p1502 p1502) (node p1502 p1502))))) (node (node (node (node p1502 p1502) (node p1502 p1502)) (node (node p1502 p1502) (node p1502 p1502))) p1502))) (node p1502 p1502) := by
                intro h
                obtain ⟨p1563, p1564, p1565, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn122 : ¬ c2 (node (node (node (node (node p1502 p1502) (node p1502 p1502)) v2) (node (node (node p1502 p1502) (node p1502 p1502)) (node (node (node (node (node p1502 p1502) (node p1502 p1502)) p1503) (node (node (node p1502 p1502) (node p1502 p1502)) (node (node (node (node p1502 p1502) p1504) (node (node p1502 p1502) (node (node (node p1502 p1502) (node p1502 p1502)) (node (node p1502 p1502) (node p1502 p1502))))) (node (node (node (node p1502 p1502) (node p1502 p1502)) (node (node p1502 p1502) (node p1502 p1502))) p1502)))) (node (node p1502 p1502) (node p1502 p1502))))) (node (node (node (node p1502 p1502) p1504) (node (node p1502 p1502) (node (node (node p1502 p1502) (node p1502 p1502)) (node (node p1502 p1502) (node p1502 p1502))))) (node (node (node (node p1502 p1502) (node p1502 p1502)) (node (node p1502 p1502) (node p1502 p1502))) p1502))) (node p1502 p1502) := by
                intro h
                obtain ⟨p1566, p1567, p1568, p1569, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn123 : ¬ c3 (node (node (node (node (node p1502 p1502) (node p1502 p1502)) v2) (node (node (node p1502 p1502) (node p1502 p1502)) (node (node (node (node (node p1502 p1502) (node p1502 p1502)) p1503) (node (node (node p1502 p1502) (node p1502 p1502)) (node (node (node (node p1502 p1502) p1504) (node (node p1502 p1502) (node (node (node p1502 p1502) (node p1502 p1502)) (node (node p1502 p1502) (node p1502 p1502))))) (node (node (node (node p1502 p1502) (node p1502 p1502)) (node (node p1502 p1502) (node p1502 p1502))) p1502)))) (node (node p1502 p1502) (node p1502 p1502))))) (node (node (node (node p1502 p1502) p1504) (node (node p1502 p1502) (node (node (node p1502 p1502) (node p1502 p1502)) (node (node p1502 p1502) (node p1502 p1502))))) (node (node (node (node p1502 p1502) (node p1502 p1502)) (node (node p1502 p1502) (node p1502 p1502))) p1502))) (node p1502 p1502) := by
                intro h
                obtain ⟨p1570, p1571, p1572, p1573, p1574, p1575, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn124 : ¬ c4 (node (node (node (node (node p1502 p1502) (node p1502 p1502)) v2) (node (node (node p1502 p1502) (node p1502 p1502)) (node (node (node (node (node p1502 p1502) (node p1502 p1502)) p1503) (node (node (node p1502 p1502) (node p1502 p1502)) (node (node (node (node p1502 p1502) p1504) (node (node p1502 p1502) (node (node (node p1502 p1502) (node p1502 p1502)) (node (node p1502 p1502) (node p1502 p1502))))) (node (node (node (node p1502 p1502) (node p1502 p1502)) (node (node p1502 p1502) (node p1502 p1502))) p1502)))) (node (node p1502 p1502) (node p1502 p1502))))) (node (node (node (node p1502 p1502) p1504) (node (node p1502 p1502) (node (node (node p1502 p1502) (node p1502 p1502)) (node (node p1502 p1502) (node p1502 p1502))))) (node (node (node (node p1502 p1502) (node p1502 p1502)) (node (node p1502 p1502) (node p1502 p1502))) p1502))) (node p1502 p1502) := by
                intro h
                obtain ⟨p1576, p1577, p1578, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn125 : ¬ c5 (node (node (node (node (node p1502 p1502) (node p1502 p1502)) v2) (node (node (node p1502 p1502) (node p1502 p1502)) (node (node (node (node (node p1502 p1502) (node p1502 p1502)) p1503) (node (node (node p1502 p1502) (node p1502 p1502)) (node (node (node (node p1502 p1502) p1504) (node (node p1502 p1502) (node (node (node p1502 p1502) (node p1502 p1502)) (node (node p1502 p1502) (node p1502 p1502))))) (node (node (node (node p1502 p1502) (node p1502 p1502)) (node (node p1502 p1502) (node p1502 p1502))) p1502)))) (node (node p1502 p1502) (node p1502 p1502))))) (node (node (node (node p1502 p1502) p1504) (node (node p1502 p1502) (node (node (node p1502 p1502) (node p1502 p1502)) (node (node p1502 p1502) (node p1502 p1502))))) (node (node (node (node p1502 p1502) (node p1502 p1502)) (node (node p1502 p1502) (node p1502 p1502))) p1502))) (node p1502 p1502) := by
                intro h
                obtain ⟨p1579, p1580, p1581, ea, eb⟩ := c5_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn126 : ¬ c6 (node (node (node (node (node p1502 p1502) (node p1502 p1502)) v2) (node (node (node p1502 p1502) (node p1502 p1502)) (node (node (node (node (node p1502 p1502) (node p1502 p1502)) p1503) (node (node (node p1502 p1502) (node p1502 p1502)) (node (node (node (node p1502 p1502) p1504) (node (node p1502 p1502) (node (node (node p1502 p1502) (node p1502 p1502)) (node (node p1502 p1502) (node p1502 p1502))))) (node (node (node (node p1502 p1502) (node p1502 p1502)) (node (node p1502 p1502) (node p1502 p1502))) p1502)))) (node (node p1502 p1502) (node p1502 p1502))))) (node (node (node (node p1502 p1502) p1504) (node (node p1502 p1502) (node (node (node p1502 p1502) (node p1502 p1502)) (node (node p1502 p1502) (node p1502 p1502))))) (node (node (node (node p1502 p1502) (node p1502 p1502)) (node (node p1502 p1502) (node p1502 p1502))) p1502))) (node p1502 p1502) := by
                intro h
                obtain ⟨p1582, p1583, p1584, ea, eb⟩ := c6_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hy127 : c7 (node (node (node (node (node p1502 p1502) (node p1502 p1502)) v2) (node (node (node p1502 p1502) (node p1502 p1502)) (node (node (node (node (node p1502 p1502) (node p1502 p1502)) p1503) (node (node (node p1502 p1502) (node p1502 p1502)) (node (node (node (node p1502 p1502) p1504) (node (node p1502 p1502) (node (node (node p1502 p1502) (node p1502 p1502)) (node (node p1502 p1502) (node p1502 p1502))))) (node (node (node (node p1502 p1502) (node p1502 p1502)) (node (node p1502 p1502) (node p1502 p1502))) p1502)))) (node (node p1502 p1502) (node p1502 p1502))))) (node (node (node (node p1502 p1502) p1504) (node (node p1502 p1502) (node (node (node p1502 p1502) (node p1502 p1502)) (node (node p1502 p1502) (node p1502 p1502))))) (node (node (node (node p1502 p1502) (node p1502 p1502)) (node (node p1502 p1502) (node p1502 p1502))) p1502))) (node p1502 p1502) := c7_intro p1502 v2 p1503 p1504 (node (node p1502 p1502) (node p1502 p1502))
              rw [op_c7 hn121 hn122 hn123 hn124 hn125 hn126 hy127]
              show (node (node (node (node (node p1502 p1502) (node p1502 p1502)) p1503) (node (node (node p1502 p1502) (node p1502 p1502)) (node (node (node (node p1502 p1502) p1504) (node (node p1502 p1502) (node (node (node p1502 p1502) (node p1502 p1502)) (node (node p1502 p1502) (node p1502 p1502))))) (node (node (node (node p1502 p1502) (node p1502 p1502)) (node (node p1502 p1502) (node p1502 p1502))) p1502)))) (node (node p1502 p1502) (node p1502 p1502))) = (node (node (node (node (node p1502 p1502) (node p1502 p1502)) p1503) (node (node (node p1502 p1502) (node p1502 p1502)) (node (node (node (node p1502 p1502) p1504) (node (node p1502 p1502) (node (node (node p1502 p1502) (node p1502 p1502)) (node (node p1502 p1502) (node p1502 p1502))))) (node (node (node (node p1502 p1502) (node p1502 p1502)) (node (node p1502 p1502) (node p1502 p1502))) p1502)))) (node (node p1502 p1502) (node p1502 p1502)))
              rfl
            · by_cases hm128 : c7 v0 v1
              · obtain ⟨p1590, p1591, p1592, p1593, p1594, ea128, eb128⟩ := c7_elim hm128
                have e128_0 : (node (node (node (node (node p1590 p1590) (node p1590 p1590)) p1591) (node (node (node p1590 p1590) (node p1590 p1590)) (node (node (node (node (node p1590 p1590) (node p1590 p1590)) p1592) (node (node (node p1590 p1590) (node p1590 p1590)) (node (node (node (node p1590 p1590) p1593) (node (node p1590 p1590) (node (node (node p1590 p1590) (node p1590 p1590)) p1594))) (node (node (node (node p1590 p1590) (node p1590 p1590)) p1594) p1590)))) p1594))) (node (node (node (node p1590 p1590) p1593) (node (node p1590 p1590) (node (node (node p1590 p1590) (node p1590 p1590)) p1594))) (node (node (node (node p1590 p1590) (node p1590 p1590)) p1594) p1590))) = v0 := by grind
                subst e128_0
                have e128_1 : (node p1590 p1590) = v1 := by grind
                subst e128_1
                rw [op_c7 hm37 hm54 hm67 hm80 hm93 hm111 hm128]
                show (node (node (node (node (node p1590 p1590) (node p1590 p1590)) p1591) (node (node (node p1590 p1590) (node p1590 p1590)) (node (node (node (node (node p1590 p1590) (node p1590 p1590)) p1592) (node (node (node p1590 p1590) (node p1590 p1590)) (node (node (node (node p1590 p1590) p1593) (node (node p1590 p1590) (node (node (node p1590 p1590) (node p1590 p1590)) p1594))) (node (node (node (node p1590 p1590) (node p1590 p1590)) p1594) p1590)))) p1594))) (node (node (node (node p1590 p1590) p1593) (node (node p1590 p1590) (node (node (node p1590 p1590) (node p1590 p1590)) p1594))) (node (node (node (node p1590 p1590) (node p1590 p1590)) p1594) p1590))) = (op (op (node (node (node (node p1590 p1590) (node p1590 p1590)) v2) (node (node (node p1590 p1590) (node p1590 p1590)) (node (node (node (node (node p1590 p1590) (node p1590 p1590)) p1591) (node (node (node p1590 p1590) (node p1590 p1590)) (node (node (node (node (node p1590 p1590) (node p1590 p1590)) p1592) (node (node (node p1590 p1590) (node p1590 p1590)) (node (node (node (node p1590 p1590) p1593) (node (node p1590 p1590) (node (node (node p1590 p1590) (node p1590 p1590)) p1594))) (node (node (node (node p1590 p1590) (node p1590 p1590)) p1594) p1590)))) p1594))) (node (node (node (node p1590 p1590) p1593) (node (node p1590 p1590) (node (node (node p1590 p1590) (node p1590 p1590)) p1594))) (node (node (node (node p1590 p1590) (node p1590 p1590)) p1594) p1590))))) (node (node (node (node (node p1590 p1590) (node p1590 p1590)) p1592) (node (node (node p1590 p1590) (node p1590 p1590)) (node (node (node (node p1590 p1590) p1593) (node (node p1590 p1590) (node (node (node p1590 p1590) (node p1590 p1590)) p1594))) (node (node (node (node p1590 p1590) (node p1590 p1590)) p1594) p1590)))) p1594)) (node p1590 p1590))
                have hn129 : ¬ c1 (node (node (node (node p1590 p1590) (node p1590 p1590)) v2) (node (node (node p1590 p1590) (node p1590 p1590)) (node (node (node (node (node p1590 p1590) (node p1590 p1590)) p1591) (node (node (node p1590 p1590) (node p1590 p1590)) (node (node (node (node (node p1590 p1590) (node p1590 p1590)) p1592) (node (node (node p1590 p1590) (node p1590 p1590)) (node (node (node (node p1590 p1590) p1593) (node (node p1590 p1590) (node (node (node p1590 p1590) (node p1590 p1590)) p1594))) (node (node (node (node p1590 p1590) (node p1590 p1590)) p1594) p1590)))) p1594))) (node (node (node (node p1590 p1590) p1593) (node (node p1590 p1590) (node (node (node p1590 p1590) (node p1590 p1590)) p1594))) (node (node (node (node p1590 p1590) (node p1590 p1590)) p1594) p1590))))) (node (node (node (node (node p1590 p1590) (node p1590 p1590)) p1592) (node (node (node p1590 p1590) (node p1590 p1590)) (node (node (node (node p1590 p1590) p1593) (node (node p1590 p1590) (node (node (node p1590 p1590) (node p1590 p1590)) p1594))) (node (node (node (node p1590 p1590) (node p1590 p1590)) p1594) p1590)))) p1594) := by
                  intro h
                  obtain ⟨p1622, p1623, p1624, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn130 : ¬ c2 (node (node (node (node p1590 p1590) (node p1590 p1590)) v2) (node (node (node p1590 p1590) (node p1590 p1590)) (node (node (node (node (node p1590 p1590) (node p1590 p1590)) p1591) (node (node (node p1590 p1590) (node p1590 p1590)) (node (node (node (node (node p1590 p1590) (node p1590 p1590)) p1592) (node (node (node p1590 p1590) (node p1590 p1590)) (node (node (node (node p1590 p1590) p1593) (node (node p1590 p1590) (node (node (node p1590 p1590) (node p1590 p1590)) p1594))) (node (node (node (node p1590 p1590) (node p1590 p1590)) p1594) p1590)))) p1594))) (node (node (node (node p1590 p1590) p1593) (node (node p1590 p1590) (node (node (node p1590 p1590) (node p1590 p1590)) p1594))) (node (node (node (node p1590 p1590) (node p1590 p1590)) p1594) p1590))))) (node (node (node (node (node p1590 p1590) (node p1590 p1590)) p1592) (node (node (node p1590 p1590) (node p1590 p1590)) (node (node (node (node p1590 p1590) p1593) (node (node p1590 p1590) (node (node (node p1590 p1590) (node p1590 p1590)) p1594))) (node (node (node (node p1590 p1590) (node p1590 p1590)) p1594) p1590)))) p1594) := by
                  intro h
                  obtain ⟨p1625, p1626, p1627, p1628, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn131 : ¬ c3 (node (node (node (node p1590 p1590) (node p1590 p1590)) v2) (node (node (node p1590 p1590) (node p1590 p1590)) (node (node (node (node (node p1590 p1590) (node p1590 p1590)) p1591) (node (node (node p1590 p1590) (node p1590 p1590)) (node (node (node (node (node p1590 p1590) (node p1590 p1590)) p1592) (node (node (node p1590 p1590) (node p1590 p1590)) (node (node (node (node p1590 p1590) p1593) (node (node p1590 p1590) (node (node (node p1590 p1590) (node p1590 p1590)) p1594))) (node (node (node (node p1590 p1590) (node p1590 p1590)) p1594) p1590)))) p1594))) (node (node (node (node p1590 p1590) p1593) (node (node p1590 p1590) (node (node (node p1590 p1590) (node p1590 p1590)) p1594))) (node (node (node (node p1590 p1590) (node p1590 p1590)) p1594) p1590))))) (node (node (node (node (node p1590 p1590) (node p1590 p1590)) p1592) (node (node (node p1590 p1590) (node p1590 p1590)) (node (node (node (node p1590 p1590) p1593) (node (node p1590 p1590) (node (node (node p1590 p1590) (node p1590 p1590)) p1594))) (node (node (node (node p1590 p1590) (node p1590 p1590)) p1594) p1590)))) p1594) := by
                  intro h
                  obtain ⟨p1629, p1630, p1631, p1632, p1633, p1634, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn132 : ¬ c4 (node (node (node (node p1590 p1590) (node p1590 p1590)) v2) (node (node (node p1590 p1590) (node p1590 p1590)) (node (node (node (node (node p1590 p1590) (node p1590 p1590)) p1591) (node (node (node p1590 p1590) (node p1590 p1590)) (node (node (node (node (node p1590 p1590) (node p1590 p1590)) p1592) (node (node (node p1590 p1590) (node p1590 p1590)) (node (node (node (node p1590 p1590) p1593) (node (node p1590 p1590) (node (node (node p1590 p1590) (node p1590 p1590)) p1594))) (node (node (node (node p1590 p1590) (node p1590 p1590)) p1594) p1590)))) p1594))) (node (node (node (node p1590 p1590) p1593) (node (node p1590 p1590) (node (node (node p1590 p1590) (node p1590 p1590)) p1594))) (node (node (node (node p1590 p1590) (node p1590 p1590)) p1594) p1590))))) (node (node (node (node (node p1590 p1590) (node p1590 p1590)) p1592) (node (node (node p1590 p1590) (node p1590 p1590)) (node (node (node (node p1590 p1590) p1593) (node (node p1590 p1590) (node (node (node p1590 p1590) (node p1590 p1590)) p1594))) (node (node (node (node p1590 p1590) (node p1590 p1590)) p1594) p1590)))) p1594) := by
                  intro h
                  obtain ⟨p1635, p1636, p1637, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn133 : ¬ c5 (node (node (node (node p1590 p1590) (node p1590 p1590)) v2) (node (node (node p1590 p1590) (node p1590 p1590)) (node (node (node (node (node p1590 p1590) (node p1590 p1590)) p1591) (node (node (node p1590 p1590) (node p1590 p1590)) (node (node (node (node (node p1590 p1590) (node p1590 p1590)) p1592) (node (node (node p1590 p1590) (node p1590 p1590)) (node (node (node (node p1590 p1590) p1593) (node (node p1590 p1590) (node (node (node p1590 p1590) (node p1590 p1590)) p1594))) (node (node (node (node p1590 p1590) (node p1590 p1590)) p1594) p1590)))) p1594))) (node (node (node (node p1590 p1590) p1593) (node (node p1590 p1590) (node (node (node p1590 p1590) (node p1590 p1590)) p1594))) (node (node (node (node p1590 p1590) (node p1590 p1590)) p1594) p1590))))) (node (node (node (node (node p1590 p1590) (node p1590 p1590)) p1592) (node (node (node p1590 p1590) (node p1590 p1590)) (node (node (node (node p1590 p1590) p1593) (node (node p1590 p1590) (node (node (node p1590 p1590) (node p1590 p1590)) p1594))) (node (node (node (node p1590 p1590) (node p1590 p1590)) p1594) p1590)))) p1594) := by
                  intro h
                  obtain ⟨p1638, p1639, p1640, ea, eb⟩ := c5_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn134 : ¬ c6 (node (node (node (node p1590 p1590) (node p1590 p1590)) v2) (node (node (node p1590 p1590) (node p1590 p1590)) (node (node (node (node (node p1590 p1590) (node p1590 p1590)) p1591) (node (node (node p1590 p1590) (node p1590 p1590)) (node (node (node (node (node p1590 p1590) (node p1590 p1590)) p1592) (node (node (node p1590 p1590) (node p1590 p1590)) (node (node (node (node p1590 p1590) p1593) (node (node p1590 p1590) (node (node (node p1590 p1590) (node p1590 p1590)) p1594))) (node (node (node (node p1590 p1590) (node p1590 p1590)) p1594) p1590)))) p1594))) (node (node (node (node p1590 p1590) p1593) (node (node p1590 p1590) (node (node (node p1590 p1590) (node p1590 p1590)) p1594))) (node (node (node (node p1590 p1590) (node p1590 p1590)) p1594) p1590))))) (node (node (node (node (node p1590 p1590) (node p1590 p1590)) p1592) (node (node (node p1590 p1590) (node p1590 p1590)) (node (node (node (node p1590 p1590) p1593) (node (node p1590 p1590) (node (node (node p1590 p1590) (node p1590 p1590)) p1594))) (node (node (node (node p1590 p1590) (node p1590 p1590)) p1594) p1590)))) p1594) := by
                  intro h
                  obtain ⟨p1641, p1642, p1643, ea, eb⟩ := c6_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn135 : ¬ c7 (node (node (node (node p1590 p1590) (node p1590 p1590)) v2) (node (node (node p1590 p1590) (node p1590 p1590)) (node (node (node (node (node p1590 p1590) (node p1590 p1590)) p1591) (node (node (node p1590 p1590) (node p1590 p1590)) (node (node (node (node (node p1590 p1590) (node p1590 p1590)) p1592) (node (node (node p1590 p1590) (node p1590 p1590)) (node (node (node (node p1590 p1590) p1593) (node (node p1590 p1590) (node (node (node p1590 p1590) (node p1590 p1590)) p1594))) (node (node (node (node p1590 p1590) (node p1590 p1590)) p1594) p1590)))) p1594))) (node (node (node (node p1590 p1590) p1593) (node (node p1590 p1590) (node (node (node p1590 p1590) (node p1590 p1590)) p1594))) (node (node (node (node p1590 p1590) (node p1590 p1590)) p1594) p1590))))) (node (node (node (node (node p1590 p1590) (node p1590 p1590)) p1592) (node (node (node p1590 p1590) (node p1590 p1590)) (node (node (node (node p1590 p1590) p1593) (node (node p1590 p1590) (node (node (node p1590 p1590) (node p1590 p1590)) p1594))) (node (node (node (node p1590 p1590) (node p1590 p1590)) p1594) p1590)))) p1594) := by
                  intro h
                  obtain ⟨p1644, p1645, p1646, p1647, p1648, ea, eb⟩ := c7_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn136 : ¬ c8 (node (node (node (node p1590 p1590) (node p1590 p1590)) v2) (node (node (node p1590 p1590) (node p1590 p1590)) (node (node (node (node (node p1590 p1590) (node p1590 p1590)) p1591) (node (node (node p1590 p1590) (node p1590 p1590)) (node (node (node (node (node p1590 p1590) (node p1590 p1590)) p1592) (node (node (node p1590 p1590) (node p1590 p1590)) (node (node (node (node p1590 p1590) p1593) (node (node p1590 p1590) (node (node (node p1590 p1590) (node p1590 p1590)) p1594))) (node (node (node (node p1590 p1590) (node p1590 p1590)) p1594) p1590)))) p1594))) (node (node (node (node p1590 p1590) p1593) (node (node p1590 p1590) (node (node (node p1590 p1590) (node p1590 p1590)) p1594))) (node (node (node (node p1590 p1590) (node p1590 p1590)) p1594) p1590))))) (node (node (node (node (node p1590 p1590) (node p1590 p1590)) p1592) (node (node (node p1590 p1590) (node p1590 p1590)) (node (node (node (node p1590 p1590) p1593) (node (node p1590 p1590) (node (node (node p1590 p1590) (node p1590 p1590)) p1594))) (node (node (node (node p1590 p1590) (node p1590 p1590)) p1594) p1590)))) p1594) := by
                  intro h
                  obtain ⟨p1649, p1650, p1651, p1652, p1653, ea, eb⟩ := c8_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn137 : ¬ c9 (node (node (node (node p1590 p1590) (node p1590 p1590)) v2) (node (node (node p1590 p1590) (node p1590 p1590)) (node (node (node (node (node p1590 p1590) (node p1590 p1590)) p1591) (node (node (node p1590 p1590) (node p1590 p1590)) (node (node (node (node (node p1590 p1590) (node p1590 p1590)) p1592) (node (node (node p1590 p1590) (node p1590 p1590)) (node (node (node (node p1590 p1590) p1593) (node (node p1590 p1590) (node (node (node p1590 p1590) (node p1590 p1590)) p1594))) (node (node (node (node p1590 p1590) (node p1590 p1590)) p1594) p1590)))) p1594))) (node (node (node (node p1590 p1590) p1593) (node (node p1590 p1590) (node (node (node p1590 p1590) (node p1590 p1590)) p1594))) (node (node (node (node p1590 p1590) (node p1590 p1590)) p1594) p1590))))) (node (node (node (node (node p1590 p1590) (node p1590 p1590)) p1592) (node (node (node p1590 p1590) (node p1590 p1590)) (node (node (node (node p1590 p1590) p1593) (node (node p1590 p1590) (node (node (node p1590 p1590) (node p1590 p1590)) p1594))) (node (node (node (node p1590 p1590) (node p1590 p1590)) p1594) p1590)))) p1594) := by
                  intro h
                  obtain ⟨p1654, p1655, p1656, p1657, ea, eb⟩ := c9_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                rw [op_free hn129 hn130 hn131 hn132 hn133 hn134 hn135 hn136 hn137]
                show (node (node (node (node (node p1590 p1590) (node p1590 p1590)) p1591) (node (node (node p1590 p1590) (node p1590 p1590)) (node (node (node (node (node p1590 p1590) (node p1590 p1590)) p1592) (node (node (node p1590 p1590) (node p1590 p1590)) (node (node (node (node p1590 p1590) p1593) (node (node p1590 p1590) (node (node (node p1590 p1590) (node p1590 p1590)) p1594))) (node (node (node (node p1590 p1590) (node p1590 p1590)) p1594) p1590)))) p1594))) (node (node (node (node p1590 p1590) p1593) (node (node p1590 p1590) (node (node (node p1590 p1590) (node p1590 p1590)) p1594))) (node (node (node (node p1590 p1590) (node p1590 p1590)) p1594) p1590))) = (op (node (node (node (node (node p1590 p1590) (node p1590 p1590)) v2) (node (node (node p1590 p1590) (node p1590 p1590)) (node (node (node (node (node p1590 p1590) (node p1590 p1590)) p1591) (node (node (node p1590 p1590) (node p1590 p1590)) (node (node (node (node (node p1590 p1590) (node p1590 p1590)) p1592) (node (node (node p1590 p1590) (node p1590 p1590)) (node (node (node (node p1590 p1590) p1593) (node (node p1590 p1590) (node (node (node p1590 p1590) (node p1590 p1590)) p1594))) (node (node (node (node p1590 p1590) (node p1590 p1590)) p1594) p1590)))) p1594))) (node (node (node (node p1590 p1590) p1593) (node (node p1590 p1590) (node (node (node p1590 p1590) (node p1590 p1590)) p1594))) (node (node (node (node p1590 p1590) (node p1590 p1590)) p1594) p1590))))) (node (node (node (node (node p1590 p1590) (node p1590 p1590)) p1592) (node (node (node p1590 p1590) (node p1590 p1590)) (node (node (node (node p1590 p1590) p1593) (node (node p1590 p1590) (node (node (node p1590 p1590) (node p1590 p1590)) p1594))) (node (node (node (node p1590 p1590) (node p1590 p1590)) p1594) p1590)))) p1594)) (node p1590 p1590))
                have hn138 : ¬ c1 (node (node (node (node (node p1590 p1590) (node p1590 p1590)) v2) (node (node (node p1590 p1590) (node p1590 p1590)) (node (node (node (node (node p1590 p1590) (node p1590 p1590)) p1591) (node (node (node p1590 p1590) (node p1590 p1590)) (node (node (node (node (node p1590 p1590) (node p1590 p1590)) p1592) (node (node (node p1590 p1590) (node p1590 p1590)) (node (node (node (node p1590 p1590) p1593) (node (node p1590 p1590) (node (node (node p1590 p1590) (node p1590 p1590)) p1594))) (node (node (node (node p1590 p1590) (node p1590 p1590)) p1594) p1590)))) p1594))) (node (node (node (node p1590 p1590) p1593) (node (node p1590 p1590) (node (node (node p1590 p1590) (node p1590 p1590)) p1594))) (node (node (node (node p1590 p1590) (node p1590 p1590)) p1594) p1590))))) (node (node (node (node (node p1590 p1590) (node p1590 p1590)) p1592) (node (node (node p1590 p1590) (node p1590 p1590)) (node (node (node (node p1590 p1590) p1593) (node (node p1590 p1590) (node (node (node p1590 p1590) (node p1590 p1590)) p1594))) (node (node (node (node p1590 p1590) (node p1590 p1590)) p1594) p1590)))) p1594)) (node p1590 p1590) := by
                  intro h
                  obtain ⟨p1658, p1659, p1660, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn139 : ¬ c2 (node (node (node (node (node p1590 p1590) (node p1590 p1590)) v2) (node (node (node p1590 p1590) (node p1590 p1590)) (node (node (node (node (node p1590 p1590) (node p1590 p1590)) p1591) (node (node (node p1590 p1590) (node p1590 p1590)) (node (node (node (node (node p1590 p1590) (node p1590 p1590)) p1592) (node (node (node p1590 p1590) (node p1590 p1590)) (node (node (node (node p1590 p1590) p1593) (node (node p1590 p1590) (node (node (node p1590 p1590) (node p1590 p1590)) p1594))) (node (node (node (node p1590 p1590) (node p1590 p1590)) p1594) p1590)))) p1594))) (node (node (node (node p1590 p1590) p1593) (node (node p1590 p1590) (node (node (node p1590 p1590) (node p1590 p1590)) p1594))) (node (node (node (node p1590 p1590) (node p1590 p1590)) p1594) p1590))))) (node (node (node (node (node p1590 p1590) (node p1590 p1590)) p1592) (node (node (node p1590 p1590) (node p1590 p1590)) (node (node (node (node p1590 p1590) p1593) (node (node p1590 p1590) (node (node (node p1590 p1590) (node p1590 p1590)) p1594))) (node (node (node (node p1590 p1590) (node p1590 p1590)) p1594) p1590)))) p1594)) (node p1590 p1590) := by
                  intro h
                  obtain ⟨p1661, p1662, p1663, p1664, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hy140 : c3 (node (node (node (node (node p1590 p1590) (node p1590 p1590)) v2) (node (node (node p1590 p1590) (node p1590 p1590)) (node (node (node (node (node p1590 p1590) (node p1590 p1590)) p1591) (node (node (node p1590 p1590) (node p1590 p1590)) (node (node (node (node (node p1590 p1590) (node p1590 p1590)) p1592) (node (node (node p1590 p1590) (node p1590 p1590)) (node (node (node (node p1590 p1590) p1593) (node (node p1590 p1590) (node (node (node p1590 p1590) (node p1590 p1590)) p1594))) (node (node (node (node p1590 p1590) (node p1590 p1590)) p1594) p1590)))) p1594))) (node (node (node (node p1590 p1590) p1593) (node (node p1590 p1590) (node (node (node p1590 p1590) (node p1590 p1590)) p1594))) (node (node (node (node p1590 p1590) (node p1590 p1590)) p1594) p1590))))) (node (node (node (node (node p1590 p1590) (node p1590 p1590)) p1592) (node (node (node p1590 p1590) (node p1590 p1590)) (node (node (node (node p1590 p1590) p1593) (node (node p1590 p1590) (node (node (node p1590 p1590) (node p1590 p1590)) p1594))) (node (node (node (node p1590 p1590) (node p1590 p1590)) p1594) p1590)))) p1594)) (node p1590 p1590) := c3_intro (node p1590 p1590) v2 p1591 p1592 (node (node (node (node p1590 p1590) p1593) (node (node p1590 p1590) (node (node (node p1590 p1590) (node p1590 p1590)) p1594))) (node (node (node (node p1590 p1590) (node p1590 p1590)) p1594) p1590)) p1594
                rw [op_c3 hn138 hn139 hy140]
                show (node (node (node (node (node p1590 p1590) (node p1590 p1590)) p1591) (node (node (node p1590 p1590) (node p1590 p1590)) (node (node (node (node (node p1590 p1590) (node p1590 p1590)) p1592) (node (node (node p1590 p1590) (node p1590 p1590)) (node (node (node (node p1590 p1590) p1593) (node (node p1590 p1590) (node (node (node p1590 p1590) (node p1590 p1590)) p1594))) (node (node (node (node p1590 p1590) (node p1590 p1590)) p1594) p1590)))) p1594))) (node (node (node (node p1590 p1590) p1593) (node (node p1590 p1590) (node (node (node p1590 p1590) (node p1590 p1590)) p1594))) (node (node (node (node p1590 p1590) (node p1590 p1590)) p1594) p1590))) = (node (node (node (node (node p1590 p1590) (node p1590 p1590)) p1591) (node (node (node p1590 p1590) (node p1590 p1590)) (node (node (node (node (node p1590 p1590) (node p1590 p1590)) p1592) (node (node (node p1590 p1590) (node p1590 p1590)) (node (node (node (node p1590 p1590) p1593) (node (node p1590 p1590) (node (node (node p1590 p1590) (node p1590 p1590)) p1594))) (node (node (node (node p1590 p1590) (node p1590 p1590)) p1594) p1590)))) p1594))) (node (node (node (node p1590 p1590) p1593) (node (node p1590 p1590) (node (node (node p1590 p1590) (node p1590 p1590)) p1594))) (node (node (node (node p1590 p1590) (node p1590 p1590)) p1594) p1590)))
                rfl
              · by_cases hm141 : c8 v0 v1
                · obtain ⟨p1671, p1672, p1673, p1674, p1675, ea141, eb141⟩ := c8_elim hm141
                  have e141_0 : (node (node (node (node (node p1671 p1671) (node p1671 p1671)) p1672) (node (node (node p1671 p1671) (node p1671 p1671)) (node (node (node (node p1671 p1671) p1673) (node (node p1671 p1671) (node (node (node p1671 p1671) (node p1671 p1671)) (node (node (node (node (node p1671 p1671) (node p1671 p1671)) p1674) (node (node (node p1671 p1671) (node p1671 p1671)) p1671)) p1675)))) (node (node (node (node p1671 p1671) (node p1671 p1671)) (node (node (node (node (node p1671 p1671) (node p1671 p1671)) p1674) (node (node (node p1671 p1671) (node p1671 p1671)) p1671)) p1675)) p1671)))) (node (node (node (node (node p1671 p1671) (node p1671 p1671)) p1674) (node (node (node p1671 p1671) (node p1671 p1671)) p1671)) p1675)) = v0 := by grind
                  subst e141_0
                  have e141_1 : (node p1671 p1671) = v1 := by grind
                  subst e141_1
                  rw [op_c8 hm37 hm54 hm67 hm80 hm93 hm111 hm128 hm141]
                  show (node (node (node (node (node p1671 p1671) (node p1671 p1671)) p1672) (node (node (node p1671 p1671) (node p1671 p1671)) (node (node (node (node p1671 p1671) p1673) (node (node p1671 p1671) (node (node (node p1671 p1671) (node p1671 p1671)) (node (node (node (node (node p1671 p1671) (node p1671 p1671)) p1674) (node (node (node p1671 p1671) (node p1671 p1671)) p1671)) p1675)))) (node (node (node (node p1671 p1671) (node p1671 p1671)) (node (node (node (node (node p1671 p1671) (node p1671 p1671)) p1674) (node (node (node p1671 p1671) (node p1671 p1671)) p1671)) p1675)) p1671)))) (node (node (node (node (node p1671 p1671) (node p1671 p1671)) p1674) (node (node (node p1671 p1671) (node p1671 p1671)) p1671)) p1675)) = (op (op (node (node (node (node p1671 p1671) (node p1671 p1671)) v2) (node (node (node p1671 p1671) (node p1671 p1671)) (node (node (node (node (node p1671 p1671) (node p1671 p1671)) p1672) (node (node (node p1671 p1671) (node p1671 p1671)) (node (node (node (node p1671 p1671) p1673) (node (node p1671 p1671) (node (node (node p1671 p1671) (node p1671 p1671)) (node (node (node (node (node p1671 p1671) (node p1671 p1671)) p1674) (node (node (node p1671 p1671) (node p1671 p1671)) p1671)) p1675)))) (node (node (node (node p1671 p1671) (node p1671 p1671)) (node (node (node (node (node p1671 p1671) (node p1671 p1671)) p1674) (node (node (node p1671 p1671) (node p1671 p1671)) p1671)) p1675)) p1671)))) (node (node (node (node (node p1671 p1671) (node p1671 p1671)) p1674) (node (node (node p1671 p1671) (node p1671 p1671)) p1671)) p1675)))) (node (node (node (node p1671 p1671) p1673) (node (node p1671 p1671) (node (node (node p1671 p1671) (node p1671 p1671)) (node (node (node (node (node p1671 p1671) (node p1671 p1671)) p1674) (node (node (node p1671 p1671) (node p1671 p1671)) p1671)) p1675)))) (node (node (node (node p1671 p1671) (node p1671 p1671)) (node (node (node (node (node p1671 p1671) (node p1671 p1671)) p1674) (node (node (node p1671 p1671) (node p1671 p1671)) p1671)) p1675)) p1671))) (node p1671 p1671))
                  have hn142 : ¬ c1 (node (node (node (node p1671 p1671) (node p1671 p1671)) v2) (node (node (node p1671 p1671) (node p1671 p1671)) (node (node (node (node (node p1671 p1671) (node p1671 p1671)) p1672) (node (node (node p1671 p1671) (node p1671 p1671)) (node (node (node (node p1671 p1671) p1673) (node (node p1671 p1671) (node (node (node p1671 p1671) (node p1671 p1671)) (node (node (node (node (node p1671 p1671) (node p1671 p1671)) p1674) (node (node (node p1671 p1671) (node p1671 p1671)) p1671)) p1675)))) (node (node (node (node p1671 p1671) (node p1671 p1671)) (node (node (node (node (node p1671 p1671) (node p1671 p1671)) p1674) (node (node (node p1671 p1671) (node p1671 p1671)) p1671)) p1675)) p1671)))) (node (node (node (node (node p1671 p1671) (node p1671 p1671)) p1674) (node (node (node p1671 p1671) (node p1671 p1671)) p1671)) p1675)))) (node (node (node (node p1671 p1671) p1673) (node (node p1671 p1671) (node (node (node p1671 p1671) (node p1671 p1671)) (node (node (node (node (node p1671 p1671) (node p1671 p1671)) p1674) (node (node (node p1671 p1671) (node p1671 p1671)) p1671)) p1675)))) (node (node (node (node p1671 p1671) (node p1671 p1671)) (node (node (node (node (node p1671 p1671) (node p1671 p1671)) p1674) (node (node (node p1671 p1671) (node p1671 p1671)) p1671)) p1675)) p1671)) := by
                    intro h
                    obtain ⟨p1708, p1709, p1710, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn143 : ¬ c2 (node (node (node (node p1671 p1671) (node p1671 p1671)) v2) (node (node (node p1671 p1671) (node p1671 p1671)) (node (node (node (node (node p1671 p1671) (node p1671 p1671)) p1672) (node (node (node p1671 p1671) (node p1671 p1671)) (node (node (node (node p1671 p1671) p1673) (node (node p1671 p1671) (node (node (node p1671 p1671) (node p1671 p1671)) (node (node (node (node (node p1671 p1671) (node p1671 p1671)) p1674) (node (node (node p1671 p1671) (node p1671 p1671)) p1671)) p1675)))) (node (node (node (node p1671 p1671) (node p1671 p1671)) (node (node (node (node (node p1671 p1671) (node p1671 p1671)) p1674) (node (node (node p1671 p1671) (node p1671 p1671)) p1671)) p1675)) p1671)))) (node (node (node (node (node p1671 p1671) (node p1671 p1671)) p1674) (node (node (node p1671 p1671) (node p1671 p1671)) p1671)) p1675)))) (node (node (node (node p1671 p1671) p1673) (node (node p1671 p1671) (node (node (node p1671 p1671) (node p1671 p1671)) (node (node (node (node (node p1671 p1671) (node p1671 p1671)) p1674) (node (node (node p1671 p1671) (node p1671 p1671)) p1671)) p1675)))) (node (node (node (node p1671 p1671) (node p1671 p1671)) (node (node (node (node (node p1671 p1671) (node p1671 p1671)) p1674) (node (node (node p1671 p1671) (node p1671 p1671)) p1671)) p1675)) p1671)) := by
                    intro h
                    obtain ⟨p1711, p1712, p1713, p1714, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn144 : ¬ c3 (node (node (node (node p1671 p1671) (node p1671 p1671)) v2) (node (node (node p1671 p1671) (node p1671 p1671)) (node (node (node (node (node p1671 p1671) (node p1671 p1671)) p1672) (node (node (node p1671 p1671) (node p1671 p1671)) (node (node (node (node p1671 p1671) p1673) (node (node p1671 p1671) (node (node (node p1671 p1671) (node p1671 p1671)) (node (node (node (node (node p1671 p1671) (node p1671 p1671)) p1674) (node (node (node p1671 p1671) (node p1671 p1671)) p1671)) p1675)))) (node (node (node (node p1671 p1671) (node p1671 p1671)) (node (node (node (node (node p1671 p1671) (node p1671 p1671)) p1674) (node (node (node p1671 p1671) (node p1671 p1671)) p1671)) p1675)) p1671)))) (node (node (node (node (node p1671 p1671) (node p1671 p1671)) p1674) (node (node (node p1671 p1671) (node p1671 p1671)) p1671)) p1675)))) (node (node (node (node p1671 p1671) p1673) (node (node p1671 p1671) (node (node (node p1671 p1671) (node p1671 p1671)) (node (node (node (node (node p1671 p1671) (node p1671 p1671)) p1674) (node (node (node p1671 p1671) (node p1671 p1671)) p1671)) p1675)))) (node (node (node (node p1671 p1671) (node p1671 p1671)) (node (node (node (node (node p1671 p1671) (node p1671 p1671)) p1674) (node (node (node p1671 p1671) (node p1671 p1671)) p1671)) p1675)) p1671)) := by
                    intro h
                    obtain ⟨p1715, p1716, p1717, p1718, p1719, p1720, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn145 : ¬ c4 (node (node (node (node p1671 p1671) (node p1671 p1671)) v2) (node (node (node p1671 p1671) (node p1671 p1671)) (node (node (node (node (node p1671 p1671) (node p1671 p1671)) p1672) (node (node (node p1671 p1671) (node p1671 p1671)) (node (node (node (node p1671 p1671) p1673) (node (node p1671 p1671) (node (node (node p1671 p1671) (node p1671 p1671)) (node (node (node (node (node p1671 p1671) (node p1671 p1671)) p1674) (node (node (node p1671 p1671) (node p1671 p1671)) p1671)) p1675)))) (node (node (node (node p1671 p1671) (node p1671 p1671)) (node (node (node (node (node p1671 p1671) (node p1671 p1671)) p1674) (node (node (node p1671 p1671) (node p1671 p1671)) p1671)) p1675)) p1671)))) (node (node (node (node (node p1671 p1671) (node p1671 p1671)) p1674) (node (node (node p1671 p1671) (node p1671 p1671)) p1671)) p1675)))) (node (node (node (node p1671 p1671) p1673) (node (node p1671 p1671) (node (node (node p1671 p1671) (node p1671 p1671)) (node (node (node (node (node p1671 p1671) (node p1671 p1671)) p1674) (node (node (node p1671 p1671) (node p1671 p1671)) p1671)) p1675)))) (node (node (node (node p1671 p1671) (node p1671 p1671)) (node (node (node (node (node p1671 p1671) (node p1671 p1671)) p1674) (node (node (node p1671 p1671) (node p1671 p1671)) p1671)) p1675)) p1671)) := by
                    intro h
                    obtain ⟨p1721, p1722, p1723, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn146 : ¬ c5 (node (node (node (node p1671 p1671) (node p1671 p1671)) v2) (node (node (node p1671 p1671) (node p1671 p1671)) (node (node (node (node (node p1671 p1671) (node p1671 p1671)) p1672) (node (node (node p1671 p1671) (node p1671 p1671)) (node (node (node (node p1671 p1671) p1673) (node (node p1671 p1671) (node (node (node p1671 p1671) (node p1671 p1671)) (node (node (node (node (node p1671 p1671) (node p1671 p1671)) p1674) (node (node (node p1671 p1671) (node p1671 p1671)) p1671)) p1675)))) (node (node (node (node p1671 p1671) (node p1671 p1671)) (node (node (node (node (node p1671 p1671) (node p1671 p1671)) p1674) (node (node (node p1671 p1671) (node p1671 p1671)) p1671)) p1675)) p1671)))) (node (node (node (node (node p1671 p1671) (node p1671 p1671)) p1674) (node (node (node p1671 p1671) (node p1671 p1671)) p1671)) p1675)))) (node (node (node (node p1671 p1671) p1673) (node (node p1671 p1671) (node (node (node p1671 p1671) (node p1671 p1671)) (node (node (node (node (node p1671 p1671) (node p1671 p1671)) p1674) (node (node (node p1671 p1671) (node p1671 p1671)) p1671)) p1675)))) (node (node (node (node p1671 p1671) (node p1671 p1671)) (node (node (node (node (node p1671 p1671) (node p1671 p1671)) p1674) (node (node (node p1671 p1671) (node p1671 p1671)) p1671)) p1675)) p1671)) := by
                    intro h
                    obtain ⟨p1724, p1725, p1726, ea, eb⟩ := c5_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn147 : ¬ c6 (node (node (node (node p1671 p1671) (node p1671 p1671)) v2) (node (node (node p1671 p1671) (node p1671 p1671)) (node (node (node (node (node p1671 p1671) (node p1671 p1671)) p1672) (node (node (node p1671 p1671) (node p1671 p1671)) (node (node (node (node p1671 p1671) p1673) (node (node p1671 p1671) (node (node (node p1671 p1671) (node p1671 p1671)) (node (node (node (node (node p1671 p1671) (node p1671 p1671)) p1674) (node (node (node p1671 p1671) (node p1671 p1671)) p1671)) p1675)))) (node (node (node (node p1671 p1671) (node p1671 p1671)) (node (node (node (node (node p1671 p1671) (node p1671 p1671)) p1674) (node (node (node p1671 p1671) (node p1671 p1671)) p1671)) p1675)) p1671)))) (node (node (node (node (node p1671 p1671) (node p1671 p1671)) p1674) (node (node (node p1671 p1671) (node p1671 p1671)) p1671)) p1675)))) (node (node (node (node p1671 p1671) p1673) (node (node p1671 p1671) (node (node (node p1671 p1671) (node p1671 p1671)) (node (node (node (node (node p1671 p1671) (node p1671 p1671)) p1674) (node (node (node p1671 p1671) (node p1671 p1671)) p1671)) p1675)))) (node (node (node (node p1671 p1671) (node p1671 p1671)) (node (node (node (node (node p1671 p1671) (node p1671 p1671)) p1674) (node (node (node p1671 p1671) (node p1671 p1671)) p1671)) p1675)) p1671)) := by
                    intro h
                    obtain ⟨p1727, p1728, p1729, ea, eb⟩ := c6_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn148 : ¬ c7 (node (node (node (node p1671 p1671) (node p1671 p1671)) v2) (node (node (node p1671 p1671) (node p1671 p1671)) (node (node (node (node (node p1671 p1671) (node p1671 p1671)) p1672) (node (node (node p1671 p1671) (node p1671 p1671)) (node (node (node (node p1671 p1671) p1673) (node (node p1671 p1671) (node (node (node p1671 p1671) (node p1671 p1671)) (node (node (node (node (node p1671 p1671) (node p1671 p1671)) p1674) (node (node (node p1671 p1671) (node p1671 p1671)) p1671)) p1675)))) (node (node (node (node p1671 p1671) (node p1671 p1671)) (node (node (node (node (node p1671 p1671) (node p1671 p1671)) p1674) (node (node (node p1671 p1671) (node p1671 p1671)) p1671)) p1675)) p1671)))) (node (node (node (node (node p1671 p1671) (node p1671 p1671)) p1674) (node (node (node p1671 p1671) (node p1671 p1671)) p1671)) p1675)))) (node (node (node (node p1671 p1671) p1673) (node (node p1671 p1671) (node (node (node p1671 p1671) (node p1671 p1671)) (node (node (node (node (node p1671 p1671) (node p1671 p1671)) p1674) (node (node (node p1671 p1671) (node p1671 p1671)) p1671)) p1675)))) (node (node (node (node p1671 p1671) (node p1671 p1671)) (node (node (node (node (node p1671 p1671) (node p1671 p1671)) p1674) (node (node (node p1671 p1671) (node p1671 p1671)) p1671)) p1675)) p1671)) := by
                    intro h
                    obtain ⟨p1730, p1731, p1732, p1733, p1734, ea, eb⟩ := c7_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn149 : ¬ c8 (node (node (node (node p1671 p1671) (node p1671 p1671)) v2) (node (node (node p1671 p1671) (node p1671 p1671)) (node (node (node (node (node p1671 p1671) (node p1671 p1671)) p1672) (node (node (node p1671 p1671) (node p1671 p1671)) (node (node (node (node p1671 p1671) p1673) (node (node p1671 p1671) (node (node (node p1671 p1671) (node p1671 p1671)) (node (node (node (node (node p1671 p1671) (node p1671 p1671)) p1674) (node (node (node p1671 p1671) (node p1671 p1671)) p1671)) p1675)))) (node (node (node (node p1671 p1671) (node p1671 p1671)) (node (node (node (node (node p1671 p1671) (node p1671 p1671)) p1674) (node (node (node p1671 p1671) (node p1671 p1671)) p1671)) p1675)) p1671)))) (node (node (node (node (node p1671 p1671) (node p1671 p1671)) p1674) (node (node (node p1671 p1671) (node p1671 p1671)) p1671)) p1675)))) (node (node (node (node p1671 p1671) p1673) (node (node p1671 p1671) (node (node (node p1671 p1671) (node p1671 p1671)) (node (node (node (node (node p1671 p1671) (node p1671 p1671)) p1674) (node (node (node p1671 p1671) (node p1671 p1671)) p1671)) p1675)))) (node (node (node (node p1671 p1671) (node p1671 p1671)) (node (node (node (node (node p1671 p1671) (node p1671 p1671)) p1674) (node (node (node p1671 p1671) (node p1671 p1671)) p1671)) p1675)) p1671)) := by
                    intro h
                    obtain ⟨p1735, p1736, p1737, p1738, p1739, ea, eb⟩ := c8_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn150 : ¬ c9 (node (node (node (node p1671 p1671) (node p1671 p1671)) v2) (node (node (node p1671 p1671) (node p1671 p1671)) (node (node (node (node (node p1671 p1671) (node p1671 p1671)) p1672) (node (node (node p1671 p1671) (node p1671 p1671)) (node (node (node (node p1671 p1671) p1673) (node (node p1671 p1671) (node (node (node p1671 p1671) (node p1671 p1671)) (node (node (node (node (node p1671 p1671) (node p1671 p1671)) p1674) (node (node (node p1671 p1671) (node p1671 p1671)) p1671)) p1675)))) (node (node (node (node p1671 p1671) (node p1671 p1671)) (node (node (node (node (node p1671 p1671) (node p1671 p1671)) p1674) (node (node (node p1671 p1671) (node p1671 p1671)) p1671)) p1675)) p1671)))) (node (node (node (node (node p1671 p1671) (node p1671 p1671)) p1674) (node (node (node p1671 p1671) (node p1671 p1671)) p1671)) p1675)))) (node (node (node (node p1671 p1671) p1673) (node (node p1671 p1671) (node (node (node p1671 p1671) (node p1671 p1671)) (node (node (node (node (node p1671 p1671) (node p1671 p1671)) p1674) (node (node (node p1671 p1671) (node p1671 p1671)) p1671)) p1675)))) (node (node (node (node p1671 p1671) (node p1671 p1671)) (node (node (node (node (node p1671 p1671) (node p1671 p1671)) p1674) (node (node (node p1671 p1671) (node p1671 p1671)) p1671)) p1675)) p1671)) := by
                    intro h
                    obtain ⟨p1740, p1741, p1742, p1743, ea, eb⟩ := c9_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  rw [op_free hn142 hn143 hn144 hn145 hn146 hn147 hn148 hn149 hn150]
                  show (node (node (node (node (node p1671 p1671) (node p1671 p1671)) p1672) (node (node (node p1671 p1671) (node p1671 p1671)) (node (node (node (node p1671 p1671) p1673) (node (node p1671 p1671) (node (node (node p1671 p1671) (node p1671 p1671)) (node (node (node (node (node p1671 p1671) (node p1671 p1671)) p1674) (node (node (node p1671 p1671) (node p1671 p1671)) p1671)) p1675)))) (node (node (node (node p1671 p1671) (node p1671 p1671)) (node (node (node (node (node p1671 p1671) (node p1671 p1671)) p1674) (node (node (node p1671 p1671) (node p1671 p1671)) p1671)) p1675)) p1671)))) (node (node (node (node (node p1671 p1671) (node p1671 p1671)) p1674) (node (node (node p1671 p1671) (node p1671 p1671)) p1671)) p1675)) = (op (node (node (node (node (node p1671 p1671) (node p1671 p1671)) v2) (node (node (node p1671 p1671) (node p1671 p1671)) (node (node (node (node (node p1671 p1671) (node p1671 p1671)) p1672) (node (node (node p1671 p1671) (node p1671 p1671)) (node (node (node (node p1671 p1671) p1673) (node (node p1671 p1671) (node (node (node p1671 p1671) (node p1671 p1671)) (node (node (node (node (node p1671 p1671) (node p1671 p1671)) p1674) (node (node (node p1671 p1671) (node p1671 p1671)) p1671)) p1675)))) (node (node (node (node p1671 p1671) (node p1671 p1671)) (node (node (node (node (node p1671 p1671) (node p1671 p1671)) p1674) (node (node (node p1671 p1671) (node p1671 p1671)) p1671)) p1675)) p1671)))) (node (node (node (node (node p1671 p1671) (node p1671 p1671)) p1674) (node (node (node p1671 p1671) (node p1671 p1671)) p1671)) p1675)))) (node (node (node (node p1671 p1671) p1673) (node (node p1671 p1671) (node (node (node p1671 p1671) (node p1671 p1671)) (node (node (node (node (node p1671 p1671) (node p1671 p1671)) p1674) (node (node (node p1671 p1671) (node p1671 p1671)) p1671)) p1675)))) (node (node (node (node p1671 p1671) (node p1671 p1671)) (node (node (node (node (node p1671 p1671) (node p1671 p1671)) p1674) (node (node (node p1671 p1671) (node p1671 p1671)) p1671)) p1675)) p1671))) (node p1671 p1671))
                  have hn151 : ¬ c1 (node (node (node (node (node p1671 p1671) (node p1671 p1671)) v2) (node (node (node p1671 p1671) (node p1671 p1671)) (node (node (node (node (node p1671 p1671) (node p1671 p1671)) p1672) (node (node (node p1671 p1671) (node p1671 p1671)) (node (node (node (node p1671 p1671) p1673) (node (node p1671 p1671) (node (node (node p1671 p1671) (node p1671 p1671)) (node (node (node (node (node p1671 p1671) (node p1671 p1671)) p1674) (node (node (node p1671 p1671) (node p1671 p1671)) p1671)) p1675)))) (node (node (node (node p1671 p1671) (node p1671 p1671)) (node (node (node (node (node p1671 p1671) (node p1671 p1671)) p1674) (node (node (node p1671 p1671) (node p1671 p1671)) p1671)) p1675)) p1671)))) (node (node (node (node (node p1671 p1671) (node p1671 p1671)) p1674) (node (node (node p1671 p1671) (node p1671 p1671)) p1671)) p1675)))) (node (node (node (node p1671 p1671) p1673) (node (node p1671 p1671) (node (node (node p1671 p1671) (node p1671 p1671)) (node (node (node (node (node p1671 p1671) (node p1671 p1671)) p1674) (node (node (node p1671 p1671) (node p1671 p1671)) p1671)) p1675)))) (node (node (node (node p1671 p1671) (node p1671 p1671)) (node (node (node (node (node p1671 p1671) (node p1671 p1671)) p1674) (node (node (node p1671 p1671) (node p1671 p1671)) p1671)) p1675)) p1671))) (node p1671 p1671) := by
                    intro h
                    obtain ⟨p1744, p1745, p1746, ea, eb⟩ := c1_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn152 : ¬ c2 (node (node (node (node (node p1671 p1671) (node p1671 p1671)) v2) (node (node (node p1671 p1671) (node p1671 p1671)) (node (node (node (node (node p1671 p1671) (node p1671 p1671)) p1672) (node (node (node p1671 p1671) (node p1671 p1671)) (node (node (node (node p1671 p1671) p1673) (node (node p1671 p1671) (node (node (node p1671 p1671) (node p1671 p1671)) (node (node (node (node (node p1671 p1671) (node p1671 p1671)) p1674) (node (node (node p1671 p1671) (node p1671 p1671)) p1671)) p1675)))) (node (node (node (node p1671 p1671) (node p1671 p1671)) (node (node (node (node (node p1671 p1671) (node p1671 p1671)) p1674) (node (node (node p1671 p1671) (node p1671 p1671)) p1671)) p1675)) p1671)))) (node (node (node (node (node p1671 p1671) (node p1671 p1671)) p1674) (node (node (node p1671 p1671) (node p1671 p1671)) p1671)) p1675)))) (node (node (node (node p1671 p1671) p1673) (node (node p1671 p1671) (node (node (node p1671 p1671) (node p1671 p1671)) (node (node (node (node (node p1671 p1671) (node p1671 p1671)) p1674) (node (node (node p1671 p1671) (node p1671 p1671)) p1671)) p1675)))) (node (node (node (node p1671 p1671) (node p1671 p1671)) (node (node (node (node (node p1671 p1671) (node p1671 p1671)) p1674) (node (node (node p1671 p1671) (node p1671 p1671)) p1671)) p1675)) p1671))) (node p1671 p1671) := by
                    intro h
                    obtain ⟨p1747, p1748, p1749, p1750, ea, eb⟩ := c2_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn153 : ¬ c3 (node (node (node (node (node p1671 p1671) (node p1671 p1671)) v2) (node (node (node p1671 p1671) (node p1671 p1671)) (node (node (node (node (node p1671 p1671) (node p1671 p1671)) p1672) (node (node (node p1671 p1671) (node p1671 p1671)) (node (node (node (node p1671 p1671) p1673) (node (node p1671 p1671) (node (node (node p1671 p1671) (node p1671 p1671)) (node (node (node (node (node p1671 p1671) (node p1671 p1671)) p1674) (node (node (node p1671 p1671) (node p1671 p1671)) p1671)) p1675)))) (node (node (node (node p1671 p1671) (node p1671 p1671)) (node (node (node (node (node p1671 p1671) (node p1671 p1671)) p1674) (node (node (node p1671 p1671) (node p1671 p1671)) p1671)) p1675)) p1671)))) (node (node (node (node (node p1671 p1671) (node p1671 p1671)) p1674) (node (node (node p1671 p1671) (node p1671 p1671)) p1671)) p1675)))) (node (node (node (node p1671 p1671) p1673) (node (node p1671 p1671) (node (node (node p1671 p1671) (node p1671 p1671)) (node (node (node (node (node p1671 p1671) (node p1671 p1671)) p1674) (node (node (node p1671 p1671) (node p1671 p1671)) p1671)) p1675)))) (node (node (node (node p1671 p1671) (node p1671 p1671)) (node (node (node (node (node p1671 p1671) (node p1671 p1671)) p1674) (node (node (node p1671 p1671) (node p1671 p1671)) p1671)) p1675)) p1671))) (node p1671 p1671) := by
                    intro h
                    obtain ⟨p1751, p1752, p1753, p1754, p1755, p1756, ea, eb⟩ := c3_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn154 : ¬ c4 (node (node (node (node (node p1671 p1671) (node p1671 p1671)) v2) (node (node (node p1671 p1671) (node p1671 p1671)) (node (node (node (node (node p1671 p1671) (node p1671 p1671)) p1672) (node (node (node p1671 p1671) (node p1671 p1671)) (node (node (node (node p1671 p1671) p1673) (node (node p1671 p1671) (node (node (node p1671 p1671) (node p1671 p1671)) (node (node (node (node (node p1671 p1671) (node p1671 p1671)) p1674) (node (node (node p1671 p1671) (node p1671 p1671)) p1671)) p1675)))) (node (node (node (node p1671 p1671) (node p1671 p1671)) (node (node (node (node (node p1671 p1671) (node p1671 p1671)) p1674) (node (node (node p1671 p1671) (node p1671 p1671)) p1671)) p1675)) p1671)))) (node (node (node (node (node p1671 p1671) (node p1671 p1671)) p1674) (node (node (node p1671 p1671) (node p1671 p1671)) p1671)) p1675)))) (node (node (node (node p1671 p1671) p1673) (node (node p1671 p1671) (node (node (node p1671 p1671) (node p1671 p1671)) (node (node (node (node (node p1671 p1671) (node p1671 p1671)) p1674) (node (node (node p1671 p1671) (node p1671 p1671)) p1671)) p1675)))) (node (node (node (node p1671 p1671) (node p1671 p1671)) (node (node (node (node (node p1671 p1671) (node p1671 p1671)) p1674) (node (node (node p1671 p1671) (node p1671 p1671)) p1671)) p1675)) p1671))) (node p1671 p1671) := by
                    intro h
                    obtain ⟨p1757, p1758, p1759, ea, eb⟩ := c4_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn155 : ¬ c5 (node (node (node (node (node p1671 p1671) (node p1671 p1671)) v2) (node (node (node p1671 p1671) (node p1671 p1671)) (node (node (node (node (node p1671 p1671) (node p1671 p1671)) p1672) (node (node (node p1671 p1671) (node p1671 p1671)) (node (node (node (node p1671 p1671) p1673) (node (node p1671 p1671) (node (node (node p1671 p1671) (node p1671 p1671)) (node (node (node (node (node p1671 p1671) (node p1671 p1671)) p1674) (node (node (node p1671 p1671) (node p1671 p1671)) p1671)) p1675)))) (node (node (node (node p1671 p1671) (node p1671 p1671)) (node (node (node (node (node p1671 p1671) (node p1671 p1671)) p1674) (node (node (node p1671 p1671) (node p1671 p1671)) p1671)) p1675)) p1671)))) (node (node (node (node (node p1671 p1671) (node p1671 p1671)) p1674) (node (node (node p1671 p1671) (node p1671 p1671)) p1671)) p1675)))) (node (node (node (node p1671 p1671) p1673) (node (node p1671 p1671) (node (node (node p1671 p1671) (node p1671 p1671)) (node (node (node (node (node p1671 p1671) (node p1671 p1671)) p1674) (node (node (node p1671 p1671) (node p1671 p1671)) p1671)) p1675)))) (node (node (node (node p1671 p1671) (node p1671 p1671)) (node (node (node (node (node p1671 p1671) (node p1671 p1671)) p1674) (node (node (node p1671 p1671) (node p1671 p1671)) p1671)) p1675)) p1671))) (node p1671 p1671) := by
                    intro h
                    obtain ⟨p1760, p1761, p1762, ea, eb⟩ := c5_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hn156 : ¬ c6 (node (node (node (node (node p1671 p1671) (node p1671 p1671)) v2) (node (node (node p1671 p1671) (node p1671 p1671)) (node (node (node (node (node p1671 p1671) (node p1671 p1671)) p1672) (node (node (node p1671 p1671) (node p1671 p1671)) (node (node (node (node p1671 p1671) p1673) (node (node p1671 p1671) (node (node (node p1671 p1671) (node p1671 p1671)) (node (node (node (node (node p1671 p1671) (node p1671 p1671)) p1674) (node (node (node p1671 p1671) (node p1671 p1671)) p1671)) p1675)))) (node (node (node (node p1671 p1671) (node p1671 p1671)) (node (node (node (node (node p1671 p1671) (node p1671 p1671)) p1674) (node (node (node p1671 p1671) (node p1671 p1671)) p1671)) p1675)) p1671)))) (node (node (node (node (node p1671 p1671) (node p1671 p1671)) p1674) (node (node (node p1671 p1671) (node p1671 p1671)) p1671)) p1675)))) (node (node (node (node p1671 p1671) p1673) (node (node p1671 p1671) (node (node (node p1671 p1671) (node p1671 p1671)) (node (node (node (node (node p1671 p1671) (node p1671 p1671)) p1674) (node (node (node p1671 p1671) (node p1671 p1671)) p1671)) p1675)))) (node (node (node (node p1671 p1671) (node p1671 p1671)) (node (node (node (node (node p1671 p1671) (node p1671 p1671)) p1674) (node (node (node p1671 p1671) (node p1671 p1671)) p1671)) p1675)) p1671))) (node p1671 p1671) := by
                    intro h
                    obtain ⟨p1763, p1764, p1765, ea, eb⟩ := c6_elim h
                    have s1 := congrArg sz ea
                    have s2 := congrArg sz eb
                    first
                      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                      | grind [sz]
                  have hy157 : c7 (node (node (node (node (node p1671 p1671) (node p1671 p1671)) v2) (node (node (node p1671 p1671) (node p1671 p1671)) (node (node (node (node (node p1671 p1671) (node p1671 p1671)) p1672) (node (node (node p1671 p1671) (node p1671 p1671)) (node (node (node (node p1671 p1671) p1673) (node (node p1671 p1671) (node (node (node p1671 p1671) (node p1671 p1671)) (node (node (node (node (node p1671 p1671) (node p1671 p1671)) p1674) (node (node (node p1671 p1671) (node p1671 p1671)) p1671)) p1675)))) (node (node (node (node p1671 p1671) (node p1671 p1671)) (node (node (node (node (node p1671 p1671) (node p1671 p1671)) p1674) (node (node (node p1671 p1671) (node p1671 p1671)) p1671)) p1675)) p1671)))) (node (node (node (node (node p1671 p1671) (node p1671 p1671)) p1674) (node (node (node p1671 p1671) (node p1671 p1671)) p1671)) p1675)))) (node (node (node (node p1671 p1671) p1673) (node (node p1671 p1671) (node (node (node p1671 p1671) (node p1671 p1671)) (node (node (node (node (node p1671 p1671) (node p1671 p1671)) p1674) (node (node (node p1671 p1671) (node p1671 p1671)) p1671)) p1675)))) (node (node (node (node p1671 p1671) (node p1671 p1671)) (node (node (node (node (node p1671 p1671) (node p1671 p1671)) p1674) (node (node (node p1671 p1671) (node p1671 p1671)) p1671)) p1675)) p1671))) (node p1671 p1671) := c7_intro p1671 v2 p1672 p1673 (node (node (node (node (node p1671 p1671) (node p1671 p1671)) p1674) (node (node (node p1671 p1671) (node p1671 p1671)) p1671)) p1675)
                  rw [op_c7 hn151 hn152 hn153 hn154 hn155 hn156 hy157]
                  show (node (node (node (node (node p1671 p1671) (node p1671 p1671)) p1672) (node (node (node p1671 p1671) (node p1671 p1671)) (node (node (node (node p1671 p1671) p1673) (node (node p1671 p1671) (node (node (node p1671 p1671) (node p1671 p1671)) (node (node (node (node (node p1671 p1671) (node p1671 p1671)) p1674) (node (node (node p1671 p1671) (node p1671 p1671)) p1671)) p1675)))) (node (node (node (node p1671 p1671) (node p1671 p1671)) (node (node (node (node (node p1671 p1671) (node p1671 p1671)) p1674) (node (node (node p1671 p1671) (node p1671 p1671)) p1671)) p1675)) p1671)))) (node (node (node (node (node p1671 p1671) (node p1671 p1671)) p1674) (node (node (node p1671 p1671) (node p1671 p1671)) p1671)) p1675)) = (node (node (node (node (node p1671 p1671) (node p1671 p1671)) p1672) (node (node (node p1671 p1671) (node p1671 p1671)) (node (node (node (node p1671 p1671) p1673) (node (node p1671 p1671) (node (node (node p1671 p1671) (node p1671 p1671)) (node (node (node (node (node p1671 p1671) (node p1671 p1671)) p1674) (node (node (node p1671 p1671) (node p1671 p1671)) p1671)) p1675)))) (node (node (node (node p1671 p1671) (node p1671 p1671)) (node (node (node (node (node p1671 p1671) (node p1671 p1671)) p1674) (node (node (node p1671 p1671) (node p1671 p1671)) p1671)) p1675)) p1671)))) (node (node (node (node (node p1671 p1671) (node p1671 p1671)) p1674) (node (node (node p1671 p1671) (node p1671 p1671)) p1671)) p1675))
                  rfl
                · by_cases hm158 : c9 v0 v1
                  · obtain ⟨p1771, p1772, p1773, p1774, ea158, eb158⟩ := c9_elim hm158
                    have e158_0 : (node (node (node (node (node p1771 p1771) (node p1771 p1771)) p1772) (node (node (node p1771 p1771) (node p1771 p1771)) (node (node (node (node p1771 p1771) p1773) (node (node p1771 p1771) (node (node (node p1771 p1771) (node p1771 p1771)) (node (node (node (node p1771 p1771) p1774) (node (node p1771 p1771) (node (node (node p1771 p1771) (node p1771 p1771)) p1771))) (node (node (node (node p1771 p1771) (node p1771 p1771)) p1771) p1771))))) (node (node (node (node p1771 p1771) (node p1771 p1771)) (node (node (node (node p1771 p1771) p1774) (node (node p1771 p1771) (node (node (node p1771 p1771) (node p1771 p1771)) p1771))) (node (node (node (node p1771 p1771) (node p1771 p1771)) p1771) p1771))) p1771)))) (node (node (node (node p1771 p1771) p1774) (node (node p1771 p1771) (node (node (node p1771 p1771) (node p1771 p1771)) p1771))) (node (node (node (node p1771 p1771) (node p1771 p1771)) p1771) p1771))) = v0 := by grind
                    subst e158_0
                    have e158_1 : (node p1771 p1771) = v1 := by grind
                    subst e158_1
                    rw [op_c9 hm37 hm54 hm67 hm80 hm93 hm111 hm128 hm141 hm158]
                    show (node (node (node (node (node p1771 p1771) (node p1771 p1771)) p1772) (node (node (node p1771 p1771) (node p1771 p1771)) (node (node (node (node p1771 p1771) p1773) (node (node p1771 p1771) (node (node (node p1771 p1771) (node p1771 p1771)) (node (node (node (node p1771 p1771) p1774) (node (node p1771 p1771) (node (node (node p1771 p1771) (node p1771 p1771)) p1771))) (node (node (node (node p1771 p1771) (node p1771 p1771)) p1771) p1771))))) (node (node (node (node p1771 p1771) (node p1771 p1771)) (node (node (node (node p1771 p1771) p1774) (node (node p1771 p1771) (node (node (node p1771 p1771) (node p1771 p1771)) p1771))) (node (node (node (node p1771 p1771) (node p1771 p1771)) p1771) p1771))) p1771)))) (node (node (node (node p1771 p1771) p1774) (node (node p1771 p1771) (node (node (node p1771 p1771) (node p1771 p1771)) p1771))) (node (node (node (node p1771 p1771) (node p1771 p1771)) p1771) p1771))) = (op (op (node (node (node (node p1771 p1771) (node p1771 p1771)) v2) (node (node (node p1771 p1771) (node p1771 p1771)) (node (node (node (node (node p1771 p1771) (node p1771 p1771)) p1772) (node (node (node p1771 p1771) (node p1771 p1771)) (node (node (node (node p1771 p1771) p1773) (node (node p1771 p1771) (node (node (node p1771 p1771) (node p1771 p1771)) (node (node (node (node p1771 p1771) p1774) (node (node p1771 p1771) (node (node (node p1771 p1771) (node p1771 p1771)) p1771))) (node (node (node (node p1771 p1771) (node p1771 p1771)) p1771) p1771))))) (node (node (node (node p1771 p1771) (node p1771 p1771)) (node (node (node (node p1771 p1771) p1774) (node (node p1771 p1771) (node (node (node p1771 p1771) (node p1771 p1771)) p1771))) (node (node (node (node p1771 p1771) (node p1771 p1771)) p1771) p1771))) p1771)))) (node (node (node (node p1771 p1771) p1774) (node (node p1771 p1771) (node (node (node p1771 p1771) (node p1771 p1771)) p1771))) (node (node (node (node p1771 p1771) (node p1771 p1771)) p1771) p1771))))) (node (node (node (node p1771 p1771) p1773) (node (node p1771 p1771) (node (node (node p1771 p1771) (node p1771 p1771)) (node (node (node (node p1771 p1771) p1774) (node (node p1771 p1771) (node (node (node p1771 p1771) (node p1771 p1771)) p1771))) (node (node (node (node p1771 p1771) (node p1771 p1771)) p1771) p1771))))) (node (node (node (node p1771 p1771) (node p1771 p1771)) (node (node (node (node p1771 p1771) p1774) (node (node p1771 p1771) (node (node (node p1771 p1771) (node p1771 p1771)) p1771))) (node (node (node (node p1771 p1771) (node p1771 p1771)) p1771) p1771))) p1771))) (node p1771 p1771))
                    have hn159 : ¬ c1 (node (node (node (node p1771 p1771) (node p1771 p1771)) v2) (node (node (node p1771 p1771) (node p1771 p1771)) (node (node (node (node (node p1771 p1771) (node p1771 p1771)) p1772) (node (node (node p1771 p1771) (node p1771 p1771)) (node (node (node (node p1771 p1771) p1773) (node (node p1771 p1771) (node (node (node p1771 p1771) (node p1771 p1771)) (node (node (node (node p1771 p1771) p1774) (node (node p1771 p1771) (node (node (node p1771 p1771) (node p1771 p1771)) p1771))) (node (node (node (node p1771 p1771) (node p1771 p1771)) p1771) p1771))))) (node (node (node (node p1771 p1771) (node p1771 p1771)) (node (node (node (node p1771 p1771) p1774) (node (node p1771 p1771) (node (node (node p1771 p1771) (node p1771 p1771)) p1771))) (node (node (node (node p1771 p1771) (node p1771 p1771)) p1771) p1771))) p1771)))) (node (node (node (node p1771 p1771) p1774) (node (node p1771 p1771) (node (node (node p1771 p1771) (node p1771 p1771)) p1771))) (node (node (node (node p1771 p1771) (node p1771 p1771)) p1771) p1771))))) (node (node (node (node p1771 p1771) p1773) (node (node p1771 p1771) (node (node (node p1771 p1771) (node p1771 p1771)) (node (node (node (node p1771 p1771) p1774) (node (node p1771 p1771) (node (node (node p1771 p1771) (node p1771 p1771)) p1771))) (node (node (node (node p1771 p1771) (node p1771 p1771)) p1771) p1771))))) (node (node (node (node p1771 p1771) (node p1771 p1771)) (node (node (node (node p1771 p1771) p1774) (node (node p1771 p1771) (node (node (node p1771 p1771) (node p1771 p1771)) p1771))) (node (node (node (node p1771 p1771) (node p1771 p1771)) p1771) p1771))) p1771)) := by
                      intro h
                      obtain ⟨p1811, p1812, p1813, ea, eb⟩ := c1_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn160 : ¬ c2 (node (node (node (node p1771 p1771) (node p1771 p1771)) v2) (node (node (node p1771 p1771) (node p1771 p1771)) (node (node (node (node (node p1771 p1771) (node p1771 p1771)) p1772) (node (node (node p1771 p1771) (node p1771 p1771)) (node (node (node (node p1771 p1771) p1773) (node (node p1771 p1771) (node (node (node p1771 p1771) (node p1771 p1771)) (node (node (node (node p1771 p1771) p1774) (node (node p1771 p1771) (node (node (node p1771 p1771) (node p1771 p1771)) p1771))) (node (node (node (node p1771 p1771) (node p1771 p1771)) p1771) p1771))))) (node (node (node (node p1771 p1771) (node p1771 p1771)) (node (node (node (node p1771 p1771) p1774) (node (node p1771 p1771) (node (node (node p1771 p1771) (node p1771 p1771)) p1771))) (node (node (node (node p1771 p1771) (node p1771 p1771)) p1771) p1771))) p1771)))) (node (node (node (node p1771 p1771) p1774) (node (node p1771 p1771) (node (node (node p1771 p1771) (node p1771 p1771)) p1771))) (node (node (node (node p1771 p1771) (node p1771 p1771)) p1771) p1771))))) (node (node (node (node p1771 p1771) p1773) (node (node p1771 p1771) (node (node (node p1771 p1771) (node p1771 p1771)) (node (node (node (node p1771 p1771) p1774) (node (node p1771 p1771) (node (node (node p1771 p1771) (node p1771 p1771)) p1771))) (node (node (node (node p1771 p1771) (node p1771 p1771)) p1771) p1771))))) (node (node (node (node p1771 p1771) (node p1771 p1771)) (node (node (node (node p1771 p1771) p1774) (node (node p1771 p1771) (node (node (node p1771 p1771) (node p1771 p1771)) p1771))) (node (node (node (node p1771 p1771) (node p1771 p1771)) p1771) p1771))) p1771)) := by
                      intro h
                      obtain ⟨p1814, p1815, p1816, p1817, ea, eb⟩ := c2_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn161 : ¬ c3 (node (node (node (node p1771 p1771) (node p1771 p1771)) v2) (node (node (node p1771 p1771) (node p1771 p1771)) (node (node (node (node (node p1771 p1771) (node p1771 p1771)) p1772) (node (node (node p1771 p1771) (node p1771 p1771)) (node (node (node (node p1771 p1771) p1773) (node (node p1771 p1771) (node (node (node p1771 p1771) (node p1771 p1771)) (node (node (node (node p1771 p1771) p1774) (node (node p1771 p1771) (node (node (node p1771 p1771) (node p1771 p1771)) p1771))) (node (node (node (node p1771 p1771) (node p1771 p1771)) p1771) p1771))))) (node (node (node (node p1771 p1771) (node p1771 p1771)) (node (node (node (node p1771 p1771) p1774) (node (node p1771 p1771) (node (node (node p1771 p1771) (node p1771 p1771)) p1771))) (node (node (node (node p1771 p1771) (node p1771 p1771)) p1771) p1771))) p1771)))) (node (node (node (node p1771 p1771) p1774) (node (node p1771 p1771) (node (node (node p1771 p1771) (node p1771 p1771)) p1771))) (node (node (node (node p1771 p1771) (node p1771 p1771)) p1771) p1771))))) (node (node (node (node p1771 p1771) p1773) (node (node p1771 p1771) (node (node (node p1771 p1771) (node p1771 p1771)) (node (node (node (node p1771 p1771) p1774) (node (node p1771 p1771) (node (node (node p1771 p1771) (node p1771 p1771)) p1771))) (node (node (node (node p1771 p1771) (node p1771 p1771)) p1771) p1771))))) (node (node (node (node p1771 p1771) (node p1771 p1771)) (node (node (node (node p1771 p1771) p1774) (node (node p1771 p1771) (node (node (node p1771 p1771) (node p1771 p1771)) p1771))) (node (node (node (node p1771 p1771) (node p1771 p1771)) p1771) p1771))) p1771)) := by
                      intro h
                      obtain ⟨p1818, p1819, p1820, p1821, p1822, p1823, ea, eb⟩ := c3_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn162 : ¬ c4 (node (node (node (node p1771 p1771) (node p1771 p1771)) v2) (node (node (node p1771 p1771) (node p1771 p1771)) (node (node (node (node (node p1771 p1771) (node p1771 p1771)) p1772) (node (node (node p1771 p1771) (node p1771 p1771)) (node (node (node (node p1771 p1771) p1773) (node (node p1771 p1771) (node (node (node p1771 p1771) (node p1771 p1771)) (node (node (node (node p1771 p1771) p1774) (node (node p1771 p1771) (node (node (node p1771 p1771) (node p1771 p1771)) p1771))) (node (node (node (node p1771 p1771) (node p1771 p1771)) p1771) p1771))))) (node (node (node (node p1771 p1771) (node p1771 p1771)) (node (node (node (node p1771 p1771) p1774) (node (node p1771 p1771) (node (node (node p1771 p1771) (node p1771 p1771)) p1771))) (node (node (node (node p1771 p1771) (node p1771 p1771)) p1771) p1771))) p1771)))) (node (node (node (node p1771 p1771) p1774) (node (node p1771 p1771) (node (node (node p1771 p1771) (node p1771 p1771)) p1771))) (node (node (node (node p1771 p1771) (node p1771 p1771)) p1771) p1771))))) (node (node (node (node p1771 p1771) p1773) (node (node p1771 p1771) (node (node (node p1771 p1771) (node p1771 p1771)) (node (node (node (node p1771 p1771) p1774) (node (node p1771 p1771) (node (node (node p1771 p1771) (node p1771 p1771)) p1771))) (node (node (node (node p1771 p1771) (node p1771 p1771)) p1771) p1771))))) (node (node (node (node p1771 p1771) (node p1771 p1771)) (node (node (node (node p1771 p1771) p1774) (node (node p1771 p1771) (node (node (node p1771 p1771) (node p1771 p1771)) p1771))) (node (node (node (node p1771 p1771) (node p1771 p1771)) p1771) p1771))) p1771)) := by
                      intro h
                      obtain ⟨p1824, p1825, p1826, ea, eb⟩ := c4_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn163 : ¬ c5 (node (node (node (node p1771 p1771) (node p1771 p1771)) v2) (node (node (node p1771 p1771) (node p1771 p1771)) (node (node (node (node (node p1771 p1771) (node p1771 p1771)) p1772) (node (node (node p1771 p1771) (node p1771 p1771)) (node (node (node (node p1771 p1771) p1773) (node (node p1771 p1771) (node (node (node p1771 p1771) (node p1771 p1771)) (node (node (node (node p1771 p1771) p1774) (node (node p1771 p1771) (node (node (node p1771 p1771) (node p1771 p1771)) p1771))) (node (node (node (node p1771 p1771) (node p1771 p1771)) p1771) p1771))))) (node (node (node (node p1771 p1771) (node p1771 p1771)) (node (node (node (node p1771 p1771) p1774) (node (node p1771 p1771) (node (node (node p1771 p1771) (node p1771 p1771)) p1771))) (node (node (node (node p1771 p1771) (node p1771 p1771)) p1771) p1771))) p1771)))) (node (node (node (node p1771 p1771) p1774) (node (node p1771 p1771) (node (node (node p1771 p1771) (node p1771 p1771)) p1771))) (node (node (node (node p1771 p1771) (node p1771 p1771)) p1771) p1771))))) (node (node (node (node p1771 p1771) p1773) (node (node p1771 p1771) (node (node (node p1771 p1771) (node p1771 p1771)) (node (node (node (node p1771 p1771) p1774) (node (node p1771 p1771) (node (node (node p1771 p1771) (node p1771 p1771)) p1771))) (node (node (node (node p1771 p1771) (node p1771 p1771)) p1771) p1771))))) (node (node (node (node p1771 p1771) (node p1771 p1771)) (node (node (node (node p1771 p1771) p1774) (node (node p1771 p1771) (node (node (node p1771 p1771) (node p1771 p1771)) p1771))) (node (node (node (node p1771 p1771) (node p1771 p1771)) p1771) p1771))) p1771)) := by
                      intro h
                      obtain ⟨p1827, p1828, p1829, ea, eb⟩ := c5_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn164 : ¬ c6 (node (node (node (node p1771 p1771) (node p1771 p1771)) v2) (node (node (node p1771 p1771) (node p1771 p1771)) (node (node (node (node (node p1771 p1771) (node p1771 p1771)) p1772) (node (node (node p1771 p1771) (node p1771 p1771)) (node (node (node (node p1771 p1771) p1773) (node (node p1771 p1771) (node (node (node p1771 p1771) (node p1771 p1771)) (node (node (node (node p1771 p1771) p1774) (node (node p1771 p1771) (node (node (node p1771 p1771) (node p1771 p1771)) p1771))) (node (node (node (node p1771 p1771) (node p1771 p1771)) p1771) p1771))))) (node (node (node (node p1771 p1771) (node p1771 p1771)) (node (node (node (node p1771 p1771) p1774) (node (node p1771 p1771) (node (node (node p1771 p1771) (node p1771 p1771)) p1771))) (node (node (node (node p1771 p1771) (node p1771 p1771)) p1771) p1771))) p1771)))) (node (node (node (node p1771 p1771) p1774) (node (node p1771 p1771) (node (node (node p1771 p1771) (node p1771 p1771)) p1771))) (node (node (node (node p1771 p1771) (node p1771 p1771)) p1771) p1771))))) (node (node (node (node p1771 p1771) p1773) (node (node p1771 p1771) (node (node (node p1771 p1771) (node p1771 p1771)) (node (node (node (node p1771 p1771) p1774) (node (node p1771 p1771) (node (node (node p1771 p1771) (node p1771 p1771)) p1771))) (node (node (node (node p1771 p1771) (node p1771 p1771)) p1771) p1771))))) (node (node (node (node p1771 p1771) (node p1771 p1771)) (node (node (node (node p1771 p1771) p1774) (node (node p1771 p1771) (node (node (node p1771 p1771) (node p1771 p1771)) p1771))) (node (node (node (node p1771 p1771) (node p1771 p1771)) p1771) p1771))) p1771)) := by
                      intro h
                      obtain ⟨p1830, p1831, p1832, ea, eb⟩ := c6_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn165 : ¬ c7 (node (node (node (node p1771 p1771) (node p1771 p1771)) v2) (node (node (node p1771 p1771) (node p1771 p1771)) (node (node (node (node (node p1771 p1771) (node p1771 p1771)) p1772) (node (node (node p1771 p1771) (node p1771 p1771)) (node (node (node (node p1771 p1771) p1773) (node (node p1771 p1771) (node (node (node p1771 p1771) (node p1771 p1771)) (node (node (node (node p1771 p1771) p1774) (node (node p1771 p1771) (node (node (node p1771 p1771) (node p1771 p1771)) p1771))) (node (node (node (node p1771 p1771) (node p1771 p1771)) p1771) p1771))))) (node (node (node (node p1771 p1771) (node p1771 p1771)) (node (node (node (node p1771 p1771) p1774) (node (node p1771 p1771) (node (node (node p1771 p1771) (node p1771 p1771)) p1771))) (node (node (node (node p1771 p1771) (node p1771 p1771)) p1771) p1771))) p1771)))) (node (node (node (node p1771 p1771) p1774) (node (node p1771 p1771) (node (node (node p1771 p1771) (node p1771 p1771)) p1771))) (node (node (node (node p1771 p1771) (node p1771 p1771)) p1771) p1771))))) (node (node (node (node p1771 p1771) p1773) (node (node p1771 p1771) (node (node (node p1771 p1771) (node p1771 p1771)) (node (node (node (node p1771 p1771) p1774) (node (node p1771 p1771) (node (node (node p1771 p1771) (node p1771 p1771)) p1771))) (node (node (node (node p1771 p1771) (node p1771 p1771)) p1771) p1771))))) (node (node (node (node p1771 p1771) (node p1771 p1771)) (node (node (node (node p1771 p1771) p1774) (node (node p1771 p1771) (node (node (node p1771 p1771) (node p1771 p1771)) p1771))) (node (node (node (node p1771 p1771) (node p1771 p1771)) p1771) p1771))) p1771)) := by
                      intro h
                      obtain ⟨p1833, p1834, p1835, p1836, p1837, ea, eb⟩ := c7_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn166 : ¬ c8 (node (node (node (node p1771 p1771) (node p1771 p1771)) v2) (node (node (node p1771 p1771) (node p1771 p1771)) (node (node (node (node (node p1771 p1771) (node p1771 p1771)) p1772) (node (node (node p1771 p1771) (node p1771 p1771)) (node (node (node (node p1771 p1771) p1773) (node (node p1771 p1771) (node (node (node p1771 p1771) (node p1771 p1771)) (node (node (node (node p1771 p1771) p1774) (node (node p1771 p1771) (node (node (node p1771 p1771) (node p1771 p1771)) p1771))) (node (node (node (node p1771 p1771) (node p1771 p1771)) p1771) p1771))))) (node (node (node (node p1771 p1771) (node p1771 p1771)) (node (node (node (node p1771 p1771) p1774) (node (node p1771 p1771) (node (node (node p1771 p1771) (node p1771 p1771)) p1771))) (node (node (node (node p1771 p1771) (node p1771 p1771)) p1771) p1771))) p1771)))) (node (node (node (node p1771 p1771) p1774) (node (node p1771 p1771) (node (node (node p1771 p1771) (node p1771 p1771)) p1771))) (node (node (node (node p1771 p1771) (node p1771 p1771)) p1771) p1771))))) (node (node (node (node p1771 p1771) p1773) (node (node p1771 p1771) (node (node (node p1771 p1771) (node p1771 p1771)) (node (node (node (node p1771 p1771) p1774) (node (node p1771 p1771) (node (node (node p1771 p1771) (node p1771 p1771)) p1771))) (node (node (node (node p1771 p1771) (node p1771 p1771)) p1771) p1771))))) (node (node (node (node p1771 p1771) (node p1771 p1771)) (node (node (node (node p1771 p1771) p1774) (node (node p1771 p1771) (node (node (node p1771 p1771) (node p1771 p1771)) p1771))) (node (node (node (node p1771 p1771) (node p1771 p1771)) p1771) p1771))) p1771)) := by
                      intro h
                      obtain ⟨p1838, p1839, p1840, p1841, p1842, ea, eb⟩ := c8_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn167 : ¬ c9 (node (node (node (node p1771 p1771) (node p1771 p1771)) v2) (node (node (node p1771 p1771) (node p1771 p1771)) (node (node (node (node (node p1771 p1771) (node p1771 p1771)) p1772) (node (node (node p1771 p1771) (node p1771 p1771)) (node (node (node (node p1771 p1771) p1773) (node (node p1771 p1771) (node (node (node p1771 p1771) (node p1771 p1771)) (node (node (node (node p1771 p1771) p1774) (node (node p1771 p1771) (node (node (node p1771 p1771) (node p1771 p1771)) p1771))) (node (node (node (node p1771 p1771) (node p1771 p1771)) p1771) p1771))))) (node (node (node (node p1771 p1771) (node p1771 p1771)) (node (node (node (node p1771 p1771) p1774) (node (node p1771 p1771) (node (node (node p1771 p1771) (node p1771 p1771)) p1771))) (node (node (node (node p1771 p1771) (node p1771 p1771)) p1771) p1771))) p1771)))) (node (node (node (node p1771 p1771) p1774) (node (node p1771 p1771) (node (node (node p1771 p1771) (node p1771 p1771)) p1771))) (node (node (node (node p1771 p1771) (node p1771 p1771)) p1771) p1771))))) (node (node (node (node p1771 p1771) p1773) (node (node p1771 p1771) (node (node (node p1771 p1771) (node p1771 p1771)) (node (node (node (node p1771 p1771) p1774) (node (node p1771 p1771) (node (node (node p1771 p1771) (node p1771 p1771)) p1771))) (node (node (node (node p1771 p1771) (node p1771 p1771)) p1771) p1771))))) (node (node (node (node p1771 p1771) (node p1771 p1771)) (node (node (node (node p1771 p1771) p1774) (node (node p1771 p1771) (node (node (node p1771 p1771) (node p1771 p1771)) p1771))) (node (node (node (node p1771 p1771) (node p1771 p1771)) p1771) p1771))) p1771)) := by
                      intro h
                      obtain ⟨p1843, p1844, p1845, p1846, ea, eb⟩ := c9_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    rw [op_free hn159 hn160 hn161 hn162 hn163 hn164 hn165 hn166 hn167]
                    show (node (node (node (node (node p1771 p1771) (node p1771 p1771)) p1772) (node (node (node p1771 p1771) (node p1771 p1771)) (node (node (node (node p1771 p1771) p1773) (node (node p1771 p1771) (node (node (node p1771 p1771) (node p1771 p1771)) (node (node (node (node p1771 p1771) p1774) (node (node p1771 p1771) (node (node (node p1771 p1771) (node p1771 p1771)) p1771))) (node (node (node (node p1771 p1771) (node p1771 p1771)) p1771) p1771))))) (node (node (node (node p1771 p1771) (node p1771 p1771)) (node (node (node (node p1771 p1771) p1774) (node (node p1771 p1771) (node (node (node p1771 p1771) (node p1771 p1771)) p1771))) (node (node (node (node p1771 p1771) (node p1771 p1771)) p1771) p1771))) p1771)))) (node (node (node (node p1771 p1771) p1774) (node (node p1771 p1771) (node (node (node p1771 p1771) (node p1771 p1771)) p1771))) (node (node (node (node p1771 p1771) (node p1771 p1771)) p1771) p1771))) = (op (node (node (node (node (node p1771 p1771) (node p1771 p1771)) v2) (node (node (node p1771 p1771) (node p1771 p1771)) (node (node (node (node (node p1771 p1771) (node p1771 p1771)) p1772) (node (node (node p1771 p1771) (node p1771 p1771)) (node (node (node (node p1771 p1771) p1773) (node (node p1771 p1771) (node (node (node p1771 p1771) (node p1771 p1771)) (node (node (node (node p1771 p1771) p1774) (node (node p1771 p1771) (node (node (node p1771 p1771) (node p1771 p1771)) p1771))) (node (node (node (node p1771 p1771) (node p1771 p1771)) p1771) p1771))))) (node (node (node (node p1771 p1771) (node p1771 p1771)) (node (node (node (node p1771 p1771) p1774) (node (node p1771 p1771) (node (node (node p1771 p1771) (node p1771 p1771)) p1771))) (node (node (node (node p1771 p1771) (node p1771 p1771)) p1771) p1771))) p1771)))) (node (node (node (node p1771 p1771) p1774) (node (node p1771 p1771) (node (node (node p1771 p1771) (node p1771 p1771)) p1771))) (node (node (node (node p1771 p1771) (node p1771 p1771)) p1771) p1771))))) (node (node (node (node p1771 p1771) p1773) (node (node p1771 p1771) (node (node (node p1771 p1771) (node p1771 p1771)) (node (node (node (node p1771 p1771) p1774) (node (node p1771 p1771) (node (node (node p1771 p1771) (node p1771 p1771)) p1771))) (node (node (node (node p1771 p1771) (node p1771 p1771)) p1771) p1771))))) (node (node (node (node p1771 p1771) (node p1771 p1771)) (node (node (node (node p1771 p1771) p1774) (node (node p1771 p1771) (node (node (node p1771 p1771) (node p1771 p1771)) p1771))) (node (node (node (node p1771 p1771) (node p1771 p1771)) p1771) p1771))) p1771))) (node p1771 p1771))
                    have hn168 : ¬ c1 (node (node (node (node (node p1771 p1771) (node p1771 p1771)) v2) (node (node (node p1771 p1771) (node p1771 p1771)) (node (node (node (node (node p1771 p1771) (node p1771 p1771)) p1772) (node (node (node p1771 p1771) (node p1771 p1771)) (node (node (node (node p1771 p1771) p1773) (node (node p1771 p1771) (node (node (node p1771 p1771) (node p1771 p1771)) (node (node (node (node p1771 p1771) p1774) (node (node p1771 p1771) (node (node (node p1771 p1771) (node p1771 p1771)) p1771))) (node (node (node (node p1771 p1771) (node p1771 p1771)) p1771) p1771))))) (node (node (node (node p1771 p1771) (node p1771 p1771)) (node (node (node (node p1771 p1771) p1774) (node (node p1771 p1771) (node (node (node p1771 p1771) (node p1771 p1771)) p1771))) (node (node (node (node p1771 p1771) (node p1771 p1771)) p1771) p1771))) p1771)))) (node (node (node (node p1771 p1771) p1774) (node (node p1771 p1771) (node (node (node p1771 p1771) (node p1771 p1771)) p1771))) (node (node (node (node p1771 p1771) (node p1771 p1771)) p1771) p1771))))) (node (node (node (node p1771 p1771) p1773) (node (node p1771 p1771) (node (node (node p1771 p1771) (node p1771 p1771)) (node (node (node (node p1771 p1771) p1774) (node (node p1771 p1771) (node (node (node p1771 p1771) (node p1771 p1771)) p1771))) (node (node (node (node p1771 p1771) (node p1771 p1771)) p1771) p1771))))) (node (node (node (node p1771 p1771) (node p1771 p1771)) (node (node (node (node p1771 p1771) p1774) (node (node p1771 p1771) (node (node (node p1771 p1771) (node p1771 p1771)) p1771))) (node (node (node (node p1771 p1771) (node p1771 p1771)) p1771) p1771))) p1771))) (node p1771 p1771) := by
                      intro h
                      obtain ⟨p1847, p1848, p1849, ea, eb⟩ := c1_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn169 : ¬ c2 (node (node (node (node (node p1771 p1771) (node p1771 p1771)) v2) (node (node (node p1771 p1771) (node p1771 p1771)) (node (node (node (node (node p1771 p1771) (node p1771 p1771)) p1772) (node (node (node p1771 p1771) (node p1771 p1771)) (node (node (node (node p1771 p1771) p1773) (node (node p1771 p1771) (node (node (node p1771 p1771) (node p1771 p1771)) (node (node (node (node p1771 p1771) p1774) (node (node p1771 p1771) (node (node (node p1771 p1771) (node p1771 p1771)) p1771))) (node (node (node (node p1771 p1771) (node p1771 p1771)) p1771) p1771))))) (node (node (node (node p1771 p1771) (node p1771 p1771)) (node (node (node (node p1771 p1771) p1774) (node (node p1771 p1771) (node (node (node p1771 p1771) (node p1771 p1771)) p1771))) (node (node (node (node p1771 p1771) (node p1771 p1771)) p1771) p1771))) p1771)))) (node (node (node (node p1771 p1771) p1774) (node (node p1771 p1771) (node (node (node p1771 p1771) (node p1771 p1771)) p1771))) (node (node (node (node p1771 p1771) (node p1771 p1771)) p1771) p1771))))) (node (node (node (node p1771 p1771) p1773) (node (node p1771 p1771) (node (node (node p1771 p1771) (node p1771 p1771)) (node (node (node (node p1771 p1771) p1774) (node (node p1771 p1771) (node (node (node p1771 p1771) (node p1771 p1771)) p1771))) (node (node (node (node p1771 p1771) (node p1771 p1771)) p1771) p1771))))) (node (node (node (node p1771 p1771) (node p1771 p1771)) (node (node (node (node p1771 p1771) p1774) (node (node p1771 p1771) (node (node (node p1771 p1771) (node p1771 p1771)) p1771))) (node (node (node (node p1771 p1771) (node p1771 p1771)) p1771) p1771))) p1771))) (node p1771 p1771) := by
                      intro h
                      obtain ⟨p1850, p1851, p1852, p1853, ea, eb⟩ := c2_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn170 : ¬ c3 (node (node (node (node (node p1771 p1771) (node p1771 p1771)) v2) (node (node (node p1771 p1771) (node p1771 p1771)) (node (node (node (node (node p1771 p1771) (node p1771 p1771)) p1772) (node (node (node p1771 p1771) (node p1771 p1771)) (node (node (node (node p1771 p1771) p1773) (node (node p1771 p1771) (node (node (node p1771 p1771) (node p1771 p1771)) (node (node (node (node p1771 p1771) p1774) (node (node p1771 p1771) (node (node (node p1771 p1771) (node p1771 p1771)) p1771))) (node (node (node (node p1771 p1771) (node p1771 p1771)) p1771) p1771))))) (node (node (node (node p1771 p1771) (node p1771 p1771)) (node (node (node (node p1771 p1771) p1774) (node (node p1771 p1771) (node (node (node p1771 p1771) (node p1771 p1771)) p1771))) (node (node (node (node p1771 p1771) (node p1771 p1771)) p1771) p1771))) p1771)))) (node (node (node (node p1771 p1771) p1774) (node (node p1771 p1771) (node (node (node p1771 p1771) (node p1771 p1771)) p1771))) (node (node (node (node p1771 p1771) (node p1771 p1771)) p1771) p1771))))) (node (node (node (node p1771 p1771) p1773) (node (node p1771 p1771) (node (node (node p1771 p1771) (node p1771 p1771)) (node (node (node (node p1771 p1771) p1774) (node (node p1771 p1771) (node (node (node p1771 p1771) (node p1771 p1771)) p1771))) (node (node (node (node p1771 p1771) (node p1771 p1771)) p1771) p1771))))) (node (node (node (node p1771 p1771) (node p1771 p1771)) (node (node (node (node p1771 p1771) p1774) (node (node p1771 p1771) (node (node (node p1771 p1771) (node p1771 p1771)) p1771))) (node (node (node (node p1771 p1771) (node p1771 p1771)) p1771) p1771))) p1771))) (node p1771 p1771) := by
                      intro h
                      obtain ⟨p1854, p1855, p1856, p1857, p1858, p1859, ea, eb⟩ := c3_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn171 : ¬ c4 (node (node (node (node (node p1771 p1771) (node p1771 p1771)) v2) (node (node (node p1771 p1771) (node p1771 p1771)) (node (node (node (node (node p1771 p1771) (node p1771 p1771)) p1772) (node (node (node p1771 p1771) (node p1771 p1771)) (node (node (node (node p1771 p1771) p1773) (node (node p1771 p1771) (node (node (node p1771 p1771) (node p1771 p1771)) (node (node (node (node p1771 p1771) p1774) (node (node p1771 p1771) (node (node (node p1771 p1771) (node p1771 p1771)) p1771))) (node (node (node (node p1771 p1771) (node p1771 p1771)) p1771) p1771))))) (node (node (node (node p1771 p1771) (node p1771 p1771)) (node (node (node (node p1771 p1771) p1774) (node (node p1771 p1771) (node (node (node p1771 p1771) (node p1771 p1771)) p1771))) (node (node (node (node p1771 p1771) (node p1771 p1771)) p1771) p1771))) p1771)))) (node (node (node (node p1771 p1771) p1774) (node (node p1771 p1771) (node (node (node p1771 p1771) (node p1771 p1771)) p1771))) (node (node (node (node p1771 p1771) (node p1771 p1771)) p1771) p1771))))) (node (node (node (node p1771 p1771) p1773) (node (node p1771 p1771) (node (node (node p1771 p1771) (node p1771 p1771)) (node (node (node (node p1771 p1771) p1774) (node (node p1771 p1771) (node (node (node p1771 p1771) (node p1771 p1771)) p1771))) (node (node (node (node p1771 p1771) (node p1771 p1771)) p1771) p1771))))) (node (node (node (node p1771 p1771) (node p1771 p1771)) (node (node (node (node p1771 p1771) p1774) (node (node p1771 p1771) (node (node (node p1771 p1771) (node p1771 p1771)) p1771))) (node (node (node (node p1771 p1771) (node p1771 p1771)) p1771) p1771))) p1771))) (node p1771 p1771) := by
                      intro h
                      obtain ⟨p1860, p1861, p1862, ea, eb⟩ := c4_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn172 : ¬ c5 (node (node (node (node (node p1771 p1771) (node p1771 p1771)) v2) (node (node (node p1771 p1771) (node p1771 p1771)) (node (node (node (node (node p1771 p1771) (node p1771 p1771)) p1772) (node (node (node p1771 p1771) (node p1771 p1771)) (node (node (node (node p1771 p1771) p1773) (node (node p1771 p1771) (node (node (node p1771 p1771) (node p1771 p1771)) (node (node (node (node p1771 p1771) p1774) (node (node p1771 p1771) (node (node (node p1771 p1771) (node p1771 p1771)) p1771))) (node (node (node (node p1771 p1771) (node p1771 p1771)) p1771) p1771))))) (node (node (node (node p1771 p1771) (node p1771 p1771)) (node (node (node (node p1771 p1771) p1774) (node (node p1771 p1771) (node (node (node p1771 p1771) (node p1771 p1771)) p1771))) (node (node (node (node p1771 p1771) (node p1771 p1771)) p1771) p1771))) p1771)))) (node (node (node (node p1771 p1771) p1774) (node (node p1771 p1771) (node (node (node p1771 p1771) (node p1771 p1771)) p1771))) (node (node (node (node p1771 p1771) (node p1771 p1771)) p1771) p1771))))) (node (node (node (node p1771 p1771) p1773) (node (node p1771 p1771) (node (node (node p1771 p1771) (node p1771 p1771)) (node (node (node (node p1771 p1771) p1774) (node (node p1771 p1771) (node (node (node p1771 p1771) (node p1771 p1771)) p1771))) (node (node (node (node p1771 p1771) (node p1771 p1771)) p1771) p1771))))) (node (node (node (node p1771 p1771) (node p1771 p1771)) (node (node (node (node p1771 p1771) p1774) (node (node p1771 p1771) (node (node (node p1771 p1771) (node p1771 p1771)) p1771))) (node (node (node (node p1771 p1771) (node p1771 p1771)) p1771) p1771))) p1771))) (node p1771 p1771) := by
                      intro h
                      obtain ⟨p1863, p1864, p1865, ea, eb⟩ := c5_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn173 : ¬ c6 (node (node (node (node (node p1771 p1771) (node p1771 p1771)) v2) (node (node (node p1771 p1771) (node p1771 p1771)) (node (node (node (node (node p1771 p1771) (node p1771 p1771)) p1772) (node (node (node p1771 p1771) (node p1771 p1771)) (node (node (node (node p1771 p1771) p1773) (node (node p1771 p1771) (node (node (node p1771 p1771) (node p1771 p1771)) (node (node (node (node p1771 p1771) p1774) (node (node p1771 p1771) (node (node (node p1771 p1771) (node p1771 p1771)) p1771))) (node (node (node (node p1771 p1771) (node p1771 p1771)) p1771) p1771))))) (node (node (node (node p1771 p1771) (node p1771 p1771)) (node (node (node (node p1771 p1771) p1774) (node (node p1771 p1771) (node (node (node p1771 p1771) (node p1771 p1771)) p1771))) (node (node (node (node p1771 p1771) (node p1771 p1771)) p1771) p1771))) p1771)))) (node (node (node (node p1771 p1771) p1774) (node (node p1771 p1771) (node (node (node p1771 p1771) (node p1771 p1771)) p1771))) (node (node (node (node p1771 p1771) (node p1771 p1771)) p1771) p1771))))) (node (node (node (node p1771 p1771) p1773) (node (node p1771 p1771) (node (node (node p1771 p1771) (node p1771 p1771)) (node (node (node (node p1771 p1771) p1774) (node (node p1771 p1771) (node (node (node p1771 p1771) (node p1771 p1771)) p1771))) (node (node (node (node p1771 p1771) (node p1771 p1771)) p1771) p1771))))) (node (node (node (node p1771 p1771) (node p1771 p1771)) (node (node (node (node p1771 p1771) p1774) (node (node p1771 p1771) (node (node (node p1771 p1771) (node p1771 p1771)) p1771))) (node (node (node (node p1771 p1771) (node p1771 p1771)) p1771) p1771))) p1771))) (node p1771 p1771) := by
                      intro h
                      obtain ⟨p1866, p1867, p1868, ea, eb⟩ := c6_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hy174 : c7 (node (node (node (node (node p1771 p1771) (node p1771 p1771)) v2) (node (node (node p1771 p1771) (node p1771 p1771)) (node (node (node (node (node p1771 p1771) (node p1771 p1771)) p1772) (node (node (node p1771 p1771) (node p1771 p1771)) (node (node (node (node p1771 p1771) p1773) (node (node p1771 p1771) (node (node (node p1771 p1771) (node p1771 p1771)) (node (node (node (node p1771 p1771) p1774) (node (node p1771 p1771) (node (node (node p1771 p1771) (node p1771 p1771)) p1771))) (node (node (node (node p1771 p1771) (node p1771 p1771)) p1771) p1771))))) (node (node (node (node p1771 p1771) (node p1771 p1771)) (node (node (node (node p1771 p1771) p1774) (node (node p1771 p1771) (node (node (node p1771 p1771) (node p1771 p1771)) p1771))) (node (node (node (node p1771 p1771) (node p1771 p1771)) p1771) p1771))) p1771)))) (node (node (node (node p1771 p1771) p1774) (node (node p1771 p1771) (node (node (node p1771 p1771) (node p1771 p1771)) p1771))) (node (node (node (node p1771 p1771) (node p1771 p1771)) p1771) p1771))))) (node (node (node (node p1771 p1771) p1773) (node (node p1771 p1771) (node (node (node p1771 p1771) (node p1771 p1771)) (node (node (node (node p1771 p1771) p1774) (node (node p1771 p1771) (node (node (node p1771 p1771) (node p1771 p1771)) p1771))) (node (node (node (node p1771 p1771) (node p1771 p1771)) p1771) p1771))))) (node (node (node (node p1771 p1771) (node p1771 p1771)) (node (node (node (node p1771 p1771) p1774) (node (node p1771 p1771) (node (node (node p1771 p1771) (node p1771 p1771)) p1771))) (node (node (node (node p1771 p1771) (node p1771 p1771)) p1771) p1771))) p1771))) (node p1771 p1771) := c7_intro p1771 v2 p1772 p1773 (node (node (node (node p1771 p1771) p1774) (node (node p1771 p1771) (node (node (node p1771 p1771) (node p1771 p1771)) p1771))) (node (node (node (node p1771 p1771) (node p1771 p1771)) p1771) p1771))
                    rw [op_c7 hn168 hn169 hn170 hn171 hn172 hn173 hy174]
                    show (node (node (node (node (node p1771 p1771) (node p1771 p1771)) p1772) (node (node (node p1771 p1771) (node p1771 p1771)) (node (node (node (node p1771 p1771) p1773) (node (node p1771 p1771) (node (node (node p1771 p1771) (node p1771 p1771)) (node (node (node (node p1771 p1771) p1774) (node (node p1771 p1771) (node (node (node p1771 p1771) (node p1771 p1771)) p1771))) (node (node (node (node p1771 p1771) (node p1771 p1771)) p1771) p1771))))) (node (node (node (node p1771 p1771) (node p1771 p1771)) (node (node (node (node p1771 p1771) p1774) (node (node p1771 p1771) (node (node (node p1771 p1771) (node p1771 p1771)) p1771))) (node (node (node (node p1771 p1771) (node p1771 p1771)) p1771) p1771))) p1771)))) (node (node (node (node p1771 p1771) p1774) (node (node p1771 p1771) (node (node (node p1771 p1771) (node p1771 p1771)) p1771))) (node (node (node (node p1771 p1771) (node p1771 p1771)) p1771) p1771))) = (node (node (node (node (node p1771 p1771) (node p1771 p1771)) p1772) (node (node (node p1771 p1771) (node p1771 p1771)) (node (node (node (node p1771 p1771) p1773) (node (node p1771 p1771) (node (node (node p1771 p1771) (node p1771 p1771)) (node (node (node (node p1771 p1771) p1774) (node (node p1771 p1771) (node (node (node p1771 p1771) (node p1771 p1771)) p1771))) (node (node (node (node p1771 p1771) (node p1771 p1771)) p1771) p1771))))) (node (node (node (node p1771 p1771) (node p1771 p1771)) (node (node (node (node p1771 p1771) p1774) (node (node p1771 p1771) (node (node (node p1771 p1771) (node p1771 p1771)) p1771))) (node (node (node (node p1771 p1771) (node p1771 p1771)) p1771) p1771))) p1771)))) (node (node (node (node p1771 p1771) p1774) (node (node p1771 p1771) (node (node (node p1771 p1771) (node p1771 p1771)) p1771))) (node (node (node (node p1771 p1771) (node p1771 p1771)) p1771) p1771)))
                    rfl
                  · rw [op_free hm37 hm54 hm67 hm80 hm93 hm111 hm128 hm141 hm158]
                    show v0 = (op (op (node (node (node v1 v1) v2) (node (node v1 v1) v0)) (node v0 v1)) v1)
                    have hn175 : ¬ c1 (node (node (node v1 v1) v2) (node (node v1 v1) v0)) (node v0 v1) := by
                      intro h
                      obtain ⟨p1874, p1875, p1876, ea, eb⟩ := c1_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn176 : ¬ c2 (node (node (node v1 v1) v2) (node (node v1 v1) v0)) (node v0 v1) := by
                      intro h
                      obtain ⟨p1877, p1878, p1879, p1880, ea, eb⟩ := c2_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn177 : ¬ c3 (node (node (node v1 v1) v2) (node (node v1 v1) v0)) (node v0 v1) := by
                      intro h
                      obtain ⟨p1881, p1882, p1883, p1884, p1885, p1886, ea, eb⟩ := c3_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn178 : ¬ c4 (node (node (node v1 v1) v2) (node (node v1 v1) v0)) (node v0 v1) := by
                      intro h
                      obtain ⟨p1887, p1888, p1889, ea, eb⟩ := c4_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn179 : ¬ c5 (node (node (node v1 v1) v2) (node (node v1 v1) v0)) (node v0 v1) := by
                      intro h
                      obtain ⟨p1890, p1891, p1892, ea, eb⟩ := c5_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn180 : ¬ c6 (node (node (node v1 v1) v2) (node (node v1 v1) v0)) (node v0 v1) := by
                      intro h
                      obtain ⟨p1893, p1894, p1895, ea, eb⟩ := c6_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn181 : ¬ c7 (node (node (node v1 v1) v2) (node (node v1 v1) v0)) (node v0 v1) := by
                      intro h
                      obtain ⟨p1896, p1897, p1898, p1899, p1900, ea, eb⟩ := c7_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn182 : ¬ c8 (node (node (node v1 v1) v2) (node (node v1 v1) v0)) (node v0 v1) := by
                      intro h
                      obtain ⟨p1901, p1902, p1903, p1904, p1905, ea, eb⟩ := c8_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    have hn183 : ¬ c9 (node (node (node v1 v1) v2) (node (node v1 v1) v0)) (node v0 v1) := by
                      intro h
                      obtain ⟨p1906, p1907, p1908, p1909, ea, eb⟩ := c9_elim h
                      have s1 := congrArg sz ea
                      have s2 := congrArg sz eb
                      first
                        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                        | grind [sz]
                    rw [op_free hn175 hn176 hn177 hn178 hn179 hn180 hn181 hn182 hn183]
                    show v0 = (op (node (node (node (node v1 v1) v2) (node (node v1 v1) v0)) (node v0 v1)) v1)
                    have hy184 : c1 (node (node (node (node v1 v1) v2) (node (node v1 v1) v0)) (node v0 v1)) v1 := c1_intro v1 v2 v0
                    rw [op_c1 hy184]
                    show v0 = v0
                    rfl

end MDLab.TermModel.A7aa70d4c41

#print axioms MDLab.TermModel.A7aa70d4c41.law
