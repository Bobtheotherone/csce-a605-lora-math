/-!
# A term model for  x = (y*y)*((x*(((x*y)*x)*(z*z)))*z)  (6 rules)

Written by p8/leanmodel9.py from the exact completion (p8/kb9.py) of the law.  Carrier: all binary trees;
product: the first rule whose left side the pair matches, else the node.  Core Lean 4, no imports.
-/

namespace MDLab.TermModel.A601e045a9f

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

/-- rule 1:  (node (node (node (node (node (node (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) (node X1 X1))) X1) (node (node X0 X0) (node X2 X2))) X2) (node (node (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) (node X1 X1))) X1) (node X3 X3))) X3) (node (node (node (node (node (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) (node X1 X1))) X1) (node (node X0 X0) (node X2 X2))) X2) (node (node (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) (node X1 X1))) X1) (node X3 X3))) X3)) * (node (node (node X4 X4) (node (node (node (node (node (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) (node X1 X1))) X1) (node (node X0 X0) (node X2 X2))) X2) (node X4 X4)) (node X5 X5))) X5)  ->  (node X4 X4) -/
def c1 (a b : Tr) : Prop := a = (node (node (node (node (node (node (node (node (l (l (l (l (l (l (l (l a)))))))) (l (l (l (l (l (l (l (l a))))))))) (node (node (node (l (l (l (l (l (l (l (l a)))))))) (l (l (l (l (l (l (l (l a))))))))) (node (l (l (l (l (l (l (l (l a)))))))) (l (l (l (l (l (l (l (l a)))))))))) (node (l (r (r (l (l (l (l (l (l a))))))))) (l (r (r (l (l (l (l (l (l a)))))))))))) (l (r (r (l (l (l (l (l (l a)))))))))) (node (node (l (l (l (l (l (l (l (l a)))))))) (l (l (l (l (l (l (l (l a))))))))) (node (l (r (r (l (l (l (l a))))))) (l (r (r (l (l (l (l a)))))))))) (l (r (r (l (l (l (l a)))))))) (node (node (node (node (l (l (l (l (l (l (l (l a)))))))) (l (l (l (l (l (l (l (l a))))))))) (node (node (node (l (l (l (l (l (l (l (l a)))))))) (l (l (l (l (l (l (l (l a))))))))) (node (l (l (l (l (l (l (l (l a)))))))) (l (l (l (l (l (l (l (l a)))))))))) (node (l (r (r (l (l (l (l (l (l a))))))))) (l (r (r (l (l (l (l (l (l a)))))))))))) (l (r (r (l (l (l (l (l (l a)))))))))) (node (l (r (r (l (l a))))) (l (r (r (l (l a)))))))) (l (r (r (l (l a)))))) (node (node (node (node (node (node (node (l (l (l (l (l (l (l (l a)))))))) (l (l (l (l (l (l (l (l a))))))))) (node (node (node (l (l (l (l (l (l (l (l a)))))))) (l (l (l (l (l (l (l (l a))))))))) (node (l (l (l (l (l (l (l (l a)))))))) (l (l (l (l (l (l (l (l a)))))))))) (node (l (r (r (l (l (l (l (l (l a))))))))) (l (r (r (l (l (l (l (l (l a)))))))))))) (l (r (r (l (l (l (l (l (l a)))))))))) (node (node (l (l (l (l (l (l (l (l a)))))))) (l (l (l (l (l (l (l (l a))))))))) (node (l (r (r (l (l (l (l a))))))) (l (r (r (l (l (l (l a)))))))))) (l (r (r (l (l (l (l a)))))))) (node (node (node (node (l (l (l (l (l (l (l (l a)))))))) (l (l (l (l (l (l (l (l a))))))))) (node (node (node (l (l (l (l (l (l (l (l a)))))))) (l (l (l (l (l (l (l (l a))))))))) (node (l (l (l (l (l (l (l (l a)))))))) (l (l (l (l (l (l (l (l a)))))))))) (node (l (r (r (l (l (l (l (l (l a))))))))) (l (r (r (l (l (l (l (l (l a)))))))))))) (l (r (r (l (l (l (l (l (l a)))))))))) (node (l (r (r (l (l a))))) (l (r (r (l (l a)))))))) (l (r (r (l (l a))))))) ∧ b = (node (node (node (l (l (l b))) (l (l (l b)))) (node (node (node (node (node (node (node (l (l (l (l (l (l (l (l a)))))))) (l (l (l (l (l (l (l (l a))))))))) (node (node (node (l (l (l (l (l (l (l (l a)))))))) (l (l (l (l (l (l (l (l a))))))))) (node (l (l (l (l (l (l (l (l a)))))))) (l (l (l (l (l (l (l (l a)))))))))) (node (l (r (r (l (l (l (l (l (l a))))))))) (l (r (r (l (l (l (l (l (l a)))))))))))) (l (r (r (l (l (l (l (l (l a)))))))))) (node (node (l (l (l (l (l (l (l (l a)))))))) (l (l (l (l (l (l (l (l a))))))))) (node (l (r (r (l (l (l (l a))))))) (l (r (r (l (l (l (l a)))))))))) (l (r (r (l (l (l (l a)))))))) (node (l (l (l b))) (l (l (l b))))) (node (l (r (r (l b)))) (l (r (r (l b))))))) (l (r (r (l b)))))

instance (a b : Tr) : Decidable (c1 a b) := by unfold c1; exact inferInstance

theorem c1_elim {a b : Tr} (h : c1 a b) : ∃ X0 X1 X2 X3 X4 X5, a = (node (node (node (node (node (node (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) (node X1 X1))) X1) (node (node X0 X0) (node X2 X2))) X2) (node (node (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) (node X1 X1))) X1) (node X3 X3))) X3) (node (node (node (node (node (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) (node X1 X1))) X1) (node (node X0 X0) (node X2 X2))) X2) (node (node (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) (node X1 X1))) X1) (node X3 X3))) X3)) ∧ b = (node (node (node X4 X4) (node (node (node (node (node (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) (node X1 X1))) X1) (node (node X0 X0) (node X2 X2))) X2) (node X4 X4)) (node X5 X5))) X5) :=
  ⟨(l (l (l (l (l (l (l (l a)))))))), (l (r (r (l (l (l (l (l (l a))))))))), (l (r (r (l (l (l (l a))))))), (l (r (r (l (l a))))), (l (l (l b))), (l (r (r (l b)))), h.1, h.2⟩

theorem c1_intro (X0 X1 X2 X3 X4 X5 : Tr) : c1 (node (node (node (node (node (node (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) (node X1 X1))) X1) (node (node X0 X0) (node X2 X2))) X2) (node (node (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) (node X1 X1))) X1) (node X3 X3))) X3) (node (node (node (node (node (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) (node X1 X1))) X1) (node (node X0 X0) (node X2 X2))) X2) (node (node (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) (node X1 X1))) X1) (node X3 X3))) X3)) (node (node (node X4 X4) (node (node (node (node (node (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) (node X1 X1))) X1) (node (node X0 X0) (node X2 X2))) X2) (node X4 X4)) (node X5 X5))) X5) := by
  simp [c1, l, r]

/-- rule 2:  (node (node (node (node (node (node X0 X0) (node (node X1 (node X0 X0)) (node X2 X2))) X2) (node (node X0 X0) (node X3 X3))) X3) (node (node (node (node (node X0 X0) (node (node X1 (node X0 X0)) (node X2 X2))) X2) (node (node X0 X0) (node X3 X3))) X3)) * (node (node (node X4 X4) (node (node (node (node (node X0 X0) (node (node X1 (node X0 X0)) (node X2 X2))) X2) (node X4 X4)) (node X5 X5))) X5)  ->  (node X4 X4) -/
def c2 (a b : Tr) : Prop := a = (node (node (node (node (node (node (l (l (l (l (l (l a)))))) (l (l (l (l (l (l a))))))) (node (node (l (l (r (l (l (l (l a))))))) (node (l (l (l (l (l (l a)))))) (l (l (l (l (l (l a)))))))) (node (l (r (r (l (l (l (l a))))))) (l (r (r (l (l (l (l a)))))))))) (l (r (r (l (l (l (l a)))))))) (node (node (l (l (l (l (l (l a)))))) (l (l (l (l (l (l a))))))) (node (l (r (r (l (l a))))) (l (r (r (l (l a)))))))) (l (r (r (l (l a)))))) (node (node (node (node (node (l (l (l (l (l (l a)))))) (l (l (l (l (l (l a))))))) (node (node (l (l (r (l (l (l (l a))))))) (node (l (l (l (l (l (l a)))))) (l (l (l (l (l (l a)))))))) (node (l (r (r (l (l (l (l a))))))) (l (r (r (l (l (l (l a)))))))))) (l (r (r (l (l (l (l a)))))))) (node (node (l (l (l (l (l (l a)))))) (l (l (l (l (l (l a))))))) (node (l (r (r (l (l a))))) (l (r (r (l (l a)))))))) (l (r (r (l (l a))))))) ∧ b = (node (node (node (l (l (l b))) (l (l (l b)))) (node (node (node (node (node (l (l (l (l (l (l a)))))) (l (l (l (l (l (l a))))))) (node (node (l (l (r (l (l (l (l a))))))) (node (l (l (l (l (l (l a)))))) (l (l (l (l (l (l a)))))))) (node (l (r (r (l (l (l (l a))))))) (l (r (r (l (l (l (l a)))))))))) (l (r (r (l (l (l (l a)))))))) (node (l (l (l b))) (l (l (l b))))) (node (l (r (r (l b)))) (l (r (r (l b))))))) (l (r (r (l b)))))

instance (a b : Tr) : Decidable (c2 a b) := by unfold c2; exact inferInstance

theorem c2_elim {a b : Tr} (h : c2 a b) : ∃ X0 X1 X2 X3 X4 X5, a = (node (node (node (node (node (node X0 X0) (node (node X1 (node X0 X0)) (node X2 X2))) X2) (node (node X0 X0) (node X3 X3))) X3) (node (node (node (node (node X0 X0) (node (node X1 (node X0 X0)) (node X2 X2))) X2) (node (node X0 X0) (node X3 X3))) X3)) ∧ b = (node (node (node X4 X4) (node (node (node (node (node X0 X0) (node (node X1 (node X0 X0)) (node X2 X2))) X2) (node X4 X4)) (node X5 X5))) X5) :=
  ⟨(l (l (l (l (l (l a)))))), (l (l (r (l (l (l (l a))))))), (l (r (r (l (l (l (l a))))))), (l (r (r (l (l a))))), (l (l (l b))), (l (r (r (l b)))), h.1, h.2⟩

theorem c2_intro (X0 X1 X2 X3 X4 X5 : Tr) : c2 (node (node (node (node (node (node X0 X0) (node (node X1 (node X0 X0)) (node X2 X2))) X2) (node (node X0 X0) (node X3 X3))) X3) (node (node (node (node (node X0 X0) (node (node X1 (node X0 X0)) (node X2 X2))) X2) (node (node X0 X0) (node X3 X3))) X3)) (node (node (node X4 X4) (node (node (node (node (node X0 X0) (node (node X1 (node X0 X0)) (node X2 X2))) X2) (node X4 X4)) (node X5 X5))) X5) := by
  simp [c2, l, r]

/-- rule 3:  (node (node (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) (node X1 X1))) X1) (node (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) (node X1 X1))) X1)) * (node (node (node (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) (node X1 X1))) X1) (node (node X0 X0) (node X2 X2))) X2)  ->  (node (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) (node X1 X1))) X1) -/
def c3 (a b : Tr) : Prop := a = (node (node (node (node (l (l (l (l a)))) (l (l (l (l a))))) (node (node (node (l (l (l (l a)))) (l (l (l (l a))))) (node (l (l (l (l a)))) (l (l (l (l a)))))) (node (l (r (r (l (l a))))) (l (r (r (l (l a)))))))) (l (r (r (l (l a)))))) (node (node (node (l (l (l (l a)))) (l (l (l (l a))))) (node (node (node (l (l (l (l a)))) (l (l (l (l a))))) (node (l (l (l (l a)))) (l (l (l (l a)))))) (node (l (r (r (l (l a))))) (l (r (r (l (l a)))))))) (l (r (r (l (l a))))))) ∧ b = (node (node (node (node (node (l (l (l (l a)))) (l (l (l (l a))))) (node (node (node (l (l (l (l a)))) (l (l (l (l a))))) (node (l (l (l (l a)))) (l (l (l (l a)))))) (node (l (r (r (l (l a))))) (l (r (r (l (l a)))))))) (l (r (r (l (l a)))))) (node (node (l (l (l (l a)))) (l (l (l (l a))))) (node (l (r (r (l b)))) (l (r (r (l b))))))) (l (r (r (l b)))))

instance (a b : Tr) : Decidable (c3 a b) := by unfold c3; exact inferInstance

theorem c3_elim {a b : Tr} (h : c3 a b) : ∃ X0 X1 X2, a = (node (node (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) (node X1 X1))) X1) (node (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) (node X1 X1))) X1)) ∧ b = (node (node (node (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) (node X1 X1))) X1) (node (node X0 X0) (node X2 X2))) X2) :=
  ⟨(l (l (l (l a)))), (l (r (r (l (l a))))), (l (r (r (l b)))), h.1, h.2⟩

theorem c3_intro (X0 X1 X2 : Tr) : c3 (node (node (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) (node X1 X1))) X1) (node (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) (node X1 X1))) X1)) (node (node (node (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) (node X1 X1))) X1) (node (node X0 X0) (node X2 X2))) X2) := by
  simp [c3, l, r]

/-- rule 4:  (node (node (node (node (node X0 (node (node (node X0 X1) X0) (node X2 X2))) X2) (node X0 (node X3 X3))) X3) (node (node (node (node X0 (node (node (node X0 X1) X0) (node X2 X2))) X2) (node X0 (node X3 X3))) X3)) * (node (node (node X4 X4) (node (node (node (node X0 (node (node (node X0 X1) X0) (node X2 X2))) X2) (node X4 X4)) (node X5 X5))) X5)  ->  (node X4 X4) -/
def c4 (a b : Tr) : Prop := a = (node (node (node (node (node (l (l (l (l (l a))))) (node (node (node (l (l (l (l (l a))))) (r (l (l (r (l (l (l (l a))))))))) (l (l (l (l (l a)))))) (node (l (r (r (l (l (l (l a))))))) (l (r (r (l (l (l (l a)))))))))) (l (r (r (l (l (l (l a)))))))) (node (l (l (l (l (l a))))) (node (l (r (r (l (l a))))) (l (r (r (l (l a)))))))) (l (r (r (l (l a)))))) (node (node (node (node (l (l (l (l (l a))))) (node (node (node (l (l (l (l (l a))))) (r (l (l (r (l (l (l (l a))))))))) (l (l (l (l (l a)))))) (node (l (r (r (l (l (l (l a))))))) (l (r (r (l (l (l (l a)))))))))) (l (r (r (l (l (l (l a)))))))) (node (l (l (l (l (l a))))) (node (l (r (r (l (l a))))) (l (r (r (l (l a)))))))) (l (r (r (l (l a))))))) ∧ b = (node (node (node (l (l (l b))) (l (l (l b)))) (node (node (node (node (l (l (l (l (l a))))) (node (node (node (l (l (l (l (l a))))) (r (l (l (r (l (l (l (l a))))))))) (l (l (l (l (l a)))))) (node (l (r (r (l (l (l (l a))))))) (l (r (r (l (l (l (l a)))))))))) (l (r (r (l (l (l (l a)))))))) (node (l (l (l b))) (l (l (l b))))) (node (l (r (r (l b)))) (l (r (r (l b))))))) (l (r (r (l b)))))

instance (a b : Tr) : Decidable (c4 a b) := by unfold c4; exact inferInstance

theorem c4_elim {a b : Tr} (h : c4 a b) : ∃ X0 X1 X2 X3 X4 X5, a = (node (node (node (node (node X0 (node (node (node X0 X1) X0) (node X2 X2))) X2) (node X0 (node X3 X3))) X3) (node (node (node (node X0 (node (node (node X0 X1) X0) (node X2 X2))) X2) (node X0 (node X3 X3))) X3)) ∧ b = (node (node (node X4 X4) (node (node (node (node X0 (node (node (node X0 X1) X0) (node X2 X2))) X2) (node X4 X4)) (node X5 X5))) X5) :=
  ⟨(l (l (l (l (l a))))), (r (l (l (r (l (l (l (l a)))))))), (l (r (r (l (l (l (l a))))))), (l (r (r (l (l a))))), (l (l (l b))), (l (r (r (l b)))), h.1, h.2⟩

theorem c4_intro (X0 X1 X2 X3 X4 X5 : Tr) : c4 (node (node (node (node (node X0 (node (node (node X0 X1) X0) (node X2 X2))) X2) (node X0 (node X3 X3))) X3) (node (node (node (node X0 (node (node (node X0 X1) X0) (node X2 X2))) X2) (node X0 (node X3 X3))) X3)) (node (node (node X4 X4) (node (node (node (node X0 (node (node (node X0 X1) X0) (node X2 X2))) X2) (node X4 X4)) (node X5 X5))) X5) := by
  simp [c4, l, r]

/-- rule 5:  (node (node (node X0 (node (node X1 X0) (node X2 X2))) X2) (node (node X0 (node (node X1 X0) (node X2 X2))) X2)) * (node (node (node X3 X3) (node (node X0 (node X3 X3)) (node X4 X4))) X4)  ->  (node X3 X3) -/
def c5 (a b : Tr) : Prop := a = (node (node (node (l (l (l a))) (node (node (l (l (r (l (l a))))) (l (l (l a)))) (node (l (r (r (l (l a))))) (l (r (r (l (l a)))))))) (l (r (r (l (l a)))))) (node (node (l (l (l a))) (node (node (l (l (r (l (l a))))) (l (l (l a)))) (node (l (r (r (l (l a))))) (l (r (r (l (l a)))))))) (l (r (r (l (l a))))))) ∧ b = (node (node (node (l (l (l b))) (l (l (l b)))) (node (node (l (l (l a))) (node (l (l (l b))) (l (l (l b))))) (node (l (r (r (l b)))) (l (r (r (l b))))))) (l (r (r (l b)))))

instance (a b : Tr) : Decidable (c5 a b) := by unfold c5; exact inferInstance

theorem c5_elim {a b : Tr} (h : c5 a b) : ∃ X0 X1 X2 X3 X4, a = (node (node (node X0 (node (node X1 X0) (node X2 X2))) X2) (node (node X0 (node (node X1 X0) (node X2 X2))) X2)) ∧ b = (node (node (node X3 X3) (node (node X0 (node X3 X3)) (node X4 X4))) X4) :=
  ⟨(l (l (l a))), (l (l (r (l (l a))))), (l (r (r (l (l a))))), (l (l (l b))), (l (r (r (l b)))), h.1, h.2⟩

theorem c5_intro (X0 X1 X2 X3 X4 : Tr) : c5 (node (node (node X0 (node (node X1 X0) (node X2 X2))) X2) (node (node X0 (node (node X1 X0) (node X2 X2))) X2)) (node (node (node X3 X3) (node (node X0 (node X3 X3)) (node X4 X4))) X4) := by
  simp [c5, l, r]

/-- rule 6:  (node X0 X0) * (node (node X1 (node (node (node X1 X0) X1) (node X2 X2))) X2)  ->  X1 -/
def c6 (a b : Tr) : Prop := a = (node (l a) (l a)) ∧ b = (node (node (l (l b)) (node (node (node (l (l b)) (l a)) (l (l b))) (node (l (r (r (l b)))) (l (r (r (l b))))))) (l (r (r (l b)))))

instance (a b : Tr) : Decidable (c6 a b) := by unfold c6; exact inferInstance

theorem c6_elim {a b : Tr} (h : c6 a b) : ∃ X0 X1 X2, a = (node X0 X0) ∧ b = (node (node X1 (node (node (node X1 X0) X1) (node X2 X2))) X2) :=
  ⟨(l a), (l (l b)), (l (r (r (l b)))), h.1, h.2⟩

theorem c6_intro (X0 X1 X2 : Tr) : c6 (node X0 X0) (node (node X1 (node (node (node X1 X0) X1) (node X2 X2))) X2) := by
  simp [c6, l, r]

def op (a b : Tr) : Tr := if c1 a b then (node (l (l (l b))) (l (l (l b)))) else if c2 a b then (node (l (l (l b))) (l (l (l b)))) else if c3 a b then (node (node (node (l (l (l (l a)))) (l (l (l (l a))))) (node (node (node (l (l (l (l a)))) (l (l (l (l a))))) (node (l (l (l (l a)))) (l (l (l (l a)))))) (node (l (r (r (l (l a))))) (l (r (r (l (l a)))))))) (l (r (r (l (l a)))))) else if c4 a b then (node (l (l (l b))) (l (l (l b)))) else if c5 a b then (node (l (l (l b))) (l (l (l b)))) else if c6 a b then (l (l b)) else node a b

theorem op_free {a b : Tr} (h1 : ¬ c1 a b) (h2 : ¬ c2 a b) (h3 : ¬ c3 a b) (h4 : ¬ c4 a b) (h5 : ¬ c5 a b) (h6 : ¬ c6 a b) : op a b = node a b := by
  simp [op, h1, h2, h3, h4, h5, h6]

theorem op_c1 {a b : Tr} (h1 : c1 a b) : op a b = (node (l (l (l b))) (l (l (l b)))) := by
  simp [op, h1]

theorem op_c2 {a b : Tr} (h1 : ¬ c1 a b) (h2 : c2 a b) : op a b = (node (l (l (l b))) (l (l (l b)))) := by
  simp [op, h1, h2]

theorem op_c3 {a b : Tr} (h1 : ¬ c1 a b) (h2 : ¬ c2 a b) (h3 : c3 a b) : op a b = (node (node (node (l (l (l (l a)))) (l (l (l (l a))))) (node (node (node (l (l (l (l a)))) (l (l (l (l a))))) (node (l (l (l (l a)))) (l (l (l (l a)))))) (node (l (r (r (l (l a))))) (l (r (r (l (l a)))))))) (l (r (r (l (l a)))))) := by
  simp [op, h1, h2, h3]

theorem op_c4 {a b : Tr} (h1 : ¬ c1 a b) (h2 : ¬ c2 a b) (h3 : ¬ c3 a b) (h4 : c4 a b) : op a b = (node (l (l (l b))) (l (l (l b)))) := by
  simp [op, h1, h2, h3, h4]

theorem op_c5 {a b : Tr} (h1 : ¬ c1 a b) (h2 : ¬ c2 a b) (h3 : ¬ c3 a b) (h4 : ¬ c4 a b) (h5 : c5 a b) : op a b = (node (l (l (l b))) (l (l (l b)))) := by
  simp [op, h1, h2, h3, h4, h5]

theorem op_c6 {a b : Tr} (h1 : ¬ c1 a b) (h2 : ¬ c2 a b) (h3 : ¬ c3 a b) (h4 : ¬ c4 a b) (h5 : ¬ c5 a b) (h6 : c6 a b) : op a b = (l (l b)) := by
  simp [op, h1, h2, h3, h4, h5, h6]

theorem law (v0 v1 v2 : Tr) : v0 = (op (op v1 v1) (op (op v0 (op (op (op v0 v1) v0) (op v2 v2))) v2)) := by
  have hn1 : ¬ c1 v1 v1 := by
    intro h
    obtain ⟨p1000, p1001, p1002, p1003, p1004, p1005, ea, eb⟩ := c1_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  have hn2 : ¬ c2 v1 v1 := by
    intro h
    obtain ⟨p1006, p1007, p1008, p1009, p1010, p1011, ea, eb⟩ := c2_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  have hn3 : ¬ c3 v1 v1 := by
    intro h
    obtain ⟨p1012, p1013, p1014, ea, eb⟩ := c3_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  have hn4 : ¬ c4 v1 v1 := by
    intro h
    obtain ⟨p1015, p1016, p1017, p1018, p1019, p1020, ea, eb⟩ := c4_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  have hn5 : ¬ c5 v1 v1 := by
    intro h
    obtain ⟨p1021, p1022, p1023, p1024, p1025, ea, eb⟩ := c5_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  have hn6 : ¬ c6 v1 v1 := by
    intro h
    obtain ⟨p1026, p1027, p1028, ea, eb⟩ := c6_elim h
    have s1 := congrArg sz ea
    have s2 := congrArg sz eb
    first
      | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
      | grind [sz]
  rw [op_free hn1 hn2 hn3 hn4 hn5 hn6]
  show v0 = (op (node v1 v1) (op (op v0 (op (op (op v0 v1) v0) (op v2 v2))) v2))
  by_cases hm7 : c1 v0 v1
  · obtain ⟨p1029, p1030, p1031, p1032, p1033, p1034, ea7, eb7⟩ := c1_elim hm7
    have e7_0 : (node (node (node (node (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node (node p1029 p1029) (node p1031 p1031))) p1031) (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node p1032 p1032))) p1032) (node (node (node (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node (node p1029 p1029) (node p1031 p1031))) p1031) (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node p1032 p1032))) p1032)) = v0 := by grind
    subst e7_0
    have e7_1 : (node (node (node p1033 p1033) (node (node (node (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node (node p1029 p1029) (node p1031 p1031))) p1031) (node p1033 p1033)) (node p1034 p1034))) p1034) = v1 := by grind
    subst e7_1
    rw [op_c1 hm7]
    show (node (node (node (node (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node (node p1029 p1029) (node p1031 p1031))) p1031) (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node p1032 p1032))) p1032) (node (node (node (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node (node p1029 p1029) (node p1031 p1031))) p1031) (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node p1032 p1032))) p1032)) = (op (node (node (node (node p1033 p1033) (node (node (node (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node (node p1029 p1029) (node p1031 p1031))) p1031) (node p1033 p1033)) (node p1034 p1034))) p1034) (node (node (node p1033 p1033) (node (node (node (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node (node p1029 p1029) (node p1031 p1031))) p1031) (node p1033 p1033)) (node p1034 p1034))) p1034)) (op (op (node (node (node (node (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node (node p1029 p1029) (node p1031 p1031))) p1031) (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node p1032 p1032))) p1032) (node (node (node (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node (node p1029 p1029) (node p1031 p1031))) p1031) (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node p1032 p1032))) p1032)) (op (op (node p1033 p1033) (node (node (node (node (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node (node p1029 p1029) (node p1031 p1031))) p1031) (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node p1032 p1032))) p1032) (node (node (node (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node (node p1029 p1029) (node p1031 p1031))) p1031) (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node p1032 p1032))) p1032))) (op v2 v2))) v2))
    have hn8 : ¬ c1 (node p1033 p1033) (node (node (node (node (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node (node p1029 p1029) (node p1031 p1031))) p1031) (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node p1032 p1032))) p1032) (node (node (node (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node (node p1029 p1029) (node p1031 p1031))) p1031) (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node p1032 p1032))) p1032)) := by
      intro h
      obtain ⟨p1041, p1042, p1043, p1044, p1045, p1046, ea, eb⟩ := c1_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    have hn9 : ¬ c2 (node p1033 p1033) (node (node (node (node (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node (node p1029 p1029) (node p1031 p1031))) p1031) (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node p1032 p1032))) p1032) (node (node (node (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node (node p1029 p1029) (node p1031 p1031))) p1031) (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node p1032 p1032))) p1032)) := by
      intro h
      obtain ⟨p1047, p1048, p1049, p1050, p1051, p1052, ea, eb⟩ := c2_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    have hn10 : ¬ c3 (node p1033 p1033) (node (node (node (node (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node (node p1029 p1029) (node p1031 p1031))) p1031) (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node p1032 p1032))) p1032) (node (node (node (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node (node p1029 p1029) (node p1031 p1031))) p1031) (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node p1032 p1032))) p1032)) := by
      intro h
      obtain ⟨p1053, p1054, p1055, ea, eb⟩ := c3_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    have hn11 : ¬ c4 (node p1033 p1033) (node (node (node (node (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node (node p1029 p1029) (node p1031 p1031))) p1031) (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node p1032 p1032))) p1032) (node (node (node (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node (node p1029 p1029) (node p1031 p1031))) p1031) (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node p1032 p1032))) p1032)) := by
      intro h
      obtain ⟨p1056, p1057, p1058, p1059, p1060, p1061, ea, eb⟩ := c4_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    have hn12 : ¬ c5 (node p1033 p1033) (node (node (node (node (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node (node p1029 p1029) (node p1031 p1031))) p1031) (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node p1032 p1032))) p1032) (node (node (node (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node (node p1029 p1029) (node p1031 p1031))) p1031) (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node p1032 p1032))) p1032)) := by
      intro h
      obtain ⟨p1062, p1063, p1064, p1065, p1066, ea, eb⟩ := c5_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    have hn13 : ¬ c6 (node p1033 p1033) (node (node (node (node (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node (node p1029 p1029) (node p1031 p1031))) p1031) (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node p1032 p1032))) p1032) (node (node (node (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node (node p1029 p1029) (node p1031 p1031))) p1031) (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node p1032 p1032))) p1032)) := by
      intro h
      obtain ⟨p1067, p1068, p1069, ea, eb⟩ := c6_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    rw [op_free hn8 hn9 hn10 hn11 hn12 hn13]
    show (node (node (node (node (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node (node p1029 p1029) (node p1031 p1031))) p1031) (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node p1032 p1032))) p1032) (node (node (node (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node (node p1029 p1029) (node p1031 p1031))) p1031) (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node p1032 p1032))) p1032)) = (op (node (node (node (node p1033 p1033) (node (node (node (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node (node p1029 p1029) (node p1031 p1031))) p1031) (node p1033 p1033)) (node p1034 p1034))) p1034) (node (node (node p1033 p1033) (node (node (node (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node (node p1029 p1029) (node p1031 p1031))) p1031) (node p1033 p1033)) (node p1034 p1034))) p1034)) (op (op (node (node (node (node (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node (node p1029 p1029) (node p1031 p1031))) p1031) (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node p1032 p1032))) p1032) (node (node (node (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node (node p1029 p1029) (node p1031 p1031))) p1031) (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node p1032 p1032))) p1032)) (op (node (node p1033 p1033) (node (node (node (node (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node (node p1029 p1029) (node p1031 p1031))) p1031) (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node p1032 p1032))) p1032) (node (node (node (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node (node p1029 p1029) (node p1031 p1031))) p1031) (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node p1032 p1032))) p1032))) (op v2 v2))) v2))
    have hn14 : ¬ c1 v2 v2 := by
      intro h
      obtain ⟨p1070, p1071, p1072, p1073, p1074, p1075, ea, eb⟩ := c1_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    have hn15 : ¬ c2 v2 v2 := by
      intro h
      obtain ⟨p1076, p1077, p1078, p1079, p1080, p1081, ea, eb⟩ := c2_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    have hn16 : ¬ c3 v2 v2 := by
      intro h
      obtain ⟨p1082, p1083, p1084, ea, eb⟩ := c3_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    have hn17 : ¬ c4 v2 v2 := by
      intro h
      obtain ⟨p1085, p1086, p1087, p1088, p1089, p1090, ea, eb⟩ := c4_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    have hn18 : ¬ c5 v2 v2 := by
      intro h
      obtain ⟨p1091, p1092, p1093, p1094, p1095, ea, eb⟩ := c5_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    have hn19 : ¬ c6 v2 v2 := by
      intro h
      obtain ⟨p1096, p1097, p1098, ea, eb⟩ := c6_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    rw [op_free hn14 hn15 hn16 hn17 hn18 hn19]
    show (node (node (node (node (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node (node p1029 p1029) (node p1031 p1031))) p1031) (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node p1032 p1032))) p1032) (node (node (node (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node (node p1029 p1029) (node p1031 p1031))) p1031) (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node p1032 p1032))) p1032)) = (op (node (node (node (node p1033 p1033) (node (node (node (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node (node p1029 p1029) (node p1031 p1031))) p1031) (node p1033 p1033)) (node p1034 p1034))) p1034) (node (node (node p1033 p1033) (node (node (node (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node (node p1029 p1029) (node p1031 p1031))) p1031) (node p1033 p1033)) (node p1034 p1034))) p1034)) (op (op (node (node (node (node (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node (node p1029 p1029) (node p1031 p1031))) p1031) (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node p1032 p1032))) p1032) (node (node (node (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node (node p1029 p1029) (node p1031 p1031))) p1031) (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node p1032 p1032))) p1032)) (op (node (node p1033 p1033) (node (node (node (node (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node (node p1029 p1029) (node p1031 p1031))) p1031) (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node p1032 p1032))) p1032) (node (node (node (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node (node p1029 p1029) (node p1031 p1031))) p1031) (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node p1032 p1032))) p1032))) (node v2 v2))) v2))
    have hn20 : ¬ c1 (node (node p1033 p1033) (node (node (node (node (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node (node p1029 p1029) (node p1031 p1031))) p1031) (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node p1032 p1032))) p1032) (node (node (node (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node (node p1029 p1029) (node p1031 p1031))) p1031) (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node p1032 p1032))) p1032))) (node v2 v2) := by
      intro h
      obtain ⟨p1099, p1100, p1101, p1102, p1103, p1104, ea, eb⟩ := c1_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    have hn21 : ¬ c2 (node (node p1033 p1033) (node (node (node (node (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node (node p1029 p1029) (node p1031 p1031))) p1031) (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node p1032 p1032))) p1032) (node (node (node (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node (node p1029 p1029) (node p1031 p1031))) p1031) (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node p1032 p1032))) p1032))) (node v2 v2) := by
      intro h
      obtain ⟨p1105, p1106, p1107, p1108, p1109, p1110, ea, eb⟩ := c2_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    have hn22 : ¬ c3 (node (node p1033 p1033) (node (node (node (node (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node (node p1029 p1029) (node p1031 p1031))) p1031) (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node p1032 p1032))) p1032) (node (node (node (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node (node p1029 p1029) (node p1031 p1031))) p1031) (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node p1032 p1032))) p1032))) (node v2 v2) := by
      intro h
      obtain ⟨p1111, p1112, p1113, ea, eb⟩ := c3_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    have hn23 : ¬ c4 (node (node p1033 p1033) (node (node (node (node (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node (node p1029 p1029) (node p1031 p1031))) p1031) (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node p1032 p1032))) p1032) (node (node (node (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node (node p1029 p1029) (node p1031 p1031))) p1031) (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node p1032 p1032))) p1032))) (node v2 v2) := by
      intro h
      obtain ⟨p1114, p1115, p1116, p1117, p1118, p1119, ea, eb⟩ := c4_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    have hn24 : ¬ c5 (node (node p1033 p1033) (node (node (node (node (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node (node p1029 p1029) (node p1031 p1031))) p1031) (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node p1032 p1032))) p1032) (node (node (node (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node (node p1029 p1029) (node p1031 p1031))) p1031) (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node p1032 p1032))) p1032))) (node v2 v2) := by
      intro h
      obtain ⟨p1120, p1121, p1122, p1123, p1124, ea, eb⟩ := c5_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    have hn25 : ¬ c6 (node (node p1033 p1033) (node (node (node (node (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node (node p1029 p1029) (node p1031 p1031))) p1031) (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node p1032 p1032))) p1032) (node (node (node (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node (node p1029 p1029) (node p1031 p1031))) p1031) (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node p1032 p1032))) p1032))) (node v2 v2) := by
      intro h
      obtain ⟨p1125, p1126, p1127, ea, eb⟩ := c6_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    rw [op_free hn20 hn21 hn22 hn23 hn24 hn25]
    show (node (node (node (node (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node (node p1029 p1029) (node p1031 p1031))) p1031) (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node p1032 p1032))) p1032) (node (node (node (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node (node p1029 p1029) (node p1031 p1031))) p1031) (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node p1032 p1032))) p1032)) = (op (node (node (node (node p1033 p1033) (node (node (node (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node (node p1029 p1029) (node p1031 p1031))) p1031) (node p1033 p1033)) (node p1034 p1034))) p1034) (node (node (node p1033 p1033) (node (node (node (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node (node p1029 p1029) (node p1031 p1031))) p1031) (node p1033 p1033)) (node p1034 p1034))) p1034)) (op (op (node (node (node (node (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node (node p1029 p1029) (node p1031 p1031))) p1031) (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node p1032 p1032))) p1032) (node (node (node (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node (node p1029 p1029) (node p1031 p1031))) p1031) (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node p1032 p1032))) p1032)) (node (node (node p1033 p1033) (node (node (node (node (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node (node p1029 p1029) (node p1031 p1031))) p1031) (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node p1032 p1032))) p1032) (node (node (node (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node (node p1029 p1029) (node p1031 p1031))) p1031) (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node p1032 p1032))) p1032))) (node v2 v2))) v2))
    have hn26 : ¬ c1 (node (node (node (node (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node (node p1029 p1029) (node p1031 p1031))) p1031) (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node p1032 p1032))) p1032) (node (node (node (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node (node p1029 p1029) (node p1031 p1031))) p1031) (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node p1032 p1032))) p1032)) (node (node (node p1033 p1033) (node (node (node (node (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node (node p1029 p1029) (node p1031 p1031))) p1031) (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node p1032 p1032))) p1032) (node (node (node (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node (node p1029 p1029) (node p1031 p1031))) p1031) (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node p1032 p1032))) p1032))) (node v2 v2)) := by
      intro h
      obtain ⟨p1128, p1129, p1130, p1131, p1132, p1133, ea, eb⟩ := c1_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    have hn27 : ¬ c2 (node (node (node (node (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node (node p1029 p1029) (node p1031 p1031))) p1031) (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node p1032 p1032))) p1032) (node (node (node (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node (node p1029 p1029) (node p1031 p1031))) p1031) (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node p1032 p1032))) p1032)) (node (node (node p1033 p1033) (node (node (node (node (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node (node p1029 p1029) (node p1031 p1031))) p1031) (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node p1032 p1032))) p1032) (node (node (node (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node (node p1029 p1029) (node p1031 p1031))) p1031) (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node p1032 p1032))) p1032))) (node v2 v2)) := by
      intro h
      obtain ⟨p1134, p1135, p1136, p1137, p1138, p1139, ea, eb⟩ := c2_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    have hn28 : ¬ c3 (node (node (node (node (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node (node p1029 p1029) (node p1031 p1031))) p1031) (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node p1032 p1032))) p1032) (node (node (node (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node (node p1029 p1029) (node p1031 p1031))) p1031) (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node p1032 p1032))) p1032)) (node (node (node p1033 p1033) (node (node (node (node (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node (node p1029 p1029) (node p1031 p1031))) p1031) (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node p1032 p1032))) p1032) (node (node (node (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node (node p1029 p1029) (node p1031 p1031))) p1031) (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node p1032 p1032))) p1032))) (node v2 v2)) := by
      intro h
      obtain ⟨p1140, p1141, p1142, ea, eb⟩ := c3_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    have hn29 : ¬ c4 (node (node (node (node (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node (node p1029 p1029) (node p1031 p1031))) p1031) (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node p1032 p1032))) p1032) (node (node (node (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node (node p1029 p1029) (node p1031 p1031))) p1031) (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node p1032 p1032))) p1032)) (node (node (node p1033 p1033) (node (node (node (node (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node (node p1029 p1029) (node p1031 p1031))) p1031) (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node p1032 p1032))) p1032) (node (node (node (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node (node p1029 p1029) (node p1031 p1031))) p1031) (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node p1032 p1032))) p1032))) (node v2 v2)) := by
      intro h
      obtain ⟨p1143, p1144, p1145, p1146, p1147, p1148, ea, eb⟩ := c4_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    have hn30 : ¬ c5 (node (node (node (node (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node (node p1029 p1029) (node p1031 p1031))) p1031) (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node p1032 p1032))) p1032) (node (node (node (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node (node p1029 p1029) (node p1031 p1031))) p1031) (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node p1032 p1032))) p1032)) (node (node (node p1033 p1033) (node (node (node (node (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node (node p1029 p1029) (node p1031 p1031))) p1031) (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node p1032 p1032))) p1032) (node (node (node (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node (node p1029 p1029) (node p1031 p1031))) p1031) (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node p1032 p1032))) p1032))) (node v2 v2)) := by
      intro h
      obtain ⟨p1149, p1150, p1151, p1152, p1153, ea, eb⟩ := c5_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    have hn31 : ¬ c6 (node (node (node (node (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node (node p1029 p1029) (node p1031 p1031))) p1031) (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node p1032 p1032))) p1032) (node (node (node (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node (node p1029 p1029) (node p1031 p1031))) p1031) (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node p1032 p1032))) p1032)) (node (node (node p1033 p1033) (node (node (node (node (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node (node p1029 p1029) (node p1031 p1031))) p1031) (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node p1032 p1032))) p1032) (node (node (node (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node (node p1029 p1029) (node p1031 p1031))) p1031) (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node p1032 p1032))) p1032))) (node v2 v2)) := by
      intro h
      obtain ⟨p1154, p1155, p1156, ea, eb⟩ := c6_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    rw [op_free hn26 hn27 hn28 hn29 hn30 hn31]
    show (node (node (node (node (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node (node p1029 p1029) (node p1031 p1031))) p1031) (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node p1032 p1032))) p1032) (node (node (node (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node (node p1029 p1029) (node p1031 p1031))) p1031) (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node p1032 p1032))) p1032)) = (op (node (node (node (node p1033 p1033) (node (node (node (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node (node p1029 p1029) (node p1031 p1031))) p1031) (node p1033 p1033)) (node p1034 p1034))) p1034) (node (node (node p1033 p1033) (node (node (node (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node (node p1029 p1029) (node p1031 p1031))) p1031) (node p1033 p1033)) (node p1034 p1034))) p1034)) (op (node (node (node (node (node (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node (node p1029 p1029) (node p1031 p1031))) p1031) (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node p1032 p1032))) p1032) (node (node (node (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node (node p1029 p1029) (node p1031 p1031))) p1031) (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node p1032 p1032))) p1032)) (node (node (node p1033 p1033) (node (node (node (node (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node (node p1029 p1029) (node p1031 p1031))) p1031) (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node p1032 p1032))) p1032) (node (node (node (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node (node p1029 p1029) (node p1031 p1031))) p1031) (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node p1032 p1032))) p1032))) (node v2 v2))) v2))
    have hn32 : ¬ c1 (node (node (node (node (node (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node (node p1029 p1029) (node p1031 p1031))) p1031) (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node p1032 p1032))) p1032) (node (node (node (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node (node p1029 p1029) (node p1031 p1031))) p1031) (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node p1032 p1032))) p1032)) (node (node (node p1033 p1033) (node (node (node (node (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node (node p1029 p1029) (node p1031 p1031))) p1031) (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node p1032 p1032))) p1032) (node (node (node (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node (node p1029 p1029) (node p1031 p1031))) p1031) (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node p1032 p1032))) p1032))) (node v2 v2))) v2 := by
      intro h
      obtain ⟨p1157, p1158, p1159, p1160, p1161, p1162, ea, eb⟩ := c1_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    have hn33 : ¬ c2 (node (node (node (node (node (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node (node p1029 p1029) (node p1031 p1031))) p1031) (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node p1032 p1032))) p1032) (node (node (node (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node (node p1029 p1029) (node p1031 p1031))) p1031) (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node p1032 p1032))) p1032)) (node (node (node p1033 p1033) (node (node (node (node (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node (node p1029 p1029) (node p1031 p1031))) p1031) (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node p1032 p1032))) p1032) (node (node (node (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node (node p1029 p1029) (node p1031 p1031))) p1031) (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node p1032 p1032))) p1032))) (node v2 v2))) v2 := by
      intro h
      obtain ⟨p1163, p1164, p1165, p1166, p1167, p1168, ea, eb⟩ := c2_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    have hn34 : ¬ c3 (node (node (node (node (node (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node (node p1029 p1029) (node p1031 p1031))) p1031) (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node p1032 p1032))) p1032) (node (node (node (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node (node p1029 p1029) (node p1031 p1031))) p1031) (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node p1032 p1032))) p1032)) (node (node (node p1033 p1033) (node (node (node (node (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node (node p1029 p1029) (node p1031 p1031))) p1031) (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node p1032 p1032))) p1032) (node (node (node (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node (node p1029 p1029) (node p1031 p1031))) p1031) (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node p1032 p1032))) p1032))) (node v2 v2))) v2 := by
      intro h
      obtain ⟨p1169, p1170, p1171, ea, eb⟩ := c3_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    have hn35 : ¬ c4 (node (node (node (node (node (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node (node p1029 p1029) (node p1031 p1031))) p1031) (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node p1032 p1032))) p1032) (node (node (node (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node (node p1029 p1029) (node p1031 p1031))) p1031) (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node p1032 p1032))) p1032)) (node (node (node p1033 p1033) (node (node (node (node (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node (node p1029 p1029) (node p1031 p1031))) p1031) (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node p1032 p1032))) p1032) (node (node (node (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node (node p1029 p1029) (node p1031 p1031))) p1031) (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node p1032 p1032))) p1032))) (node v2 v2))) v2 := by
      intro h
      obtain ⟨p1172, p1173, p1174, p1175, p1176, p1177, ea, eb⟩ := c4_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    have hn36 : ¬ c5 (node (node (node (node (node (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node (node p1029 p1029) (node p1031 p1031))) p1031) (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node p1032 p1032))) p1032) (node (node (node (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node (node p1029 p1029) (node p1031 p1031))) p1031) (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node p1032 p1032))) p1032)) (node (node (node p1033 p1033) (node (node (node (node (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node (node p1029 p1029) (node p1031 p1031))) p1031) (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node p1032 p1032))) p1032) (node (node (node (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node (node p1029 p1029) (node p1031 p1031))) p1031) (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node p1032 p1032))) p1032))) (node v2 v2))) v2 := by
      intro h
      obtain ⟨p1178, p1179, p1180, p1181, p1182, ea, eb⟩ := c5_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    have hn37 : ¬ c6 (node (node (node (node (node (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node (node p1029 p1029) (node p1031 p1031))) p1031) (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node p1032 p1032))) p1032) (node (node (node (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node (node p1029 p1029) (node p1031 p1031))) p1031) (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node p1032 p1032))) p1032)) (node (node (node p1033 p1033) (node (node (node (node (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node (node p1029 p1029) (node p1031 p1031))) p1031) (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node p1032 p1032))) p1032) (node (node (node (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node (node p1029 p1029) (node p1031 p1031))) p1031) (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node p1032 p1032))) p1032))) (node v2 v2))) v2 := by
      intro h
      obtain ⟨p1183, p1184, p1185, ea, eb⟩ := c6_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    rw [op_free hn32 hn33 hn34 hn35 hn36 hn37]
    show (node (node (node (node (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node (node p1029 p1029) (node p1031 p1031))) p1031) (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node p1032 p1032))) p1032) (node (node (node (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node (node p1029 p1029) (node p1031 p1031))) p1031) (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node p1032 p1032))) p1032)) = (op (node (node (node (node p1033 p1033) (node (node (node (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node (node p1029 p1029) (node p1031 p1031))) p1031) (node p1033 p1033)) (node p1034 p1034))) p1034) (node (node (node p1033 p1033) (node (node (node (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node (node p1029 p1029) (node p1031 p1031))) p1031) (node p1033 p1033)) (node p1034 p1034))) p1034)) (node (node (node (node (node (node (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node (node p1029 p1029) (node p1031 p1031))) p1031) (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node p1032 p1032))) p1032) (node (node (node (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node (node p1029 p1029) (node p1031 p1031))) p1031) (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node p1032 p1032))) p1032)) (node (node (node p1033 p1033) (node (node (node (node (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node (node p1029 p1029) (node p1031 p1031))) p1031) (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node p1032 p1032))) p1032) (node (node (node (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node (node p1029 p1029) (node p1031 p1031))) p1031) (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node p1032 p1032))) p1032))) (node v2 v2))) v2))
    have hn38 : ¬ c1 (node (node (node (node p1033 p1033) (node (node (node (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node (node p1029 p1029) (node p1031 p1031))) p1031) (node p1033 p1033)) (node p1034 p1034))) p1034) (node (node (node p1033 p1033) (node (node (node (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node (node p1029 p1029) (node p1031 p1031))) p1031) (node p1033 p1033)) (node p1034 p1034))) p1034)) (node (node (node (node (node (node (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node (node p1029 p1029) (node p1031 p1031))) p1031) (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node p1032 p1032))) p1032) (node (node (node (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node (node p1029 p1029) (node p1031 p1031))) p1031) (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node p1032 p1032))) p1032)) (node (node (node p1033 p1033) (node (node (node (node (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node (node p1029 p1029) (node p1031 p1031))) p1031) (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node p1032 p1032))) p1032) (node (node (node (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node (node p1029 p1029) (node p1031 p1031))) p1031) (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node p1032 p1032))) p1032))) (node v2 v2))) v2) := by
      intro h
      obtain ⟨p1186, p1187, p1188, p1189, p1190, p1191, ea, eb⟩ := c1_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    have hn39 : ¬ c2 (node (node (node (node p1033 p1033) (node (node (node (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node (node p1029 p1029) (node p1031 p1031))) p1031) (node p1033 p1033)) (node p1034 p1034))) p1034) (node (node (node p1033 p1033) (node (node (node (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node (node p1029 p1029) (node p1031 p1031))) p1031) (node p1033 p1033)) (node p1034 p1034))) p1034)) (node (node (node (node (node (node (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node (node p1029 p1029) (node p1031 p1031))) p1031) (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node p1032 p1032))) p1032) (node (node (node (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node (node p1029 p1029) (node p1031 p1031))) p1031) (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node p1032 p1032))) p1032)) (node (node (node p1033 p1033) (node (node (node (node (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node (node p1029 p1029) (node p1031 p1031))) p1031) (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node p1032 p1032))) p1032) (node (node (node (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node (node p1029 p1029) (node p1031 p1031))) p1031) (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node p1032 p1032))) p1032))) (node v2 v2))) v2) := by
      intro h
      obtain ⟨p1192, p1193, p1194, p1195, p1196, p1197, ea, eb⟩ := c2_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    have hn40 : ¬ c3 (node (node (node (node p1033 p1033) (node (node (node (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node (node p1029 p1029) (node p1031 p1031))) p1031) (node p1033 p1033)) (node p1034 p1034))) p1034) (node (node (node p1033 p1033) (node (node (node (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node (node p1029 p1029) (node p1031 p1031))) p1031) (node p1033 p1033)) (node p1034 p1034))) p1034)) (node (node (node (node (node (node (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node (node p1029 p1029) (node p1031 p1031))) p1031) (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node p1032 p1032))) p1032) (node (node (node (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node (node p1029 p1029) (node p1031 p1031))) p1031) (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node p1032 p1032))) p1032)) (node (node (node p1033 p1033) (node (node (node (node (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node (node p1029 p1029) (node p1031 p1031))) p1031) (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node p1032 p1032))) p1032) (node (node (node (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node (node p1029 p1029) (node p1031 p1031))) p1031) (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node p1032 p1032))) p1032))) (node v2 v2))) v2) := by
      intro h
      obtain ⟨p1198, p1199, p1200, ea, eb⟩ := c3_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    have hn41 : ¬ c4 (node (node (node (node p1033 p1033) (node (node (node (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node (node p1029 p1029) (node p1031 p1031))) p1031) (node p1033 p1033)) (node p1034 p1034))) p1034) (node (node (node p1033 p1033) (node (node (node (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node (node p1029 p1029) (node p1031 p1031))) p1031) (node p1033 p1033)) (node p1034 p1034))) p1034)) (node (node (node (node (node (node (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node (node p1029 p1029) (node p1031 p1031))) p1031) (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node p1032 p1032))) p1032) (node (node (node (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node (node p1029 p1029) (node p1031 p1031))) p1031) (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node p1032 p1032))) p1032)) (node (node (node p1033 p1033) (node (node (node (node (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node (node p1029 p1029) (node p1031 p1031))) p1031) (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node p1032 p1032))) p1032) (node (node (node (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node (node p1029 p1029) (node p1031 p1031))) p1031) (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node p1032 p1032))) p1032))) (node v2 v2))) v2) := by
      intro h
      obtain ⟨p1201, p1202, p1203, p1204, p1205, p1206, ea, eb⟩ := c4_elim h
      have s1 := congrArg sz ea
      have s2 := congrArg sz eb
      first
        | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
        | grind [sz]
    have hy42 : c5 (node (node (node (node p1033 p1033) (node (node (node (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node (node p1029 p1029) (node p1031 p1031))) p1031) (node p1033 p1033)) (node p1034 p1034))) p1034) (node (node (node p1033 p1033) (node (node (node (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node (node p1029 p1029) (node p1031 p1031))) p1031) (node p1033 p1033)) (node p1034 p1034))) p1034)) (node (node (node (node (node (node (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node (node p1029 p1029) (node p1031 p1031))) p1031) (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node p1032 p1032))) p1032) (node (node (node (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node (node p1029 p1029) (node p1031 p1031))) p1031) (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node p1032 p1032))) p1032)) (node (node (node p1033 p1033) (node (node (node (node (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node (node p1029 p1029) (node p1031 p1031))) p1031) (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node p1032 p1032))) p1032) (node (node (node (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node (node p1029 p1029) (node p1031 p1031))) p1031) (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node p1032 p1032))) p1032))) (node v2 v2))) v2) := c5_intro (node p1033 p1033) (node (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node (node p1029 p1029) (node p1031 p1031))) p1031) p1034 (node (node (node (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node (node p1029 p1029) (node p1031 p1031))) p1031) (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node p1032 p1032))) p1032) v2
    rw [op_c5 hn38 hn39 hn40 hn41 hy42]
    show (node (node (node (node (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node (node p1029 p1029) (node p1031 p1031))) p1031) (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node p1032 p1032))) p1032) (node (node (node (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node (node p1029 p1029) (node p1031 p1031))) p1031) (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node p1032 p1032))) p1032)) = (node (node (node (node (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node (node p1029 p1029) (node p1031 p1031))) p1031) (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node p1032 p1032))) p1032) (node (node (node (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node (node p1029 p1029) (node p1031 p1031))) p1031) (node (node (node (node p1029 p1029) (node (node (node p1029 p1029) (node p1029 p1029)) (node p1030 p1030))) p1030) (node p1032 p1032))) p1032))
    rfl
  · by_cases hm43 : c2 v0 v1
    · obtain ⟨p1212, p1213, p1214, p1215, p1216, p1217, ea43, eb43⟩ := c2_elim hm43
      have e43_0 : (node (node (node (node (node (node p1212 p1212) (node (node p1213 (node p1212 p1212)) (node p1214 p1214))) p1214) (node (node p1212 p1212) (node p1215 p1215))) p1215) (node (node (node (node (node p1212 p1212) (node (node p1213 (node p1212 p1212)) (node p1214 p1214))) p1214) (node (node p1212 p1212) (node p1215 p1215))) p1215)) = v0 := by grind
      subst e43_0
      have e43_1 : (node (node (node p1216 p1216) (node (node (node (node (node p1212 p1212) (node (node p1213 (node p1212 p1212)) (node p1214 p1214))) p1214) (node p1216 p1216)) (node p1217 p1217))) p1217) = v1 := by grind
      subst e43_1
      rw [op_c2 hm7 hm43]
      show (node (node (node (node (node (node p1212 p1212) (node (node p1213 (node p1212 p1212)) (node p1214 p1214))) p1214) (node (node p1212 p1212) (node p1215 p1215))) p1215) (node (node (node (node (node p1212 p1212) (node (node p1213 (node p1212 p1212)) (node p1214 p1214))) p1214) (node (node p1212 p1212) (node p1215 p1215))) p1215)) = (op (node (node (node (node p1216 p1216) (node (node (node (node (node p1212 p1212) (node (node p1213 (node p1212 p1212)) (node p1214 p1214))) p1214) (node p1216 p1216)) (node p1217 p1217))) p1217) (node (node (node p1216 p1216) (node (node (node (node (node p1212 p1212) (node (node p1213 (node p1212 p1212)) (node p1214 p1214))) p1214) (node p1216 p1216)) (node p1217 p1217))) p1217)) (op (op (node (node (node (node (node (node p1212 p1212) (node (node p1213 (node p1212 p1212)) (node p1214 p1214))) p1214) (node (node p1212 p1212) (node p1215 p1215))) p1215) (node (node (node (node (node p1212 p1212) (node (node p1213 (node p1212 p1212)) (node p1214 p1214))) p1214) (node (node p1212 p1212) (node p1215 p1215))) p1215)) (op (op (node p1216 p1216) (node (node (node (node (node (node p1212 p1212) (node (node p1213 (node p1212 p1212)) (node p1214 p1214))) p1214) (node (node p1212 p1212) (node p1215 p1215))) p1215) (node (node (node (node (node p1212 p1212) (node (node p1213 (node p1212 p1212)) (node p1214 p1214))) p1214) (node (node p1212 p1212) (node p1215 p1215))) p1215))) (op v2 v2))) v2))
      have hn44 : ¬ c1 (node p1216 p1216) (node (node (node (node (node (node p1212 p1212) (node (node p1213 (node p1212 p1212)) (node p1214 p1214))) p1214) (node (node p1212 p1212) (node p1215 p1215))) p1215) (node (node (node (node (node p1212 p1212) (node (node p1213 (node p1212 p1212)) (node p1214 p1214))) p1214) (node (node p1212 p1212) (node p1215 p1215))) p1215)) := by
        intro h
        obtain ⟨p1230, p1231, p1232, p1233, p1234, p1235, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn45 : ¬ c2 (node p1216 p1216) (node (node (node (node (node (node p1212 p1212) (node (node p1213 (node p1212 p1212)) (node p1214 p1214))) p1214) (node (node p1212 p1212) (node p1215 p1215))) p1215) (node (node (node (node (node p1212 p1212) (node (node p1213 (node p1212 p1212)) (node p1214 p1214))) p1214) (node (node p1212 p1212) (node p1215 p1215))) p1215)) := by
        intro h
        obtain ⟨p1236, p1237, p1238, p1239, p1240, p1241, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn46 : ¬ c3 (node p1216 p1216) (node (node (node (node (node (node p1212 p1212) (node (node p1213 (node p1212 p1212)) (node p1214 p1214))) p1214) (node (node p1212 p1212) (node p1215 p1215))) p1215) (node (node (node (node (node p1212 p1212) (node (node p1213 (node p1212 p1212)) (node p1214 p1214))) p1214) (node (node p1212 p1212) (node p1215 p1215))) p1215)) := by
        intro h
        obtain ⟨p1242, p1243, p1244, ea, eb⟩ := c3_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn47 : ¬ c4 (node p1216 p1216) (node (node (node (node (node (node p1212 p1212) (node (node p1213 (node p1212 p1212)) (node p1214 p1214))) p1214) (node (node p1212 p1212) (node p1215 p1215))) p1215) (node (node (node (node (node p1212 p1212) (node (node p1213 (node p1212 p1212)) (node p1214 p1214))) p1214) (node (node p1212 p1212) (node p1215 p1215))) p1215)) := by
        intro h
        obtain ⟨p1245, p1246, p1247, p1248, p1249, p1250, ea, eb⟩ := c4_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn48 : ¬ c5 (node p1216 p1216) (node (node (node (node (node (node p1212 p1212) (node (node p1213 (node p1212 p1212)) (node p1214 p1214))) p1214) (node (node p1212 p1212) (node p1215 p1215))) p1215) (node (node (node (node (node p1212 p1212) (node (node p1213 (node p1212 p1212)) (node p1214 p1214))) p1214) (node (node p1212 p1212) (node p1215 p1215))) p1215)) := by
        intro h
        obtain ⟨p1251, p1252, p1253, p1254, p1255, ea, eb⟩ := c5_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn49 : ¬ c6 (node p1216 p1216) (node (node (node (node (node (node p1212 p1212) (node (node p1213 (node p1212 p1212)) (node p1214 p1214))) p1214) (node (node p1212 p1212) (node p1215 p1215))) p1215) (node (node (node (node (node p1212 p1212) (node (node p1213 (node p1212 p1212)) (node p1214 p1214))) p1214) (node (node p1212 p1212) (node p1215 p1215))) p1215)) := by
        intro h
        obtain ⟨p1256, p1257, p1258, ea, eb⟩ := c6_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      rw [op_free hn44 hn45 hn46 hn47 hn48 hn49]
      show (node (node (node (node (node (node p1212 p1212) (node (node p1213 (node p1212 p1212)) (node p1214 p1214))) p1214) (node (node p1212 p1212) (node p1215 p1215))) p1215) (node (node (node (node (node p1212 p1212) (node (node p1213 (node p1212 p1212)) (node p1214 p1214))) p1214) (node (node p1212 p1212) (node p1215 p1215))) p1215)) = (op (node (node (node (node p1216 p1216) (node (node (node (node (node p1212 p1212) (node (node p1213 (node p1212 p1212)) (node p1214 p1214))) p1214) (node p1216 p1216)) (node p1217 p1217))) p1217) (node (node (node p1216 p1216) (node (node (node (node (node p1212 p1212) (node (node p1213 (node p1212 p1212)) (node p1214 p1214))) p1214) (node p1216 p1216)) (node p1217 p1217))) p1217)) (op (op (node (node (node (node (node (node p1212 p1212) (node (node p1213 (node p1212 p1212)) (node p1214 p1214))) p1214) (node (node p1212 p1212) (node p1215 p1215))) p1215) (node (node (node (node (node p1212 p1212) (node (node p1213 (node p1212 p1212)) (node p1214 p1214))) p1214) (node (node p1212 p1212) (node p1215 p1215))) p1215)) (op (node (node p1216 p1216) (node (node (node (node (node (node p1212 p1212) (node (node p1213 (node p1212 p1212)) (node p1214 p1214))) p1214) (node (node p1212 p1212) (node p1215 p1215))) p1215) (node (node (node (node (node p1212 p1212) (node (node p1213 (node p1212 p1212)) (node p1214 p1214))) p1214) (node (node p1212 p1212) (node p1215 p1215))) p1215))) (op v2 v2))) v2))
      have hn50 : ¬ c1 v2 v2 := by
        intro h
        obtain ⟨p1259, p1260, p1261, p1262, p1263, p1264, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn51 : ¬ c2 v2 v2 := by
        intro h
        obtain ⟨p1265, p1266, p1267, p1268, p1269, p1270, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn52 : ¬ c3 v2 v2 := by
        intro h
        obtain ⟨p1271, p1272, p1273, ea, eb⟩ := c3_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn53 : ¬ c4 v2 v2 := by
        intro h
        obtain ⟨p1274, p1275, p1276, p1277, p1278, p1279, ea, eb⟩ := c4_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn54 : ¬ c5 v2 v2 := by
        intro h
        obtain ⟨p1280, p1281, p1282, p1283, p1284, ea, eb⟩ := c5_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn55 : ¬ c6 v2 v2 := by
        intro h
        obtain ⟨p1285, p1286, p1287, ea, eb⟩ := c6_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      rw [op_free hn50 hn51 hn52 hn53 hn54 hn55]
      show (node (node (node (node (node (node p1212 p1212) (node (node p1213 (node p1212 p1212)) (node p1214 p1214))) p1214) (node (node p1212 p1212) (node p1215 p1215))) p1215) (node (node (node (node (node p1212 p1212) (node (node p1213 (node p1212 p1212)) (node p1214 p1214))) p1214) (node (node p1212 p1212) (node p1215 p1215))) p1215)) = (op (node (node (node (node p1216 p1216) (node (node (node (node (node p1212 p1212) (node (node p1213 (node p1212 p1212)) (node p1214 p1214))) p1214) (node p1216 p1216)) (node p1217 p1217))) p1217) (node (node (node p1216 p1216) (node (node (node (node (node p1212 p1212) (node (node p1213 (node p1212 p1212)) (node p1214 p1214))) p1214) (node p1216 p1216)) (node p1217 p1217))) p1217)) (op (op (node (node (node (node (node (node p1212 p1212) (node (node p1213 (node p1212 p1212)) (node p1214 p1214))) p1214) (node (node p1212 p1212) (node p1215 p1215))) p1215) (node (node (node (node (node p1212 p1212) (node (node p1213 (node p1212 p1212)) (node p1214 p1214))) p1214) (node (node p1212 p1212) (node p1215 p1215))) p1215)) (op (node (node p1216 p1216) (node (node (node (node (node (node p1212 p1212) (node (node p1213 (node p1212 p1212)) (node p1214 p1214))) p1214) (node (node p1212 p1212) (node p1215 p1215))) p1215) (node (node (node (node (node p1212 p1212) (node (node p1213 (node p1212 p1212)) (node p1214 p1214))) p1214) (node (node p1212 p1212) (node p1215 p1215))) p1215))) (node v2 v2))) v2))
      have hn56 : ¬ c1 (node (node p1216 p1216) (node (node (node (node (node (node p1212 p1212) (node (node p1213 (node p1212 p1212)) (node p1214 p1214))) p1214) (node (node p1212 p1212) (node p1215 p1215))) p1215) (node (node (node (node (node p1212 p1212) (node (node p1213 (node p1212 p1212)) (node p1214 p1214))) p1214) (node (node p1212 p1212) (node p1215 p1215))) p1215))) (node v2 v2) := by
        intro h
        obtain ⟨p1288, p1289, p1290, p1291, p1292, p1293, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn57 : ¬ c2 (node (node p1216 p1216) (node (node (node (node (node (node p1212 p1212) (node (node p1213 (node p1212 p1212)) (node p1214 p1214))) p1214) (node (node p1212 p1212) (node p1215 p1215))) p1215) (node (node (node (node (node p1212 p1212) (node (node p1213 (node p1212 p1212)) (node p1214 p1214))) p1214) (node (node p1212 p1212) (node p1215 p1215))) p1215))) (node v2 v2) := by
        intro h
        obtain ⟨p1294, p1295, p1296, p1297, p1298, p1299, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn58 : ¬ c3 (node (node p1216 p1216) (node (node (node (node (node (node p1212 p1212) (node (node p1213 (node p1212 p1212)) (node p1214 p1214))) p1214) (node (node p1212 p1212) (node p1215 p1215))) p1215) (node (node (node (node (node p1212 p1212) (node (node p1213 (node p1212 p1212)) (node p1214 p1214))) p1214) (node (node p1212 p1212) (node p1215 p1215))) p1215))) (node v2 v2) := by
        intro h
        obtain ⟨p1300, p1301, p1302, ea, eb⟩ := c3_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn59 : ¬ c4 (node (node p1216 p1216) (node (node (node (node (node (node p1212 p1212) (node (node p1213 (node p1212 p1212)) (node p1214 p1214))) p1214) (node (node p1212 p1212) (node p1215 p1215))) p1215) (node (node (node (node (node p1212 p1212) (node (node p1213 (node p1212 p1212)) (node p1214 p1214))) p1214) (node (node p1212 p1212) (node p1215 p1215))) p1215))) (node v2 v2) := by
        intro h
        obtain ⟨p1303, p1304, p1305, p1306, p1307, p1308, ea, eb⟩ := c4_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn60 : ¬ c5 (node (node p1216 p1216) (node (node (node (node (node (node p1212 p1212) (node (node p1213 (node p1212 p1212)) (node p1214 p1214))) p1214) (node (node p1212 p1212) (node p1215 p1215))) p1215) (node (node (node (node (node p1212 p1212) (node (node p1213 (node p1212 p1212)) (node p1214 p1214))) p1214) (node (node p1212 p1212) (node p1215 p1215))) p1215))) (node v2 v2) := by
        intro h
        obtain ⟨p1309, p1310, p1311, p1312, p1313, ea, eb⟩ := c5_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn61 : ¬ c6 (node (node p1216 p1216) (node (node (node (node (node (node p1212 p1212) (node (node p1213 (node p1212 p1212)) (node p1214 p1214))) p1214) (node (node p1212 p1212) (node p1215 p1215))) p1215) (node (node (node (node (node p1212 p1212) (node (node p1213 (node p1212 p1212)) (node p1214 p1214))) p1214) (node (node p1212 p1212) (node p1215 p1215))) p1215))) (node v2 v2) := by
        intro h
        obtain ⟨p1314, p1315, p1316, ea, eb⟩ := c6_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      rw [op_free hn56 hn57 hn58 hn59 hn60 hn61]
      show (node (node (node (node (node (node p1212 p1212) (node (node p1213 (node p1212 p1212)) (node p1214 p1214))) p1214) (node (node p1212 p1212) (node p1215 p1215))) p1215) (node (node (node (node (node p1212 p1212) (node (node p1213 (node p1212 p1212)) (node p1214 p1214))) p1214) (node (node p1212 p1212) (node p1215 p1215))) p1215)) = (op (node (node (node (node p1216 p1216) (node (node (node (node (node p1212 p1212) (node (node p1213 (node p1212 p1212)) (node p1214 p1214))) p1214) (node p1216 p1216)) (node p1217 p1217))) p1217) (node (node (node p1216 p1216) (node (node (node (node (node p1212 p1212) (node (node p1213 (node p1212 p1212)) (node p1214 p1214))) p1214) (node p1216 p1216)) (node p1217 p1217))) p1217)) (op (op (node (node (node (node (node (node p1212 p1212) (node (node p1213 (node p1212 p1212)) (node p1214 p1214))) p1214) (node (node p1212 p1212) (node p1215 p1215))) p1215) (node (node (node (node (node p1212 p1212) (node (node p1213 (node p1212 p1212)) (node p1214 p1214))) p1214) (node (node p1212 p1212) (node p1215 p1215))) p1215)) (node (node (node p1216 p1216) (node (node (node (node (node (node p1212 p1212) (node (node p1213 (node p1212 p1212)) (node p1214 p1214))) p1214) (node (node p1212 p1212) (node p1215 p1215))) p1215) (node (node (node (node (node p1212 p1212) (node (node p1213 (node p1212 p1212)) (node p1214 p1214))) p1214) (node (node p1212 p1212) (node p1215 p1215))) p1215))) (node v2 v2))) v2))
      have hn62 : ¬ c1 (node (node (node (node (node (node p1212 p1212) (node (node p1213 (node p1212 p1212)) (node p1214 p1214))) p1214) (node (node p1212 p1212) (node p1215 p1215))) p1215) (node (node (node (node (node p1212 p1212) (node (node p1213 (node p1212 p1212)) (node p1214 p1214))) p1214) (node (node p1212 p1212) (node p1215 p1215))) p1215)) (node (node (node p1216 p1216) (node (node (node (node (node (node p1212 p1212) (node (node p1213 (node p1212 p1212)) (node p1214 p1214))) p1214) (node (node p1212 p1212) (node p1215 p1215))) p1215) (node (node (node (node (node p1212 p1212) (node (node p1213 (node p1212 p1212)) (node p1214 p1214))) p1214) (node (node p1212 p1212) (node p1215 p1215))) p1215))) (node v2 v2)) := by
        intro h
        obtain ⟨p1317, p1318, p1319, p1320, p1321, p1322, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn63 : ¬ c2 (node (node (node (node (node (node p1212 p1212) (node (node p1213 (node p1212 p1212)) (node p1214 p1214))) p1214) (node (node p1212 p1212) (node p1215 p1215))) p1215) (node (node (node (node (node p1212 p1212) (node (node p1213 (node p1212 p1212)) (node p1214 p1214))) p1214) (node (node p1212 p1212) (node p1215 p1215))) p1215)) (node (node (node p1216 p1216) (node (node (node (node (node (node p1212 p1212) (node (node p1213 (node p1212 p1212)) (node p1214 p1214))) p1214) (node (node p1212 p1212) (node p1215 p1215))) p1215) (node (node (node (node (node p1212 p1212) (node (node p1213 (node p1212 p1212)) (node p1214 p1214))) p1214) (node (node p1212 p1212) (node p1215 p1215))) p1215))) (node v2 v2)) := by
        intro h
        obtain ⟨p1323, p1324, p1325, p1326, p1327, p1328, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn64 : ¬ c3 (node (node (node (node (node (node p1212 p1212) (node (node p1213 (node p1212 p1212)) (node p1214 p1214))) p1214) (node (node p1212 p1212) (node p1215 p1215))) p1215) (node (node (node (node (node p1212 p1212) (node (node p1213 (node p1212 p1212)) (node p1214 p1214))) p1214) (node (node p1212 p1212) (node p1215 p1215))) p1215)) (node (node (node p1216 p1216) (node (node (node (node (node (node p1212 p1212) (node (node p1213 (node p1212 p1212)) (node p1214 p1214))) p1214) (node (node p1212 p1212) (node p1215 p1215))) p1215) (node (node (node (node (node p1212 p1212) (node (node p1213 (node p1212 p1212)) (node p1214 p1214))) p1214) (node (node p1212 p1212) (node p1215 p1215))) p1215))) (node v2 v2)) := by
        intro h
        obtain ⟨p1329, p1330, p1331, ea, eb⟩ := c3_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn65 : ¬ c4 (node (node (node (node (node (node p1212 p1212) (node (node p1213 (node p1212 p1212)) (node p1214 p1214))) p1214) (node (node p1212 p1212) (node p1215 p1215))) p1215) (node (node (node (node (node p1212 p1212) (node (node p1213 (node p1212 p1212)) (node p1214 p1214))) p1214) (node (node p1212 p1212) (node p1215 p1215))) p1215)) (node (node (node p1216 p1216) (node (node (node (node (node (node p1212 p1212) (node (node p1213 (node p1212 p1212)) (node p1214 p1214))) p1214) (node (node p1212 p1212) (node p1215 p1215))) p1215) (node (node (node (node (node p1212 p1212) (node (node p1213 (node p1212 p1212)) (node p1214 p1214))) p1214) (node (node p1212 p1212) (node p1215 p1215))) p1215))) (node v2 v2)) := by
        intro h
        obtain ⟨p1332, p1333, p1334, p1335, p1336, p1337, ea, eb⟩ := c4_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn66 : ¬ c5 (node (node (node (node (node (node p1212 p1212) (node (node p1213 (node p1212 p1212)) (node p1214 p1214))) p1214) (node (node p1212 p1212) (node p1215 p1215))) p1215) (node (node (node (node (node p1212 p1212) (node (node p1213 (node p1212 p1212)) (node p1214 p1214))) p1214) (node (node p1212 p1212) (node p1215 p1215))) p1215)) (node (node (node p1216 p1216) (node (node (node (node (node (node p1212 p1212) (node (node p1213 (node p1212 p1212)) (node p1214 p1214))) p1214) (node (node p1212 p1212) (node p1215 p1215))) p1215) (node (node (node (node (node p1212 p1212) (node (node p1213 (node p1212 p1212)) (node p1214 p1214))) p1214) (node (node p1212 p1212) (node p1215 p1215))) p1215))) (node v2 v2)) := by
        intro h
        obtain ⟨p1338, p1339, p1340, p1341, p1342, ea, eb⟩ := c5_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn67 : ¬ c6 (node (node (node (node (node (node p1212 p1212) (node (node p1213 (node p1212 p1212)) (node p1214 p1214))) p1214) (node (node p1212 p1212) (node p1215 p1215))) p1215) (node (node (node (node (node p1212 p1212) (node (node p1213 (node p1212 p1212)) (node p1214 p1214))) p1214) (node (node p1212 p1212) (node p1215 p1215))) p1215)) (node (node (node p1216 p1216) (node (node (node (node (node (node p1212 p1212) (node (node p1213 (node p1212 p1212)) (node p1214 p1214))) p1214) (node (node p1212 p1212) (node p1215 p1215))) p1215) (node (node (node (node (node p1212 p1212) (node (node p1213 (node p1212 p1212)) (node p1214 p1214))) p1214) (node (node p1212 p1212) (node p1215 p1215))) p1215))) (node v2 v2)) := by
        intro h
        obtain ⟨p1343, p1344, p1345, ea, eb⟩ := c6_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      rw [op_free hn62 hn63 hn64 hn65 hn66 hn67]
      show (node (node (node (node (node (node p1212 p1212) (node (node p1213 (node p1212 p1212)) (node p1214 p1214))) p1214) (node (node p1212 p1212) (node p1215 p1215))) p1215) (node (node (node (node (node p1212 p1212) (node (node p1213 (node p1212 p1212)) (node p1214 p1214))) p1214) (node (node p1212 p1212) (node p1215 p1215))) p1215)) = (op (node (node (node (node p1216 p1216) (node (node (node (node (node p1212 p1212) (node (node p1213 (node p1212 p1212)) (node p1214 p1214))) p1214) (node p1216 p1216)) (node p1217 p1217))) p1217) (node (node (node p1216 p1216) (node (node (node (node (node p1212 p1212) (node (node p1213 (node p1212 p1212)) (node p1214 p1214))) p1214) (node p1216 p1216)) (node p1217 p1217))) p1217)) (op (node (node (node (node (node (node (node p1212 p1212) (node (node p1213 (node p1212 p1212)) (node p1214 p1214))) p1214) (node (node p1212 p1212) (node p1215 p1215))) p1215) (node (node (node (node (node p1212 p1212) (node (node p1213 (node p1212 p1212)) (node p1214 p1214))) p1214) (node (node p1212 p1212) (node p1215 p1215))) p1215)) (node (node (node p1216 p1216) (node (node (node (node (node (node p1212 p1212) (node (node p1213 (node p1212 p1212)) (node p1214 p1214))) p1214) (node (node p1212 p1212) (node p1215 p1215))) p1215) (node (node (node (node (node p1212 p1212) (node (node p1213 (node p1212 p1212)) (node p1214 p1214))) p1214) (node (node p1212 p1212) (node p1215 p1215))) p1215))) (node v2 v2))) v2))
      have hn68 : ¬ c1 (node (node (node (node (node (node (node p1212 p1212) (node (node p1213 (node p1212 p1212)) (node p1214 p1214))) p1214) (node (node p1212 p1212) (node p1215 p1215))) p1215) (node (node (node (node (node p1212 p1212) (node (node p1213 (node p1212 p1212)) (node p1214 p1214))) p1214) (node (node p1212 p1212) (node p1215 p1215))) p1215)) (node (node (node p1216 p1216) (node (node (node (node (node (node p1212 p1212) (node (node p1213 (node p1212 p1212)) (node p1214 p1214))) p1214) (node (node p1212 p1212) (node p1215 p1215))) p1215) (node (node (node (node (node p1212 p1212) (node (node p1213 (node p1212 p1212)) (node p1214 p1214))) p1214) (node (node p1212 p1212) (node p1215 p1215))) p1215))) (node v2 v2))) v2 := by
        intro h
        obtain ⟨p1346, p1347, p1348, p1349, p1350, p1351, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn69 : ¬ c2 (node (node (node (node (node (node (node p1212 p1212) (node (node p1213 (node p1212 p1212)) (node p1214 p1214))) p1214) (node (node p1212 p1212) (node p1215 p1215))) p1215) (node (node (node (node (node p1212 p1212) (node (node p1213 (node p1212 p1212)) (node p1214 p1214))) p1214) (node (node p1212 p1212) (node p1215 p1215))) p1215)) (node (node (node p1216 p1216) (node (node (node (node (node (node p1212 p1212) (node (node p1213 (node p1212 p1212)) (node p1214 p1214))) p1214) (node (node p1212 p1212) (node p1215 p1215))) p1215) (node (node (node (node (node p1212 p1212) (node (node p1213 (node p1212 p1212)) (node p1214 p1214))) p1214) (node (node p1212 p1212) (node p1215 p1215))) p1215))) (node v2 v2))) v2 := by
        intro h
        obtain ⟨p1352, p1353, p1354, p1355, p1356, p1357, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn70 : ¬ c3 (node (node (node (node (node (node (node p1212 p1212) (node (node p1213 (node p1212 p1212)) (node p1214 p1214))) p1214) (node (node p1212 p1212) (node p1215 p1215))) p1215) (node (node (node (node (node p1212 p1212) (node (node p1213 (node p1212 p1212)) (node p1214 p1214))) p1214) (node (node p1212 p1212) (node p1215 p1215))) p1215)) (node (node (node p1216 p1216) (node (node (node (node (node (node p1212 p1212) (node (node p1213 (node p1212 p1212)) (node p1214 p1214))) p1214) (node (node p1212 p1212) (node p1215 p1215))) p1215) (node (node (node (node (node p1212 p1212) (node (node p1213 (node p1212 p1212)) (node p1214 p1214))) p1214) (node (node p1212 p1212) (node p1215 p1215))) p1215))) (node v2 v2))) v2 := by
        intro h
        obtain ⟨p1358, p1359, p1360, ea, eb⟩ := c3_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn71 : ¬ c4 (node (node (node (node (node (node (node p1212 p1212) (node (node p1213 (node p1212 p1212)) (node p1214 p1214))) p1214) (node (node p1212 p1212) (node p1215 p1215))) p1215) (node (node (node (node (node p1212 p1212) (node (node p1213 (node p1212 p1212)) (node p1214 p1214))) p1214) (node (node p1212 p1212) (node p1215 p1215))) p1215)) (node (node (node p1216 p1216) (node (node (node (node (node (node p1212 p1212) (node (node p1213 (node p1212 p1212)) (node p1214 p1214))) p1214) (node (node p1212 p1212) (node p1215 p1215))) p1215) (node (node (node (node (node p1212 p1212) (node (node p1213 (node p1212 p1212)) (node p1214 p1214))) p1214) (node (node p1212 p1212) (node p1215 p1215))) p1215))) (node v2 v2))) v2 := by
        intro h
        obtain ⟨p1361, p1362, p1363, p1364, p1365, p1366, ea, eb⟩ := c4_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn72 : ¬ c5 (node (node (node (node (node (node (node p1212 p1212) (node (node p1213 (node p1212 p1212)) (node p1214 p1214))) p1214) (node (node p1212 p1212) (node p1215 p1215))) p1215) (node (node (node (node (node p1212 p1212) (node (node p1213 (node p1212 p1212)) (node p1214 p1214))) p1214) (node (node p1212 p1212) (node p1215 p1215))) p1215)) (node (node (node p1216 p1216) (node (node (node (node (node (node p1212 p1212) (node (node p1213 (node p1212 p1212)) (node p1214 p1214))) p1214) (node (node p1212 p1212) (node p1215 p1215))) p1215) (node (node (node (node (node p1212 p1212) (node (node p1213 (node p1212 p1212)) (node p1214 p1214))) p1214) (node (node p1212 p1212) (node p1215 p1215))) p1215))) (node v2 v2))) v2 := by
        intro h
        obtain ⟨p1367, p1368, p1369, p1370, p1371, ea, eb⟩ := c5_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn73 : ¬ c6 (node (node (node (node (node (node (node p1212 p1212) (node (node p1213 (node p1212 p1212)) (node p1214 p1214))) p1214) (node (node p1212 p1212) (node p1215 p1215))) p1215) (node (node (node (node (node p1212 p1212) (node (node p1213 (node p1212 p1212)) (node p1214 p1214))) p1214) (node (node p1212 p1212) (node p1215 p1215))) p1215)) (node (node (node p1216 p1216) (node (node (node (node (node (node p1212 p1212) (node (node p1213 (node p1212 p1212)) (node p1214 p1214))) p1214) (node (node p1212 p1212) (node p1215 p1215))) p1215) (node (node (node (node (node p1212 p1212) (node (node p1213 (node p1212 p1212)) (node p1214 p1214))) p1214) (node (node p1212 p1212) (node p1215 p1215))) p1215))) (node v2 v2))) v2 := by
        intro h
        obtain ⟨p1372, p1373, p1374, ea, eb⟩ := c6_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      rw [op_free hn68 hn69 hn70 hn71 hn72 hn73]
      show (node (node (node (node (node (node p1212 p1212) (node (node p1213 (node p1212 p1212)) (node p1214 p1214))) p1214) (node (node p1212 p1212) (node p1215 p1215))) p1215) (node (node (node (node (node p1212 p1212) (node (node p1213 (node p1212 p1212)) (node p1214 p1214))) p1214) (node (node p1212 p1212) (node p1215 p1215))) p1215)) = (op (node (node (node (node p1216 p1216) (node (node (node (node (node p1212 p1212) (node (node p1213 (node p1212 p1212)) (node p1214 p1214))) p1214) (node p1216 p1216)) (node p1217 p1217))) p1217) (node (node (node p1216 p1216) (node (node (node (node (node p1212 p1212) (node (node p1213 (node p1212 p1212)) (node p1214 p1214))) p1214) (node p1216 p1216)) (node p1217 p1217))) p1217)) (node (node (node (node (node (node (node (node p1212 p1212) (node (node p1213 (node p1212 p1212)) (node p1214 p1214))) p1214) (node (node p1212 p1212) (node p1215 p1215))) p1215) (node (node (node (node (node p1212 p1212) (node (node p1213 (node p1212 p1212)) (node p1214 p1214))) p1214) (node (node p1212 p1212) (node p1215 p1215))) p1215)) (node (node (node p1216 p1216) (node (node (node (node (node (node p1212 p1212) (node (node p1213 (node p1212 p1212)) (node p1214 p1214))) p1214) (node (node p1212 p1212) (node p1215 p1215))) p1215) (node (node (node (node (node p1212 p1212) (node (node p1213 (node p1212 p1212)) (node p1214 p1214))) p1214) (node (node p1212 p1212) (node p1215 p1215))) p1215))) (node v2 v2))) v2))
      have hn74 : ¬ c1 (node (node (node (node p1216 p1216) (node (node (node (node (node p1212 p1212) (node (node p1213 (node p1212 p1212)) (node p1214 p1214))) p1214) (node p1216 p1216)) (node p1217 p1217))) p1217) (node (node (node p1216 p1216) (node (node (node (node (node p1212 p1212) (node (node p1213 (node p1212 p1212)) (node p1214 p1214))) p1214) (node p1216 p1216)) (node p1217 p1217))) p1217)) (node (node (node (node (node (node (node (node p1212 p1212) (node (node p1213 (node p1212 p1212)) (node p1214 p1214))) p1214) (node (node p1212 p1212) (node p1215 p1215))) p1215) (node (node (node (node (node p1212 p1212) (node (node p1213 (node p1212 p1212)) (node p1214 p1214))) p1214) (node (node p1212 p1212) (node p1215 p1215))) p1215)) (node (node (node p1216 p1216) (node (node (node (node (node (node p1212 p1212) (node (node p1213 (node p1212 p1212)) (node p1214 p1214))) p1214) (node (node p1212 p1212) (node p1215 p1215))) p1215) (node (node (node (node (node p1212 p1212) (node (node p1213 (node p1212 p1212)) (node p1214 p1214))) p1214) (node (node p1212 p1212) (node p1215 p1215))) p1215))) (node v2 v2))) v2) := by
        intro h
        obtain ⟨p1375, p1376, p1377, p1378, p1379, p1380, ea, eb⟩ := c1_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn75 : ¬ c2 (node (node (node (node p1216 p1216) (node (node (node (node (node p1212 p1212) (node (node p1213 (node p1212 p1212)) (node p1214 p1214))) p1214) (node p1216 p1216)) (node p1217 p1217))) p1217) (node (node (node p1216 p1216) (node (node (node (node (node p1212 p1212) (node (node p1213 (node p1212 p1212)) (node p1214 p1214))) p1214) (node p1216 p1216)) (node p1217 p1217))) p1217)) (node (node (node (node (node (node (node (node p1212 p1212) (node (node p1213 (node p1212 p1212)) (node p1214 p1214))) p1214) (node (node p1212 p1212) (node p1215 p1215))) p1215) (node (node (node (node (node p1212 p1212) (node (node p1213 (node p1212 p1212)) (node p1214 p1214))) p1214) (node (node p1212 p1212) (node p1215 p1215))) p1215)) (node (node (node p1216 p1216) (node (node (node (node (node (node p1212 p1212) (node (node p1213 (node p1212 p1212)) (node p1214 p1214))) p1214) (node (node p1212 p1212) (node p1215 p1215))) p1215) (node (node (node (node (node p1212 p1212) (node (node p1213 (node p1212 p1212)) (node p1214 p1214))) p1214) (node (node p1212 p1212) (node p1215 p1215))) p1215))) (node v2 v2))) v2) := by
        intro h
        obtain ⟨p1381, p1382, p1383, p1384, p1385, p1386, ea, eb⟩ := c2_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn76 : ¬ c3 (node (node (node (node p1216 p1216) (node (node (node (node (node p1212 p1212) (node (node p1213 (node p1212 p1212)) (node p1214 p1214))) p1214) (node p1216 p1216)) (node p1217 p1217))) p1217) (node (node (node p1216 p1216) (node (node (node (node (node p1212 p1212) (node (node p1213 (node p1212 p1212)) (node p1214 p1214))) p1214) (node p1216 p1216)) (node p1217 p1217))) p1217)) (node (node (node (node (node (node (node (node p1212 p1212) (node (node p1213 (node p1212 p1212)) (node p1214 p1214))) p1214) (node (node p1212 p1212) (node p1215 p1215))) p1215) (node (node (node (node (node p1212 p1212) (node (node p1213 (node p1212 p1212)) (node p1214 p1214))) p1214) (node (node p1212 p1212) (node p1215 p1215))) p1215)) (node (node (node p1216 p1216) (node (node (node (node (node (node p1212 p1212) (node (node p1213 (node p1212 p1212)) (node p1214 p1214))) p1214) (node (node p1212 p1212) (node p1215 p1215))) p1215) (node (node (node (node (node p1212 p1212) (node (node p1213 (node p1212 p1212)) (node p1214 p1214))) p1214) (node (node p1212 p1212) (node p1215 p1215))) p1215))) (node v2 v2))) v2) := by
        intro h
        obtain ⟨p1387, p1388, p1389, ea, eb⟩ := c3_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hn77 : ¬ c4 (node (node (node (node p1216 p1216) (node (node (node (node (node p1212 p1212) (node (node p1213 (node p1212 p1212)) (node p1214 p1214))) p1214) (node p1216 p1216)) (node p1217 p1217))) p1217) (node (node (node p1216 p1216) (node (node (node (node (node p1212 p1212) (node (node p1213 (node p1212 p1212)) (node p1214 p1214))) p1214) (node p1216 p1216)) (node p1217 p1217))) p1217)) (node (node (node (node (node (node (node (node p1212 p1212) (node (node p1213 (node p1212 p1212)) (node p1214 p1214))) p1214) (node (node p1212 p1212) (node p1215 p1215))) p1215) (node (node (node (node (node p1212 p1212) (node (node p1213 (node p1212 p1212)) (node p1214 p1214))) p1214) (node (node p1212 p1212) (node p1215 p1215))) p1215)) (node (node (node p1216 p1216) (node (node (node (node (node (node p1212 p1212) (node (node p1213 (node p1212 p1212)) (node p1214 p1214))) p1214) (node (node p1212 p1212) (node p1215 p1215))) p1215) (node (node (node (node (node p1212 p1212) (node (node p1213 (node p1212 p1212)) (node p1214 p1214))) p1214) (node (node p1212 p1212) (node p1215 p1215))) p1215))) (node v2 v2))) v2) := by
        intro h
        obtain ⟨p1390, p1391, p1392, p1393, p1394, p1395, ea, eb⟩ := c4_elim h
        have s1 := congrArg sz ea
        have s2 := congrArg sz eb
        first
          | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
          | grind [sz]
      have hy78 : c5 (node (node (node (node p1216 p1216) (node (node (node (node (node p1212 p1212) (node (node p1213 (node p1212 p1212)) (node p1214 p1214))) p1214) (node p1216 p1216)) (node p1217 p1217))) p1217) (node (node (node p1216 p1216) (node (node (node (node (node p1212 p1212) (node (node p1213 (node p1212 p1212)) (node p1214 p1214))) p1214) (node p1216 p1216)) (node p1217 p1217))) p1217)) (node (node (node (node (node (node (node (node p1212 p1212) (node (node p1213 (node p1212 p1212)) (node p1214 p1214))) p1214) (node (node p1212 p1212) (node p1215 p1215))) p1215) (node (node (node (node (node p1212 p1212) (node (node p1213 (node p1212 p1212)) (node p1214 p1214))) p1214) (node (node p1212 p1212) (node p1215 p1215))) p1215)) (node (node (node p1216 p1216) (node (node (node (node (node (node p1212 p1212) (node (node p1213 (node p1212 p1212)) (node p1214 p1214))) p1214) (node (node p1212 p1212) (node p1215 p1215))) p1215) (node (node (node (node (node p1212 p1212) (node (node p1213 (node p1212 p1212)) (node p1214 p1214))) p1214) (node (node p1212 p1212) (node p1215 p1215))) p1215))) (node v2 v2))) v2) := c5_intro (node p1216 p1216) (node (node (node p1212 p1212) (node (node p1213 (node p1212 p1212)) (node p1214 p1214))) p1214) p1217 (node (node (node (node (node p1212 p1212) (node (node p1213 (node p1212 p1212)) (node p1214 p1214))) p1214) (node (node p1212 p1212) (node p1215 p1215))) p1215) v2
      rw [op_c5 hn74 hn75 hn76 hn77 hy78]
      show (node (node (node (node (node (node p1212 p1212) (node (node p1213 (node p1212 p1212)) (node p1214 p1214))) p1214) (node (node p1212 p1212) (node p1215 p1215))) p1215) (node (node (node (node (node p1212 p1212) (node (node p1213 (node p1212 p1212)) (node p1214 p1214))) p1214) (node (node p1212 p1212) (node p1215 p1215))) p1215)) = (node (node (node (node (node (node p1212 p1212) (node (node p1213 (node p1212 p1212)) (node p1214 p1214))) p1214) (node (node p1212 p1212) (node p1215 p1215))) p1215) (node (node (node (node (node p1212 p1212) (node (node p1213 (node p1212 p1212)) (node p1214 p1214))) p1214) (node (node p1212 p1212) (node p1215 p1215))) p1215))
      rfl
    · by_cases hm79 : c3 v0 v1
      · obtain ⟨p1401, p1402, p1403, ea79, eb79⟩ := c3_elim hm79
        have e79_0 : (node (node (node (node p1401 p1401) (node (node (node p1401 p1401) (node p1401 p1401)) (node p1402 p1402))) p1402) (node (node (node p1401 p1401) (node (node (node p1401 p1401) (node p1401 p1401)) (node p1402 p1402))) p1402)) = v0 := by grind
        subst e79_0
        have e79_1 : (node (node (node (node (node p1401 p1401) (node (node (node p1401 p1401) (node p1401 p1401)) (node p1402 p1402))) p1402) (node (node p1401 p1401) (node p1403 p1403))) p1403) = v1 := by grind
        subst e79_1
        rw [op_c3 hm7 hm43 hm79]
        show (node (node (node (node p1401 p1401) (node (node (node p1401 p1401) (node p1401 p1401)) (node p1402 p1402))) p1402) (node (node (node p1401 p1401) (node (node (node p1401 p1401) (node p1401 p1401)) (node p1402 p1402))) p1402)) = (op (node (node (node (node (node (node p1401 p1401) (node (node (node p1401 p1401) (node p1401 p1401)) (node p1402 p1402))) p1402) (node (node p1401 p1401) (node p1403 p1403))) p1403) (node (node (node (node (node p1401 p1401) (node (node (node p1401 p1401) (node p1401 p1401)) (node p1402 p1402))) p1402) (node (node p1401 p1401) (node p1403 p1403))) p1403)) (op (op (node (node (node (node p1401 p1401) (node (node (node p1401 p1401) (node p1401 p1401)) (node p1402 p1402))) p1402) (node (node (node p1401 p1401) (node (node (node p1401 p1401) (node p1401 p1401)) (node p1402 p1402))) p1402)) (op (op (node (node (node p1401 p1401) (node (node (node p1401 p1401) (node p1401 p1401)) (node p1402 p1402))) p1402) (node (node (node (node p1401 p1401) (node (node (node p1401 p1401) (node p1401 p1401)) (node p1402 p1402))) p1402) (node (node (node p1401 p1401) (node (node (node p1401 p1401) (node p1401 p1401)) (node p1402 p1402))) p1402))) (op v2 v2))) v2))
        have hn80 : ¬ c1 (node (node (node p1401 p1401) (node (node (node p1401 p1401) (node p1401 p1401)) (node p1402 p1402))) p1402) (node (node (node (node p1401 p1401) (node (node (node p1401 p1401) (node p1401 p1401)) (node p1402 p1402))) p1402) (node (node (node p1401 p1401) (node (node (node p1401 p1401) (node p1401 p1401)) (node p1402 p1402))) p1402)) := by
          intro h
          obtain ⟨p1419, p1420, p1421, p1422, p1423, p1424, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn81 : ¬ c2 (node (node (node p1401 p1401) (node (node (node p1401 p1401) (node p1401 p1401)) (node p1402 p1402))) p1402) (node (node (node (node p1401 p1401) (node (node (node p1401 p1401) (node p1401 p1401)) (node p1402 p1402))) p1402) (node (node (node p1401 p1401) (node (node (node p1401 p1401) (node p1401 p1401)) (node p1402 p1402))) p1402)) := by
          intro h
          obtain ⟨p1425, p1426, p1427, p1428, p1429, p1430, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn82 : ¬ c3 (node (node (node p1401 p1401) (node (node (node p1401 p1401) (node p1401 p1401)) (node p1402 p1402))) p1402) (node (node (node (node p1401 p1401) (node (node (node p1401 p1401) (node p1401 p1401)) (node p1402 p1402))) p1402) (node (node (node p1401 p1401) (node (node (node p1401 p1401) (node p1401 p1401)) (node p1402 p1402))) p1402)) := by
          intro h
          obtain ⟨p1431, p1432, p1433, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn83 : ¬ c4 (node (node (node p1401 p1401) (node (node (node p1401 p1401) (node p1401 p1401)) (node p1402 p1402))) p1402) (node (node (node (node p1401 p1401) (node (node (node p1401 p1401) (node p1401 p1401)) (node p1402 p1402))) p1402) (node (node (node p1401 p1401) (node (node (node p1401 p1401) (node p1401 p1401)) (node p1402 p1402))) p1402)) := by
          intro h
          obtain ⟨p1434, p1435, p1436, p1437, p1438, p1439, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn84 : ¬ c5 (node (node (node p1401 p1401) (node (node (node p1401 p1401) (node p1401 p1401)) (node p1402 p1402))) p1402) (node (node (node (node p1401 p1401) (node (node (node p1401 p1401) (node p1401 p1401)) (node p1402 p1402))) p1402) (node (node (node p1401 p1401) (node (node (node p1401 p1401) (node p1401 p1401)) (node p1402 p1402))) p1402)) := by
          intro h
          obtain ⟨p1440, p1441, p1442, p1443, p1444, ea, eb⟩ := c5_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn85 : ¬ c6 (node (node (node p1401 p1401) (node (node (node p1401 p1401) (node p1401 p1401)) (node p1402 p1402))) p1402) (node (node (node (node p1401 p1401) (node (node (node p1401 p1401) (node p1401 p1401)) (node p1402 p1402))) p1402) (node (node (node p1401 p1401) (node (node (node p1401 p1401) (node p1401 p1401)) (node p1402 p1402))) p1402)) := by
          intro h
          obtain ⟨p1445, p1446, p1447, ea, eb⟩ := c6_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn80 hn81 hn82 hn83 hn84 hn85]
        show (node (node (node (node p1401 p1401) (node (node (node p1401 p1401) (node p1401 p1401)) (node p1402 p1402))) p1402) (node (node (node p1401 p1401) (node (node (node p1401 p1401) (node p1401 p1401)) (node p1402 p1402))) p1402)) = (op (node (node (node (node (node (node p1401 p1401) (node (node (node p1401 p1401) (node p1401 p1401)) (node p1402 p1402))) p1402) (node (node p1401 p1401) (node p1403 p1403))) p1403) (node (node (node (node (node p1401 p1401) (node (node (node p1401 p1401) (node p1401 p1401)) (node p1402 p1402))) p1402) (node (node p1401 p1401) (node p1403 p1403))) p1403)) (op (op (node (node (node (node p1401 p1401) (node (node (node p1401 p1401) (node p1401 p1401)) (node p1402 p1402))) p1402) (node (node (node p1401 p1401) (node (node (node p1401 p1401) (node p1401 p1401)) (node p1402 p1402))) p1402)) (op (node (node (node (node p1401 p1401) (node (node (node p1401 p1401) (node p1401 p1401)) (node p1402 p1402))) p1402) (node (node (node (node p1401 p1401) (node (node (node p1401 p1401) (node p1401 p1401)) (node p1402 p1402))) p1402) (node (node (node p1401 p1401) (node (node (node p1401 p1401) (node p1401 p1401)) (node p1402 p1402))) p1402))) (op v2 v2))) v2))
        have hn86 : ¬ c1 v2 v2 := by
          intro h
          obtain ⟨p1448, p1449, p1450, p1451, p1452, p1453, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn87 : ¬ c2 v2 v2 := by
          intro h
          obtain ⟨p1454, p1455, p1456, p1457, p1458, p1459, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn88 : ¬ c3 v2 v2 := by
          intro h
          obtain ⟨p1460, p1461, p1462, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn89 : ¬ c4 v2 v2 := by
          intro h
          obtain ⟨p1463, p1464, p1465, p1466, p1467, p1468, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn90 : ¬ c5 v2 v2 := by
          intro h
          obtain ⟨p1469, p1470, p1471, p1472, p1473, ea, eb⟩ := c5_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn91 : ¬ c6 v2 v2 := by
          intro h
          obtain ⟨p1474, p1475, p1476, ea, eb⟩ := c6_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn86 hn87 hn88 hn89 hn90 hn91]
        show (node (node (node (node p1401 p1401) (node (node (node p1401 p1401) (node p1401 p1401)) (node p1402 p1402))) p1402) (node (node (node p1401 p1401) (node (node (node p1401 p1401) (node p1401 p1401)) (node p1402 p1402))) p1402)) = (op (node (node (node (node (node (node p1401 p1401) (node (node (node p1401 p1401) (node p1401 p1401)) (node p1402 p1402))) p1402) (node (node p1401 p1401) (node p1403 p1403))) p1403) (node (node (node (node (node p1401 p1401) (node (node (node p1401 p1401) (node p1401 p1401)) (node p1402 p1402))) p1402) (node (node p1401 p1401) (node p1403 p1403))) p1403)) (op (op (node (node (node (node p1401 p1401) (node (node (node p1401 p1401) (node p1401 p1401)) (node p1402 p1402))) p1402) (node (node (node p1401 p1401) (node (node (node p1401 p1401) (node p1401 p1401)) (node p1402 p1402))) p1402)) (op (node (node (node (node p1401 p1401) (node (node (node p1401 p1401) (node p1401 p1401)) (node p1402 p1402))) p1402) (node (node (node (node p1401 p1401) (node (node (node p1401 p1401) (node p1401 p1401)) (node p1402 p1402))) p1402) (node (node (node p1401 p1401) (node (node (node p1401 p1401) (node p1401 p1401)) (node p1402 p1402))) p1402))) (node v2 v2))) v2))
        have hn92 : ¬ c1 (node (node (node (node p1401 p1401) (node (node (node p1401 p1401) (node p1401 p1401)) (node p1402 p1402))) p1402) (node (node (node (node p1401 p1401) (node (node (node p1401 p1401) (node p1401 p1401)) (node p1402 p1402))) p1402) (node (node (node p1401 p1401) (node (node (node p1401 p1401) (node p1401 p1401)) (node p1402 p1402))) p1402))) (node v2 v2) := by
          intro h
          obtain ⟨p1477, p1478, p1479, p1480, p1481, p1482, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn93 : ¬ c2 (node (node (node (node p1401 p1401) (node (node (node p1401 p1401) (node p1401 p1401)) (node p1402 p1402))) p1402) (node (node (node (node p1401 p1401) (node (node (node p1401 p1401) (node p1401 p1401)) (node p1402 p1402))) p1402) (node (node (node p1401 p1401) (node (node (node p1401 p1401) (node p1401 p1401)) (node p1402 p1402))) p1402))) (node v2 v2) := by
          intro h
          obtain ⟨p1483, p1484, p1485, p1486, p1487, p1488, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn94 : ¬ c3 (node (node (node (node p1401 p1401) (node (node (node p1401 p1401) (node p1401 p1401)) (node p1402 p1402))) p1402) (node (node (node (node p1401 p1401) (node (node (node p1401 p1401) (node p1401 p1401)) (node p1402 p1402))) p1402) (node (node (node p1401 p1401) (node (node (node p1401 p1401) (node p1401 p1401)) (node p1402 p1402))) p1402))) (node v2 v2) := by
          intro h
          obtain ⟨p1489, p1490, p1491, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn95 : ¬ c4 (node (node (node (node p1401 p1401) (node (node (node p1401 p1401) (node p1401 p1401)) (node p1402 p1402))) p1402) (node (node (node (node p1401 p1401) (node (node (node p1401 p1401) (node p1401 p1401)) (node p1402 p1402))) p1402) (node (node (node p1401 p1401) (node (node (node p1401 p1401) (node p1401 p1401)) (node p1402 p1402))) p1402))) (node v2 v2) := by
          intro h
          obtain ⟨p1492, p1493, p1494, p1495, p1496, p1497, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn96 : ¬ c5 (node (node (node (node p1401 p1401) (node (node (node p1401 p1401) (node p1401 p1401)) (node p1402 p1402))) p1402) (node (node (node (node p1401 p1401) (node (node (node p1401 p1401) (node p1401 p1401)) (node p1402 p1402))) p1402) (node (node (node p1401 p1401) (node (node (node p1401 p1401) (node p1401 p1401)) (node p1402 p1402))) p1402))) (node v2 v2) := by
          intro h
          obtain ⟨p1498, p1499, p1500, p1501, p1502, ea, eb⟩ := c5_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn97 : ¬ c6 (node (node (node (node p1401 p1401) (node (node (node p1401 p1401) (node p1401 p1401)) (node p1402 p1402))) p1402) (node (node (node (node p1401 p1401) (node (node (node p1401 p1401) (node p1401 p1401)) (node p1402 p1402))) p1402) (node (node (node p1401 p1401) (node (node (node p1401 p1401) (node p1401 p1401)) (node p1402 p1402))) p1402))) (node v2 v2) := by
          intro h
          obtain ⟨p1503, p1504, p1505, ea, eb⟩ := c6_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn92 hn93 hn94 hn95 hn96 hn97]
        show (node (node (node (node p1401 p1401) (node (node (node p1401 p1401) (node p1401 p1401)) (node p1402 p1402))) p1402) (node (node (node p1401 p1401) (node (node (node p1401 p1401) (node p1401 p1401)) (node p1402 p1402))) p1402)) = (op (node (node (node (node (node (node p1401 p1401) (node (node (node p1401 p1401) (node p1401 p1401)) (node p1402 p1402))) p1402) (node (node p1401 p1401) (node p1403 p1403))) p1403) (node (node (node (node (node p1401 p1401) (node (node (node p1401 p1401) (node p1401 p1401)) (node p1402 p1402))) p1402) (node (node p1401 p1401) (node p1403 p1403))) p1403)) (op (op (node (node (node (node p1401 p1401) (node (node (node p1401 p1401) (node p1401 p1401)) (node p1402 p1402))) p1402) (node (node (node p1401 p1401) (node (node (node p1401 p1401) (node p1401 p1401)) (node p1402 p1402))) p1402)) (node (node (node (node (node p1401 p1401) (node (node (node p1401 p1401) (node p1401 p1401)) (node p1402 p1402))) p1402) (node (node (node (node p1401 p1401) (node (node (node p1401 p1401) (node p1401 p1401)) (node p1402 p1402))) p1402) (node (node (node p1401 p1401) (node (node (node p1401 p1401) (node p1401 p1401)) (node p1402 p1402))) p1402))) (node v2 v2))) v2))
        have hn98 : ¬ c1 (node (node (node (node p1401 p1401) (node (node (node p1401 p1401) (node p1401 p1401)) (node p1402 p1402))) p1402) (node (node (node p1401 p1401) (node (node (node p1401 p1401) (node p1401 p1401)) (node p1402 p1402))) p1402)) (node (node (node (node (node p1401 p1401) (node (node (node p1401 p1401) (node p1401 p1401)) (node p1402 p1402))) p1402) (node (node (node (node p1401 p1401) (node (node (node p1401 p1401) (node p1401 p1401)) (node p1402 p1402))) p1402) (node (node (node p1401 p1401) (node (node (node p1401 p1401) (node p1401 p1401)) (node p1402 p1402))) p1402))) (node v2 v2)) := by
          intro h
          obtain ⟨p1506, p1507, p1508, p1509, p1510, p1511, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn99 : ¬ c2 (node (node (node (node p1401 p1401) (node (node (node p1401 p1401) (node p1401 p1401)) (node p1402 p1402))) p1402) (node (node (node p1401 p1401) (node (node (node p1401 p1401) (node p1401 p1401)) (node p1402 p1402))) p1402)) (node (node (node (node (node p1401 p1401) (node (node (node p1401 p1401) (node p1401 p1401)) (node p1402 p1402))) p1402) (node (node (node (node p1401 p1401) (node (node (node p1401 p1401) (node p1401 p1401)) (node p1402 p1402))) p1402) (node (node (node p1401 p1401) (node (node (node p1401 p1401) (node p1401 p1401)) (node p1402 p1402))) p1402))) (node v2 v2)) := by
          intro h
          obtain ⟨p1512, p1513, p1514, p1515, p1516, p1517, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn100 : ¬ c3 (node (node (node (node p1401 p1401) (node (node (node p1401 p1401) (node p1401 p1401)) (node p1402 p1402))) p1402) (node (node (node p1401 p1401) (node (node (node p1401 p1401) (node p1401 p1401)) (node p1402 p1402))) p1402)) (node (node (node (node (node p1401 p1401) (node (node (node p1401 p1401) (node p1401 p1401)) (node p1402 p1402))) p1402) (node (node (node (node p1401 p1401) (node (node (node p1401 p1401) (node p1401 p1401)) (node p1402 p1402))) p1402) (node (node (node p1401 p1401) (node (node (node p1401 p1401) (node p1401 p1401)) (node p1402 p1402))) p1402))) (node v2 v2)) := by
          intro h
          obtain ⟨p1518, p1519, p1520, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn101 : ¬ c4 (node (node (node (node p1401 p1401) (node (node (node p1401 p1401) (node p1401 p1401)) (node p1402 p1402))) p1402) (node (node (node p1401 p1401) (node (node (node p1401 p1401) (node p1401 p1401)) (node p1402 p1402))) p1402)) (node (node (node (node (node p1401 p1401) (node (node (node p1401 p1401) (node p1401 p1401)) (node p1402 p1402))) p1402) (node (node (node (node p1401 p1401) (node (node (node p1401 p1401) (node p1401 p1401)) (node p1402 p1402))) p1402) (node (node (node p1401 p1401) (node (node (node p1401 p1401) (node p1401 p1401)) (node p1402 p1402))) p1402))) (node v2 v2)) := by
          intro h
          obtain ⟨p1521, p1522, p1523, p1524, p1525, p1526, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn102 : ¬ c5 (node (node (node (node p1401 p1401) (node (node (node p1401 p1401) (node p1401 p1401)) (node p1402 p1402))) p1402) (node (node (node p1401 p1401) (node (node (node p1401 p1401) (node p1401 p1401)) (node p1402 p1402))) p1402)) (node (node (node (node (node p1401 p1401) (node (node (node p1401 p1401) (node p1401 p1401)) (node p1402 p1402))) p1402) (node (node (node (node p1401 p1401) (node (node (node p1401 p1401) (node p1401 p1401)) (node p1402 p1402))) p1402) (node (node (node p1401 p1401) (node (node (node p1401 p1401) (node p1401 p1401)) (node p1402 p1402))) p1402))) (node v2 v2)) := by
          intro h
          obtain ⟨p1527, p1528, p1529, p1530, p1531, ea, eb⟩ := c5_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn103 : ¬ c6 (node (node (node (node p1401 p1401) (node (node (node p1401 p1401) (node p1401 p1401)) (node p1402 p1402))) p1402) (node (node (node p1401 p1401) (node (node (node p1401 p1401) (node p1401 p1401)) (node p1402 p1402))) p1402)) (node (node (node (node (node p1401 p1401) (node (node (node p1401 p1401) (node p1401 p1401)) (node p1402 p1402))) p1402) (node (node (node (node p1401 p1401) (node (node (node p1401 p1401) (node p1401 p1401)) (node p1402 p1402))) p1402) (node (node (node p1401 p1401) (node (node (node p1401 p1401) (node p1401 p1401)) (node p1402 p1402))) p1402))) (node v2 v2)) := by
          intro h
          obtain ⟨p1532, p1533, p1534, ea, eb⟩ := c6_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn98 hn99 hn100 hn101 hn102 hn103]
        show (node (node (node (node p1401 p1401) (node (node (node p1401 p1401) (node p1401 p1401)) (node p1402 p1402))) p1402) (node (node (node p1401 p1401) (node (node (node p1401 p1401) (node p1401 p1401)) (node p1402 p1402))) p1402)) = (op (node (node (node (node (node (node p1401 p1401) (node (node (node p1401 p1401) (node p1401 p1401)) (node p1402 p1402))) p1402) (node (node p1401 p1401) (node p1403 p1403))) p1403) (node (node (node (node (node p1401 p1401) (node (node (node p1401 p1401) (node p1401 p1401)) (node p1402 p1402))) p1402) (node (node p1401 p1401) (node p1403 p1403))) p1403)) (op (node (node (node (node (node p1401 p1401) (node (node (node p1401 p1401) (node p1401 p1401)) (node p1402 p1402))) p1402) (node (node (node p1401 p1401) (node (node (node p1401 p1401) (node p1401 p1401)) (node p1402 p1402))) p1402)) (node (node (node (node (node p1401 p1401) (node (node (node p1401 p1401) (node p1401 p1401)) (node p1402 p1402))) p1402) (node (node (node (node p1401 p1401) (node (node (node p1401 p1401) (node p1401 p1401)) (node p1402 p1402))) p1402) (node (node (node p1401 p1401) (node (node (node p1401 p1401) (node p1401 p1401)) (node p1402 p1402))) p1402))) (node v2 v2))) v2))
        have hn104 : ¬ c1 (node (node (node (node (node p1401 p1401) (node (node (node p1401 p1401) (node p1401 p1401)) (node p1402 p1402))) p1402) (node (node (node p1401 p1401) (node (node (node p1401 p1401) (node p1401 p1401)) (node p1402 p1402))) p1402)) (node (node (node (node (node p1401 p1401) (node (node (node p1401 p1401) (node p1401 p1401)) (node p1402 p1402))) p1402) (node (node (node (node p1401 p1401) (node (node (node p1401 p1401) (node p1401 p1401)) (node p1402 p1402))) p1402) (node (node (node p1401 p1401) (node (node (node p1401 p1401) (node p1401 p1401)) (node p1402 p1402))) p1402))) (node v2 v2))) v2 := by
          intro h
          obtain ⟨p1535, p1536, p1537, p1538, p1539, p1540, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn105 : ¬ c2 (node (node (node (node (node p1401 p1401) (node (node (node p1401 p1401) (node p1401 p1401)) (node p1402 p1402))) p1402) (node (node (node p1401 p1401) (node (node (node p1401 p1401) (node p1401 p1401)) (node p1402 p1402))) p1402)) (node (node (node (node (node p1401 p1401) (node (node (node p1401 p1401) (node p1401 p1401)) (node p1402 p1402))) p1402) (node (node (node (node p1401 p1401) (node (node (node p1401 p1401) (node p1401 p1401)) (node p1402 p1402))) p1402) (node (node (node p1401 p1401) (node (node (node p1401 p1401) (node p1401 p1401)) (node p1402 p1402))) p1402))) (node v2 v2))) v2 := by
          intro h
          obtain ⟨p1541, p1542, p1543, p1544, p1545, p1546, ea, eb⟩ := c2_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn106 : ¬ c3 (node (node (node (node (node p1401 p1401) (node (node (node p1401 p1401) (node p1401 p1401)) (node p1402 p1402))) p1402) (node (node (node p1401 p1401) (node (node (node p1401 p1401) (node p1401 p1401)) (node p1402 p1402))) p1402)) (node (node (node (node (node p1401 p1401) (node (node (node p1401 p1401) (node p1401 p1401)) (node p1402 p1402))) p1402) (node (node (node (node p1401 p1401) (node (node (node p1401 p1401) (node p1401 p1401)) (node p1402 p1402))) p1402) (node (node (node p1401 p1401) (node (node (node p1401 p1401) (node p1401 p1401)) (node p1402 p1402))) p1402))) (node v2 v2))) v2 := by
          intro h
          obtain ⟨p1547, p1548, p1549, ea, eb⟩ := c3_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn107 : ¬ c4 (node (node (node (node (node p1401 p1401) (node (node (node p1401 p1401) (node p1401 p1401)) (node p1402 p1402))) p1402) (node (node (node p1401 p1401) (node (node (node p1401 p1401) (node p1401 p1401)) (node p1402 p1402))) p1402)) (node (node (node (node (node p1401 p1401) (node (node (node p1401 p1401) (node p1401 p1401)) (node p1402 p1402))) p1402) (node (node (node (node p1401 p1401) (node (node (node p1401 p1401) (node p1401 p1401)) (node p1402 p1402))) p1402) (node (node (node p1401 p1401) (node (node (node p1401 p1401) (node p1401 p1401)) (node p1402 p1402))) p1402))) (node v2 v2))) v2 := by
          intro h
          obtain ⟨p1550, p1551, p1552, p1553, p1554, p1555, ea, eb⟩ := c4_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn108 : ¬ c5 (node (node (node (node (node p1401 p1401) (node (node (node p1401 p1401) (node p1401 p1401)) (node p1402 p1402))) p1402) (node (node (node p1401 p1401) (node (node (node p1401 p1401) (node p1401 p1401)) (node p1402 p1402))) p1402)) (node (node (node (node (node p1401 p1401) (node (node (node p1401 p1401) (node p1401 p1401)) (node p1402 p1402))) p1402) (node (node (node (node p1401 p1401) (node (node (node p1401 p1401) (node p1401 p1401)) (node p1402 p1402))) p1402) (node (node (node p1401 p1401) (node (node (node p1401 p1401) (node p1401 p1401)) (node p1402 p1402))) p1402))) (node v2 v2))) v2 := by
          intro h
          obtain ⟨p1556, p1557, p1558, p1559, p1560, ea, eb⟩ := c5_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hn109 : ¬ c6 (node (node (node (node (node p1401 p1401) (node (node (node p1401 p1401) (node p1401 p1401)) (node p1402 p1402))) p1402) (node (node (node p1401 p1401) (node (node (node p1401 p1401) (node p1401 p1401)) (node p1402 p1402))) p1402)) (node (node (node (node (node p1401 p1401) (node (node (node p1401 p1401) (node p1401 p1401)) (node p1402 p1402))) p1402) (node (node (node (node p1401 p1401) (node (node (node p1401 p1401) (node p1401 p1401)) (node p1402 p1402))) p1402) (node (node (node p1401 p1401) (node (node (node p1401 p1401) (node p1401 p1401)) (node p1402 p1402))) p1402))) (node v2 v2))) v2 := by
          intro h
          obtain ⟨p1561, p1562, p1563, ea, eb⟩ := c6_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        rw [op_free hn104 hn105 hn106 hn107 hn108 hn109]
        show (node (node (node (node p1401 p1401) (node (node (node p1401 p1401) (node p1401 p1401)) (node p1402 p1402))) p1402) (node (node (node p1401 p1401) (node (node (node p1401 p1401) (node p1401 p1401)) (node p1402 p1402))) p1402)) = (op (node (node (node (node (node (node p1401 p1401) (node (node (node p1401 p1401) (node p1401 p1401)) (node p1402 p1402))) p1402) (node (node p1401 p1401) (node p1403 p1403))) p1403) (node (node (node (node (node p1401 p1401) (node (node (node p1401 p1401) (node p1401 p1401)) (node p1402 p1402))) p1402) (node (node p1401 p1401) (node p1403 p1403))) p1403)) (node (node (node (node (node (node p1401 p1401) (node (node (node p1401 p1401) (node p1401 p1401)) (node p1402 p1402))) p1402) (node (node (node p1401 p1401) (node (node (node p1401 p1401) (node p1401 p1401)) (node p1402 p1402))) p1402)) (node (node (node (node (node p1401 p1401) (node (node (node p1401 p1401) (node p1401 p1401)) (node p1402 p1402))) p1402) (node (node (node (node p1401 p1401) (node (node (node p1401 p1401) (node p1401 p1401)) (node p1402 p1402))) p1402) (node (node (node p1401 p1401) (node (node (node p1401 p1401) (node p1401 p1401)) (node p1402 p1402))) p1402))) (node v2 v2))) v2))
        have hn110 : ¬ c1 (node (node (node (node (node (node p1401 p1401) (node (node (node p1401 p1401) (node p1401 p1401)) (node p1402 p1402))) p1402) (node (node p1401 p1401) (node p1403 p1403))) p1403) (node (node (node (node (node p1401 p1401) (node (node (node p1401 p1401) (node p1401 p1401)) (node p1402 p1402))) p1402) (node (node p1401 p1401) (node p1403 p1403))) p1403)) (node (node (node (node (node (node p1401 p1401) (node (node (node p1401 p1401) (node p1401 p1401)) (node p1402 p1402))) p1402) (node (node (node p1401 p1401) (node (node (node p1401 p1401) (node p1401 p1401)) (node p1402 p1402))) p1402)) (node (node (node (node (node p1401 p1401) (node (node (node p1401 p1401) (node p1401 p1401)) (node p1402 p1402))) p1402) (node (node (node (node p1401 p1401) (node (node (node p1401 p1401) (node p1401 p1401)) (node p1402 p1402))) p1402) (node (node (node p1401 p1401) (node (node (node p1401 p1401) (node p1401 p1401)) (node p1402 p1402))) p1402))) (node v2 v2))) v2) := by
          intro h
          obtain ⟨p1564, p1565, p1566, p1567, p1568, p1569, ea, eb⟩ := c1_elim h
          have s1 := congrArg sz ea
          have s2 := congrArg sz eb
          first
            | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
            | grind [sz]
        have hy111 : c2 (node (node (node (node (node (node p1401 p1401) (node (node (node p1401 p1401) (node p1401 p1401)) (node p1402 p1402))) p1402) (node (node p1401 p1401) (node p1403 p1403))) p1403) (node (node (node (node (node p1401 p1401) (node (node (node p1401 p1401) (node p1401 p1401)) (node p1402 p1402))) p1402) (node (node p1401 p1401) (node p1403 p1403))) p1403)) (node (node (node (node (node (node p1401 p1401) (node (node (node p1401 p1401) (node p1401 p1401)) (node p1402 p1402))) p1402) (node (node (node p1401 p1401) (node (node (node p1401 p1401) (node p1401 p1401)) (node p1402 p1402))) p1402)) (node (node (node (node (node p1401 p1401) (node (node (node p1401 p1401) (node p1401 p1401)) (node p1402 p1402))) p1402) (node (node (node (node p1401 p1401) (node (node (node p1401 p1401) (node p1401 p1401)) (node p1402 p1402))) p1402) (node (node (node p1401 p1401) (node (node (node p1401 p1401) (node p1401 p1401)) (node p1402 p1402))) p1402))) (node v2 v2))) v2) := c2_intro p1401 (node p1401 p1401) p1402 p1403 (node (node (node p1401 p1401) (node (node (node p1401 p1401) (node p1401 p1401)) (node p1402 p1402))) p1402) v2
        rw [op_c2 hn110 hy111]
        show (node (node (node (node p1401 p1401) (node (node (node p1401 p1401) (node p1401 p1401)) (node p1402 p1402))) p1402) (node (node (node p1401 p1401) (node (node (node p1401 p1401) (node p1401 p1401)) (node p1402 p1402))) p1402)) = (node (node (node (node p1401 p1401) (node (node (node p1401 p1401) (node p1401 p1401)) (node p1402 p1402))) p1402) (node (node (node p1401 p1401) (node (node (node p1401 p1401) (node p1401 p1401)) (node p1402 p1402))) p1402))
        rfl
      · by_cases hm112 : c4 v0 v1
        · obtain ⟨p1576, p1577, p1578, p1579, p1580, p1581, ea112, eb112⟩ := c4_elim hm112
          have e112_0 : (node (node (node (node (node p1576 (node (node (node p1576 p1577) p1576) (node p1578 p1578))) p1578) (node p1576 (node p1579 p1579))) p1579) (node (node (node (node p1576 (node (node (node p1576 p1577) p1576) (node p1578 p1578))) p1578) (node p1576 (node p1579 p1579))) p1579)) = v0 := by grind
          subst e112_0
          have e112_1 : (node (node (node p1580 p1580) (node (node (node (node p1576 (node (node (node p1576 p1577) p1576) (node p1578 p1578))) p1578) (node p1580 p1580)) (node p1581 p1581))) p1581) = v1 := by grind
          subst e112_1
          rw [op_c4 hm7 hm43 hm79 hm112]
          show (node (node (node (node (node p1576 (node (node (node p1576 p1577) p1576) (node p1578 p1578))) p1578) (node p1576 (node p1579 p1579))) p1579) (node (node (node (node p1576 (node (node (node p1576 p1577) p1576) (node p1578 p1578))) p1578) (node p1576 (node p1579 p1579))) p1579)) = (op (node (node (node (node p1580 p1580) (node (node (node (node p1576 (node (node (node p1576 p1577) p1576) (node p1578 p1578))) p1578) (node p1580 p1580)) (node p1581 p1581))) p1581) (node (node (node p1580 p1580) (node (node (node (node p1576 (node (node (node p1576 p1577) p1576) (node p1578 p1578))) p1578) (node p1580 p1580)) (node p1581 p1581))) p1581)) (op (op (node (node (node (node (node p1576 (node (node (node p1576 p1577) p1576) (node p1578 p1578))) p1578) (node p1576 (node p1579 p1579))) p1579) (node (node (node (node p1576 (node (node (node p1576 p1577) p1576) (node p1578 p1578))) p1578) (node p1576 (node p1579 p1579))) p1579)) (op (op (node p1580 p1580) (node (node (node (node (node p1576 (node (node (node p1576 p1577) p1576) (node p1578 p1578))) p1578) (node p1576 (node p1579 p1579))) p1579) (node (node (node (node p1576 (node (node (node p1576 p1577) p1576) (node p1578 p1578))) p1578) (node p1576 (node p1579 p1579))) p1579))) (op v2 v2))) v2))
          have hn113 : ¬ c1 (node p1580 p1580) (node (node (node (node (node p1576 (node (node (node p1576 p1577) p1576) (node p1578 p1578))) p1578) (node p1576 (node p1579 p1579))) p1579) (node (node (node (node p1576 (node (node (node p1576 p1577) p1576) (node p1578 p1578))) p1578) (node p1576 (node p1579 p1579))) p1579)) := by
            intro h
            obtain ⟨p1603, p1604, p1605, p1606, p1607, p1608, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn114 : ¬ c2 (node p1580 p1580) (node (node (node (node (node p1576 (node (node (node p1576 p1577) p1576) (node p1578 p1578))) p1578) (node p1576 (node p1579 p1579))) p1579) (node (node (node (node p1576 (node (node (node p1576 p1577) p1576) (node p1578 p1578))) p1578) (node p1576 (node p1579 p1579))) p1579)) := by
            intro h
            obtain ⟨p1609, p1610, p1611, p1612, p1613, p1614, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn115 : ¬ c3 (node p1580 p1580) (node (node (node (node (node p1576 (node (node (node p1576 p1577) p1576) (node p1578 p1578))) p1578) (node p1576 (node p1579 p1579))) p1579) (node (node (node (node p1576 (node (node (node p1576 p1577) p1576) (node p1578 p1578))) p1578) (node p1576 (node p1579 p1579))) p1579)) := by
            intro h
            obtain ⟨p1615, p1616, p1617, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn116 : ¬ c4 (node p1580 p1580) (node (node (node (node (node p1576 (node (node (node p1576 p1577) p1576) (node p1578 p1578))) p1578) (node p1576 (node p1579 p1579))) p1579) (node (node (node (node p1576 (node (node (node p1576 p1577) p1576) (node p1578 p1578))) p1578) (node p1576 (node p1579 p1579))) p1579)) := by
            intro h
            obtain ⟨p1618, p1619, p1620, p1621, p1622, p1623, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn117 : ¬ c5 (node p1580 p1580) (node (node (node (node (node p1576 (node (node (node p1576 p1577) p1576) (node p1578 p1578))) p1578) (node p1576 (node p1579 p1579))) p1579) (node (node (node (node p1576 (node (node (node p1576 p1577) p1576) (node p1578 p1578))) p1578) (node p1576 (node p1579 p1579))) p1579)) := by
            intro h
            obtain ⟨p1624, p1625, p1626, p1627, p1628, ea, eb⟩ := c5_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn118 : ¬ c6 (node p1580 p1580) (node (node (node (node (node p1576 (node (node (node p1576 p1577) p1576) (node p1578 p1578))) p1578) (node p1576 (node p1579 p1579))) p1579) (node (node (node (node p1576 (node (node (node p1576 p1577) p1576) (node p1578 p1578))) p1578) (node p1576 (node p1579 p1579))) p1579)) := by
            intro h
            obtain ⟨p1629, p1630, p1631, ea, eb⟩ := c6_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn113 hn114 hn115 hn116 hn117 hn118]
          show (node (node (node (node (node p1576 (node (node (node p1576 p1577) p1576) (node p1578 p1578))) p1578) (node p1576 (node p1579 p1579))) p1579) (node (node (node (node p1576 (node (node (node p1576 p1577) p1576) (node p1578 p1578))) p1578) (node p1576 (node p1579 p1579))) p1579)) = (op (node (node (node (node p1580 p1580) (node (node (node (node p1576 (node (node (node p1576 p1577) p1576) (node p1578 p1578))) p1578) (node p1580 p1580)) (node p1581 p1581))) p1581) (node (node (node p1580 p1580) (node (node (node (node p1576 (node (node (node p1576 p1577) p1576) (node p1578 p1578))) p1578) (node p1580 p1580)) (node p1581 p1581))) p1581)) (op (op (node (node (node (node (node p1576 (node (node (node p1576 p1577) p1576) (node p1578 p1578))) p1578) (node p1576 (node p1579 p1579))) p1579) (node (node (node (node p1576 (node (node (node p1576 p1577) p1576) (node p1578 p1578))) p1578) (node p1576 (node p1579 p1579))) p1579)) (op (node (node p1580 p1580) (node (node (node (node (node p1576 (node (node (node p1576 p1577) p1576) (node p1578 p1578))) p1578) (node p1576 (node p1579 p1579))) p1579) (node (node (node (node p1576 (node (node (node p1576 p1577) p1576) (node p1578 p1578))) p1578) (node p1576 (node p1579 p1579))) p1579))) (op v2 v2))) v2))
          have hn119 : ¬ c1 v2 v2 := by
            intro h
            obtain ⟨p1632, p1633, p1634, p1635, p1636, p1637, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn120 : ¬ c2 v2 v2 := by
            intro h
            obtain ⟨p1638, p1639, p1640, p1641, p1642, p1643, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn121 : ¬ c3 v2 v2 := by
            intro h
            obtain ⟨p1644, p1645, p1646, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn122 : ¬ c4 v2 v2 := by
            intro h
            obtain ⟨p1647, p1648, p1649, p1650, p1651, p1652, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn123 : ¬ c5 v2 v2 := by
            intro h
            obtain ⟨p1653, p1654, p1655, p1656, p1657, ea, eb⟩ := c5_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn124 : ¬ c6 v2 v2 := by
            intro h
            obtain ⟨p1658, p1659, p1660, ea, eb⟩ := c6_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn119 hn120 hn121 hn122 hn123 hn124]
          show (node (node (node (node (node p1576 (node (node (node p1576 p1577) p1576) (node p1578 p1578))) p1578) (node p1576 (node p1579 p1579))) p1579) (node (node (node (node p1576 (node (node (node p1576 p1577) p1576) (node p1578 p1578))) p1578) (node p1576 (node p1579 p1579))) p1579)) = (op (node (node (node (node p1580 p1580) (node (node (node (node p1576 (node (node (node p1576 p1577) p1576) (node p1578 p1578))) p1578) (node p1580 p1580)) (node p1581 p1581))) p1581) (node (node (node p1580 p1580) (node (node (node (node p1576 (node (node (node p1576 p1577) p1576) (node p1578 p1578))) p1578) (node p1580 p1580)) (node p1581 p1581))) p1581)) (op (op (node (node (node (node (node p1576 (node (node (node p1576 p1577) p1576) (node p1578 p1578))) p1578) (node p1576 (node p1579 p1579))) p1579) (node (node (node (node p1576 (node (node (node p1576 p1577) p1576) (node p1578 p1578))) p1578) (node p1576 (node p1579 p1579))) p1579)) (op (node (node p1580 p1580) (node (node (node (node (node p1576 (node (node (node p1576 p1577) p1576) (node p1578 p1578))) p1578) (node p1576 (node p1579 p1579))) p1579) (node (node (node (node p1576 (node (node (node p1576 p1577) p1576) (node p1578 p1578))) p1578) (node p1576 (node p1579 p1579))) p1579))) (node v2 v2))) v2))
          have hn125 : ¬ c1 (node (node p1580 p1580) (node (node (node (node (node p1576 (node (node (node p1576 p1577) p1576) (node p1578 p1578))) p1578) (node p1576 (node p1579 p1579))) p1579) (node (node (node (node p1576 (node (node (node p1576 p1577) p1576) (node p1578 p1578))) p1578) (node p1576 (node p1579 p1579))) p1579))) (node v2 v2) := by
            intro h
            obtain ⟨p1661, p1662, p1663, p1664, p1665, p1666, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn126 : ¬ c2 (node (node p1580 p1580) (node (node (node (node (node p1576 (node (node (node p1576 p1577) p1576) (node p1578 p1578))) p1578) (node p1576 (node p1579 p1579))) p1579) (node (node (node (node p1576 (node (node (node p1576 p1577) p1576) (node p1578 p1578))) p1578) (node p1576 (node p1579 p1579))) p1579))) (node v2 v2) := by
            intro h
            obtain ⟨p1667, p1668, p1669, p1670, p1671, p1672, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn127 : ¬ c3 (node (node p1580 p1580) (node (node (node (node (node p1576 (node (node (node p1576 p1577) p1576) (node p1578 p1578))) p1578) (node p1576 (node p1579 p1579))) p1579) (node (node (node (node p1576 (node (node (node p1576 p1577) p1576) (node p1578 p1578))) p1578) (node p1576 (node p1579 p1579))) p1579))) (node v2 v2) := by
            intro h
            obtain ⟨p1673, p1674, p1675, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn128 : ¬ c4 (node (node p1580 p1580) (node (node (node (node (node p1576 (node (node (node p1576 p1577) p1576) (node p1578 p1578))) p1578) (node p1576 (node p1579 p1579))) p1579) (node (node (node (node p1576 (node (node (node p1576 p1577) p1576) (node p1578 p1578))) p1578) (node p1576 (node p1579 p1579))) p1579))) (node v2 v2) := by
            intro h
            obtain ⟨p1676, p1677, p1678, p1679, p1680, p1681, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn129 : ¬ c5 (node (node p1580 p1580) (node (node (node (node (node p1576 (node (node (node p1576 p1577) p1576) (node p1578 p1578))) p1578) (node p1576 (node p1579 p1579))) p1579) (node (node (node (node p1576 (node (node (node p1576 p1577) p1576) (node p1578 p1578))) p1578) (node p1576 (node p1579 p1579))) p1579))) (node v2 v2) := by
            intro h
            obtain ⟨p1682, p1683, p1684, p1685, p1686, ea, eb⟩ := c5_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn130 : ¬ c6 (node (node p1580 p1580) (node (node (node (node (node p1576 (node (node (node p1576 p1577) p1576) (node p1578 p1578))) p1578) (node p1576 (node p1579 p1579))) p1579) (node (node (node (node p1576 (node (node (node p1576 p1577) p1576) (node p1578 p1578))) p1578) (node p1576 (node p1579 p1579))) p1579))) (node v2 v2) := by
            intro h
            obtain ⟨p1687, p1688, p1689, ea, eb⟩ := c6_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn125 hn126 hn127 hn128 hn129 hn130]
          show (node (node (node (node (node p1576 (node (node (node p1576 p1577) p1576) (node p1578 p1578))) p1578) (node p1576 (node p1579 p1579))) p1579) (node (node (node (node p1576 (node (node (node p1576 p1577) p1576) (node p1578 p1578))) p1578) (node p1576 (node p1579 p1579))) p1579)) = (op (node (node (node (node p1580 p1580) (node (node (node (node p1576 (node (node (node p1576 p1577) p1576) (node p1578 p1578))) p1578) (node p1580 p1580)) (node p1581 p1581))) p1581) (node (node (node p1580 p1580) (node (node (node (node p1576 (node (node (node p1576 p1577) p1576) (node p1578 p1578))) p1578) (node p1580 p1580)) (node p1581 p1581))) p1581)) (op (op (node (node (node (node (node p1576 (node (node (node p1576 p1577) p1576) (node p1578 p1578))) p1578) (node p1576 (node p1579 p1579))) p1579) (node (node (node (node p1576 (node (node (node p1576 p1577) p1576) (node p1578 p1578))) p1578) (node p1576 (node p1579 p1579))) p1579)) (node (node (node p1580 p1580) (node (node (node (node (node p1576 (node (node (node p1576 p1577) p1576) (node p1578 p1578))) p1578) (node p1576 (node p1579 p1579))) p1579) (node (node (node (node p1576 (node (node (node p1576 p1577) p1576) (node p1578 p1578))) p1578) (node p1576 (node p1579 p1579))) p1579))) (node v2 v2))) v2))
          have hn131 : ¬ c1 (node (node (node (node (node p1576 (node (node (node p1576 p1577) p1576) (node p1578 p1578))) p1578) (node p1576 (node p1579 p1579))) p1579) (node (node (node (node p1576 (node (node (node p1576 p1577) p1576) (node p1578 p1578))) p1578) (node p1576 (node p1579 p1579))) p1579)) (node (node (node p1580 p1580) (node (node (node (node (node p1576 (node (node (node p1576 p1577) p1576) (node p1578 p1578))) p1578) (node p1576 (node p1579 p1579))) p1579) (node (node (node (node p1576 (node (node (node p1576 p1577) p1576) (node p1578 p1578))) p1578) (node p1576 (node p1579 p1579))) p1579))) (node v2 v2)) := by
            intro h
            obtain ⟨p1690, p1691, p1692, p1693, p1694, p1695, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn132 : ¬ c2 (node (node (node (node (node p1576 (node (node (node p1576 p1577) p1576) (node p1578 p1578))) p1578) (node p1576 (node p1579 p1579))) p1579) (node (node (node (node p1576 (node (node (node p1576 p1577) p1576) (node p1578 p1578))) p1578) (node p1576 (node p1579 p1579))) p1579)) (node (node (node p1580 p1580) (node (node (node (node (node p1576 (node (node (node p1576 p1577) p1576) (node p1578 p1578))) p1578) (node p1576 (node p1579 p1579))) p1579) (node (node (node (node p1576 (node (node (node p1576 p1577) p1576) (node p1578 p1578))) p1578) (node p1576 (node p1579 p1579))) p1579))) (node v2 v2)) := by
            intro h
            obtain ⟨p1696, p1697, p1698, p1699, p1700, p1701, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn133 : ¬ c3 (node (node (node (node (node p1576 (node (node (node p1576 p1577) p1576) (node p1578 p1578))) p1578) (node p1576 (node p1579 p1579))) p1579) (node (node (node (node p1576 (node (node (node p1576 p1577) p1576) (node p1578 p1578))) p1578) (node p1576 (node p1579 p1579))) p1579)) (node (node (node p1580 p1580) (node (node (node (node (node p1576 (node (node (node p1576 p1577) p1576) (node p1578 p1578))) p1578) (node p1576 (node p1579 p1579))) p1579) (node (node (node (node p1576 (node (node (node p1576 p1577) p1576) (node p1578 p1578))) p1578) (node p1576 (node p1579 p1579))) p1579))) (node v2 v2)) := by
            intro h
            obtain ⟨p1702, p1703, p1704, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn134 : ¬ c4 (node (node (node (node (node p1576 (node (node (node p1576 p1577) p1576) (node p1578 p1578))) p1578) (node p1576 (node p1579 p1579))) p1579) (node (node (node (node p1576 (node (node (node p1576 p1577) p1576) (node p1578 p1578))) p1578) (node p1576 (node p1579 p1579))) p1579)) (node (node (node p1580 p1580) (node (node (node (node (node p1576 (node (node (node p1576 p1577) p1576) (node p1578 p1578))) p1578) (node p1576 (node p1579 p1579))) p1579) (node (node (node (node p1576 (node (node (node p1576 p1577) p1576) (node p1578 p1578))) p1578) (node p1576 (node p1579 p1579))) p1579))) (node v2 v2)) := by
            intro h
            obtain ⟨p1705, p1706, p1707, p1708, p1709, p1710, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn135 : ¬ c5 (node (node (node (node (node p1576 (node (node (node p1576 p1577) p1576) (node p1578 p1578))) p1578) (node p1576 (node p1579 p1579))) p1579) (node (node (node (node p1576 (node (node (node p1576 p1577) p1576) (node p1578 p1578))) p1578) (node p1576 (node p1579 p1579))) p1579)) (node (node (node p1580 p1580) (node (node (node (node (node p1576 (node (node (node p1576 p1577) p1576) (node p1578 p1578))) p1578) (node p1576 (node p1579 p1579))) p1579) (node (node (node (node p1576 (node (node (node p1576 p1577) p1576) (node p1578 p1578))) p1578) (node p1576 (node p1579 p1579))) p1579))) (node v2 v2)) := by
            intro h
            obtain ⟨p1711, p1712, p1713, p1714, p1715, ea, eb⟩ := c5_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn136 : ¬ c6 (node (node (node (node (node p1576 (node (node (node p1576 p1577) p1576) (node p1578 p1578))) p1578) (node p1576 (node p1579 p1579))) p1579) (node (node (node (node p1576 (node (node (node p1576 p1577) p1576) (node p1578 p1578))) p1578) (node p1576 (node p1579 p1579))) p1579)) (node (node (node p1580 p1580) (node (node (node (node (node p1576 (node (node (node p1576 p1577) p1576) (node p1578 p1578))) p1578) (node p1576 (node p1579 p1579))) p1579) (node (node (node (node p1576 (node (node (node p1576 p1577) p1576) (node p1578 p1578))) p1578) (node p1576 (node p1579 p1579))) p1579))) (node v2 v2)) := by
            intro h
            obtain ⟨p1716, p1717, p1718, ea, eb⟩ := c6_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn131 hn132 hn133 hn134 hn135 hn136]
          show (node (node (node (node (node p1576 (node (node (node p1576 p1577) p1576) (node p1578 p1578))) p1578) (node p1576 (node p1579 p1579))) p1579) (node (node (node (node p1576 (node (node (node p1576 p1577) p1576) (node p1578 p1578))) p1578) (node p1576 (node p1579 p1579))) p1579)) = (op (node (node (node (node p1580 p1580) (node (node (node (node p1576 (node (node (node p1576 p1577) p1576) (node p1578 p1578))) p1578) (node p1580 p1580)) (node p1581 p1581))) p1581) (node (node (node p1580 p1580) (node (node (node (node p1576 (node (node (node p1576 p1577) p1576) (node p1578 p1578))) p1578) (node p1580 p1580)) (node p1581 p1581))) p1581)) (op (node (node (node (node (node (node p1576 (node (node (node p1576 p1577) p1576) (node p1578 p1578))) p1578) (node p1576 (node p1579 p1579))) p1579) (node (node (node (node p1576 (node (node (node p1576 p1577) p1576) (node p1578 p1578))) p1578) (node p1576 (node p1579 p1579))) p1579)) (node (node (node p1580 p1580) (node (node (node (node (node p1576 (node (node (node p1576 p1577) p1576) (node p1578 p1578))) p1578) (node p1576 (node p1579 p1579))) p1579) (node (node (node (node p1576 (node (node (node p1576 p1577) p1576) (node p1578 p1578))) p1578) (node p1576 (node p1579 p1579))) p1579))) (node v2 v2))) v2))
          have hn137 : ¬ c1 (node (node (node (node (node (node p1576 (node (node (node p1576 p1577) p1576) (node p1578 p1578))) p1578) (node p1576 (node p1579 p1579))) p1579) (node (node (node (node p1576 (node (node (node p1576 p1577) p1576) (node p1578 p1578))) p1578) (node p1576 (node p1579 p1579))) p1579)) (node (node (node p1580 p1580) (node (node (node (node (node p1576 (node (node (node p1576 p1577) p1576) (node p1578 p1578))) p1578) (node p1576 (node p1579 p1579))) p1579) (node (node (node (node p1576 (node (node (node p1576 p1577) p1576) (node p1578 p1578))) p1578) (node p1576 (node p1579 p1579))) p1579))) (node v2 v2))) v2 := by
            intro h
            obtain ⟨p1719, p1720, p1721, p1722, p1723, p1724, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn138 : ¬ c2 (node (node (node (node (node (node p1576 (node (node (node p1576 p1577) p1576) (node p1578 p1578))) p1578) (node p1576 (node p1579 p1579))) p1579) (node (node (node (node p1576 (node (node (node p1576 p1577) p1576) (node p1578 p1578))) p1578) (node p1576 (node p1579 p1579))) p1579)) (node (node (node p1580 p1580) (node (node (node (node (node p1576 (node (node (node p1576 p1577) p1576) (node p1578 p1578))) p1578) (node p1576 (node p1579 p1579))) p1579) (node (node (node (node p1576 (node (node (node p1576 p1577) p1576) (node p1578 p1578))) p1578) (node p1576 (node p1579 p1579))) p1579))) (node v2 v2))) v2 := by
            intro h
            obtain ⟨p1725, p1726, p1727, p1728, p1729, p1730, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn139 : ¬ c3 (node (node (node (node (node (node p1576 (node (node (node p1576 p1577) p1576) (node p1578 p1578))) p1578) (node p1576 (node p1579 p1579))) p1579) (node (node (node (node p1576 (node (node (node p1576 p1577) p1576) (node p1578 p1578))) p1578) (node p1576 (node p1579 p1579))) p1579)) (node (node (node p1580 p1580) (node (node (node (node (node p1576 (node (node (node p1576 p1577) p1576) (node p1578 p1578))) p1578) (node p1576 (node p1579 p1579))) p1579) (node (node (node (node p1576 (node (node (node p1576 p1577) p1576) (node p1578 p1578))) p1578) (node p1576 (node p1579 p1579))) p1579))) (node v2 v2))) v2 := by
            intro h
            obtain ⟨p1731, p1732, p1733, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn140 : ¬ c4 (node (node (node (node (node (node p1576 (node (node (node p1576 p1577) p1576) (node p1578 p1578))) p1578) (node p1576 (node p1579 p1579))) p1579) (node (node (node (node p1576 (node (node (node p1576 p1577) p1576) (node p1578 p1578))) p1578) (node p1576 (node p1579 p1579))) p1579)) (node (node (node p1580 p1580) (node (node (node (node (node p1576 (node (node (node p1576 p1577) p1576) (node p1578 p1578))) p1578) (node p1576 (node p1579 p1579))) p1579) (node (node (node (node p1576 (node (node (node p1576 p1577) p1576) (node p1578 p1578))) p1578) (node p1576 (node p1579 p1579))) p1579))) (node v2 v2))) v2 := by
            intro h
            obtain ⟨p1734, p1735, p1736, p1737, p1738, p1739, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn141 : ¬ c5 (node (node (node (node (node (node p1576 (node (node (node p1576 p1577) p1576) (node p1578 p1578))) p1578) (node p1576 (node p1579 p1579))) p1579) (node (node (node (node p1576 (node (node (node p1576 p1577) p1576) (node p1578 p1578))) p1578) (node p1576 (node p1579 p1579))) p1579)) (node (node (node p1580 p1580) (node (node (node (node (node p1576 (node (node (node p1576 p1577) p1576) (node p1578 p1578))) p1578) (node p1576 (node p1579 p1579))) p1579) (node (node (node (node p1576 (node (node (node p1576 p1577) p1576) (node p1578 p1578))) p1578) (node p1576 (node p1579 p1579))) p1579))) (node v2 v2))) v2 := by
            intro h
            obtain ⟨p1740, p1741, p1742, p1743, p1744, ea, eb⟩ := c5_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn142 : ¬ c6 (node (node (node (node (node (node p1576 (node (node (node p1576 p1577) p1576) (node p1578 p1578))) p1578) (node p1576 (node p1579 p1579))) p1579) (node (node (node (node p1576 (node (node (node p1576 p1577) p1576) (node p1578 p1578))) p1578) (node p1576 (node p1579 p1579))) p1579)) (node (node (node p1580 p1580) (node (node (node (node (node p1576 (node (node (node p1576 p1577) p1576) (node p1578 p1578))) p1578) (node p1576 (node p1579 p1579))) p1579) (node (node (node (node p1576 (node (node (node p1576 p1577) p1576) (node p1578 p1578))) p1578) (node p1576 (node p1579 p1579))) p1579))) (node v2 v2))) v2 := by
            intro h
            obtain ⟨p1745, p1746, p1747, ea, eb⟩ := c6_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          rw [op_free hn137 hn138 hn139 hn140 hn141 hn142]
          show (node (node (node (node (node p1576 (node (node (node p1576 p1577) p1576) (node p1578 p1578))) p1578) (node p1576 (node p1579 p1579))) p1579) (node (node (node (node p1576 (node (node (node p1576 p1577) p1576) (node p1578 p1578))) p1578) (node p1576 (node p1579 p1579))) p1579)) = (op (node (node (node (node p1580 p1580) (node (node (node (node p1576 (node (node (node p1576 p1577) p1576) (node p1578 p1578))) p1578) (node p1580 p1580)) (node p1581 p1581))) p1581) (node (node (node p1580 p1580) (node (node (node (node p1576 (node (node (node p1576 p1577) p1576) (node p1578 p1578))) p1578) (node p1580 p1580)) (node p1581 p1581))) p1581)) (node (node (node (node (node (node (node p1576 (node (node (node p1576 p1577) p1576) (node p1578 p1578))) p1578) (node p1576 (node p1579 p1579))) p1579) (node (node (node (node p1576 (node (node (node p1576 p1577) p1576) (node p1578 p1578))) p1578) (node p1576 (node p1579 p1579))) p1579)) (node (node (node p1580 p1580) (node (node (node (node (node p1576 (node (node (node p1576 p1577) p1576) (node p1578 p1578))) p1578) (node p1576 (node p1579 p1579))) p1579) (node (node (node (node p1576 (node (node (node p1576 p1577) p1576) (node p1578 p1578))) p1578) (node p1576 (node p1579 p1579))) p1579))) (node v2 v2))) v2))
          have hn143 : ¬ c1 (node (node (node (node p1580 p1580) (node (node (node (node p1576 (node (node (node p1576 p1577) p1576) (node p1578 p1578))) p1578) (node p1580 p1580)) (node p1581 p1581))) p1581) (node (node (node p1580 p1580) (node (node (node (node p1576 (node (node (node p1576 p1577) p1576) (node p1578 p1578))) p1578) (node p1580 p1580)) (node p1581 p1581))) p1581)) (node (node (node (node (node (node (node p1576 (node (node (node p1576 p1577) p1576) (node p1578 p1578))) p1578) (node p1576 (node p1579 p1579))) p1579) (node (node (node (node p1576 (node (node (node p1576 p1577) p1576) (node p1578 p1578))) p1578) (node p1576 (node p1579 p1579))) p1579)) (node (node (node p1580 p1580) (node (node (node (node (node p1576 (node (node (node p1576 p1577) p1576) (node p1578 p1578))) p1578) (node p1576 (node p1579 p1579))) p1579) (node (node (node (node p1576 (node (node (node p1576 p1577) p1576) (node p1578 p1578))) p1578) (node p1576 (node p1579 p1579))) p1579))) (node v2 v2))) v2) := by
            intro h
            obtain ⟨p1748, p1749, p1750, p1751, p1752, p1753, ea, eb⟩ := c1_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn144 : ¬ c2 (node (node (node (node p1580 p1580) (node (node (node (node p1576 (node (node (node p1576 p1577) p1576) (node p1578 p1578))) p1578) (node p1580 p1580)) (node p1581 p1581))) p1581) (node (node (node p1580 p1580) (node (node (node (node p1576 (node (node (node p1576 p1577) p1576) (node p1578 p1578))) p1578) (node p1580 p1580)) (node p1581 p1581))) p1581)) (node (node (node (node (node (node (node p1576 (node (node (node p1576 p1577) p1576) (node p1578 p1578))) p1578) (node p1576 (node p1579 p1579))) p1579) (node (node (node (node p1576 (node (node (node p1576 p1577) p1576) (node p1578 p1578))) p1578) (node p1576 (node p1579 p1579))) p1579)) (node (node (node p1580 p1580) (node (node (node (node (node p1576 (node (node (node p1576 p1577) p1576) (node p1578 p1578))) p1578) (node p1576 (node p1579 p1579))) p1579) (node (node (node (node p1576 (node (node (node p1576 p1577) p1576) (node p1578 p1578))) p1578) (node p1576 (node p1579 p1579))) p1579))) (node v2 v2))) v2) := by
            intro h
            obtain ⟨p1754, p1755, p1756, p1757, p1758, p1759, ea, eb⟩ := c2_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn145 : ¬ c3 (node (node (node (node p1580 p1580) (node (node (node (node p1576 (node (node (node p1576 p1577) p1576) (node p1578 p1578))) p1578) (node p1580 p1580)) (node p1581 p1581))) p1581) (node (node (node p1580 p1580) (node (node (node (node p1576 (node (node (node p1576 p1577) p1576) (node p1578 p1578))) p1578) (node p1580 p1580)) (node p1581 p1581))) p1581)) (node (node (node (node (node (node (node p1576 (node (node (node p1576 p1577) p1576) (node p1578 p1578))) p1578) (node p1576 (node p1579 p1579))) p1579) (node (node (node (node p1576 (node (node (node p1576 p1577) p1576) (node p1578 p1578))) p1578) (node p1576 (node p1579 p1579))) p1579)) (node (node (node p1580 p1580) (node (node (node (node (node p1576 (node (node (node p1576 p1577) p1576) (node p1578 p1578))) p1578) (node p1576 (node p1579 p1579))) p1579) (node (node (node (node p1576 (node (node (node p1576 p1577) p1576) (node p1578 p1578))) p1578) (node p1576 (node p1579 p1579))) p1579))) (node v2 v2))) v2) := by
            intro h
            obtain ⟨p1760, p1761, p1762, ea, eb⟩ := c3_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hn146 : ¬ c4 (node (node (node (node p1580 p1580) (node (node (node (node p1576 (node (node (node p1576 p1577) p1576) (node p1578 p1578))) p1578) (node p1580 p1580)) (node p1581 p1581))) p1581) (node (node (node p1580 p1580) (node (node (node (node p1576 (node (node (node p1576 p1577) p1576) (node p1578 p1578))) p1578) (node p1580 p1580)) (node p1581 p1581))) p1581)) (node (node (node (node (node (node (node p1576 (node (node (node p1576 p1577) p1576) (node p1578 p1578))) p1578) (node p1576 (node p1579 p1579))) p1579) (node (node (node (node p1576 (node (node (node p1576 p1577) p1576) (node p1578 p1578))) p1578) (node p1576 (node p1579 p1579))) p1579)) (node (node (node p1580 p1580) (node (node (node (node (node p1576 (node (node (node p1576 p1577) p1576) (node p1578 p1578))) p1578) (node p1576 (node p1579 p1579))) p1579) (node (node (node (node p1576 (node (node (node p1576 p1577) p1576) (node p1578 p1578))) p1578) (node p1576 (node p1579 p1579))) p1579))) (node v2 v2))) v2) := by
            intro h
            obtain ⟨p1763, p1764, p1765, p1766, p1767, p1768, ea, eb⟩ := c4_elim h
            have s1 := congrArg sz ea
            have s2 := congrArg sz eb
            first
              | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
              | grind [sz]
          have hy147 : c5 (node (node (node (node p1580 p1580) (node (node (node (node p1576 (node (node (node p1576 p1577) p1576) (node p1578 p1578))) p1578) (node p1580 p1580)) (node p1581 p1581))) p1581) (node (node (node p1580 p1580) (node (node (node (node p1576 (node (node (node p1576 p1577) p1576) (node p1578 p1578))) p1578) (node p1580 p1580)) (node p1581 p1581))) p1581)) (node (node (node (node (node (node (node p1576 (node (node (node p1576 p1577) p1576) (node p1578 p1578))) p1578) (node p1576 (node p1579 p1579))) p1579) (node (node (node (node p1576 (node (node (node p1576 p1577) p1576) (node p1578 p1578))) p1578) (node p1576 (node p1579 p1579))) p1579)) (node (node (node p1580 p1580) (node (node (node (node (node p1576 (node (node (node p1576 p1577) p1576) (node p1578 p1578))) p1578) (node p1576 (node p1579 p1579))) p1579) (node (node (node (node p1576 (node (node (node p1576 p1577) p1576) (node p1578 p1578))) p1578) (node p1576 (node p1579 p1579))) p1579))) (node v2 v2))) v2) := c5_intro (node p1580 p1580) (node (node p1576 (node (node (node p1576 p1577) p1576) (node p1578 p1578))) p1578) p1581 (node (node (node (node p1576 (node (node (node p1576 p1577) p1576) (node p1578 p1578))) p1578) (node p1576 (node p1579 p1579))) p1579) v2
          rw [op_c5 hn143 hn144 hn145 hn146 hy147]
          show (node (node (node (node (node p1576 (node (node (node p1576 p1577) p1576) (node p1578 p1578))) p1578) (node p1576 (node p1579 p1579))) p1579) (node (node (node (node p1576 (node (node (node p1576 p1577) p1576) (node p1578 p1578))) p1578) (node p1576 (node p1579 p1579))) p1579)) = (node (node (node (node (node p1576 (node (node (node p1576 p1577) p1576) (node p1578 p1578))) p1578) (node p1576 (node p1579 p1579))) p1579) (node (node (node (node p1576 (node (node (node p1576 p1577) p1576) (node p1578 p1578))) p1578) (node p1576 (node p1579 p1579))) p1579))
          rfl
        · by_cases hm148 : c5 v0 v1
          · obtain ⟨p1774, p1775, p1776, p1777, p1778, ea148, eb148⟩ := c5_elim hm148
            have e148_0 : (node (node (node p1774 (node (node p1775 p1774) (node p1776 p1776))) p1776) (node (node p1774 (node (node p1775 p1774) (node p1776 p1776))) p1776)) = v0 := by grind
            subst e148_0
            have e148_1 : (node (node (node p1777 p1777) (node (node p1774 (node p1777 p1777)) (node p1778 p1778))) p1778) = v1 := by grind
            subst e148_1
            rw [op_c5 hm7 hm43 hm79 hm112 hm148]
            show (node (node (node p1774 (node (node p1775 p1774) (node p1776 p1776))) p1776) (node (node p1774 (node (node p1775 p1774) (node p1776 p1776))) p1776)) = (op (node (node (node (node p1777 p1777) (node (node p1774 (node p1777 p1777)) (node p1778 p1778))) p1778) (node (node (node p1777 p1777) (node (node p1774 (node p1777 p1777)) (node p1778 p1778))) p1778)) (op (op (node (node (node p1774 (node (node p1775 p1774) (node p1776 p1776))) p1776) (node (node p1774 (node (node p1775 p1774) (node p1776 p1776))) p1776)) (op (op (node p1777 p1777) (node (node (node p1774 (node (node p1775 p1774) (node p1776 p1776))) p1776) (node (node p1774 (node (node p1775 p1774) (node p1776 p1776))) p1776))) (op v2 v2))) v2))
            have hn149 : ¬ c1 (node p1777 p1777) (node (node (node p1774 (node (node p1775 p1774) (node p1776 p1776))) p1776) (node (node p1774 (node (node p1775 p1774) (node p1776 p1776))) p1776)) := by
              intro h
              obtain ⟨p1805, p1806, p1807, p1808, p1809, p1810, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn150 : ¬ c2 (node p1777 p1777) (node (node (node p1774 (node (node p1775 p1774) (node p1776 p1776))) p1776) (node (node p1774 (node (node p1775 p1774) (node p1776 p1776))) p1776)) := by
              intro h
              obtain ⟨p1811, p1812, p1813, p1814, p1815, p1816, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn151 : ¬ c3 (node p1777 p1777) (node (node (node p1774 (node (node p1775 p1774) (node p1776 p1776))) p1776) (node (node p1774 (node (node p1775 p1774) (node p1776 p1776))) p1776)) := by
              intro h
              obtain ⟨p1817, p1818, p1819, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn152 : ¬ c4 (node p1777 p1777) (node (node (node p1774 (node (node p1775 p1774) (node p1776 p1776))) p1776) (node (node p1774 (node (node p1775 p1774) (node p1776 p1776))) p1776)) := by
              intro h
              obtain ⟨p1820, p1821, p1822, p1823, p1824, p1825, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn153 : ¬ c5 (node p1777 p1777) (node (node (node p1774 (node (node p1775 p1774) (node p1776 p1776))) p1776) (node (node p1774 (node (node p1775 p1774) (node p1776 p1776))) p1776)) := by
              intro h
              obtain ⟨p1826, p1827, p1828, p1829, p1830, ea, eb⟩ := c5_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn154 : ¬ c6 (node p1777 p1777) (node (node (node p1774 (node (node p1775 p1774) (node p1776 p1776))) p1776) (node (node p1774 (node (node p1775 p1774) (node p1776 p1776))) p1776)) := by
              intro h
              obtain ⟨p1831, p1832, p1833, ea, eb⟩ := c6_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn149 hn150 hn151 hn152 hn153 hn154]
            show (node (node (node p1774 (node (node p1775 p1774) (node p1776 p1776))) p1776) (node (node p1774 (node (node p1775 p1774) (node p1776 p1776))) p1776)) = (op (node (node (node (node p1777 p1777) (node (node p1774 (node p1777 p1777)) (node p1778 p1778))) p1778) (node (node (node p1777 p1777) (node (node p1774 (node p1777 p1777)) (node p1778 p1778))) p1778)) (op (op (node (node (node p1774 (node (node p1775 p1774) (node p1776 p1776))) p1776) (node (node p1774 (node (node p1775 p1774) (node p1776 p1776))) p1776)) (op (node (node p1777 p1777) (node (node (node p1774 (node (node p1775 p1774) (node p1776 p1776))) p1776) (node (node p1774 (node (node p1775 p1774) (node p1776 p1776))) p1776))) (op v2 v2))) v2))
            have hn155 : ¬ c1 v2 v2 := by
              intro h
              obtain ⟨p1834, p1835, p1836, p1837, p1838, p1839, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn156 : ¬ c2 v2 v2 := by
              intro h
              obtain ⟨p1840, p1841, p1842, p1843, p1844, p1845, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn157 : ¬ c3 v2 v2 := by
              intro h
              obtain ⟨p1846, p1847, p1848, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn158 : ¬ c4 v2 v2 := by
              intro h
              obtain ⟨p1849, p1850, p1851, p1852, p1853, p1854, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn159 : ¬ c5 v2 v2 := by
              intro h
              obtain ⟨p1855, p1856, p1857, p1858, p1859, ea, eb⟩ := c5_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn160 : ¬ c6 v2 v2 := by
              intro h
              obtain ⟨p1860, p1861, p1862, ea, eb⟩ := c6_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn155 hn156 hn157 hn158 hn159 hn160]
            show (node (node (node p1774 (node (node p1775 p1774) (node p1776 p1776))) p1776) (node (node p1774 (node (node p1775 p1774) (node p1776 p1776))) p1776)) = (op (node (node (node (node p1777 p1777) (node (node p1774 (node p1777 p1777)) (node p1778 p1778))) p1778) (node (node (node p1777 p1777) (node (node p1774 (node p1777 p1777)) (node p1778 p1778))) p1778)) (op (op (node (node (node p1774 (node (node p1775 p1774) (node p1776 p1776))) p1776) (node (node p1774 (node (node p1775 p1774) (node p1776 p1776))) p1776)) (op (node (node p1777 p1777) (node (node (node p1774 (node (node p1775 p1774) (node p1776 p1776))) p1776) (node (node p1774 (node (node p1775 p1774) (node p1776 p1776))) p1776))) (node v2 v2))) v2))
            have hn161 : ¬ c1 (node (node p1777 p1777) (node (node (node p1774 (node (node p1775 p1774) (node p1776 p1776))) p1776) (node (node p1774 (node (node p1775 p1774) (node p1776 p1776))) p1776))) (node v2 v2) := by
              intro h
              obtain ⟨p1863, p1864, p1865, p1866, p1867, p1868, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn162 : ¬ c2 (node (node p1777 p1777) (node (node (node p1774 (node (node p1775 p1774) (node p1776 p1776))) p1776) (node (node p1774 (node (node p1775 p1774) (node p1776 p1776))) p1776))) (node v2 v2) := by
              intro h
              obtain ⟨p1869, p1870, p1871, p1872, p1873, p1874, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn163 : ¬ c3 (node (node p1777 p1777) (node (node (node p1774 (node (node p1775 p1774) (node p1776 p1776))) p1776) (node (node p1774 (node (node p1775 p1774) (node p1776 p1776))) p1776))) (node v2 v2) := by
              intro h
              obtain ⟨p1875, p1876, p1877, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn164 : ¬ c4 (node (node p1777 p1777) (node (node (node p1774 (node (node p1775 p1774) (node p1776 p1776))) p1776) (node (node p1774 (node (node p1775 p1774) (node p1776 p1776))) p1776))) (node v2 v2) := by
              intro h
              obtain ⟨p1878, p1879, p1880, p1881, p1882, p1883, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn165 : ¬ c5 (node (node p1777 p1777) (node (node (node p1774 (node (node p1775 p1774) (node p1776 p1776))) p1776) (node (node p1774 (node (node p1775 p1774) (node p1776 p1776))) p1776))) (node v2 v2) := by
              intro h
              obtain ⟨p1884, p1885, p1886, p1887, p1888, ea, eb⟩ := c5_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn166 : ¬ c6 (node (node p1777 p1777) (node (node (node p1774 (node (node p1775 p1774) (node p1776 p1776))) p1776) (node (node p1774 (node (node p1775 p1774) (node p1776 p1776))) p1776))) (node v2 v2) := by
              intro h
              obtain ⟨p1889, p1890, p1891, ea, eb⟩ := c6_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn161 hn162 hn163 hn164 hn165 hn166]
            show (node (node (node p1774 (node (node p1775 p1774) (node p1776 p1776))) p1776) (node (node p1774 (node (node p1775 p1774) (node p1776 p1776))) p1776)) = (op (node (node (node (node p1777 p1777) (node (node p1774 (node p1777 p1777)) (node p1778 p1778))) p1778) (node (node (node p1777 p1777) (node (node p1774 (node p1777 p1777)) (node p1778 p1778))) p1778)) (op (op (node (node (node p1774 (node (node p1775 p1774) (node p1776 p1776))) p1776) (node (node p1774 (node (node p1775 p1774) (node p1776 p1776))) p1776)) (node (node (node p1777 p1777) (node (node (node p1774 (node (node p1775 p1774) (node p1776 p1776))) p1776) (node (node p1774 (node (node p1775 p1774) (node p1776 p1776))) p1776))) (node v2 v2))) v2))
            have hn167 : ¬ c1 (node (node (node p1774 (node (node p1775 p1774) (node p1776 p1776))) p1776) (node (node p1774 (node (node p1775 p1774) (node p1776 p1776))) p1776)) (node (node (node p1777 p1777) (node (node (node p1774 (node (node p1775 p1774) (node p1776 p1776))) p1776) (node (node p1774 (node (node p1775 p1774) (node p1776 p1776))) p1776))) (node v2 v2)) := by
              intro h
              obtain ⟨p1892, p1893, p1894, p1895, p1896, p1897, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn168 : ¬ c2 (node (node (node p1774 (node (node p1775 p1774) (node p1776 p1776))) p1776) (node (node p1774 (node (node p1775 p1774) (node p1776 p1776))) p1776)) (node (node (node p1777 p1777) (node (node (node p1774 (node (node p1775 p1774) (node p1776 p1776))) p1776) (node (node p1774 (node (node p1775 p1774) (node p1776 p1776))) p1776))) (node v2 v2)) := by
              intro h
              obtain ⟨p1898, p1899, p1900, p1901, p1902, p1903, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn169 : ¬ c3 (node (node (node p1774 (node (node p1775 p1774) (node p1776 p1776))) p1776) (node (node p1774 (node (node p1775 p1774) (node p1776 p1776))) p1776)) (node (node (node p1777 p1777) (node (node (node p1774 (node (node p1775 p1774) (node p1776 p1776))) p1776) (node (node p1774 (node (node p1775 p1774) (node p1776 p1776))) p1776))) (node v2 v2)) := by
              intro h
              obtain ⟨p1904, p1905, p1906, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn170 : ¬ c4 (node (node (node p1774 (node (node p1775 p1774) (node p1776 p1776))) p1776) (node (node p1774 (node (node p1775 p1774) (node p1776 p1776))) p1776)) (node (node (node p1777 p1777) (node (node (node p1774 (node (node p1775 p1774) (node p1776 p1776))) p1776) (node (node p1774 (node (node p1775 p1774) (node p1776 p1776))) p1776))) (node v2 v2)) := by
              intro h
              obtain ⟨p1907, p1908, p1909, p1910, p1911, p1912, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn171 : ¬ c5 (node (node (node p1774 (node (node p1775 p1774) (node p1776 p1776))) p1776) (node (node p1774 (node (node p1775 p1774) (node p1776 p1776))) p1776)) (node (node (node p1777 p1777) (node (node (node p1774 (node (node p1775 p1774) (node p1776 p1776))) p1776) (node (node p1774 (node (node p1775 p1774) (node p1776 p1776))) p1776))) (node v2 v2)) := by
              intro h
              obtain ⟨p1913, p1914, p1915, p1916, p1917, ea, eb⟩ := c5_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn172 : ¬ c6 (node (node (node p1774 (node (node p1775 p1774) (node p1776 p1776))) p1776) (node (node p1774 (node (node p1775 p1774) (node p1776 p1776))) p1776)) (node (node (node p1777 p1777) (node (node (node p1774 (node (node p1775 p1774) (node p1776 p1776))) p1776) (node (node p1774 (node (node p1775 p1774) (node p1776 p1776))) p1776))) (node v2 v2)) := by
              intro h
              obtain ⟨p1918, p1919, p1920, ea, eb⟩ := c6_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn167 hn168 hn169 hn170 hn171 hn172]
            show (node (node (node p1774 (node (node p1775 p1774) (node p1776 p1776))) p1776) (node (node p1774 (node (node p1775 p1774) (node p1776 p1776))) p1776)) = (op (node (node (node (node p1777 p1777) (node (node p1774 (node p1777 p1777)) (node p1778 p1778))) p1778) (node (node (node p1777 p1777) (node (node p1774 (node p1777 p1777)) (node p1778 p1778))) p1778)) (op (node (node (node (node p1774 (node (node p1775 p1774) (node p1776 p1776))) p1776) (node (node p1774 (node (node p1775 p1774) (node p1776 p1776))) p1776)) (node (node (node p1777 p1777) (node (node (node p1774 (node (node p1775 p1774) (node p1776 p1776))) p1776) (node (node p1774 (node (node p1775 p1774) (node p1776 p1776))) p1776))) (node v2 v2))) v2))
            have hn173 : ¬ c1 (node (node (node (node p1774 (node (node p1775 p1774) (node p1776 p1776))) p1776) (node (node p1774 (node (node p1775 p1774) (node p1776 p1776))) p1776)) (node (node (node p1777 p1777) (node (node (node p1774 (node (node p1775 p1774) (node p1776 p1776))) p1776) (node (node p1774 (node (node p1775 p1774) (node p1776 p1776))) p1776))) (node v2 v2))) v2 := by
              intro h
              obtain ⟨p1921, p1922, p1923, p1924, p1925, p1926, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn174 : ¬ c2 (node (node (node (node p1774 (node (node p1775 p1774) (node p1776 p1776))) p1776) (node (node p1774 (node (node p1775 p1774) (node p1776 p1776))) p1776)) (node (node (node p1777 p1777) (node (node (node p1774 (node (node p1775 p1774) (node p1776 p1776))) p1776) (node (node p1774 (node (node p1775 p1774) (node p1776 p1776))) p1776))) (node v2 v2))) v2 := by
              intro h
              obtain ⟨p1927, p1928, p1929, p1930, p1931, p1932, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn175 : ¬ c3 (node (node (node (node p1774 (node (node p1775 p1774) (node p1776 p1776))) p1776) (node (node p1774 (node (node p1775 p1774) (node p1776 p1776))) p1776)) (node (node (node p1777 p1777) (node (node (node p1774 (node (node p1775 p1774) (node p1776 p1776))) p1776) (node (node p1774 (node (node p1775 p1774) (node p1776 p1776))) p1776))) (node v2 v2))) v2 := by
              intro h
              obtain ⟨p1933, p1934, p1935, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn176 : ¬ c4 (node (node (node (node p1774 (node (node p1775 p1774) (node p1776 p1776))) p1776) (node (node p1774 (node (node p1775 p1774) (node p1776 p1776))) p1776)) (node (node (node p1777 p1777) (node (node (node p1774 (node (node p1775 p1774) (node p1776 p1776))) p1776) (node (node p1774 (node (node p1775 p1774) (node p1776 p1776))) p1776))) (node v2 v2))) v2 := by
              intro h
              obtain ⟨p1936, p1937, p1938, p1939, p1940, p1941, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn177 : ¬ c5 (node (node (node (node p1774 (node (node p1775 p1774) (node p1776 p1776))) p1776) (node (node p1774 (node (node p1775 p1774) (node p1776 p1776))) p1776)) (node (node (node p1777 p1777) (node (node (node p1774 (node (node p1775 p1774) (node p1776 p1776))) p1776) (node (node p1774 (node (node p1775 p1774) (node p1776 p1776))) p1776))) (node v2 v2))) v2 := by
              intro h
              obtain ⟨p1942, p1943, p1944, p1945, p1946, ea, eb⟩ := c5_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn178 : ¬ c6 (node (node (node (node p1774 (node (node p1775 p1774) (node p1776 p1776))) p1776) (node (node p1774 (node (node p1775 p1774) (node p1776 p1776))) p1776)) (node (node (node p1777 p1777) (node (node (node p1774 (node (node p1775 p1774) (node p1776 p1776))) p1776) (node (node p1774 (node (node p1775 p1774) (node p1776 p1776))) p1776))) (node v2 v2))) v2 := by
              intro h
              obtain ⟨p1947, p1948, p1949, ea, eb⟩ := c6_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            rw [op_free hn173 hn174 hn175 hn176 hn177 hn178]
            show (node (node (node p1774 (node (node p1775 p1774) (node p1776 p1776))) p1776) (node (node p1774 (node (node p1775 p1774) (node p1776 p1776))) p1776)) = (op (node (node (node (node p1777 p1777) (node (node p1774 (node p1777 p1777)) (node p1778 p1778))) p1778) (node (node (node p1777 p1777) (node (node p1774 (node p1777 p1777)) (node p1778 p1778))) p1778)) (node (node (node (node (node p1774 (node (node p1775 p1774) (node p1776 p1776))) p1776) (node (node p1774 (node (node p1775 p1774) (node p1776 p1776))) p1776)) (node (node (node p1777 p1777) (node (node (node p1774 (node (node p1775 p1774) (node p1776 p1776))) p1776) (node (node p1774 (node (node p1775 p1774) (node p1776 p1776))) p1776))) (node v2 v2))) v2))
            have hn179 : ¬ c1 (node (node (node (node p1777 p1777) (node (node p1774 (node p1777 p1777)) (node p1778 p1778))) p1778) (node (node (node p1777 p1777) (node (node p1774 (node p1777 p1777)) (node p1778 p1778))) p1778)) (node (node (node (node (node p1774 (node (node p1775 p1774) (node p1776 p1776))) p1776) (node (node p1774 (node (node p1775 p1774) (node p1776 p1776))) p1776)) (node (node (node p1777 p1777) (node (node (node p1774 (node (node p1775 p1774) (node p1776 p1776))) p1776) (node (node p1774 (node (node p1775 p1774) (node p1776 p1776))) p1776))) (node v2 v2))) v2) := by
              intro h
              obtain ⟨p1950, p1951, p1952, p1953, p1954, p1955, ea, eb⟩ := c1_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn180 : ¬ c2 (node (node (node (node p1777 p1777) (node (node p1774 (node p1777 p1777)) (node p1778 p1778))) p1778) (node (node (node p1777 p1777) (node (node p1774 (node p1777 p1777)) (node p1778 p1778))) p1778)) (node (node (node (node (node p1774 (node (node p1775 p1774) (node p1776 p1776))) p1776) (node (node p1774 (node (node p1775 p1774) (node p1776 p1776))) p1776)) (node (node (node p1777 p1777) (node (node (node p1774 (node (node p1775 p1774) (node p1776 p1776))) p1776) (node (node p1774 (node (node p1775 p1774) (node p1776 p1776))) p1776))) (node v2 v2))) v2) := by
              intro h
              obtain ⟨p1956, p1957, p1958, p1959, p1960, p1961, ea, eb⟩ := c2_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn181 : ¬ c3 (node (node (node (node p1777 p1777) (node (node p1774 (node p1777 p1777)) (node p1778 p1778))) p1778) (node (node (node p1777 p1777) (node (node p1774 (node p1777 p1777)) (node p1778 p1778))) p1778)) (node (node (node (node (node p1774 (node (node p1775 p1774) (node p1776 p1776))) p1776) (node (node p1774 (node (node p1775 p1774) (node p1776 p1776))) p1776)) (node (node (node p1777 p1777) (node (node (node p1774 (node (node p1775 p1774) (node p1776 p1776))) p1776) (node (node p1774 (node (node p1775 p1774) (node p1776 p1776))) p1776))) (node v2 v2))) v2) := by
              intro h
              obtain ⟨p1962, p1963, p1964, ea, eb⟩ := c3_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hn182 : ¬ c4 (node (node (node (node p1777 p1777) (node (node p1774 (node p1777 p1777)) (node p1778 p1778))) p1778) (node (node (node p1777 p1777) (node (node p1774 (node p1777 p1777)) (node p1778 p1778))) p1778)) (node (node (node (node (node p1774 (node (node p1775 p1774) (node p1776 p1776))) p1776) (node (node p1774 (node (node p1775 p1774) (node p1776 p1776))) p1776)) (node (node (node p1777 p1777) (node (node (node p1774 (node (node p1775 p1774) (node p1776 p1776))) p1776) (node (node p1774 (node (node p1775 p1774) (node p1776 p1776))) p1776))) (node v2 v2))) v2) := by
              intro h
              obtain ⟨p1965, p1966, p1967, p1968, p1969, p1970, ea, eb⟩ := c4_elim h
              have s1 := congrArg sz ea
              have s2 := congrArg sz eb
              first
                | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                | grind [sz]
            have hy183 : c5 (node (node (node (node p1777 p1777) (node (node p1774 (node p1777 p1777)) (node p1778 p1778))) p1778) (node (node (node p1777 p1777) (node (node p1774 (node p1777 p1777)) (node p1778 p1778))) p1778)) (node (node (node (node (node p1774 (node (node p1775 p1774) (node p1776 p1776))) p1776) (node (node p1774 (node (node p1775 p1774) (node p1776 p1776))) p1776)) (node (node (node p1777 p1777) (node (node (node p1774 (node (node p1775 p1774) (node p1776 p1776))) p1776) (node (node p1774 (node (node p1775 p1774) (node p1776 p1776))) p1776))) (node v2 v2))) v2) := c5_intro (node p1777 p1777) p1774 p1778 (node (node p1774 (node (node p1775 p1774) (node p1776 p1776))) p1776) v2
            rw [op_c5 hn179 hn180 hn181 hn182 hy183]
            show (node (node (node p1774 (node (node p1775 p1774) (node p1776 p1776))) p1776) (node (node p1774 (node (node p1775 p1774) (node p1776 p1776))) p1776)) = (node (node (node p1774 (node (node p1775 p1774) (node p1776 p1776))) p1776) (node (node p1774 (node (node p1775 p1774) (node p1776 p1776))) p1776))
            rfl
          · by_cases hm184 : c6 v0 v1
            · obtain ⟨p1976, p1977, p1978, ea184, eb184⟩ := c6_elim hm184
              have e184_0 : (node p1976 p1976) = v0 := by grind
              subst e184_0
              have e184_1 : (node (node p1977 (node (node (node p1977 p1976) p1977) (node p1978 p1978))) p1978) = v1 := by grind
              subst e184_1
              rw [op_c6 hm7 hm43 hm79 hm112 hm148 hm184]
              show (node p1976 p1976) = (op (node (node (node p1977 (node (node (node p1977 p1976) p1977) (node p1978 p1978))) p1978) (node (node p1977 (node (node (node p1977 p1976) p1977) (node p1978 p1978))) p1978)) (op (op (node p1976 p1976) (op (op p1977 (node p1976 p1976)) (op v2 v2))) v2))
              have hn185 : ¬ c1 p1977 (node p1976 p1976) := by
                intro h
                obtain ⟨p2008, p2009, p2010, p2011, p2012, p2013, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn186 : ¬ c2 p1977 (node p1976 p1976) := by
                intro h
                obtain ⟨p2014, p2015, p2016, p2017, p2018, p2019, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn187 : ¬ c3 p1977 (node p1976 p1976) := by
                intro h
                obtain ⟨p2020, p2021, p2022, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn188 : ¬ c4 p1977 (node p1976 p1976) := by
                intro h
                obtain ⟨p2023, p2024, p2025, p2026, p2027, p2028, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn189 : ¬ c5 p1977 (node p1976 p1976) := by
                intro h
                obtain ⟨p2029, p2030, p2031, p2032, p2033, ea, eb⟩ := c5_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn190 : ¬ c6 p1977 (node p1976 p1976) := by
                intro h
                obtain ⟨p2034, p2035, p2036, ea, eb⟩ := c6_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn185 hn186 hn187 hn188 hn189 hn190]
              show (node p1976 p1976) = (op (node (node (node p1977 (node (node (node p1977 p1976) p1977) (node p1978 p1978))) p1978) (node (node p1977 (node (node (node p1977 p1976) p1977) (node p1978 p1978))) p1978)) (op (op (node p1976 p1976) (op (node p1977 (node p1976 p1976)) (op v2 v2))) v2))
              have hn191 : ¬ c1 v2 v2 := by
                intro h
                obtain ⟨p2037, p2038, p2039, p2040, p2041, p2042, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn192 : ¬ c2 v2 v2 := by
                intro h
                obtain ⟨p2043, p2044, p2045, p2046, p2047, p2048, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn193 : ¬ c3 v2 v2 := by
                intro h
                obtain ⟨p2049, p2050, p2051, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn194 : ¬ c4 v2 v2 := by
                intro h
                obtain ⟨p2052, p2053, p2054, p2055, p2056, p2057, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn195 : ¬ c5 v2 v2 := by
                intro h
                obtain ⟨p2058, p2059, p2060, p2061, p2062, ea, eb⟩ := c5_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn196 : ¬ c6 v2 v2 := by
                intro h
                obtain ⟨p2063, p2064, p2065, ea, eb⟩ := c6_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn191 hn192 hn193 hn194 hn195 hn196]
              show (node p1976 p1976) = (op (node (node (node p1977 (node (node (node p1977 p1976) p1977) (node p1978 p1978))) p1978) (node (node p1977 (node (node (node p1977 p1976) p1977) (node p1978 p1978))) p1978)) (op (op (node p1976 p1976) (op (node p1977 (node p1976 p1976)) (node v2 v2))) v2))
              have hn197 : ¬ c1 (node p1977 (node p1976 p1976)) (node v2 v2) := by
                intro h
                obtain ⟨p2066, p2067, p2068, p2069, p2070, p2071, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn198 : ¬ c2 (node p1977 (node p1976 p1976)) (node v2 v2) := by
                intro h
                obtain ⟨p2072, p2073, p2074, p2075, p2076, p2077, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn199 : ¬ c3 (node p1977 (node p1976 p1976)) (node v2 v2) := by
                intro h
                obtain ⟨p2078, p2079, p2080, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn200 : ¬ c4 (node p1977 (node p1976 p1976)) (node v2 v2) := by
                intro h
                obtain ⟨p2081, p2082, p2083, p2084, p2085, p2086, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn201 : ¬ c5 (node p1977 (node p1976 p1976)) (node v2 v2) := by
                intro h
                obtain ⟨p2087, p2088, p2089, p2090, p2091, ea, eb⟩ := c5_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn202 : ¬ c6 (node p1977 (node p1976 p1976)) (node v2 v2) := by
                intro h
                obtain ⟨p2092, p2093, p2094, ea, eb⟩ := c6_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn197 hn198 hn199 hn200 hn201 hn202]
              show (node p1976 p1976) = (op (node (node (node p1977 (node (node (node p1977 p1976) p1977) (node p1978 p1978))) p1978) (node (node p1977 (node (node (node p1977 p1976) p1977) (node p1978 p1978))) p1978)) (op (op (node p1976 p1976) (node (node p1977 (node p1976 p1976)) (node v2 v2))) v2))
              have hn203 : ¬ c1 (node p1976 p1976) (node (node p1977 (node p1976 p1976)) (node v2 v2)) := by
                intro h
                obtain ⟨p2095, p2096, p2097, p2098, p2099, p2100, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn204 : ¬ c2 (node p1976 p1976) (node (node p1977 (node p1976 p1976)) (node v2 v2)) := by
                intro h
                obtain ⟨p2101, p2102, p2103, p2104, p2105, p2106, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn205 : ¬ c3 (node p1976 p1976) (node (node p1977 (node p1976 p1976)) (node v2 v2)) := by
                intro h
                obtain ⟨p2107, p2108, p2109, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn206 : ¬ c4 (node p1976 p1976) (node (node p1977 (node p1976 p1976)) (node v2 v2)) := by
                intro h
                obtain ⟨p2110, p2111, p2112, p2113, p2114, p2115, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn207 : ¬ c5 (node p1976 p1976) (node (node p1977 (node p1976 p1976)) (node v2 v2)) := by
                intro h
                obtain ⟨p2116, p2117, p2118, p2119, p2120, ea, eb⟩ := c5_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn208 : ¬ c6 (node p1976 p1976) (node (node p1977 (node p1976 p1976)) (node v2 v2)) := by
                intro h
                obtain ⟨p2121, p2122, p2123, ea, eb⟩ := c6_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn203 hn204 hn205 hn206 hn207 hn208]
              show (node p1976 p1976) = (op (node (node (node p1977 (node (node (node p1977 p1976) p1977) (node p1978 p1978))) p1978) (node (node p1977 (node (node (node p1977 p1976) p1977) (node p1978 p1978))) p1978)) (op (node (node p1976 p1976) (node (node p1977 (node p1976 p1976)) (node v2 v2))) v2))
              have hn209 : ¬ c1 (node (node p1976 p1976) (node (node p1977 (node p1976 p1976)) (node v2 v2))) v2 := by
                intro h
                obtain ⟨p2124, p2125, p2126, p2127, p2128, p2129, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn210 : ¬ c2 (node (node p1976 p1976) (node (node p1977 (node p1976 p1976)) (node v2 v2))) v2 := by
                intro h
                obtain ⟨p2130, p2131, p2132, p2133, p2134, p2135, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn211 : ¬ c3 (node (node p1976 p1976) (node (node p1977 (node p1976 p1976)) (node v2 v2))) v2 := by
                intro h
                obtain ⟨p2136, p2137, p2138, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn212 : ¬ c4 (node (node p1976 p1976) (node (node p1977 (node p1976 p1976)) (node v2 v2))) v2 := by
                intro h
                obtain ⟨p2139, p2140, p2141, p2142, p2143, p2144, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn213 : ¬ c5 (node (node p1976 p1976) (node (node p1977 (node p1976 p1976)) (node v2 v2))) v2 := by
                intro h
                obtain ⟨p2145, p2146, p2147, p2148, p2149, ea, eb⟩ := c5_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn214 : ¬ c6 (node (node p1976 p1976) (node (node p1977 (node p1976 p1976)) (node v2 v2))) v2 := by
                intro h
                obtain ⟨p2150, p2151, p2152, ea, eb⟩ := c6_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              rw [op_free hn209 hn210 hn211 hn212 hn213 hn214]
              show (node p1976 p1976) = (op (node (node (node p1977 (node (node (node p1977 p1976) p1977) (node p1978 p1978))) p1978) (node (node p1977 (node (node (node p1977 p1976) p1977) (node p1978 p1978))) p1978)) (node (node (node p1976 p1976) (node (node p1977 (node p1976 p1976)) (node v2 v2))) v2))
              have hn215 : ¬ c1 (node (node (node p1977 (node (node (node p1977 p1976) p1977) (node p1978 p1978))) p1978) (node (node p1977 (node (node (node p1977 p1976) p1977) (node p1978 p1978))) p1978)) (node (node (node p1976 p1976) (node (node p1977 (node p1976 p1976)) (node v2 v2))) v2) := by
                intro h
                obtain ⟨p2153, p2154, p2155, p2156, p2157, p2158, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn216 : ¬ c2 (node (node (node p1977 (node (node (node p1977 p1976) p1977) (node p1978 p1978))) p1978) (node (node p1977 (node (node (node p1977 p1976) p1977) (node p1978 p1978))) p1978)) (node (node (node p1976 p1976) (node (node p1977 (node p1976 p1976)) (node v2 v2))) v2) := by
                intro h
                obtain ⟨p2159, p2160, p2161, p2162, p2163, p2164, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn217 : ¬ c3 (node (node (node p1977 (node (node (node p1977 p1976) p1977) (node p1978 p1978))) p1978) (node (node p1977 (node (node (node p1977 p1976) p1977) (node p1978 p1978))) p1978)) (node (node (node p1976 p1976) (node (node p1977 (node p1976 p1976)) (node v2 v2))) v2) := by
                intro h
                obtain ⟨p2165, p2166, p2167, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn218 : ¬ c4 (node (node (node p1977 (node (node (node p1977 p1976) p1977) (node p1978 p1978))) p1978) (node (node p1977 (node (node (node p1977 p1976) p1977) (node p1978 p1978))) p1978)) (node (node (node p1976 p1976) (node (node p1977 (node p1976 p1976)) (node v2 v2))) v2) := by
                intro h
                obtain ⟨p2168, p2169, p2170, p2171, p2172, p2173, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hy219 : c5 (node (node (node p1977 (node (node (node p1977 p1976) p1977) (node p1978 p1978))) p1978) (node (node p1977 (node (node (node p1977 p1976) p1977) (node p1978 p1978))) p1978)) (node (node (node p1976 p1976) (node (node p1977 (node p1976 p1976)) (node v2 v2))) v2) := c5_intro p1977 (node p1977 p1976) p1978 p1976 v2
              rw [op_c5 hn215 hn216 hn217 hn218 hy219]
              show (node p1976 p1976) = (node p1976 p1976)
              rfl
            · rw [op_free hm7 hm43 hm79 hm112 hm148 hm184]
              show v0 = (op (node v1 v1) (op (op v0 (op (op (node v0 v1) v0) (op v2 v2))) v2))
              have hn220 : ¬ c1 (node v0 v1) v0 := by
                intro h
                obtain ⟨p2179, p2180, p2181, p2182, p2183, p2184, ea, eb⟩ := c1_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn221 : ¬ c2 (node v0 v1) v0 := by
                intro h
                obtain ⟨p2185, p2186, p2187, p2188, p2189, p2190, ea, eb⟩ := c2_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn222 : ¬ c3 (node v0 v1) v0 := by
                intro h
                obtain ⟨p2191, p2192, p2193, ea, eb⟩ := c3_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              have hn223 : ¬ c4 (node v0 v1) v0 := by
                intro h
                obtain ⟨p2194, p2195, p2196, p2197, p2198, p2199, ea, eb⟩ := c4_elim h
                have s1 := congrArg sz ea
                have s2 := congrArg sz eb
                first
                  | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                  | grind [sz]
              by_cases hm224 : c5 (node v0 v1) v0
              · obtain ⟨p2200, p2201, p2202, p2203, p2204, ea224, eb224⟩ := c5_elim hm224
                have e224_0 : (node (node (node p2203 p2203) (node (node (node p2203 p2203) (node p2203 p2203)) (node p2204 p2204))) p2204) = v0 := by grind
                subst e224_0
                have e224_1 : (node (node (node p2203 p2203) (node (node (node p2203 p2203) (node p2203 p2203)) (node p2204 p2204))) p2204) = v1 := by grind
                subst e224_1
                have e224_2 : (node p2203 p2203) = p2200 := by grind
                subst e224_2
                have e224_3 : (node p2203 p2203) = p2201 := by grind
                subst e224_3
                have e224_4 : p2204 = p2202 := by grind
                subst e224_4
                rw [op_c5 hn220 hn221 hn222 hn223 hm224]
                show (node (node (node p2203 p2203) (node (node (node p2203 p2203) (node p2203 p2203)) (node p2204 p2204))) p2204) = (op (node (node (node (node p2203 p2203) (node (node (node p2203 p2203) (node p2203 p2203)) (node p2204 p2204))) p2204) (node (node (node p2203 p2203) (node (node (node p2203 p2203) (node p2203 p2203)) (node p2204 p2204))) p2204)) (op (op (node (node (node p2203 p2203) (node (node (node p2203 p2203) (node p2203 p2203)) (node p2204 p2204))) p2204) (op (node p2203 p2203) (op v2 v2))) v2))
                have hn225 : ¬ c1 v2 v2 := by
                  intro h
                  obtain ⟨p2239, p2240, p2241, p2242, p2243, p2244, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn226 : ¬ c2 v2 v2 := by
                  intro h
                  obtain ⟨p2245, p2246, p2247, p2248, p2249, p2250, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn227 : ¬ c3 v2 v2 := by
                  intro h
                  obtain ⟨p2251, p2252, p2253, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn228 : ¬ c4 v2 v2 := by
                  intro h
                  obtain ⟨p2254, p2255, p2256, p2257, p2258, p2259, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn229 : ¬ c5 v2 v2 := by
                  intro h
                  obtain ⟨p2260, p2261, p2262, p2263, p2264, ea, eb⟩ := c5_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn230 : ¬ c6 v2 v2 := by
                  intro h
                  obtain ⟨p2265, p2266, p2267, ea, eb⟩ := c6_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                rw [op_free hn225 hn226 hn227 hn228 hn229 hn230]
                show (node (node (node p2203 p2203) (node (node (node p2203 p2203) (node p2203 p2203)) (node p2204 p2204))) p2204) = (op (node (node (node (node p2203 p2203) (node (node (node p2203 p2203) (node p2203 p2203)) (node p2204 p2204))) p2204) (node (node (node p2203 p2203) (node (node (node p2203 p2203) (node p2203 p2203)) (node p2204 p2204))) p2204)) (op (op (node (node (node p2203 p2203) (node (node (node p2203 p2203) (node p2203 p2203)) (node p2204 p2204))) p2204) (op (node p2203 p2203) (node v2 v2))) v2))
                have hn231 : ¬ c1 (node p2203 p2203) (node v2 v2) := by
                  intro h
                  obtain ⟨p2268, p2269, p2270, p2271, p2272, p2273, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn232 : ¬ c2 (node p2203 p2203) (node v2 v2) := by
                  intro h
                  obtain ⟨p2274, p2275, p2276, p2277, p2278, p2279, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn233 : ¬ c3 (node p2203 p2203) (node v2 v2) := by
                  intro h
                  obtain ⟨p2280, p2281, p2282, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn234 : ¬ c4 (node p2203 p2203) (node v2 v2) := by
                  intro h
                  obtain ⟨p2283, p2284, p2285, p2286, p2287, p2288, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn235 : ¬ c5 (node p2203 p2203) (node v2 v2) := by
                  intro h
                  obtain ⟨p2289, p2290, p2291, p2292, p2293, ea, eb⟩ := c5_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn236 : ¬ c6 (node p2203 p2203) (node v2 v2) := by
                  intro h
                  obtain ⟨p2294, p2295, p2296, ea, eb⟩ := c6_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                rw [op_free hn231 hn232 hn233 hn234 hn235 hn236]
                show (node (node (node p2203 p2203) (node (node (node p2203 p2203) (node p2203 p2203)) (node p2204 p2204))) p2204) = (op (node (node (node (node p2203 p2203) (node (node (node p2203 p2203) (node p2203 p2203)) (node p2204 p2204))) p2204) (node (node (node p2203 p2203) (node (node (node p2203 p2203) (node p2203 p2203)) (node p2204 p2204))) p2204)) (op (op (node (node (node p2203 p2203) (node (node (node p2203 p2203) (node p2203 p2203)) (node p2204 p2204))) p2204) (node (node p2203 p2203) (node v2 v2))) v2))
                have hn237 : ¬ c1 (node (node (node p2203 p2203) (node (node (node p2203 p2203) (node p2203 p2203)) (node p2204 p2204))) p2204) (node (node p2203 p2203) (node v2 v2)) := by
                  intro h
                  obtain ⟨p2297, p2298, p2299, p2300, p2301, p2302, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn238 : ¬ c2 (node (node (node p2203 p2203) (node (node (node p2203 p2203) (node p2203 p2203)) (node p2204 p2204))) p2204) (node (node p2203 p2203) (node v2 v2)) := by
                  intro h
                  obtain ⟨p2303, p2304, p2305, p2306, p2307, p2308, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn239 : ¬ c3 (node (node (node p2203 p2203) (node (node (node p2203 p2203) (node p2203 p2203)) (node p2204 p2204))) p2204) (node (node p2203 p2203) (node v2 v2)) := by
                  intro h
                  obtain ⟨p2309, p2310, p2311, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn240 : ¬ c4 (node (node (node p2203 p2203) (node (node (node p2203 p2203) (node p2203 p2203)) (node p2204 p2204))) p2204) (node (node p2203 p2203) (node v2 v2)) := by
                  intro h
                  obtain ⟨p2312, p2313, p2314, p2315, p2316, p2317, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn241 : ¬ c5 (node (node (node p2203 p2203) (node (node (node p2203 p2203) (node p2203 p2203)) (node p2204 p2204))) p2204) (node (node p2203 p2203) (node v2 v2)) := by
                  intro h
                  obtain ⟨p2318, p2319, p2320, p2321, p2322, ea, eb⟩ := c5_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn242 : ¬ c6 (node (node (node p2203 p2203) (node (node (node p2203 p2203) (node p2203 p2203)) (node p2204 p2204))) p2204) (node (node p2203 p2203) (node v2 v2)) := by
                  intro h
                  obtain ⟨p2323, p2324, p2325, ea, eb⟩ := c6_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                rw [op_free hn237 hn238 hn239 hn240 hn241 hn242]
                show (node (node (node p2203 p2203) (node (node (node p2203 p2203) (node p2203 p2203)) (node p2204 p2204))) p2204) = (op (node (node (node (node p2203 p2203) (node (node (node p2203 p2203) (node p2203 p2203)) (node p2204 p2204))) p2204) (node (node (node p2203 p2203) (node (node (node p2203 p2203) (node p2203 p2203)) (node p2204 p2204))) p2204)) (op (node (node (node (node p2203 p2203) (node (node (node p2203 p2203) (node p2203 p2203)) (node p2204 p2204))) p2204) (node (node p2203 p2203) (node v2 v2))) v2))
                have hn243 : ¬ c1 (node (node (node (node p2203 p2203) (node (node (node p2203 p2203) (node p2203 p2203)) (node p2204 p2204))) p2204) (node (node p2203 p2203) (node v2 v2))) v2 := by
                  intro h
                  obtain ⟨p2326, p2327, p2328, p2329, p2330, p2331, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn244 : ¬ c2 (node (node (node (node p2203 p2203) (node (node (node p2203 p2203) (node p2203 p2203)) (node p2204 p2204))) p2204) (node (node p2203 p2203) (node v2 v2))) v2 := by
                  intro h
                  obtain ⟨p2332, p2333, p2334, p2335, p2336, p2337, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn245 : ¬ c3 (node (node (node (node p2203 p2203) (node (node (node p2203 p2203) (node p2203 p2203)) (node p2204 p2204))) p2204) (node (node p2203 p2203) (node v2 v2))) v2 := by
                  intro h
                  obtain ⟨p2338, p2339, p2340, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn246 : ¬ c4 (node (node (node (node p2203 p2203) (node (node (node p2203 p2203) (node p2203 p2203)) (node p2204 p2204))) p2204) (node (node p2203 p2203) (node v2 v2))) v2 := by
                  intro h
                  obtain ⟨p2341, p2342, p2343, p2344, p2345, p2346, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn247 : ¬ c5 (node (node (node (node p2203 p2203) (node (node (node p2203 p2203) (node p2203 p2203)) (node p2204 p2204))) p2204) (node (node p2203 p2203) (node v2 v2))) v2 := by
                  intro h
                  obtain ⟨p2347, p2348, p2349, p2350, p2351, ea, eb⟩ := c5_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn248 : ¬ c6 (node (node (node (node p2203 p2203) (node (node (node p2203 p2203) (node p2203 p2203)) (node p2204 p2204))) p2204) (node (node p2203 p2203) (node v2 v2))) v2 := by
                  intro h
                  obtain ⟨p2352, p2353, p2354, ea, eb⟩ := c6_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                rw [op_free hn243 hn244 hn245 hn246 hn247 hn248]
                show (node (node (node p2203 p2203) (node (node (node p2203 p2203) (node p2203 p2203)) (node p2204 p2204))) p2204) = (op (node (node (node (node p2203 p2203) (node (node (node p2203 p2203) (node p2203 p2203)) (node p2204 p2204))) p2204) (node (node (node p2203 p2203) (node (node (node p2203 p2203) (node p2203 p2203)) (node p2204 p2204))) p2204)) (node (node (node (node (node p2203 p2203) (node (node (node p2203 p2203) (node p2203 p2203)) (node p2204 p2204))) p2204) (node (node p2203 p2203) (node v2 v2))) v2))
                have hn249 : ¬ c1 (node (node (node (node p2203 p2203) (node (node (node p2203 p2203) (node p2203 p2203)) (node p2204 p2204))) p2204) (node (node (node p2203 p2203) (node (node (node p2203 p2203) (node p2203 p2203)) (node p2204 p2204))) p2204)) (node (node (node (node (node p2203 p2203) (node (node (node p2203 p2203) (node p2203 p2203)) (node p2204 p2204))) p2204) (node (node p2203 p2203) (node v2 v2))) v2) := by
                  intro h
                  obtain ⟨p2355, p2356, p2357, p2358, p2359, p2360, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn250 : ¬ c2 (node (node (node (node p2203 p2203) (node (node (node p2203 p2203) (node p2203 p2203)) (node p2204 p2204))) p2204) (node (node (node p2203 p2203) (node (node (node p2203 p2203) (node p2203 p2203)) (node p2204 p2204))) p2204)) (node (node (node (node (node p2203 p2203) (node (node (node p2203 p2203) (node p2203 p2203)) (node p2204 p2204))) p2204) (node (node p2203 p2203) (node v2 v2))) v2) := by
                  intro h
                  obtain ⟨p2361, p2362, p2363, p2364, p2365, p2366, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hy251 : c3 (node (node (node (node p2203 p2203) (node (node (node p2203 p2203) (node p2203 p2203)) (node p2204 p2204))) p2204) (node (node (node p2203 p2203) (node (node (node p2203 p2203) (node p2203 p2203)) (node p2204 p2204))) p2204)) (node (node (node (node (node p2203 p2203) (node (node (node p2203 p2203) (node p2203 p2203)) (node p2204 p2204))) p2204) (node (node p2203 p2203) (node v2 v2))) v2) := c3_intro p2203 p2204 v2
                rw [op_c3 hn249 hn250 hy251]
                show (node (node (node p2203 p2203) (node (node (node p2203 p2203) (node p2203 p2203)) (node p2204 p2204))) p2204) = (node (node (node p2203 p2203) (node (node (node p2203 p2203) (node p2203 p2203)) (node p2204 p2204))) p2204)
                rfl
              · have hn252 : ¬ c6 (node v0 v1) v0 := by
                  intro h
                  obtain ⟨p2370, p2371, p2372, ea, eb⟩ := c6_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                rw [op_free hn220 hn221 hn222 hn223 hm224 hn252]
                show v0 = (op (node v1 v1) (op (op v0 (op (node (node v0 v1) v0) (op v2 v2))) v2))
                have hn253 : ¬ c1 v2 v2 := by
                  intro h
                  obtain ⟨p2373, p2374, p2375, p2376, p2377, p2378, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn254 : ¬ c2 v2 v2 := by
                  intro h
                  obtain ⟨p2379, p2380, p2381, p2382, p2383, p2384, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn255 : ¬ c3 v2 v2 := by
                  intro h
                  obtain ⟨p2385, p2386, p2387, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn256 : ¬ c4 v2 v2 := by
                  intro h
                  obtain ⟨p2388, p2389, p2390, p2391, p2392, p2393, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn257 : ¬ c5 v2 v2 := by
                  intro h
                  obtain ⟨p2394, p2395, p2396, p2397, p2398, ea, eb⟩ := c5_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn258 : ¬ c6 v2 v2 := by
                  intro h
                  obtain ⟨p2399, p2400, p2401, ea, eb⟩ := c6_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                rw [op_free hn253 hn254 hn255 hn256 hn257 hn258]
                show v0 = (op (node v1 v1) (op (op v0 (op (node (node v0 v1) v0) (node v2 v2))) v2))
                have hn259 : ¬ c1 (node (node v0 v1) v0) (node v2 v2) := by
                  intro h
                  obtain ⟨p2402, p2403, p2404, p2405, p2406, p2407, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn260 : ¬ c2 (node (node v0 v1) v0) (node v2 v2) := by
                  intro h
                  obtain ⟨p2408, p2409, p2410, p2411, p2412, p2413, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn261 : ¬ c3 (node (node v0 v1) v0) (node v2 v2) := by
                  intro h
                  obtain ⟨p2414, p2415, p2416, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn262 : ¬ c4 (node (node v0 v1) v0) (node v2 v2) := by
                  intro h
                  obtain ⟨p2417, p2418, p2419, p2420, p2421, p2422, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn263 : ¬ c5 (node (node v0 v1) v0) (node v2 v2) := by
                  intro h
                  obtain ⟨p2423, p2424, p2425, p2426, p2427, ea, eb⟩ := c5_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn264 : ¬ c6 (node (node v0 v1) v0) (node v2 v2) := by
                  intro h
                  obtain ⟨p2428, p2429, p2430, ea, eb⟩ := c6_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                rw [op_free hn259 hn260 hn261 hn262 hn263 hn264]
                show v0 = (op (node v1 v1) (op (op v0 (node (node (node v0 v1) v0) (node v2 v2))) v2))
                have hn265 : ¬ c1 v0 (node (node (node v0 v1) v0) (node v2 v2)) := by
                  intro h
                  obtain ⟨p2431, p2432, p2433, p2434, p2435, p2436, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn266 : ¬ c2 v0 (node (node (node v0 v1) v0) (node v2 v2)) := by
                  intro h
                  obtain ⟨p2437, p2438, p2439, p2440, p2441, p2442, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn267 : ¬ c3 v0 (node (node (node v0 v1) v0) (node v2 v2)) := by
                  intro h
                  obtain ⟨p2443, p2444, p2445, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn268 : ¬ c4 v0 (node (node (node v0 v1) v0) (node v2 v2)) := by
                  intro h
                  obtain ⟨p2446, p2447, p2448, p2449, p2450, p2451, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn269 : ¬ c5 v0 (node (node (node v0 v1) v0) (node v2 v2)) := by
                  intro h
                  obtain ⟨p2452, p2453, p2454, p2455, p2456, ea, eb⟩ := c5_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn270 : ¬ c6 v0 (node (node (node v0 v1) v0) (node v2 v2)) := by
                  intro h
                  obtain ⟨p2457, p2458, p2459, ea, eb⟩ := c6_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                rw [op_free hn265 hn266 hn267 hn268 hn269 hn270]
                show v0 = (op (node v1 v1) (op (node v0 (node (node (node v0 v1) v0) (node v2 v2))) v2))
                have hn271 : ¬ c1 (node v0 (node (node (node v0 v1) v0) (node v2 v2))) v2 := by
                  intro h
                  obtain ⟨p2460, p2461, p2462, p2463, p2464, p2465, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn272 : ¬ c2 (node v0 (node (node (node v0 v1) v0) (node v2 v2))) v2 := by
                  intro h
                  obtain ⟨p2466, p2467, p2468, p2469, p2470, p2471, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn273 : ¬ c3 (node v0 (node (node (node v0 v1) v0) (node v2 v2))) v2 := by
                  intro h
                  obtain ⟨p2472, p2473, p2474, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn274 : ¬ c4 (node v0 (node (node (node v0 v1) v0) (node v2 v2))) v2 := by
                  intro h
                  obtain ⟨p2475, p2476, p2477, p2478, p2479, p2480, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn275 : ¬ c5 (node v0 (node (node (node v0 v1) v0) (node v2 v2))) v2 := by
                  intro h
                  obtain ⟨p2481, p2482, p2483, p2484, p2485, ea, eb⟩ := c5_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn276 : ¬ c6 (node v0 (node (node (node v0 v1) v0) (node v2 v2))) v2 := by
                  intro h
                  obtain ⟨p2486, p2487, p2488, ea, eb⟩ := c6_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                rw [op_free hn271 hn272 hn273 hn274 hn275 hn276]
                show v0 = (op (node v1 v1) (node (node v0 (node (node (node v0 v1) v0) (node v2 v2))) v2))
                have hn277 : ¬ c1 (node v1 v1) (node (node v0 (node (node (node v0 v1) v0) (node v2 v2))) v2) := by
                  intro h
                  obtain ⟨p2489, p2490, p2491, p2492, p2493, p2494, ea, eb⟩ := c1_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn278 : ¬ c2 (node v1 v1) (node (node v0 (node (node (node v0 v1) v0) (node v2 v2))) v2) := by
                  intro h
                  obtain ⟨p2495, p2496, p2497, p2498, p2499, p2500, ea, eb⟩ := c2_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn279 : ¬ c3 (node v1 v1) (node (node v0 (node (node (node v0 v1) v0) (node v2 v2))) v2) := by
                  intro h
                  obtain ⟨p2501, p2502, p2503, ea, eb⟩ := c3_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn280 : ¬ c4 (node v1 v1) (node (node v0 (node (node (node v0 v1) v0) (node v2 v2))) v2) := by
                  intro h
                  obtain ⟨p2504, p2505, p2506, p2507, p2508, p2509, ea, eb⟩ := c4_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hn281 : ¬ c5 (node v1 v1) (node (node v0 (node (node (node v0 v1) v0) (node v2 v2))) v2) := by
                  intro h
                  obtain ⟨p2510, p2511, p2512, p2513, p2514, ea, eb⟩ := c5_elim h
                  have s1 := congrArg sz ea
                  have s2 := congrArg sz eb
                  first
                    | ((try simp only [sz] at s1); (try simp only [sz] at s2); omega)
                    | grind [sz]
                have hy282 : c6 (node v1 v1) (node (node v0 (node (node (node v0 v1) v0) (node v2 v2))) v2) := c6_intro v1 v0 v2
                rw [op_c6 hn277 hn278 hn279 hn280 hn281 hy282]
                show v0 = v0
                rfl

end MDLab.TermModel.A601e045a9f

#print axioms MDLab.TermModel.A601e045a9f.law
