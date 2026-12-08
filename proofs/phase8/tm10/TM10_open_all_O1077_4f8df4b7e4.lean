/-!
# A term model for  x = (y*y)*((x*(((x*y)*x)*(z*z)))*z)  (6 rules; mode nf; the law itself)

Written by p8/leanmodel10.py from an exact completion (p8/kb9.py).  Carrier: the binary trees in normal form (no subterm is an instance of a left side);
product: the first rule whose left side the pair matches, else the node.  Core Lean 4, no imports.
-/

set_option linter.unusedVariables false

namespace MDLab.TM10.A4f8df4b7e4

inductive Tr where
  | leaf : Nat → Tr
  | node : Tr → Tr → Tr
  deriving DecidableEq

open Tr

def sz : Tr → Nat
  | leaf _ => 1
  | node a b => sz a + sz b + 1

/-- x is a proper subterm of t (the certificate of an occurs-check cycle is a path) -/
inductive Psub : Tr → Tr → Prop
  | l (a b : Tr) : Psub a (node a b)
  | r (a b : Tr) : Psub b (node a b)
  | tl {x a b : Tr} : Psub x a → Psub x (node a b)
  | tr {x a b : Tr} : Psub x b → Psub x (node a b)

theorem Psub.sz_lt {x t : Tr} (h : Psub x t) : sz x < sz t := by
  induction h with
  | l a b => simp only [sz]; omega
  | r a b => simp only [sz]; omega
  | tl _ ih => simp only [sz]; omega
  | tr _ ih => simp only [sz]; omega

def l : Tr → Tr
  | node a _ => a
  | t => t

def r : Tr → Tr
  | node _ b => b
  | t => t

/-- rule 1:  (node X0 X0) * (node (node X1 (node (node (node X1 X0) X1) (node X2 X2))) X2)  ->  X1 -/
def c1 (a b : Tr) : Prop := a = (node (l a) (l a)) ∧ b = (node (node (l (l b)) (node (node (node (l (l b)) (l a)) (l (l b))) (node (l (r (r (l b)))) (l (r (r (l b))))))) (l (r (r (l b)))))

instance (a b : Tr) : Decidable (c1 a b) := by unfold c1; exact inferInstance

theorem c1_elim {a b : Tr} (h : c1 a b) : ∃ X0 X1 X2, a = (node X0 X0) ∧ b = (node (node X1 (node (node (node X1 X0) X1) (node X2 X2))) X2) :=
  ⟨(l a), (l (l b)), (l (r (r (l b)))), h.1, h.2⟩

theorem c1_intro (X0 X1 X2 : Tr) : c1 (node X0 X0) (node (node X1 (node (node (node X1 X0) X1) (node X2 X2))) X2) := by
  simp [c1, l, r]

/-- rule 2:  (node (node (node X0 (node (node X1 X0) (node X2 X2))) X2) (node (node X0 (node (node X1 X0) (node X2 X2))) X2)) * (node (node (node X3 X3) (node (node X0 (node X3 X3)) (node X4 X4))) X4)  ->  (node X3 X3) -/
def c2 (a b : Tr) : Prop := a = (node (node (node (l (l (l a))) (node (node (l (l (r (l (l a))))) (l (l (l a)))) (node (l (r (r (l (l a))))) (l (r (r (l (l a)))))))) (l (r (r (l (l a)))))) (node (node (l (l (l a))) (node (node (l (l (r (l (l a))))) (l (l (l a)))) (node (l (r (r (l (l a))))) (l (r (r (l (l a)))))))) (l (r (r (l (l a))))))) ∧ b = (node (node (node (l (l (l b))) (l (l (l b)))) (node (node (l (l (l a))) (node (l (l (l b))) (l (l (l b))))) (node (l (r (r (l b)))) (l (r (r (l b))))))) (l (r (r (l b)))))

instance (a b : Tr) : Decidable (c2 a b) := by unfold c2; exact inferInstance

theorem c2_elim {a b : Tr} (h : c2 a b) : ∃ X0 X1 X2 X3 X4, a = (node (node (node X0 (node (node X1 X0) (node X2 X2))) X2) (node (node X0 (node (node X1 X0) (node X2 X2))) X2)) ∧ b = (node (node (node X3 X3) (node (node X0 (node X3 X3)) (node X4 X4))) X4) :=
  ⟨(l (l (l a))), (l (l (r (l (l a))))), (l (r (r (l (l a))))), (l (l (l b))), (l (r (r (l b)))), h.1, h.2⟩

theorem c2_intro (X0 X1 X2 X3 X4 : Tr) : c2 (node (node (node X0 (node (node X1 X0) (node X2 X2))) X2) (node (node X0 (node (node X1 X0) (node X2 X2))) X2)) (node (node (node X3 X3) (node (node X0 (node X3 X3)) (node X4 X4))) X4) := by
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

/-- rule 5:  (node (node (node (node (node (node X0 X0) (node (node X1 (node X0 X0)) (node X2 X2))) X2) (node (node X0 X0) (node X3 X3))) X3) (node (node (node (node (node X0 X0) (node (node X1 (node X0 X0)) (node X2 X2))) X2) (node (node X0 X0) (node X3 X3))) X3)) * (node (node (node X4 X4) (node (node (node (node (node X0 X0) (node (node X1 (node X0 X0)) (node X2 X2))) X2) (node X4 X4)) (node X5 X5))) X5)  ->  (node X4 X4) -/
def c5 (a b : Tr) : Prop := a = (node (node (node (node (node (node (l (l (l (l (l (l a)))))) (l (l (l (l (l (l a))))))) (node (node (l (l (r (l (l (l (l a))))))) (node (l (l (l (l (l (l a)))))) (l (l (l (l (l (l a)))))))) (node (l (r (r (l (l (l (l a))))))) (l (r (r (l (l (l (l a)))))))))) (l (r (r (l (l (l (l a)))))))) (node (node (l (l (l (l (l (l a)))))) (l (l (l (l (l (l a))))))) (node (l (r (r (l (l a))))) (l (r (r (l (l a)))))))) (l (r (r (l (l a)))))) (node (node (node (node (node (l (l (l (l (l (l a)))))) (l (l (l (l (l (l a))))))) (node (node (l (l (r (l (l (l (l a))))))) (node (l (l (l (l (l (l a)))))) (l (l (l (l (l (l a)))))))) (node (l (r (r (l (l (l (l a))))))) (l (r (r (l (l (l (l a)))))))))) (l (r (r (l (l (l (l a)))))))) (node (node (l (l (l (l (l (l a)))))) (l (l (l (l (l (l a))))))) (node (l (r (r (l (l a))))) (l (r (r (l (l a)))))))) (l (r (r (l (l a))))))) ∧ b = (node (node (node (l (l (l b))) (l (l (l b)))) (node (node (node (node (node (l (l (l (l (l (l a)))))) (l (l (l (l (l (l a))))))) (node (node (l (l (r (l (l (l (l a))))))) (node (l (l (l (l (l (l a)))))) (l (l (l (l (l (l a)))))))) (node (l (r (r (l (l (l (l a))))))) (l (r (r (l (l (l (l a)))))))))) (l (r (r (l (l (l (l a)))))))) (node (l (l (l b))) (l (l (l b))))) (node (l (r (r (l b)))) (l (r (r (l b))))))) (l (r (r (l b)))))

instance (a b : Tr) : Decidable (c5 a b) := by unfold c5; exact inferInstance

theorem c5_elim {a b : Tr} (h : c5 a b) : ∃ X0 X1 X2 X3 X4 X5, a = (node (node (node (node (node (node X0 X0) (node (node X1 (node X0 X0)) (node X2 X2))) X2) (node (node X0 X0) (node X3 X3))) X3) (node (node (node (node (node X0 X0) (node (node X1 (node X0 X0)) (node X2 X2))) X2) (node (node X0 X0) (node X3 X3))) X3)) ∧ b = (node (node (node X4 X4) (node (node (node (node (node X0 X0) (node (node X1 (node X0 X0)) (node X2 X2))) X2) (node X4 X4)) (node X5 X5))) X5) :=
  ⟨(l (l (l (l (l (l a)))))), (l (l (r (l (l (l (l a))))))), (l (r (r (l (l (l (l a))))))), (l (r (r (l (l a))))), (l (l (l b))), (l (r (r (l b)))), h.1, h.2⟩

theorem c5_intro (X0 X1 X2 X3 X4 X5 : Tr) : c5 (node (node (node (node (node (node X0 X0) (node (node X1 (node X0 X0)) (node X2 X2))) X2) (node (node X0 X0) (node X3 X3))) X3) (node (node (node (node (node X0 X0) (node (node X1 (node X0 X0)) (node X2 X2))) X2) (node (node X0 X0) (node X3 X3))) X3)) (node (node (node X4 X4) (node (node (node (node (node X0 X0) (node (node X1 (node X0 X0)) (node X2 X2))) X2) (node X4 X4)) (node X5 X5))) X5) := by
  simp [c5, l, r]

/-- rule 6:  (node (node (node (node (node (node (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) (node X1 X1))) X1) (node (node X0 X0) (node X2 X2))) X2) (node (node (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) (node X1 X1))) X1) (node X3 X3))) X3) (node (node (node (node (node (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) (node X1 X1))) X1) (node (node X0 X0) (node X2 X2))) X2) (node (node (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) (node X1 X1))) X1) (node X3 X3))) X3)) * (node (node (node X4 X4) (node (node (node (node (node (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) (node X1 X1))) X1) (node (node X0 X0) (node X2 X2))) X2) (node X4 X4)) (node X5 X5))) X5)  ->  (node X4 X4) -/
def c6 (a b : Tr) : Prop := a = (node (node (node (node (node (node (node (node (l (l (l (l (l (l (l (l a)))))))) (l (l (l (l (l (l (l (l a))))))))) (node (node (node (l (l (l (l (l (l (l (l a)))))))) (l (l (l (l (l (l (l (l a))))))))) (node (l (l (l (l (l (l (l (l a)))))))) (l (l (l (l (l (l (l (l a)))))))))) (node (l (r (r (l (l (l (l (l (l a))))))))) (l (r (r (l (l (l (l (l (l a)))))))))))) (l (r (r (l (l (l (l (l (l a)))))))))) (node (node (l (l (l (l (l (l (l (l a)))))))) (l (l (l (l (l (l (l (l a))))))))) (node (l (r (r (l (l (l (l a))))))) (l (r (r (l (l (l (l a)))))))))) (l (r (r (l (l (l (l a)))))))) (node (node (node (node (l (l (l (l (l (l (l (l a)))))))) (l (l (l (l (l (l (l (l a))))))))) (node (node (node (l (l (l (l (l (l (l (l a)))))))) (l (l (l (l (l (l (l (l a))))))))) (node (l (l (l (l (l (l (l (l a)))))))) (l (l (l (l (l (l (l (l a)))))))))) (node (l (r (r (l (l (l (l (l (l a))))))))) (l (r (r (l (l (l (l (l (l a)))))))))))) (l (r (r (l (l (l (l (l (l a)))))))))) (node (l (r (r (l (l a))))) (l (r (r (l (l a)))))))) (l (r (r (l (l a)))))) (node (node (node (node (node (node (node (l (l (l (l (l (l (l (l a)))))))) (l (l (l (l (l (l (l (l a))))))))) (node (node (node (l (l (l (l (l (l (l (l a)))))))) (l (l (l (l (l (l (l (l a))))))))) (node (l (l (l (l (l (l (l (l a)))))))) (l (l (l (l (l (l (l (l a)))))))))) (node (l (r (r (l (l (l (l (l (l a))))))))) (l (r (r (l (l (l (l (l (l a)))))))))))) (l (r (r (l (l (l (l (l (l a)))))))))) (node (node (l (l (l (l (l (l (l (l a)))))))) (l (l (l (l (l (l (l (l a))))))))) (node (l (r (r (l (l (l (l a))))))) (l (r (r (l (l (l (l a)))))))))) (l (r (r (l (l (l (l a)))))))) (node (node (node (node (l (l (l (l (l (l (l (l a)))))))) (l (l (l (l (l (l (l (l a))))))))) (node (node (node (l (l (l (l (l (l (l (l a)))))))) (l (l (l (l (l (l (l (l a))))))))) (node (l (l (l (l (l (l (l (l a)))))))) (l (l (l (l (l (l (l (l a)))))))))) (node (l (r (r (l (l (l (l (l (l a))))))))) (l (r (r (l (l (l (l (l (l a)))))))))))) (l (r (r (l (l (l (l (l (l a)))))))))) (node (l (r (r (l (l a))))) (l (r (r (l (l a)))))))) (l (r (r (l (l a))))))) ∧ b = (node (node (node (l (l (l b))) (l (l (l b)))) (node (node (node (node (node (node (node (l (l (l (l (l (l (l (l a)))))))) (l (l (l (l (l (l (l (l a))))))))) (node (node (node (l (l (l (l (l (l (l (l a)))))))) (l (l (l (l (l (l (l (l a))))))))) (node (l (l (l (l (l (l (l (l a)))))))) (l (l (l (l (l (l (l (l a)))))))))) (node (l (r (r (l (l (l (l (l (l a))))))))) (l (r (r (l (l (l (l (l (l a)))))))))))) (l (r (r (l (l (l (l (l (l a)))))))))) (node (node (l (l (l (l (l (l (l (l a)))))))) (l (l (l (l (l (l (l (l a))))))))) (node (l (r (r (l (l (l (l a))))))) (l (r (r (l (l (l (l a)))))))))) (l (r (r (l (l (l (l a)))))))) (node (l (l (l b))) (l (l (l b))))) (node (l (r (r (l b)))) (l (r (r (l b))))))) (l (r (r (l b)))))

instance (a b : Tr) : Decidable (c6 a b) := by unfold c6; exact inferInstance

theorem c6_elim {a b : Tr} (h : c6 a b) : ∃ X0 X1 X2 X3 X4 X5, a = (node (node (node (node (node (node (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) (node X1 X1))) X1) (node (node X0 X0) (node X2 X2))) X2) (node (node (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) (node X1 X1))) X1) (node X3 X3))) X3) (node (node (node (node (node (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) (node X1 X1))) X1) (node (node X0 X0) (node X2 X2))) X2) (node (node (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) (node X1 X1))) X1) (node X3 X3))) X3)) ∧ b = (node (node (node X4 X4) (node (node (node (node (node (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) (node X1 X1))) X1) (node (node X0 X0) (node X2 X2))) X2) (node X4 X4)) (node X5 X5))) X5) :=
  ⟨(l (l (l (l (l (l (l (l a)))))))), (l (r (r (l (l (l (l (l (l a))))))))), (l (r (r (l (l (l (l a))))))), (l (r (r (l (l a))))), (l (l (l b))), (l (r (r (l b)))), h.1, h.2⟩

theorem c6_intro (X0 X1 X2 X3 X4 X5 : Tr) : c6 (node (node (node (node (node (node (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) (node X1 X1))) X1) (node (node X0 X0) (node X2 X2))) X2) (node (node (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) (node X1 X1))) X1) (node X3 X3))) X3) (node (node (node (node (node (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) (node X1 X1))) X1) (node (node X0 X0) (node X2 X2))) X2) (node (node (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) (node X1 X1))) X1) (node X3 X3))) X3)) (node (node (node X4 X4) (node (node (node (node (node (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) (node X1 X1))) X1) (node (node X0 X0) (node X2 X2))) X2) (node X4 X4)) (node X5 X5))) X5) := by
  simp [c6, l, r]

def op (a b : Tr) : Tr := if c1 a b then (l (l b)) else if c2 a b then (node (l (l (l b))) (l (l (l b)))) else if c3 a b then (node (node (node (l (l (l (l a)))) (l (l (l (l a))))) (node (node (node (l (l (l (l a)))) (l (l (l (l a))))) (node (l (l (l (l a)))) (l (l (l (l a)))))) (node (l (r (r (l (l a))))) (l (r (r (l (l a)))))))) (l (r (r (l (l a)))))) else if c4 a b then (node (l (l (l b))) (l (l (l b)))) else if c5 a b then (node (l (l (l b))) (l (l (l b)))) else if c6 a b then (node (l (l (l b))) (l (l (l b)))) else node a b

theorem op_free {a b : Tr} (h1 : ¬ c1 a b) (h2 : ¬ c2 a b) (h3 : ¬ c3 a b) (h4 : ¬ c4 a b) (h5 : ¬ c5 a b) (h6 : ¬ c6 a b) : op a b = node a b := by
  rw [op, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_right h5, ite_eq_right h6]

theorem op_c1 (X0 X1 X2 : Tr)  : op (node X0 X0) (node (node X1 (node (node (node X1 X0) X1) (node X2 X2))) X2) = X1 := by
  rw [op, if_pos (c1_intro X0 X1 X2)] <;> rfl

theorem op_c2 (X0 X1 X2 X3 X4 : Tr) (h1 : ¬ c1 (node (node (node X0 (node (node X1 X0) (node X2 X2))) X2) (node (node X0 (node (node X1 X0) (node X2 X2))) X2)) (node (node (node X3 X3) (node (node X0 (node X3 X3)) (node X4 X4))) X4)) : op (node (node (node X0 (node (node X1 X0) (node X2 X2))) X2) (node (node X0 (node (node X1 X0) (node X2 X2))) X2)) (node (node (node X3 X3) (node (node X0 (node X3 X3)) (node X4 X4))) X4) = (node X3 X3) := by
  rw [op, ite_eq_right h1, if_pos (c2_intro X0 X1 X2 X3 X4)] <;> rfl

theorem op_c3 (X0 X1 X2 : Tr) (h1 : ¬ c1 (node (node (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) (node X1 X1))) X1) (node (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) (node X1 X1))) X1)) (node (node (node (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) (node X1 X1))) X1) (node (node X0 X0) (node X2 X2))) X2)) (h2 : ¬ c2 (node (node (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) (node X1 X1))) X1) (node (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) (node X1 X1))) X1)) (node (node (node (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) (node X1 X1))) X1) (node (node X0 X0) (node X2 X2))) X2)) : op (node (node (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) (node X1 X1))) X1) (node (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) (node X1 X1))) X1)) (node (node (node (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) (node X1 X1))) X1) (node (node X0 X0) (node X2 X2))) X2) = (node (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) (node X1 X1))) X1) := by
  rw [op, ite_eq_right h1, ite_eq_right h2, if_pos (c3_intro X0 X1 X2)] <;> rfl

theorem op_c4 (X0 X1 X2 X3 X4 X5 : Tr) (h1 : ¬ c1 (node (node (node (node (node X0 (node (node (node X0 X1) X0) (node X2 X2))) X2) (node X0 (node X3 X3))) X3) (node (node (node (node X0 (node (node (node X0 X1) X0) (node X2 X2))) X2) (node X0 (node X3 X3))) X3)) (node (node (node X4 X4) (node (node (node (node X0 (node (node (node X0 X1) X0) (node X2 X2))) X2) (node X4 X4)) (node X5 X5))) X5)) (h2 : ¬ c2 (node (node (node (node (node X0 (node (node (node X0 X1) X0) (node X2 X2))) X2) (node X0 (node X3 X3))) X3) (node (node (node (node X0 (node (node (node X0 X1) X0) (node X2 X2))) X2) (node X0 (node X3 X3))) X3)) (node (node (node X4 X4) (node (node (node (node X0 (node (node (node X0 X1) X0) (node X2 X2))) X2) (node X4 X4)) (node X5 X5))) X5)) (h3 : ¬ c3 (node (node (node (node (node X0 (node (node (node X0 X1) X0) (node X2 X2))) X2) (node X0 (node X3 X3))) X3) (node (node (node (node X0 (node (node (node X0 X1) X0) (node X2 X2))) X2) (node X0 (node X3 X3))) X3)) (node (node (node X4 X4) (node (node (node (node X0 (node (node (node X0 X1) X0) (node X2 X2))) X2) (node X4 X4)) (node X5 X5))) X5)) : op (node (node (node (node (node X0 (node (node (node X0 X1) X0) (node X2 X2))) X2) (node X0 (node X3 X3))) X3) (node (node (node (node X0 (node (node (node X0 X1) X0) (node X2 X2))) X2) (node X0 (node X3 X3))) X3)) (node (node (node X4 X4) (node (node (node (node X0 (node (node (node X0 X1) X0) (node X2 X2))) X2) (node X4 X4)) (node X5 X5))) X5) = (node X4 X4) := by
  rw [op, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, if_pos (c4_intro X0 X1 X2 X3 X4 X5)] <;> rfl

theorem op_c5 (X0 X1 X2 X3 X4 X5 : Tr) (h1 : ¬ c1 (node (node (node (node (node (node X0 X0) (node (node X1 (node X0 X0)) (node X2 X2))) X2) (node (node X0 X0) (node X3 X3))) X3) (node (node (node (node (node X0 X0) (node (node X1 (node X0 X0)) (node X2 X2))) X2) (node (node X0 X0) (node X3 X3))) X3)) (node (node (node X4 X4) (node (node (node (node (node X0 X0) (node (node X1 (node X0 X0)) (node X2 X2))) X2) (node X4 X4)) (node X5 X5))) X5)) (h2 : ¬ c2 (node (node (node (node (node (node X0 X0) (node (node X1 (node X0 X0)) (node X2 X2))) X2) (node (node X0 X0) (node X3 X3))) X3) (node (node (node (node (node X0 X0) (node (node X1 (node X0 X0)) (node X2 X2))) X2) (node (node X0 X0) (node X3 X3))) X3)) (node (node (node X4 X4) (node (node (node (node (node X0 X0) (node (node X1 (node X0 X0)) (node X2 X2))) X2) (node X4 X4)) (node X5 X5))) X5)) (h3 : ¬ c3 (node (node (node (node (node (node X0 X0) (node (node X1 (node X0 X0)) (node X2 X2))) X2) (node (node X0 X0) (node X3 X3))) X3) (node (node (node (node (node X0 X0) (node (node X1 (node X0 X0)) (node X2 X2))) X2) (node (node X0 X0) (node X3 X3))) X3)) (node (node (node X4 X4) (node (node (node (node (node X0 X0) (node (node X1 (node X0 X0)) (node X2 X2))) X2) (node X4 X4)) (node X5 X5))) X5)) (h4 : ¬ c4 (node (node (node (node (node (node X0 X0) (node (node X1 (node X0 X0)) (node X2 X2))) X2) (node (node X0 X0) (node X3 X3))) X3) (node (node (node (node (node X0 X0) (node (node X1 (node X0 X0)) (node X2 X2))) X2) (node (node X0 X0) (node X3 X3))) X3)) (node (node (node X4 X4) (node (node (node (node (node X0 X0) (node (node X1 (node X0 X0)) (node X2 X2))) X2) (node X4 X4)) (node X5 X5))) X5)) : op (node (node (node (node (node (node X0 X0) (node (node X1 (node X0 X0)) (node X2 X2))) X2) (node (node X0 X0) (node X3 X3))) X3) (node (node (node (node (node X0 X0) (node (node X1 (node X0 X0)) (node X2 X2))) X2) (node (node X0 X0) (node X3 X3))) X3)) (node (node (node X4 X4) (node (node (node (node (node X0 X0) (node (node X1 (node X0 X0)) (node X2 X2))) X2) (node X4 X4)) (node X5 X5))) X5) = (node X4 X4) := by
  rw [op, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, if_pos (c5_intro X0 X1 X2 X3 X4 X5)] <;> rfl

theorem op_c6 (X0 X1 X2 X3 X4 X5 : Tr) (h1 : ¬ c1 (node (node (node (node (node (node (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) (node X1 X1))) X1) (node (node X0 X0) (node X2 X2))) X2) (node (node (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) (node X1 X1))) X1) (node X3 X3))) X3) (node (node (node (node (node (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) (node X1 X1))) X1) (node (node X0 X0) (node X2 X2))) X2) (node (node (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) (node X1 X1))) X1) (node X3 X3))) X3)) (node (node (node X4 X4) (node (node (node (node (node (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) (node X1 X1))) X1) (node (node X0 X0) (node X2 X2))) X2) (node X4 X4)) (node X5 X5))) X5)) (h2 : ¬ c2 (node (node (node (node (node (node (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) (node X1 X1))) X1) (node (node X0 X0) (node X2 X2))) X2) (node (node (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) (node X1 X1))) X1) (node X3 X3))) X3) (node (node (node (node (node (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) (node X1 X1))) X1) (node (node X0 X0) (node X2 X2))) X2) (node (node (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) (node X1 X1))) X1) (node X3 X3))) X3)) (node (node (node X4 X4) (node (node (node (node (node (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) (node X1 X1))) X1) (node (node X0 X0) (node X2 X2))) X2) (node X4 X4)) (node X5 X5))) X5)) (h3 : ¬ c3 (node (node (node (node (node (node (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) (node X1 X1))) X1) (node (node X0 X0) (node X2 X2))) X2) (node (node (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) (node X1 X1))) X1) (node X3 X3))) X3) (node (node (node (node (node (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) (node X1 X1))) X1) (node (node X0 X0) (node X2 X2))) X2) (node (node (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) (node X1 X1))) X1) (node X3 X3))) X3)) (node (node (node X4 X4) (node (node (node (node (node (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) (node X1 X1))) X1) (node (node X0 X0) (node X2 X2))) X2) (node X4 X4)) (node X5 X5))) X5)) (h4 : ¬ c4 (node (node (node (node (node (node (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) (node X1 X1))) X1) (node (node X0 X0) (node X2 X2))) X2) (node (node (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) (node X1 X1))) X1) (node X3 X3))) X3) (node (node (node (node (node (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) (node X1 X1))) X1) (node (node X0 X0) (node X2 X2))) X2) (node (node (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) (node X1 X1))) X1) (node X3 X3))) X3)) (node (node (node X4 X4) (node (node (node (node (node (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) (node X1 X1))) X1) (node (node X0 X0) (node X2 X2))) X2) (node X4 X4)) (node X5 X5))) X5)) (h5 : ¬ c5 (node (node (node (node (node (node (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) (node X1 X1))) X1) (node (node X0 X0) (node X2 X2))) X2) (node (node (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) (node X1 X1))) X1) (node X3 X3))) X3) (node (node (node (node (node (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) (node X1 X1))) X1) (node (node X0 X0) (node X2 X2))) X2) (node (node (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) (node X1 X1))) X1) (node X3 X3))) X3)) (node (node (node X4 X4) (node (node (node (node (node (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) (node X1 X1))) X1) (node (node X0 X0) (node X2 X2))) X2) (node X4 X4)) (node X5 X5))) X5)) : op (node (node (node (node (node (node (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) (node X1 X1))) X1) (node (node X0 X0) (node X2 X2))) X2) (node (node (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) (node X1 X1))) X1) (node X3 X3))) X3) (node (node (node (node (node (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) (node X1 X1))) X1) (node (node X0 X0) (node X2 X2))) X2) (node (node (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) (node X1 X1))) X1) (node X3 X3))) X3)) (node (node (node X4 X4) (node (node (node (node (node (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) (node X1 X1))) X1) (node (node X0 X0) (node X2 X2))) X2) (node X4 X4)) (node X5 X5))) X5) = (node X4 X4) := by
  rw [op, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_right h5, if_pos (c6_intro X0 X1 X2 X3 X4 X5)] <;> rfl

/-- normal form: no subterm is an instance of a left side -/
def NF : Tr → Prop
  | leaf _ => True
  | node a b => NF a ∧ NF b ∧ ¬ c1 a b ∧ ¬ c2 a b ∧ ¬ c3 a b ∧ ¬ c4 a b ∧ ¬ c5 a b ∧ ¬ c6 a b

theorem nf_l {a b : Tr} (h : NF (node a b)) : NF a := h.1

theorem nf_r {a b : Tr} (h : NF (node a b)) : NF b := h.2.1

theorem nf_c1 {a b : Tr} (h : NF (node a b)) : ¬ c1 a b := h.2.2.1

theorem nf_c2 {a b : Tr} (h : NF (node a b)) : ¬ c2 a b := h.2.2.2.1

theorem nf_c3 {a b : Tr} (h : NF (node a b)) : ¬ c3 a b := h.2.2.2.2.1

theorem nf_c4 {a b : Tr} (h : NF (node a b)) : ¬ c4 a b := h.2.2.2.2.2.1

theorem nf_c5 {a b : Tr} (h : NF (node a b)) : ¬ c5 a b := h.2.2.2.2.2.2.1

theorem nf_c6 {a b : Tr} (h : NF (node a b)) : ¬ c6 a b := h.2.2.2.2.2.2.2

theorem nf_mk {a b : Tr} (ha : NF a) (hb : NF b) (h1 : ¬ c1 a b) (h2 : ¬ c2 a b) (h3 : ¬ c3 a b) (h4 : ¬ c4 a b) (h5 : ¬ c5 a b) (h6 : ¬ c6 a b) : NF (node a b) := by
  unfold NF; exact ⟨ha, hb, h1, h2, h3, h4, h5, h6⟩

attribute [irreducible] op c1 c2 c3 c4 c5 c6

theorem ref1 (v0 : Tr) : ¬ c1 v0 v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.r _ _))))))

theorem ref2 (v0 : Tr) : ¬ c2 v0 v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, ea, eb⟩ := c2_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := e4.1
  subst e5
  exact absurd (congrArg sz e4.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref3 (v0 : Tr) : ¬ c3 v0 v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  exact absurd (congrArg sz e5.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref4 (v0 : Tr) : ¬ c4 v0 v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c4_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  exact absurd (congrArg sz e6.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref5 (v0 : Tr) : ¬ c5 v0 v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c5_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := Tr.node.inj e6.1
  exact absurd (congrArg sz e7.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref6 (v0 : Tr) : ¬ c6 v0 v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c6_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := Tr.node.inj e6.1
  have e8 := Tr.node.inj e7.1
  have e9 := Tr.node.inj e8.1
  exact absurd (congrArg sz e9.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref7 (v0 v1 : Tr) : ¬ c1 v0 (node v1 v1) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  exact absurd (congrArg sz e2.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.l _ _)))))

theorem ref8 (v0 v1 : Tr) : ¬ c2 v0 (node v1 v1) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, ea, eb⟩ := c2_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  exact absurd (congrArg sz e2.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.l _ _)))))

theorem ref9 (v0 v1 : Tr) : ¬ c3 v0 (node v1 v1) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  exact absurd (congrArg sz e2.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.l _ _)))))

theorem ref10 (v0 v1 : Tr) : ¬ c4 v0 (node v1 v1) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c4_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  exact absurd (congrArg sz e2.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.l _ _)))))

theorem ref11 (v0 v1 : Tr) : ¬ c5 v0 (node v1 v1) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c5_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  exact absurd (congrArg sz e2.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.l _ _)))))

theorem ref12 (v0 v1 : Tr) : ¬ c6 v0 (node v1 v1) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c6_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  exact absurd (congrArg sz e2.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.l _ _)))))

theorem ref13 (v0 v1 v2 : Tr) : ¬ c1 (node v0 (node v1 v1)) (node v2 v2) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := e1.2
  subst e3
  have e4 := Tr.node.inj eb
  have e5 := (e4.1).symm
  subst e5
  exact absurd (congrArg sz e4.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.l _ _)))))

theorem ref14 (v0 v1 v2 : Tr) : ¬ c2 (node v0 (node v1 v1)) (node v2 v2) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := (e3.1).symm
  subst e4
  exact absurd (congrArg sz e3.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.l _ _)))))

theorem ref15 (v0 v1 v2 : Tr) : ¬ c3 (node v0 (node v1 v1)) (node v2 v2) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := (e3.1).symm
  subst e4
  exact absurd (congrArg sz e3.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.l _ _)))))

theorem ref16 (v0 v1 v2 : Tr) : ¬ c4 (node v0 (node v1 v1)) (node v2 v2) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := (e3.1).symm
  subst e4
  exact absurd (congrArg sz e3.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.l _ _)))))

theorem ref17 (v0 v1 v2 : Tr) : ¬ c5 (node v0 (node v1 v1)) (node v2 v2) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := (e3.1).symm
  subst e4
  exact absurd (congrArg sz e3.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.l _ _)))))

theorem ref18 (v0 v1 v2 : Tr) : ¬ c6 (node v0 (node v1 v1)) (node v2 v2) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c6_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := (e3.1).symm
  subst e4
  exact absurd (congrArg sz e3.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.l _ _)))))

theorem ref19 (v0 v1 v2 : Tr) : ¬ c1 (node v0 v0) (node (node v1 (node v0 v0)) (node v2 v2)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj eb
  have e4 := Tr.node.inj e3.1
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  exact absurd (congrArg sz e6.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref20 (v0 v1 v2 : Tr) : ¬ c2 (node v0 v0) (node (node v1 (node v0 v0)) (node v2 v2)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj eb
  have e4 := Tr.node.inj e3.1
  have e5 := (e4.1).symm
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := Tr.node.inj e6.1
  exact absurd (congrArg sz e7.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref21 (v0 v1 v2 : Tr) : ¬ c3 (node v0 v0) (node (node v1 (node v0 v0)) (node v2 v2)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj eb
  have e4 := Tr.node.inj e3.1
  have e5 := (e4.1).symm
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := Tr.node.inj e6.1
  exact absurd (congrArg sz e7.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref22 (v0 v1 v2 : Tr) : ¬ c4 (node v0 v0) (node (node v1 (node v0 v0)) (node v2 v2)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj eb
  have e4 := Tr.node.inj e3.1
  have e5 := (e4.1).symm
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := Tr.node.inj e6.1
  have e8 := Tr.node.inj e7.1
  have e9 := Tr.node.inj e8.1
  exact absurd (congrArg sz e9.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref23 (v0 v1 v2 : Tr) : ¬ c5 (node v0 v0) (node (node v1 (node v0 v0)) (node v2 v2)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj eb
  have e4 := Tr.node.inj e3.1
  have e5 := (e4.1).symm
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := Tr.node.inj e6.1
  have e8 := Tr.node.inj e7.1
  have e9 := Tr.node.inj e8.1
  have e10 := Tr.node.inj e9.1
  exact absurd (congrArg sz e10.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref24 (v0 v1 v2 : Tr) : ¬ c6 (node v0 v0) (node (node v1 (node v0 v0)) (node v2 v2)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c6_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj eb
  have e4 := Tr.node.inj e3.1
  have e5 := (e4.1).symm
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := Tr.node.inj e6.1
  have e8 := Tr.node.inj e7.1
  have e9 := Tr.node.inj e8.1
  have e10 := Tr.node.inj e9.1
  have e11 := Tr.node.inj e10.1
  have e12 := Tr.node.inj e11.1
  exact absurd (congrArg sz e12.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref25 (v0 v1 v2 : Tr) : ¬ c1 (node (node v0 v0) (node (node v1 (node v0 v0)) (node v2 v2))) v2 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref26 (v0 v1 v2 : Tr) : ¬ c2 (node (node v0 v0) (node (node v1 (node v0 v0)) (node v2 v2))) v2 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := (e2.1).symm
  subst e3
  exact absurd (congrArg sz e2.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.l _ _)))))

theorem ref27 (v0 v1 v2 : Tr) : ¬ c3 (node (node v0 v0) (node (node v1 (node v0 v0)) (node v2 v2))) v2 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := (e2.1).symm
  subst e3
  exact absurd (congrArg sz e2.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.l _ _)))))

theorem ref28 (v0 v1 v2 : Tr) : ¬ c4 (node (node v0 v0) (node (node v1 (node v0 v0)) (node v2 v2))) v2 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := (e2.1).symm
  subst e3
  exact absurd (congrArg sz e2.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.l _ _)))))

theorem ref29 (v0 v1 v2 : Tr) : ¬ c5 (node (node v0 v0) (node (node v1 (node v0 v0)) (node v2 v2))) v2 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := (e2.1).symm
  subst e3
  exact absurd (congrArg sz e2.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.l _ _)))))

theorem ref30 (v0 v1 v2 : Tr) : ¬ c6 (node (node v0 v0) (node (node v1 (node v0 v0)) (node v2 v2))) v2 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c6_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := (e2.1).symm
  subst e3
  exact absurd (congrArg sz e2.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.l _ _)))))

theorem ref31 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node (node v0 (node (node (node v0 v1) v0) (node v2 v2))) v2) (node (node v0 (node (node (node v0 v1) v0) (node v2 v2))) v2)) (node (node (node v1 v1) (node (node v0 (node v1 v1)) (node v3 v3))) v3) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj eb
  have e4 := Tr.node.inj e3.1
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := Tr.node.inj e6.1
  exact absurd (congrArg sz e7.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.l _ _)))))

theorem ref32 (v0 v1 v2 v3 : Tr) : ¬ c1 (node v0 v0) (node (node (node v1 (node (node v2 v1) (node v3 v3))) v3) (node (node v1 (node (node v2 v1) (node v3 v3))) v3)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj eb
  have e4 := Tr.node.inj e3.1
  have e5 := e4.1
  subst e5
  exact absurd (congrArg sz e4.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.tr (Psub.l _ _))))))))

theorem ref33 (v0 v1 v2 v3 : Tr) : ¬ c2 (node v0 v0) (node (node (node v1 (node (node v2 v1) (node v3 v3))) v3) (node (node v1 (node (node v2 v1) (node v3 v3))) v3)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj eb
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  exact absurd (congrArg sz e5.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref34 (v0 v1 v2 v3 : Tr) : ¬ c3 (node v0 v0) (node (node (node v1 (node (node v2 v1) (node v3 v3))) v3) (node (node v1 (node (node v2 v1) (node v3 v3))) v3)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj eb
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := (e5.1).symm
  subst e6
  exact absurd (congrArg sz e5.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tr (Psub.tr (Psub.l _ _)))))))

theorem ref35 (v0 v1 v2 v3 : Tr) : ¬ c4 (node v0 v0) (node (node (node v1 (node (node v2 v1) (node v3 v3))) v3) (node (node v1 (node (node v2 v1) (node v3 v3))) v3)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj eb
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  exact absurd (congrArg sz e5.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref36 (v0 v1 v2 v3 : Tr) : ¬ c5 (node v0 v0) (node (node (node v1 (node (node v2 v1) (node v3 v3))) v3) (node (node v1 (node (node v2 v1) (node v3 v3))) v3)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj eb
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  exact absurd (congrArg sz e5.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref37 (v0 v1 v2 v3 : Tr) : ¬ c6 (node v0 v0) (node (node (node v1 (node (node v2 v1) (node v3 v3))) v3) (node (node v1 (node (node v2 v1) (node v3 v3))) v3)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c6_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj eb
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  exact absurd (congrArg sz e5.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref38 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node (node v0 v0) (node (node (node v1 (node (node v2 v1) (node v3 v3))) v3) (node (node v1 (node (node v2 v1) (node v3 v3))) v3))) (node v4 v4) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  have e5 := Tr.node.inj eb
  have e6 := (e5.1).symm
  subst e6
  exact absurd (congrArg sz e5.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.l _ _)))))

theorem ref39 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node (node v0 v0) (node (node (node v1 (node (node v2 v1) (node v3 v3))) v3) (node (node v1 (node (node v2 v1) (node v3 v3))) v3))) (node v4 v4) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := (e2.1).symm
  subst e3
  exact absurd (congrArg sz e2.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.l _ _)))))

theorem ref40 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node (node v0 v0) (node (node (node v1 (node (node v2 v1) (node v3 v3))) v3) (node (node v1 (node (node v2 v1) (node v3 v3))) v3))) (node v4 v4) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := (e2.1).symm
  subst e3
  exact absurd (congrArg sz e2.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.l _ _)))))

theorem ref41 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node (node v0 v0) (node (node (node v1 (node (node v2 v1) (node v3 v3))) v3) (node (node v1 (node (node v2 v1) (node v3 v3))) v3))) (node v4 v4) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := (e2.1).symm
  subst e3
  exact absurd (congrArg sz e2.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.l _ _)))))

theorem ref42 (v0 v1 v2 v3 v4 : Tr) : ¬ c5 (node (node v0 v0) (node (node (node v1 (node (node v2 v1) (node v3 v3))) v3) (node (node v1 (node (node v2 v1) (node v3 v3))) v3))) (node v4 v4) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := (e2.1).symm
  subst e3
  exact absurd (congrArg sz e2.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.l _ _)))))

theorem ref43 (v0 v1 v2 v3 v4 : Tr) : ¬ c6 (node (node v0 v0) (node (node (node v1 (node (node v2 v1) (node v3 v3))) v3) (node (node v1 (node (node v2 v1) (node v3 v3))) v3))) (node v4 v4) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c6_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := (e2.1).symm
  subst e3
  exact absurd (congrArg sz e2.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.l _ _)))))

theorem ref44 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node (node (node v0 (node (node v1 v0) (node v2 v2))) v2) (node (node v0 (node (node v1 v0) (node v2 v2))) v2)) (node (node (node v3 v3) (node (node (node v0 (node (node v1 v0) (node v2 v2))) v2) (node (node v0 (node (node v1 v0) (node v2 v2))) v2))) (node v4 v4)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj eb
  have e4 := Tr.node.inj e3.1
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := Tr.node.inj e6.1
  have e8 := Tr.node.inj e7.1
  have e9 := (e8.1).symm
  subst e9
  have e10 := Tr.node.inj e8.2
  have e11 := Tr.node.inj e10.1
  have e12 := (e11.1).symm
  subst e12
  have e13 := Tr.node.inj e11.2
  exact absurd (congrArg sz e13.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref45 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node (node (node v0 (node (node v1 v0) (node v2 v2))) v2) (node (node v0 (node (node v1 v0) (node v2 v2))) v2)) (node (node (node v3 v3) (node (node (node v0 (node (node v1 v0) (node v2 v2))) v2) (node (node v0 (node (node v1 v0) (node v2 v2))) v2))) (node v4 v4)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := e3.1
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := Tr.node.inj e5.1
  have e7 := e6.1
  subst e7
  have e8 := Tr.node.inj e5.2
  have e9 := e8.1
  subst e9
  have e10 := Tr.node.inj eb
  have e11 := Tr.node.inj e10.1
  have e12 := Tr.node.inj e11.1
  have e13 := e12.1
  subst e13
  have e14 := Tr.node.inj e11.2
  have e15 := Tr.node.inj e14.1
  exact absurd (congrArg sz e15.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref46 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node (node (node v0 (node (node v1 v0) (node v2 v2))) v2) (node (node v0 (node (node v1 v0) (node v2 v2))) v2)) (node (node (node v3 v3) (node (node (node v0 (node (node v1 v0) (node v2 v2))) v2) (node (node v0 (node (node v1 v0) (node v2 v2))) v2))) (node v4 v4)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := (e3.1).symm
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := Tr.node.inj e5.1
  have e7 := (e6.1).symm
  subst e7
  have e8 := Tr.node.inj e5.2
  have e9 := e8.1
  subst e9
  have e10 := Tr.node.inj eb
  have e11 := Tr.node.inj e10.1
  have e12 := Tr.node.inj e11.1
  have e13 := (e12.1).symm
  subst e13
  exact absurd (congrArg sz e12.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.l _ _)))))

theorem ref47 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node (node (node v0 (node (node v1 v0) (node v2 v2))) v2) (node (node v0 (node (node v1 v0) (node v2 v2))) v2)) (node (node (node v3 v3) (node (node (node v0 (node (node v1 v0) (node v2 v2))) v2) (node (node v0 (node (node v1 v0) (node v2 v2))) v2))) (node v4 v4)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := (e3.1).symm
  subst e4
  have e5 := Tr.node.inj e3.2
  exact absurd (congrArg sz e5.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.l _ _)))))

theorem ref48 (v0 v1 v2 v3 v4 : Tr) : ¬ c5 (node (node (node v0 (node (node v1 v0) (node v2 v2))) v2) (node (node v0 (node (node v1 v0) (node v2 v2))) v2)) (node (node (node v3 v3) (node (node (node v0 (node (node v1 v0) (node v2 v2))) v2) (node (node v0 (node (node v1 v0) (node v2 v2))) v2))) (node v4 v4)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := (e3.1).symm
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := Tr.node.inj e5.1
  have e7 := e6.1
  subst e7
  exact absurd (congrArg sz e6.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref49 (v0 v1 v2 v3 v4 : Tr) : ¬ c6 (node (node (node v0 (node (node v1 v0) (node v2 v2))) v2) (node (node v0 (node (node v1 v0) (node v2 v2))) v2)) (node (node (node v3 v3) (node (node (node v0 (node (node v1 v0) (node v2 v2))) v2) (node (node v0 (node (node v1 v0) (node v2 v2))) v2))) (node v4 v4)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c6_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := (e3.1).symm
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := Tr.node.inj e5.1
  have e7 := (e6.1).symm
  subst e7
  exact absurd (congrArg sz e6.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.tr (Psub.l _ _))))))))

theorem ref50 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node (node (node (node v0 (node (node v1 v0) (node v2 v2))) v2) (node (node v0 (node (node v1 v0) (node v2 v2))) v2)) (node (node (node v3 v3) (node (node (node v0 (node (node v1 v0) (node v2 v2))) v2) (node (node v0 (node (node v1 v0) (node v2 v2))) v2))) (node v4 v4))) v4 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := (e5.1).symm
  subst e6
  exact absurd (congrArg sz e5.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref51 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node (node (node (node v0 (node (node v1 v0) (node v2 v2))) v2) (node (node v0 (node (node v1 v0) (node v2 v2))) v2)) (node (node (node v3 v3) (node (node (node v0 (node (node v1 v0) (node v2 v2))) v2) (node (node v0 (node (node v1 v0) (node v2 v2))) v2))) (node v4 v4))) v4 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := e3.1
  subst e4
  exact absurd (congrArg sz e3.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tr (Psub.tr (Psub.l _ _)))))))

theorem ref52 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node (node (node (node v0 (node (node v1 v0) (node v2 v2))) v2) (node (node v0 (node (node v1 v0) (node v2 v2))) v2)) (node (node (node v3 v3) (node (node (node v0 (node (node v1 v0) (node v2 v2))) v2) (node (node v0 (node (node v1 v0) (node v2 v2))) v2))) (node v4 v4))) v4 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := e4.1
  subst e5
  exact absurd (congrArg sz e4.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref53 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node (node (node (node v0 (node (node v1 v0) (node v2 v2))) v2) (node (node v0 (node (node v1 v0) (node v2 v2))) v2)) (node (node (node v3 v3) (node (node (node v0 (node (node v1 v0) (node v2 v2))) v2) (node (node v0 (node (node v1 v0) (node v2 v2))) v2))) (node v4 v4))) v4 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := (e4.1).symm
  subst e5
  exact absurd (congrArg sz e4.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tr (Psub.tr (Psub.l _ _)))))))

theorem ref54 (v0 v1 v2 v3 v4 : Tr) : ¬ c5 (node (node (node (node v0 (node (node v1 v0) (node v2 v2))) v2) (node (node v0 (node (node v1 v0) (node v2 v2))) v2)) (node (node (node v3 v3) (node (node (node v0 (node (node v1 v0) (node v2 v2))) v2) (node (node v0 (node (node v1 v0) (node v2 v2))) v2))) (node v4 v4))) v4 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := (e4.1).symm
  subst e5
  exact absurd (congrArg sz e4.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tr (Psub.tr (Psub.l _ _)))))))

theorem ref55 (v0 v1 v2 v3 v4 : Tr) : ¬ c6 (node (node (node (node v0 (node (node v1 v0) (node v2 v2))) v2) (node (node v0 (node (node v1 v0) (node v2 v2))) v2)) (node (node (node v3 v3) (node (node (node v0 (node (node v1 v0) (node v2 v2))) v2) (node (node v0 (node (node v1 v0) (node v2 v2))) v2))) (node v4 v4))) v4 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c6_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := (e4.1).symm
  subst e5
  exact absurd (congrArg sz e4.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tr (Psub.tr (Psub.l _ _)))))))

theorem ref56 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 (node (node (node (node v0 v0) (node (node v1 (node v0 v0)) (node v2 v2))) v2) (node (node (node v0 v0) (node (node v1 (node v0 v0)) (node v2 v2))) v2)) (node (node (node (node (node v1 (node (node v3 v1) (node v4 v4))) v4) (node (node v1 (node (node v3 v1) (node v4 v4))) v4)) (node (node (node v0 v0) (node (node (node v1 (node (node v3 v1) (node v4 v4))) v4) (node (node v1 (node (node v3 v1) (node v4 v4))) v4))) (node v5 v5))) v5) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj eb
  have e4 := Tr.node.inj e3.1
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := Tr.node.inj e6.1
  have e8 := Tr.node.inj e7.1
  have e9 := (e8.1).symm
  subst e9
  have e10 := Tr.node.inj e8.2
  have e11 := Tr.node.inj e10.1
  have e12 := Tr.node.inj e11.1
  exact absurd (congrArg sz e12.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref57 (v0 v1 : Tr) : ¬ c1 (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1) (node (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1) (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.l _ _)))))

theorem ref58 (v0 v1 : Tr) : ¬ c2 (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1) (node (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1) (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := e3.1
  subst e4
  exact absurd (congrArg sz e3.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref59 (v0 v1 : Tr) : ¬ c3 (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1) (node (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1) (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := (e3.1).symm
  subst e4
  have e5 := Tr.node.inj e3.2
  exact absurd (congrArg sz e5.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref60 (v0 v1 : Tr) : ¬ c4 (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1) (node (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1) (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := (e3.1).symm
  subst e4
  have e5 := Tr.node.inj e3.2
  exact absurd (congrArg sz e5.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref61 (v0 v1 : Tr) : ¬ c5 (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1) (node (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1) (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := (e3.1).symm
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := Tr.node.inj e5.1
  exact absurd (congrArg sz e6.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref62 (v0 v1 : Tr) : ¬ c6 (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1) (node (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1) (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c6_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := (e3.1).symm
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := Tr.node.inj e5.1
  have e7 := Tr.node.inj e6.1
  have e8 := Tr.node.inj e7.1
  exact absurd (congrArg sz e8.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref63 (v0 v1 v2 : Tr) : ¬ c1 (node (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1) (node (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1) (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1))) (node v2 v2) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  exact absurd (congrArg sz e5.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref64 (v0 v1 v2 : Tr) : ¬ c2 (node (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1) (node (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1) (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1))) (node v2 v2) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := e3.1
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := Tr.node.inj e5.1
  have e7 := e6.1
  subst e7
  have e8 := Tr.node.inj e5.2
  have e9 := e8.1
  subst e9
  have e10 := Tr.node.inj e1.2
  have e11 := Tr.node.inj e10.1
  have e12 := Tr.node.inj e11.1
  exact absurd (congrArg sz e12.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref65 (v0 v1 v2 : Tr) : ¬ c3 (node (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1) (node (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1) (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1))) (node v2 v2) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e3.2
  have e7 := Tr.node.inj e6.2
  have e8 := e7.1
  subst e8
  have e9 := Tr.node.inj e1.2
  have e10 := Tr.node.inj e9.1
  have e11 := Tr.node.inj e10.1
  exact absurd (congrArg sz e11.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref66 (v0 v1 v2 : Tr) : ¬ c4 (node (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1) (node (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1) (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1))) (node v2 v2) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := (e4.1).symm
  subst e5
  exact absurd (congrArg sz e4.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.l _ _)))))

theorem ref67 (v0 v1 v2 : Tr) : ¬ c5 (node (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1) (node (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1) (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1))) (node v2 v2) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := (e4.1).symm
  subst e5
  exact absurd (congrArg sz e4.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.l _ _)))))

theorem ref68 (v0 v1 v2 : Tr) : ¬ c6 (node (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1) (node (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1) (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1))) (node v2 v2) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c6_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := (e4.1).symm
  subst e5
  exact absurd (congrArg sz e4.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.l _ _)))))

theorem ref69 (v0 v1 v2 : Tr) : ¬ c1 (node (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1) (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1)) (node (node (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1) (node (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1) (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1))) (node v2 v2)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj eb
  have e4 := Tr.node.inj e3.1
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := Tr.node.inj e6.1
  have e8 := Tr.node.inj e7.1
  have e9 := Tr.node.inj e8.1
  exact absurd (congrArg sz e9.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref70 (v0 v1 v2 : Tr) : ¬ c2 (node (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1) (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1)) (node (node (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1) (node (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1) (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1))) (node v2 v2)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := e3.1
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := Tr.node.inj e5.1
  have e7 := e6.1
  subst e7
  have e8 := Tr.node.inj e5.2
  have e9 := e8.1
  subst e9
  have e10 := Tr.node.inj eb
  have e11 := Tr.node.inj e10.1
  have e12 := Tr.node.inj e11.1
  have e13 := e12.1
  subst e13
  exact absurd (congrArg sz e12.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.l _ _)))))

theorem ref71 (v0 v1 v2 : Tr) : ¬ c3 (node (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1) (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1)) (node (node (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1) (node (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1) (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1))) (node v2 v2)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e3.2
  have e7 := Tr.node.inj e6.2
  have e8 := e7.1
  subst e8
  have e9 := Tr.node.inj eb
  have e10 := Tr.node.inj e9.1
  have e11 := Tr.node.inj e10.2
  have e12 := Tr.node.inj e11.1
  exact absurd (congrArg sz e12.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref72 (v0 v1 v2 : Tr) : ¬ c4 (node (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1) (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1)) (node (node (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1) (node (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1) (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1))) (node v2 v2)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := (e4.1).symm
  subst e5
  exact absurd (congrArg sz e4.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.l _ _)))))

theorem ref73 (v0 v1 v2 : Tr) : ¬ c5 (node (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1) (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1)) (node (node (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1) (node (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1) (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1))) (node v2 v2)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := (e4.1).symm
  subst e5
  exact absurd (congrArg sz e4.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.l _ _)))))

theorem ref74 (v0 v1 v2 : Tr) : ¬ c6 (node (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1) (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1)) (node (node (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1) (node (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1) (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1))) (node v2 v2)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c6_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := (e4.1).symm
  subst e5
  exact absurd (congrArg sz e4.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.l _ _)))))

theorem ref75 (v0 v1 v2 : Tr) : ¬ c1 (node (node (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1) (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1)) (node (node (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1) (node (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1) (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1))) (node v2 v2))) v2 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  exact absurd (congrArg sz e6.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref76 (v0 v1 v2 : Tr) : ¬ c2 (node (node (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1) (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1)) (node (node (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1) (node (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1) (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1))) (node v2 v2))) v2 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := e3.1
  subst e4
  exact absurd (congrArg sz e3.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tr (Psub.tr (Psub.l _ _)))))))

theorem ref77 (v0 v1 v2 : Tr) : ¬ c3 (node (node (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1) (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1)) (node (node (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1) (node (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1) (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1))) (node v2 v2))) v2 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  exact absurd (congrArg sz e6.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref78 (v0 v1 v2 : Tr) : ¬ c4 (node (node (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1) (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1)) (node (node (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1) (node (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1) (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1))) (node v2 v2))) v2 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  exact absurd (congrArg sz e5.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref79 (v0 v1 v2 : Tr) : ¬ c5 (node (node (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1) (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1)) (node (node (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1) (node (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1) (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1))) (node v2 v2))) v2 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := (e5.1).symm
  subst e6
  have e7 := Tr.node.inj e5.2
  exact absurd (congrArg sz e7.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref80 (v0 v1 v2 : Tr) : ¬ c6 (node (node (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1) (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1)) (node (node (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1) (node (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1) (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1))) (node v2 v2))) v2 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c6_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := (e5.1).symm
  subst e6
  have e7 := Tr.node.inj e5.2
  have e8 := Tr.node.inj e7.1
  exact absurd (congrArg sz e8.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref81 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node (node (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1) (node (node v0 v0) (node v2 v2))) v2) (node (node (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1) (node (node v0 v0) (node v2 v2))) v2)) (node (node (node (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1) (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1)) (node (node (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1) (node (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1) (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1))) (node v3 v3))) v3) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj eb
  have e4 := Tr.node.inj e3.1
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := Tr.node.inj e6.1
  have e8 := Tr.node.inj e7.1
  have e9 := Tr.node.inj e8.1
  have e10 := Tr.node.inj e9.1
  exact absurd (congrArg sz e10.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref82 (v0 v1 v2 v3 : Tr) : ¬ c2 (node (node (node (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1) (node (node v0 v0) (node v2 v2))) v2) (node (node (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1) (node (node v0 v0) (node v2 v2))) v2)) (node (node (node (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1) (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1)) (node (node (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1) (node (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1) (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1))) (node v3 v3))) v3) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := e3.1
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := Tr.node.inj e5.1
  have e7 := e6.1
  subst e7
  exact absurd (congrArg sz e6.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref83 (v0 v1 v2 v3 : Tr) : ¬ c3 (node (node (node (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1) (node (node v0 v0) (node v2 v2))) v2) (node (node (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1) (node (node v0 v0) (node v2 v2))) v2)) (node (node (node (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1) (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1)) (node (node (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1) (node (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1) (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1))) (node v3 v3))) v3) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := e4.1
  subst e5
  exact absurd (congrArg sz e4.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.l _ _)))))

theorem ref84 (v0 v1 v2 v3 : Tr) : ¬ c4 (node (node (node (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1) (node (node v0 v0) (node v2 v2))) v2) (node (node (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1) (node (node v0 v0) (node v2 v2))) v2)) (node (node (node (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1) (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1)) (node (node (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1) (node (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1) (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1))) (node v3 v3))) v3) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  have e7 := Tr.node.inj e5.2
  have e8 := Tr.node.inj e7.1
  have e9 := Tr.node.inj e8.1
  exact absurd (congrArg sz e9.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref85 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node v0 v0) (node (node (node (node (node v1 (node (node (node v1 v2) v1) (node v3 v3))) v3) (node v1 (node v4 v4))) v4) (node (node (node (node v1 (node (node (node v1 v2) v1) (node v3 v3))) v3) (node v1 (node v4 v4))) v4)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj eb
  have e4 := Tr.node.inj e3.1
  have e5 := e4.1
  subst e5
  exact absurd (congrArg sz e4.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.tr (Psub.l _ _))))))))

theorem ref86 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node v0 v0) (node (node (node (node (node v1 (node (node (node v1 v2) v1) (node v3 v3))) v3) (node v1 (node v4 v4))) v4) (node (node (node (node v1 (node (node (node v1 v2) v1) (node v3 v3))) v3) (node v1 (node v4 v4))) v4)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj eb
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  have e7 := Tr.node.inj e5.2
  exact absurd (congrArg sz e7.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref87 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node v0 v0) (node (node (node (node (node v1 (node (node (node v1 v2) v1) (node v3 v3))) v3) (node v1 (node v4 v4))) v4) (node (node (node (node v1 (node (node (node v1 v2) v1) (node v3 v3))) v3) (node v1 (node v4 v4))) v4)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj eb
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := Tr.node.inj e6.1
  have e8 := e7.1
  subst e8
  exact absurd (congrArg sz e7.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref88 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node v0 v0) (node (node (node (node (node v1 (node (node (node v1 v2) v1) (node v3 v3))) v3) (node v1 (node v4 v4))) v4) (node (node (node (node v1 (node (node (node v1 v2) v1) (node v3 v3))) v3) (node v1 (node v4 v4))) v4)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj eb
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  have e7 := Tr.node.inj e5.2
  exact absurd (congrArg sz e7.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref89 (v0 v1 v2 v3 v4 : Tr) : ¬ c5 (node v0 v0) (node (node (node (node (node v1 (node (node (node v1 v2) v1) (node v3 v3))) v3) (node v1 (node v4 v4))) v4) (node (node (node (node v1 (node (node (node v1 v2) v1) (node v3 v3))) v3) (node v1 (node v4 v4))) v4)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj eb
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  have e7 := Tr.node.inj e5.2
  exact absurd (congrArg sz e7.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref90 (v0 v1 v2 v3 v4 : Tr) : ¬ c6 (node v0 v0) (node (node (node (node (node v1 (node (node (node v1 v2) v1) (node v3 v3))) v3) (node v1 (node v4 v4))) v4) (node (node (node (node v1 (node (node (node v1 v2) v1) (node v3 v3))) v3) (node v1 (node v4 v4))) v4)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c6_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj eb
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  have e7 := Tr.node.inj e5.2
  exact absurd (congrArg sz e7.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref91 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 (node (node v0 v0) (node (node (node (node (node v1 (node (node (node v1 v2) v1) (node v3 v3))) v3) (node v1 (node v4 v4))) v4) (node (node (node (node v1 (node (node (node v1 v2) v1) (node v3 v3))) v3) (node v1 (node v4 v4))) v4))) (node v5 v5) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  have e5 := Tr.node.inj eb
  have e6 := (e5.1).symm
  subst e6
  exact absurd (congrArg sz e5.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.l _ _)))))

theorem ref92 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 (node (node v0 v0) (node (node (node (node (node v1 (node (node (node v1 v2) v1) (node v3 v3))) v3) (node v1 (node v4 v4))) v4) (node (node (node (node v1 (node (node (node v1 v2) v1) (node v3 v3))) v3) (node v1 (node v4 v4))) v4))) (node v5 v5) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := (e2.1).symm
  subst e3
  exact absurd (congrArg sz e2.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.l _ _)))))

theorem ref93 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c3 (node (node v0 v0) (node (node (node (node (node v1 (node (node (node v1 v2) v1) (node v3 v3))) v3) (node v1 (node v4 v4))) v4) (node (node (node (node v1 (node (node (node v1 v2) v1) (node v3 v3))) v3) (node v1 (node v4 v4))) v4))) (node v5 v5) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := (e2.1).symm
  subst e3
  exact absurd (congrArg sz e2.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.l _ _)))))

theorem ref94 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c4 (node (node v0 v0) (node (node (node (node (node v1 (node (node (node v1 v2) v1) (node v3 v3))) v3) (node v1 (node v4 v4))) v4) (node (node (node (node v1 (node (node (node v1 v2) v1) (node v3 v3))) v3) (node v1 (node v4 v4))) v4))) (node v5 v5) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := (e2.1).symm
  subst e3
  exact absurd (congrArg sz e2.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.l _ _)))))

theorem ref95 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c5 (node (node v0 v0) (node (node (node (node (node v1 (node (node (node v1 v2) v1) (node v3 v3))) v3) (node v1 (node v4 v4))) v4) (node (node (node (node v1 (node (node (node v1 v2) v1) (node v3 v3))) v3) (node v1 (node v4 v4))) v4))) (node v5 v5) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := (e2.1).symm
  subst e3
  exact absurd (congrArg sz e2.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.l _ _)))))

theorem ref96 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c6 (node (node v0 v0) (node (node (node (node (node v1 (node (node (node v1 v2) v1) (node v3 v3))) v3) (node v1 (node v4 v4))) v4) (node (node (node (node v1 (node (node (node v1 v2) v1) (node v3 v3))) v3) (node v1 (node v4 v4))) v4))) (node v5 v5) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c6_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := (e2.1).symm
  subst e3
  exact absurd (congrArg sz e2.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.l _ _)))))

theorem ref97 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 (node (node (node (node (node v0 (node (node (node v0 v1) v0) (node v2 v2))) v2) (node v0 (node v3 v3))) v3) (node (node (node (node v0 (node (node (node v0 v1) v0) (node v2 v2))) v2) (node v0 (node v3 v3))) v3)) (node (node (node v4 v4) (node (node (node (node (node v0 (node (node (node v0 v1) v0) (node v2 v2))) v2) (node v0 (node v3 v3))) v3) (node (node (node (node v0 (node (node (node v0 v1) v0) (node v2 v2))) v2) (node v0 (node v3 v3))) v3))) (node v5 v5)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj eb
  have e4 := Tr.node.inj e3.1
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := Tr.node.inj e6.1
  have e8 := Tr.node.inj e7.1
  have e9 := Tr.node.inj e8.1
  have e10 := e9.1
  subst e10
  exact absurd (congrArg sz e9.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.l _ _)))))

theorem ref98 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 (node (node (node (node (node v0 (node (node (node v0 v1) v0) (node v2 v2))) v2) (node v0 (node v3 v3))) v3) (node (node (node (node v0 (node (node (node v0 v1) v0) (node v2 v2))) v2) (node v0 (node v3 v3))) v3)) (node (node (node v4 v4) (node (node (node (node (node v0 (node (node (node v0 v1) v0) (node v2 v2))) v2) (node v0 (node v3 v3))) v3) (node (node (node (node v0 (node (node (node v0 v1) v0) (node v2 v2))) v2) (node v0 (node v3 v3))) v3))) (node v5 v5)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := e3.1
  subst e4
  have e5 := Tr.node.inj e3.2
  exact absurd (congrArg sz e5.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.l _ _)))))

theorem ref99 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c3 (node (node (node (node (node v0 (node (node (node v0 v1) v0) (node v2 v2))) v2) (node v0 (node v3 v3))) v3) (node (node (node (node v0 (node (node (node v0 v1) v0) (node v2 v2))) v2) (node v0 (node v3 v3))) v3)) (node (node (node v4 v4) (node (node (node (node (node v0 (node (node (node v0 v1) v0) (node v2 v2))) v2) (node v0 (node v3 v3))) v3) (node (node (node (node v0 (node (node (node v0 v1) v0) (node v2 v2))) v2) (node v0 (node v3 v3))) v3))) (node v5 v5)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := e4.1
  subst e5
  exact absurd (congrArg sz e4.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.l _ _)))))

theorem ref100 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c4 (node (node (node (node (node v0 (node (node (node v0 v1) v0) (node v2 v2))) v2) (node v0 (node v3 v3))) v3) (node (node (node (node v0 (node (node (node v0 v1) v0) (node v2 v2))) v2) (node v0 (node v3 v3))) v3)) (node (node (node v4 v4) (node (node (node (node (node v0 (node (node (node v0 v1) v0) (node v2 v2))) v2) (node v0 (node v3 v3))) v3) (node (node (node (node v0 (node (node (node v0 v1) v0) (node v2 v2))) v2) (node v0 (node v3 v3))) v3))) (node v5 v5)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  have e7 := Tr.node.inj e5.2
  have e8 := Tr.node.inj e7.1
  have e9 := Tr.node.inj e8.1
  have e10 := e9.2
  subst e10
  have e11 := Tr.node.inj e7.2
  have e12 := e11.1
  subst e12
  have e13 := Tr.node.inj e3.2
  have e14 := Tr.node.inj e13.2
  have e15 := e14.1
  subst e15
  have e16 := Tr.node.inj eb
  have e17 := Tr.node.inj e16.1
  have e18 := Tr.node.inj e17.1
  have e19 := e18.1
  subst e19
  have e20 := Tr.node.inj e17.2
  have e21 := Tr.node.inj e20.1
  have e22 := Tr.node.inj e21.1
  have e23 := Tr.node.inj e22.1
  exact absurd (congrArg sz e23.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref101 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c5 (node (node (node (node (node v0 (node (node (node v0 v1) v0) (node v2 v2))) v2) (node v0 (node v3 v3))) v3) (node (node (node (node v0 (node (node (node v0 v1) v0) (node v2 v2))) v2) (node v0 (node v3 v3))) v3)) (node (node (node v4 v4) (node (node (node (node (node v0 (node (node (node v0 v1) v0) (node v2 v2))) v2) (node v0 (node v3 v3))) v3) (node (node (node (node v0 (node (node (node v0 v1) v0) (node v2 v2))) v2) (node v0 (node v3 v3))) v3))) (node v5 v5)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := (e5.1).symm
  subst e6
  have e7 := Tr.node.inj e5.2
  have e8 := Tr.node.inj e7.1
  have e9 := e8.1
  subst e9
  have e10 := Tr.node.inj e7.2
  have e11 := e10.1
  subst e11
  have e12 := Tr.node.inj e3.2
  have e13 := Tr.node.inj e12.2
  have e14 := e13.1
  subst e14
  have e15 := Tr.node.inj eb
  have e16 := Tr.node.inj e15.1
  have e17 := Tr.node.inj e16.1
  have e18 := e17.1
  subst e18
  have e19 := Tr.node.inj e16.2
  have e20 := Tr.node.inj e19.1
  have e21 := Tr.node.inj e20.1
  have e22 := Tr.node.inj e21.1
  have e23 := Tr.node.inj e22.1
  exact absurd (congrArg sz e23.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref102 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c6 (node (node (node (node (node v0 (node (node (node v0 v1) v0) (node v2 v2))) v2) (node v0 (node v3 v3))) v3) (node (node (node (node v0 (node (node (node v0 v1) v0) (node v2 v2))) v2) (node v0 (node v3 v3))) v3)) (node (node (node v4 v4) (node (node (node (node (node v0 (node (node (node v0 v1) v0) (node v2 v2))) v2) (node v0 (node v3 v3))) v3) (node (node (node (node v0 (node (node (node v0 v1) v0) (node v2 v2))) v2) (node v0 (node v3 v3))) v3))) (node v5 v5)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c6_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := (e5.1).symm
  subst e6
  have e7 := Tr.node.inj e5.2
  have e8 := Tr.node.inj e7.1
  exact absurd (congrArg sz e8.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref103 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 (node (node (node (node (node (node v0 (node (node (node v0 v1) v0) (node v2 v2))) v2) (node v0 (node v3 v3))) v3) (node (node (node (node v0 (node (node (node v0 v1) v0) (node v2 v2))) v2) (node v0 (node v3 v3))) v3)) (node (node (node v4 v4) (node (node (node (node (node v0 (node (node (node v0 v1) v0) (node v2 v2))) v2) (node v0 (node v3 v3))) v3) (node (node (node (node v0 (node (node (node v0 v1) v0) (node v2 v2))) v2) (node v0 (node v3 v3))) v3))) (node v5 v5))) v5 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := (e5.1).symm
  subst e6
  have e7 := Tr.node.inj e5.2
  exact absurd (congrArg sz e7.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref104 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 (node (node (node (node (node (node v0 (node (node (node v0 v1) v0) (node v2 v2))) v2) (node v0 (node v3 v3))) v3) (node (node (node (node v0 (node (node (node v0 v1) v0) (node v2 v2))) v2) (node v0 (node v3 v3))) v3)) (node (node (node v4 v4) (node (node (node (node (node v0 (node (node (node v0 v1) v0) (node v2 v2))) v2) (node v0 (node v3 v3))) v3) (node (node (node (node v0 (node (node (node v0 v1) v0) (node v2 v2))) v2) (node v0 (node v3 v3))) v3))) (node v5 v5))) v5 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := e3.1
  subst e4
  exact absurd (congrArg sz e3.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tr (Psub.tr (Psub.l _ _)))))))

theorem ref105 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c3 (node (node (node (node (node (node v0 (node (node (node v0 v1) v0) (node v2 v2))) v2) (node v0 (node v3 v3))) v3) (node (node (node (node v0 (node (node (node v0 v1) v0) (node v2 v2))) v2) (node v0 (node v3 v3))) v3)) (node (node (node v4 v4) (node (node (node (node (node v0 (node (node (node v0 v1) v0) (node v2 v2))) v2) (node v0 (node v3 v3))) v3) (node (node (node (node v0 (node (node (node v0 v1) v0) (node v2 v2))) v2) (node v0 (node v3 v3))) v3))) (node v5 v5))) v5 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  exact absurd (congrArg sz e6.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref106 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c4 (node (node (node (node (node (node v0 (node (node (node v0 v1) v0) (node v2 v2))) v2) (node v0 (node v3 v3))) v3) (node (node (node (node v0 (node (node (node v0 v1) v0) (node v2 v2))) v2) (node v0 (node v3 v3))) v3)) (node (node (node v4 v4) (node (node (node (node (node v0 (node (node (node v0 v1) v0) (node v2 v2))) v2) (node v0 (node v3 v3))) v3) (node (node (node (node v0 (node (node (node v0 v1) v0) (node v2 v2))) v2) (node v0 (node v3 v3))) v3))) (node v5 v5))) v5 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  exact absurd (congrArg sz e5.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.tr (Psub.l _ _))))))))

theorem ref107 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c5 (node (node (node (node (node (node v0 (node (node (node v0 v1) v0) (node v2 v2))) v2) (node v0 (node v3 v3))) v3) (node (node (node (node v0 (node (node (node v0 v1) v0) (node v2 v2))) v2) (node v0 (node v3 v3))) v3)) (node (node (node v4 v4) (node (node (node (node (node v0 (node (node (node v0 v1) v0) (node v2 v2))) v2) (node v0 (node v3 v3))) v3) (node (node (node (node v0 (node (node (node v0 v1) v0) (node v2 v2))) v2) (node v0 (node v3 v3))) v3))) (node v5 v5))) v5 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := e6.1
  subst e7
  exact absurd (congrArg sz e6.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref108 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c6 (node (node (node (node (node (node v0 (node (node (node v0 v1) v0) (node v2 v2))) v2) (node v0 (node v3 v3))) v3) (node (node (node (node v0 (node (node (node v0 v1) v0) (node v2 v2))) v2) (node v0 (node v3 v3))) v3)) (node (node (node v4 v4) (node (node (node (node (node v0 (node (node (node v0 v1) v0) (node v2 v2))) v2) (node v0 (node v3 v3))) v3) (node (node (node (node v0 (node (node (node v0 v1) v0) (node v2 v2))) v2) (node v0 (node v3 v3))) v3))) (node v5 v5))) v5 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c6_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := (e6.1).symm
  subst e7
  exact absurd (congrArg sz e6.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.tr (Psub.l _ _))))))))

theorem ref109 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c1 (node (node (node (node v0 v0) (node (node (node (node v1 (node (node (node v1 v2) v1) (node v3 v3))) v3) (node v0 v0)) (node v4 v4))) v4) (node (node (node v0 v0) (node (node (node (node v1 (node (node (node v1 v2) v1) (node v3 v3))) v3) (node v0 v0)) (node v4 v4))) v4)) (node (node (node (node (node (node (node v1 (node (node (node v1 v2) v1) (node v3 v3))) v3) (node v1 (node v5 v5))) v5) (node (node (node (node v1 (node (node (node v1 v2) v1) (node v3 v3))) v3) (node v1 (node v5 v5))) v5)) (node (node (node v0 v0) (node (node (node (node (node v1 (node (node (node v1 v2) v1) (node v3 v3))) v3) (node v1 (node v5 v5))) v5) (node (node (node (node v1 (node (node (node v1 v2) v1) (node v3 v3))) v3) (node v1 (node v5 v5))) v5))) (node v6 v6))) v6) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj eb
  have e4 := Tr.node.inj e3.1
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := Tr.node.inj e6.1
  have e8 := Tr.node.inj e7.1
  have e9 := (e8.1).symm
  subst e9
  have e10 := Tr.node.inj e8.2
  have e11 := Tr.node.inj e10.1
  have e12 := Tr.node.inj e11.1
  have e13 := Tr.node.inj e12.1
  have e14 := Tr.node.inj e13.1
  exact absurd (congrArg sz e14.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref110 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node v0 v0) (node (node (node (node (node (node v1 v1) (node (node v2 (node v1 v1)) (node v3 v3))) v3) (node (node v1 v1) (node v4 v4))) v4) (node (node (node (node (node v1 v1) (node (node v2 (node v1 v1)) (node v3 v3))) v3) (node (node v1 v1) (node v4 v4))) v4)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj eb
  have e4 := Tr.node.inj e3.1
  have e5 := e4.1
  subst e5
  exact absurd (congrArg sz e4.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.tr (Psub.l _ _))))))))

theorem ref111 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node v0 v0) (node (node (node (node (node (node v1 v1) (node (node v2 (node v1 v1)) (node v3 v3))) v3) (node (node v1 v1) (node v4 v4))) v4) (node (node (node (node (node v1 v1) (node (node v2 (node v1 v1)) (node v3 v3))) v3) (node (node v1 v1) (node v4 v4))) v4)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj eb
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  have e7 := Tr.node.inj e5.2
  have e8 := Tr.node.inj e7.1
  exact absurd (congrArg sz e8.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref112 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node v0 v0) (node (node (node (node (node (node v1 v1) (node (node v2 (node v1 v1)) (node v3 v3))) v3) (node (node v1 v1) (node v4 v4))) v4) (node (node (node (node (node v1 v1) (node (node v2 (node v1 v1)) (node v3 v3))) v3) (node (node v1 v1) (node v4 v4))) v4)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj eb
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := Tr.node.inj e6.1
  have e8 := e7.1
  subst e8
  have e9 := Tr.node.inj e7.2
  exact absurd (congrArg sz e9.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref113 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node v0 v0) (node (node (node (node (node (node v1 v1) (node (node v2 (node v1 v1)) (node v3 v3))) v3) (node (node v1 v1) (node v4 v4))) v4) (node (node (node (node (node v1 v1) (node (node v2 (node v1 v1)) (node v3 v3))) v3) (node (node v1 v1) (node v4 v4))) v4)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj eb
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  have e7 := Tr.node.inj e5.2
  have e8 := Tr.node.inj e7.1
  exact absurd (congrArg sz e8.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref114 (v0 v1 v2 v3 v4 : Tr) : ¬ c5 (node v0 v0) (node (node (node (node (node (node v1 v1) (node (node v2 (node v1 v1)) (node v3 v3))) v3) (node (node v1 v1) (node v4 v4))) v4) (node (node (node (node (node v1 v1) (node (node v2 (node v1 v1)) (node v3 v3))) v3) (node (node v1 v1) (node v4 v4))) v4)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj eb
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  have e7 := Tr.node.inj e5.2
  have e8 := Tr.node.inj e7.1
  exact absurd (congrArg sz e8.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref115 (v0 v1 v2 v3 v4 : Tr) : ¬ c6 (node v0 v0) (node (node (node (node (node (node v1 v1) (node (node v2 (node v1 v1)) (node v3 v3))) v3) (node (node v1 v1) (node v4 v4))) v4) (node (node (node (node (node v1 v1) (node (node v2 (node v1 v1)) (node v3 v3))) v3) (node (node v1 v1) (node v4 v4))) v4)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c6_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj eb
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  have e7 := Tr.node.inj e5.2
  have e8 := Tr.node.inj e7.1
  exact absurd (congrArg sz e8.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref116 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 (node (node v0 v0) (node (node (node (node (node (node v1 v1) (node (node v2 (node v1 v1)) (node v3 v3))) v3) (node (node v1 v1) (node v4 v4))) v4) (node (node (node (node (node v1 v1) (node (node v2 (node v1 v1)) (node v3 v3))) v3) (node (node v1 v1) (node v4 v4))) v4))) (node v5 v5) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  have e5 := Tr.node.inj eb
  have e6 := (e5.1).symm
  subst e6
  exact absurd (congrArg sz e5.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.l _ _)))))

theorem ref117 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 (node (node v0 v0) (node (node (node (node (node (node v1 v1) (node (node v2 (node v1 v1)) (node v3 v3))) v3) (node (node v1 v1) (node v4 v4))) v4) (node (node (node (node (node v1 v1) (node (node v2 (node v1 v1)) (node v3 v3))) v3) (node (node v1 v1) (node v4 v4))) v4))) (node v5 v5) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := (e2.1).symm
  subst e3
  exact absurd (congrArg sz e2.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.l _ _)))))

theorem ref118 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c3 (node (node v0 v0) (node (node (node (node (node (node v1 v1) (node (node v2 (node v1 v1)) (node v3 v3))) v3) (node (node v1 v1) (node v4 v4))) v4) (node (node (node (node (node v1 v1) (node (node v2 (node v1 v1)) (node v3 v3))) v3) (node (node v1 v1) (node v4 v4))) v4))) (node v5 v5) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := (e2.1).symm
  subst e3
  exact absurd (congrArg sz e2.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.l _ _)))))

theorem ref119 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c4 (node (node v0 v0) (node (node (node (node (node (node v1 v1) (node (node v2 (node v1 v1)) (node v3 v3))) v3) (node (node v1 v1) (node v4 v4))) v4) (node (node (node (node (node v1 v1) (node (node v2 (node v1 v1)) (node v3 v3))) v3) (node (node v1 v1) (node v4 v4))) v4))) (node v5 v5) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := (e2.1).symm
  subst e3
  exact absurd (congrArg sz e2.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.l _ _)))))

theorem ref120 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c5 (node (node v0 v0) (node (node (node (node (node (node v1 v1) (node (node v2 (node v1 v1)) (node v3 v3))) v3) (node (node v1 v1) (node v4 v4))) v4) (node (node (node (node (node v1 v1) (node (node v2 (node v1 v1)) (node v3 v3))) v3) (node (node v1 v1) (node v4 v4))) v4))) (node v5 v5) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := (e2.1).symm
  subst e3
  exact absurd (congrArg sz e2.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.l _ _)))))

theorem ref121 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c6 (node (node v0 v0) (node (node (node (node (node (node v1 v1) (node (node v2 (node v1 v1)) (node v3 v3))) v3) (node (node v1 v1) (node v4 v4))) v4) (node (node (node (node (node v1 v1) (node (node v2 (node v1 v1)) (node v3 v3))) v3) (node (node v1 v1) (node v4 v4))) v4))) (node v5 v5) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c6_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := (e2.1).symm
  subst e3
  exact absurd (congrArg sz e2.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.l _ _)))))

theorem ref122 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 (node (node (node (node (node (node v0 v0) (node (node v1 (node v0 v0)) (node v2 v2))) v2) (node (node v0 v0) (node v3 v3))) v3) (node (node (node (node (node v0 v0) (node (node v1 (node v0 v0)) (node v2 v2))) v2) (node (node v0 v0) (node v3 v3))) v3)) (node (node (node v4 v4) (node (node (node (node (node (node v0 v0) (node (node v1 (node v0 v0)) (node v2 v2))) v2) (node (node v0 v0) (node v3 v3))) v3) (node (node (node (node (node v0 v0) (node (node v1 (node v0 v0)) (node v2 v2))) v2) (node (node v0 v0) (node v3 v3))) v3))) (node v5 v5)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj eb
  have e4 := Tr.node.inj e3.1
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := Tr.node.inj e6.1
  have e8 := Tr.node.inj e7.1
  have e9 := Tr.node.inj e8.1
  have e10 := e9.1
  subst e10
  exact absurd (congrArg sz e9.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.l _ _)))))

theorem ref123 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 (node (node (node (node (node (node v0 v0) (node (node v1 (node v0 v0)) (node v2 v2))) v2) (node (node v0 v0) (node v3 v3))) v3) (node (node (node (node (node v0 v0) (node (node v1 (node v0 v0)) (node v2 v2))) v2) (node (node v0 v0) (node v3 v3))) v3)) (node (node (node v4 v4) (node (node (node (node (node (node v0 v0) (node (node v1 (node v0 v0)) (node v2 v2))) v2) (node (node v0 v0) (node v3 v3))) v3) (node (node (node (node (node v0 v0) (node (node v1 (node v0 v0)) (node v2 v2))) v2) (node (node v0 v0) (node v3 v3))) v3))) (node v5 v5)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := e3.1
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := Tr.node.inj e5.1
  have e7 := e6.1
  subst e7
  exact absurd (congrArg sz e6.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref124 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c3 (node (node (node (node (node (node v0 v0) (node (node v1 (node v0 v0)) (node v2 v2))) v2) (node (node v0 v0) (node v3 v3))) v3) (node (node (node (node (node v0 v0) (node (node v1 (node v0 v0)) (node v2 v2))) v2) (node (node v0 v0) (node v3 v3))) v3)) (node (node (node v4 v4) (node (node (node (node (node (node v0 v0) (node (node v1 (node v0 v0)) (node v2 v2))) v2) (node (node v0 v0) (node v3 v3))) v3) (node (node (node (node (node v0 v0) (node (node v1 (node v0 v0)) (node v2 v2))) v2) (node (node v0 v0) (node v3 v3))) v3))) (node v5 v5)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := e4.1
  subst e5
  exact absurd (congrArg sz e4.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.l _ _)))))

theorem ref125 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c4 (node (node (node (node (node (node v0 v0) (node (node v1 (node v0 v0)) (node v2 v2))) v2) (node (node v0 v0) (node v3 v3))) v3) (node (node (node (node (node v0 v0) (node (node v1 (node v0 v0)) (node v2 v2))) v2) (node (node v0 v0) (node v3 v3))) v3)) (node (node (node v4 v4) (node (node (node (node (node (node v0 v0) (node (node v1 (node v0 v0)) (node v2 v2))) v2) (node (node v0 v0) (node v3 v3))) v3) (node (node (node (node (node v0 v0) (node (node v1 (node v0 v0)) (node v2 v2))) v2) (node (node v0 v0) (node v3 v3))) v3))) (node v5 v5)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  have e7 := Tr.node.inj e5.2
  have e8 := Tr.node.inj e7.1
  have e9 := (e8.1).symm
  subst e9
  have e10 := Tr.node.inj e7.2
  have e11 := e10.1
  subst e11
  have e12 := Tr.node.inj e3.2
  have e13 := Tr.node.inj e12.2
  have e14 := e13.1
  subst e14
  have e15 := Tr.node.inj eb
  have e16 := Tr.node.inj e15.1
  have e17 := Tr.node.inj e16.1
  have e18 := e17.1
  subst e18
  have e19 := Tr.node.inj e16.2
  have e20 := Tr.node.inj e19.1
  have e21 := Tr.node.inj e20.1
  have e22 := Tr.node.inj e21.1
  have e23 := Tr.node.inj e22.1
  exact absurd (congrArg sz e23.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref126 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c5 (node (node (node (node (node (node v0 v0) (node (node v1 (node v0 v0)) (node v2 v2))) v2) (node (node v0 v0) (node v3 v3))) v3) (node (node (node (node (node v0 v0) (node (node v1 (node v0 v0)) (node v2 v2))) v2) (node (node v0 v0) (node v3 v3))) v3)) (node (node (node v4 v4) (node (node (node (node (node (node v0 v0) (node (node v1 (node v0 v0)) (node v2 v2))) v2) (node (node v0 v0) (node v3 v3))) v3) (node (node (node (node (node v0 v0) (node (node v1 (node v0 v0)) (node v2 v2))) v2) (node (node v0 v0) (node v3 v3))) v3))) (node v5 v5)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := e6.1
  subst e7
  have e8 := Tr.node.inj e5.2
  have e9 := Tr.node.inj e8.1
  have e10 := e9.1
  subst e10
  have e11 := Tr.node.inj e8.2
  have e12 := e11.1
  subst e12
  have e13 := Tr.node.inj e3.2
  have e14 := Tr.node.inj e13.2
  have e15 := e14.1
  subst e15
  have e16 := Tr.node.inj eb
  have e17 := Tr.node.inj e16.1
  have e18 := Tr.node.inj e17.1
  have e19 := e18.1
  subst e19
  have e20 := Tr.node.inj e17.2
  have e21 := Tr.node.inj e20.1
  have e22 := Tr.node.inj e21.1
  have e23 := Tr.node.inj e22.1
  have e24 := Tr.node.inj e23.1
  exact absurd (congrArg sz e24.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref127 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c6 (node (node (node (node (node (node v0 v0) (node (node v1 (node v0 v0)) (node v2 v2))) v2) (node (node v0 v0) (node v3 v3))) v3) (node (node (node (node (node v0 v0) (node (node v1 (node v0 v0)) (node v2 v2))) v2) (node (node v0 v0) (node v3 v3))) v3)) (node (node (node v4 v4) (node (node (node (node (node (node v0 v0) (node (node v1 (node v0 v0)) (node v2 v2))) v2) (node (node v0 v0) (node v3 v3))) v3) (node (node (node (node (node v0 v0) (node (node v1 (node v0 v0)) (node v2 v2))) v2) (node (node v0 v0) (node v3 v3))) v3))) (node v5 v5)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c6_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := (e6.1).symm
  subst e7
  exact absurd (congrArg sz e6.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.l _ _)))))

theorem ref128 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 (node (node (node (node (node (node (node v0 v0) (node (node v1 (node v0 v0)) (node v2 v2))) v2) (node (node v0 v0) (node v3 v3))) v3) (node (node (node (node (node v0 v0) (node (node v1 (node v0 v0)) (node v2 v2))) v2) (node (node v0 v0) (node v3 v3))) v3)) (node (node (node v4 v4) (node (node (node (node (node (node v0 v0) (node (node v1 (node v0 v0)) (node v2 v2))) v2) (node (node v0 v0) (node v3 v3))) v3) (node (node (node (node (node v0 v0) (node (node v1 (node v0 v0)) (node v2 v2))) v2) (node (node v0 v0) (node v3 v3))) v3))) (node v5 v5))) v5 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := (e5.1).symm
  subst e6
  have e7 := Tr.node.inj e5.2
  have e8 := Tr.node.inj e7.1
  exact absurd (congrArg sz e8.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref129 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 (node (node (node (node (node (node (node v0 v0) (node (node v1 (node v0 v0)) (node v2 v2))) v2) (node (node v0 v0) (node v3 v3))) v3) (node (node (node (node (node v0 v0) (node (node v1 (node v0 v0)) (node v2 v2))) v2) (node (node v0 v0) (node v3 v3))) v3)) (node (node (node v4 v4) (node (node (node (node (node (node v0 v0) (node (node v1 (node v0 v0)) (node v2 v2))) v2) (node (node v0 v0) (node v3 v3))) v3) (node (node (node (node (node v0 v0) (node (node v1 (node v0 v0)) (node v2 v2))) v2) (node (node v0 v0) (node v3 v3))) v3))) (node v5 v5))) v5 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := e3.1
  subst e4
  exact absurd (congrArg sz e3.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tr (Psub.tr (Psub.l _ _)))))))

theorem ref130 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c3 (node (node (node (node (node (node (node v0 v0) (node (node v1 (node v0 v0)) (node v2 v2))) v2) (node (node v0 v0) (node v3 v3))) v3) (node (node (node (node (node v0 v0) (node (node v1 (node v0 v0)) (node v2 v2))) v2) (node (node v0 v0) (node v3 v3))) v3)) (node (node (node v4 v4) (node (node (node (node (node (node v0 v0) (node (node v1 (node v0 v0)) (node v2 v2))) v2) (node (node v0 v0) (node v3 v3))) v3) (node (node (node (node (node v0 v0) (node (node v1 (node v0 v0)) (node v2 v2))) v2) (node (node v0 v0) (node v3 v3))) v3))) (node v5 v5))) v5 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := Tr.node.inj e6.1
  exact absurd (congrArg sz e7.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref131 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c4 (node (node (node (node (node (node (node v0 v0) (node (node v1 (node v0 v0)) (node v2 v2))) v2) (node (node v0 v0) (node v3 v3))) v3) (node (node (node (node (node v0 v0) (node (node v1 (node v0 v0)) (node v2 v2))) v2) (node (node v0 v0) (node v3 v3))) v3)) (node (node (node v4 v4) (node (node (node (node (node (node v0 v0) (node (node v1 (node v0 v0)) (node v2 v2))) v2) (node (node v0 v0) (node v3 v3))) v3) (node (node (node (node (node v0 v0) (node (node v1 (node v0 v0)) (node v2 v2))) v2) (node (node v0 v0) (node v3 v3))) v3))) (node v5 v5))) v5 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  exact absurd (congrArg sz e5.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.tr (Psub.l _ _))))))))

theorem ref132 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c5 (node (node (node (node (node (node (node v0 v0) (node (node v1 (node v0 v0)) (node v2 v2))) v2) (node (node v0 v0) (node v3 v3))) v3) (node (node (node (node (node v0 v0) (node (node v1 (node v0 v0)) (node v2 v2))) v2) (node (node v0 v0) (node v3 v3))) v3)) (node (node (node v4 v4) (node (node (node (node (node (node v0 v0) (node (node v1 (node v0 v0)) (node v2 v2))) v2) (node (node v0 v0) (node v3 v3))) v3) (node (node (node (node (node v0 v0) (node (node v1 (node v0 v0)) (node v2 v2))) v2) (node (node v0 v0) (node v3 v3))) v3))) (node v5 v5))) v5 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := e6.1
  subst e7
  have e8 := Tr.node.inj e6.2
  exact absurd (congrArg sz e8.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref133 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c6 (node (node (node (node (node (node (node v0 v0) (node (node v1 (node v0 v0)) (node v2 v2))) v2) (node (node v0 v0) (node v3 v3))) v3) (node (node (node (node (node v0 v0) (node (node v1 (node v0 v0)) (node v2 v2))) v2) (node (node v0 v0) (node v3 v3))) v3)) (node (node (node v4 v4) (node (node (node (node (node (node v0 v0) (node (node v1 (node v0 v0)) (node v2 v2))) v2) (node (node v0 v0) (node v3 v3))) v3) (node (node (node (node (node v0 v0) (node (node v1 (node v0 v0)) (node v2 v2))) v2) (node (node v0 v0) (node v3 v3))) v3))) (node v5 v5))) v5 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c6_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := Tr.node.inj e6.1
  have e8 := (e7.1).symm
  subst e8
  have e9 := Tr.node.inj e7.2
  exact absurd (congrArg sz e9.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref134 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c1 (node (node (node (node v0 v0) (node (node (node (node (node v1 v1) (node (node v2 (node v1 v1)) (node v3 v3))) v3) (node v0 v0)) (node v4 v4))) v4) (node (node (node v0 v0) (node (node (node (node (node v1 v1) (node (node v2 (node v1 v1)) (node v3 v3))) v3) (node v0 v0)) (node v4 v4))) v4)) (node (node (node (node (node (node (node (node v1 v1) (node (node v2 (node v1 v1)) (node v3 v3))) v3) (node (node v1 v1) (node v5 v5))) v5) (node (node (node (node (node v1 v1) (node (node v2 (node v1 v1)) (node v3 v3))) v3) (node (node v1 v1) (node v5 v5))) v5)) (node (node (node v0 v0) (node (node (node (node (node (node v1 v1) (node (node v2 (node v1 v1)) (node v3 v3))) v3) (node (node v1 v1) (node v5 v5))) v5) (node (node (node (node (node v1 v1) (node (node v2 (node v1 v1)) (node v3 v3))) v3) (node (node v1 v1) (node v5 v5))) v5))) (node v6 v6))) v6) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj eb
  have e4 := Tr.node.inj e3.1
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := Tr.node.inj e6.1
  have e8 := Tr.node.inj e7.1
  have e9 := (e8.1).symm
  subst e9
  have e10 := Tr.node.inj e8.2
  have e11 := Tr.node.inj e10.1
  have e12 := Tr.node.inj e11.1
  have e13 := Tr.node.inj e12.1
  have e14 := Tr.node.inj e13.1
  have e15 := Tr.node.inj e14.1
  exact absurd (congrArg sz e15.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref135 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node v0 v0) (node (node (node (node (node (node (node (node v1 v1) (node (node (node v1 v1) (node v1 v1)) (node v2 v2))) v2) (node (node v1 v1) (node v3 v3))) v3) (node (node (node (node v1 v1) (node (node (node v1 v1) (node v1 v1)) (node v2 v2))) v2) (node v4 v4))) v4) (node (node (node (node (node (node (node v1 v1) (node (node (node v1 v1) (node v1 v1)) (node v2 v2))) v2) (node (node v1 v1) (node v3 v3))) v3) (node (node (node (node v1 v1) (node (node (node v1 v1) (node v1 v1)) (node v2 v2))) v2) (node v4 v4))) v4)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj eb
  have e4 := Tr.node.inj e3.1
  have e5 := e4.1
  subst e5
  exact absurd (congrArg sz e4.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.tr (Psub.l _ _))))))))

theorem ref136 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node v0 v0) (node (node (node (node (node (node (node (node v1 v1) (node (node (node v1 v1) (node v1 v1)) (node v2 v2))) v2) (node (node v1 v1) (node v3 v3))) v3) (node (node (node (node v1 v1) (node (node (node v1 v1) (node v1 v1)) (node v2 v2))) v2) (node v4 v4))) v4) (node (node (node (node (node (node (node v1 v1) (node (node (node v1 v1) (node v1 v1)) (node v2 v2))) v2) (node (node v1 v1) (node v3 v3))) v3) (node (node (node (node v1 v1) (node (node (node v1 v1) (node v1 v1)) (node v2 v2))) v2) (node v4 v4))) v4)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj eb
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  have e7 := Tr.node.inj e5.2
  have e8 := Tr.node.inj e7.1
  have e9 := Tr.node.inj e8.1
  have e10 := Tr.node.inj e9.1
  exact absurd (congrArg sz e10.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref137 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node v0 v0) (node (node (node (node (node (node (node (node v1 v1) (node (node (node v1 v1) (node v1 v1)) (node v2 v2))) v2) (node (node v1 v1) (node v3 v3))) v3) (node (node (node (node v1 v1) (node (node (node v1 v1) (node v1 v1)) (node v2 v2))) v2) (node v4 v4))) v4) (node (node (node (node (node (node (node v1 v1) (node (node (node v1 v1) (node v1 v1)) (node v2 v2))) v2) (node (node v1 v1) (node v3 v3))) v3) (node (node (node (node v1 v1) (node (node (node v1 v1) (node v1 v1)) (node v2 v2))) v2) (node v4 v4))) v4)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj eb
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := Tr.node.inj e6.1
  have e8 := e7.1
  subst e8
  have e9 := Tr.node.inj e7.2
  have e10 := Tr.node.inj e9.1
  exact absurd (congrArg sz e10.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref138 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node v0 v0) (node (node (node (node (node (node (node (node v1 v1) (node (node (node v1 v1) (node v1 v1)) (node v2 v2))) v2) (node (node v1 v1) (node v3 v3))) v3) (node (node (node (node v1 v1) (node (node (node v1 v1) (node v1 v1)) (node v2 v2))) v2) (node v4 v4))) v4) (node (node (node (node (node (node (node v1 v1) (node (node (node v1 v1) (node v1 v1)) (node v2 v2))) v2) (node (node v1 v1) (node v3 v3))) v3) (node (node (node (node v1 v1) (node (node (node v1 v1) (node v1 v1)) (node v2 v2))) v2) (node v4 v4))) v4)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj eb
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  have e7 := Tr.node.inj e5.2
  have e8 := Tr.node.inj e7.1
  have e9 := Tr.node.inj e8.1
  have e10 := Tr.node.inj e9.1
  exact absurd (congrArg sz e10.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref139 (v0 v1 v2 v3 v4 : Tr) : ¬ c5 (node v0 v0) (node (node (node (node (node (node (node (node v1 v1) (node (node (node v1 v1) (node v1 v1)) (node v2 v2))) v2) (node (node v1 v1) (node v3 v3))) v3) (node (node (node (node v1 v1) (node (node (node v1 v1) (node v1 v1)) (node v2 v2))) v2) (node v4 v4))) v4) (node (node (node (node (node (node (node v1 v1) (node (node (node v1 v1) (node v1 v1)) (node v2 v2))) v2) (node (node v1 v1) (node v3 v3))) v3) (node (node (node (node v1 v1) (node (node (node v1 v1) (node v1 v1)) (node v2 v2))) v2) (node v4 v4))) v4)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj eb
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  have e7 := Tr.node.inj e5.2
  have e8 := Tr.node.inj e7.1
  have e9 := Tr.node.inj e8.1
  have e10 := Tr.node.inj e9.1
  exact absurd (congrArg sz e10.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref140 (v0 v1 v2 v3 v4 : Tr) : ¬ c6 (node v0 v0) (node (node (node (node (node (node (node (node v1 v1) (node (node (node v1 v1) (node v1 v1)) (node v2 v2))) v2) (node (node v1 v1) (node v3 v3))) v3) (node (node (node (node v1 v1) (node (node (node v1 v1) (node v1 v1)) (node v2 v2))) v2) (node v4 v4))) v4) (node (node (node (node (node (node (node v1 v1) (node (node (node v1 v1) (node v1 v1)) (node v2 v2))) v2) (node (node v1 v1) (node v3 v3))) v3) (node (node (node (node v1 v1) (node (node (node v1 v1) (node v1 v1)) (node v2 v2))) v2) (node v4 v4))) v4)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c6_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj eb
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  have e7 := Tr.node.inj e5.2
  have e8 := Tr.node.inj e7.1
  have e9 := Tr.node.inj e8.1
  have e10 := Tr.node.inj e9.1
  exact absurd (congrArg sz e10.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref141 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 (node (node v0 v0) (node (node (node (node (node (node (node (node v1 v1) (node (node (node v1 v1) (node v1 v1)) (node v2 v2))) v2) (node (node v1 v1) (node v3 v3))) v3) (node (node (node (node v1 v1) (node (node (node v1 v1) (node v1 v1)) (node v2 v2))) v2) (node v4 v4))) v4) (node (node (node (node (node (node (node v1 v1) (node (node (node v1 v1) (node v1 v1)) (node v2 v2))) v2) (node (node v1 v1) (node v3 v3))) v3) (node (node (node (node v1 v1) (node (node (node v1 v1) (node v1 v1)) (node v2 v2))) v2) (node v4 v4))) v4))) (node v5 v5) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  have e5 := Tr.node.inj eb
  have e6 := (e5.1).symm
  subst e6
  exact absurd (congrArg sz e5.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.l _ _)))))

theorem ref142 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 (node (node v0 v0) (node (node (node (node (node (node (node (node v1 v1) (node (node (node v1 v1) (node v1 v1)) (node v2 v2))) v2) (node (node v1 v1) (node v3 v3))) v3) (node (node (node (node v1 v1) (node (node (node v1 v1) (node v1 v1)) (node v2 v2))) v2) (node v4 v4))) v4) (node (node (node (node (node (node (node v1 v1) (node (node (node v1 v1) (node v1 v1)) (node v2 v2))) v2) (node (node v1 v1) (node v3 v3))) v3) (node (node (node (node v1 v1) (node (node (node v1 v1) (node v1 v1)) (node v2 v2))) v2) (node v4 v4))) v4))) (node v5 v5) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := (e2.1).symm
  subst e3
  exact absurd (congrArg sz e2.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.l _ _)))))

theorem ref143 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c3 (node (node v0 v0) (node (node (node (node (node (node (node (node v1 v1) (node (node (node v1 v1) (node v1 v1)) (node v2 v2))) v2) (node (node v1 v1) (node v3 v3))) v3) (node (node (node (node v1 v1) (node (node (node v1 v1) (node v1 v1)) (node v2 v2))) v2) (node v4 v4))) v4) (node (node (node (node (node (node (node v1 v1) (node (node (node v1 v1) (node v1 v1)) (node v2 v2))) v2) (node (node v1 v1) (node v3 v3))) v3) (node (node (node (node v1 v1) (node (node (node v1 v1) (node v1 v1)) (node v2 v2))) v2) (node v4 v4))) v4))) (node v5 v5) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := (e2.1).symm
  subst e3
  exact absurd (congrArg sz e2.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.l _ _)))))

theorem ref144 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c4 (node (node v0 v0) (node (node (node (node (node (node (node (node v1 v1) (node (node (node v1 v1) (node v1 v1)) (node v2 v2))) v2) (node (node v1 v1) (node v3 v3))) v3) (node (node (node (node v1 v1) (node (node (node v1 v1) (node v1 v1)) (node v2 v2))) v2) (node v4 v4))) v4) (node (node (node (node (node (node (node v1 v1) (node (node (node v1 v1) (node v1 v1)) (node v2 v2))) v2) (node (node v1 v1) (node v3 v3))) v3) (node (node (node (node v1 v1) (node (node (node v1 v1) (node v1 v1)) (node v2 v2))) v2) (node v4 v4))) v4))) (node v5 v5) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := (e2.1).symm
  subst e3
  exact absurd (congrArg sz e2.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.l _ _)))))

theorem ref145 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c5 (node (node v0 v0) (node (node (node (node (node (node (node (node v1 v1) (node (node (node v1 v1) (node v1 v1)) (node v2 v2))) v2) (node (node v1 v1) (node v3 v3))) v3) (node (node (node (node v1 v1) (node (node (node v1 v1) (node v1 v1)) (node v2 v2))) v2) (node v4 v4))) v4) (node (node (node (node (node (node (node v1 v1) (node (node (node v1 v1) (node v1 v1)) (node v2 v2))) v2) (node (node v1 v1) (node v3 v3))) v3) (node (node (node (node v1 v1) (node (node (node v1 v1) (node v1 v1)) (node v2 v2))) v2) (node v4 v4))) v4))) (node v5 v5) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := (e2.1).symm
  subst e3
  exact absurd (congrArg sz e2.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.l _ _)))))

theorem ref146 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c6 (node (node v0 v0) (node (node (node (node (node (node (node (node v1 v1) (node (node (node v1 v1) (node v1 v1)) (node v2 v2))) v2) (node (node v1 v1) (node v3 v3))) v3) (node (node (node (node v1 v1) (node (node (node v1 v1) (node v1 v1)) (node v2 v2))) v2) (node v4 v4))) v4) (node (node (node (node (node (node (node v1 v1) (node (node (node v1 v1) (node v1 v1)) (node v2 v2))) v2) (node (node v1 v1) (node v3 v3))) v3) (node (node (node (node v1 v1) (node (node (node v1 v1) (node v1 v1)) (node v2 v2))) v2) (node v4 v4))) v4))) (node v5 v5) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c6_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := (e2.1).symm
  subst e3
  exact absurd (congrArg sz e2.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.l _ _)))))

theorem ref147 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 (node (node (node (node (node (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1) (node (node v0 v0) (node v2 v2))) v2) (node (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1) (node v3 v3))) v3) (node (node (node (node (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1) (node (node v0 v0) (node v2 v2))) v2) (node (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1) (node v3 v3))) v3)) (node (node (node v4 v4) (node (node (node (node (node (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1) (node (node v0 v0) (node v2 v2))) v2) (node (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1) (node v3 v3))) v3) (node (node (node (node (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1) (node (node v0 v0) (node v2 v2))) v2) (node (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1) (node v3 v3))) v3))) (node v5 v5)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj eb
  have e4 := Tr.node.inj e3.1
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := Tr.node.inj e6.1
  have e8 := Tr.node.inj e7.1
  have e9 := Tr.node.inj e8.1
  have e10 := e9.1
  subst e10
  exact absurd (congrArg sz e9.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.l _ _)))))

theorem ref148 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 (node (node (node (node (node (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1) (node (node v0 v0) (node v2 v2))) v2) (node (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1) (node v3 v3))) v3) (node (node (node (node (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1) (node (node v0 v0) (node v2 v2))) v2) (node (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1) (node v3 v3))) v3)) (node (node (node v4 v4) (node (node (node (node (node (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1) (node (node v0 v0) (node v2 v2))) v2) (node (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1) (node v3 v3))) v3) (node (node (node (node (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1) (node (node v0 v0) (node v2 v2))) v2) (node (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1) (node v3 v3))) v3))) (node v5 v5)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := e3.1
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := Tr.node.inj e5.1
  have e7 := e6.1
  subst e7
  exact absurd (congrArg sz e6.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.tr (Psub.l _ _))))))))

theorem ref149 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c3 (node (node (node (node (node (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1) (node (node v0 v0) (node v2 v2))) v2) (node (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1) (node v3 v3))) v3) (node (node (node (node (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1) (node (node v0 v0) (node v2 v2))) v2) (node (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1) (node v3 v3))) v3)) (node (node (node v4 v4) (node (node (node (node (node (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1) (node (node v0 v0) (node v2 v2))) v2) (node (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1) (node v3 v3))) v3) (node (node (node (node (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1) (node (node v0 v0) (node v2 v2))) v2) (node (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1) (node v3 v3))) v3))) (node v5 v5)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := e4.1
  subst e5
  exact absurd (congrArg sz e4.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.l _ _)))))

theorem ref150 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c4 (node (node (node (node (node (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1) (node (node v0 v0) (node v2 v2))) v2) (node (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1) (node v3 v3))) v3) (node (node (node (node (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1) (node (node v0 v0) (node v2 v2))) v2) (node (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1) (node v3 v3))) v3)) (node (node (node v4 v4) (node (node (node (node (node (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1) (node (node v0 v0) (node v2 v2))) v2) (node (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1) (node v3 v3))) v3) (node (node (node (node (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1) (node (node v0 v0) (node v2 v2))) v2) (node (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1) (node v3 v3))) v3))) (node v5 v5)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  have e7 := Tr.node.inj e5.2
  have e8 := Tr.node.inj e7.1
  exact absurd (congrArg sz e8.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref151 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c5 (node (node (node (node (node (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1) (node (node v0 v0) (node v2 v2))) v2) (node (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1) (node v3 v3))) v3) (node (node (node (node (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1) (node (node v0 v0) (node v2 v2))) v2) (node (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1) (node v3 v3))) v3)) (node (node (node v4 v4) (node (node (node (node (node (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1) (node (node v0 v0) (node v2 v2))) v2) (node (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1) (node v3 v3))) v3) (node (node (node (node (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1) (node (node v0 v0) (node v2 v2))) v2) (node (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1) (node v3 v3))) v3))) (node v5 v5)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := e6.1
  subst e7
  exact absurd (congrArg sz e6.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.l _ _)))))

theorem ref152 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c6 (node (node (node (node (node (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1) (node (node v0 v0) (node v2 v2))) v2) (node (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1) (node v3 v3))) v3) (node (node (node (node (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1) (node (node v0 v0) (node v2 v2))) v2) (node (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1) (node v3 v3))) v3)) (node (node (node v4 v4) (node (node (node (node (node (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1) (node (node v0 v0) (node v2 v2))) v2) (node (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1) (node v3 v3))) v3) (node (node (node (node (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1) (node (node v0 v0) (node v2 v2))) v2) (node (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1) (node v3 v3))) v3))) (node v5 v5)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c6_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := Tr.node.inj e6.1
  have e8 := Tr.node.inj e7.1
  have e9 := e8.1
  subst e9
  have e10 := Tr.node.inj e7.2
  have e11 := Tr.node.inj e10.2
  have e12 := e11.1
  subst e12
  have e13 := Tr.node.inj e5.2
  have e14 := Tr.node.inj e13.2
  have e15 := e14.1
  subst e15
  have e16 := Tr.node.inj e3.2
  have e17 := Tr.node.inj e16.2
  have e18 := e17.1
  subst e18
  have e19 := Tr.node.inj eb
  have e20 := Tr.node.inj e19.1
  have e21 := Tr.node.inj e20.1
  have e22 := e21.1
  subst e22
  have e23 := Tr.node.inj e20.2
  have e24 := Tr.node.inj e23.1
  have e25 := Tr.node.inj e24.1
  have e26 := Tr.node.inj e25.1
  have e27 := Tr.node.inj e26.1
  have e28 := Tr.node.inj e27.1
  have e29 := Tr.node.inj e28.1
  exact absurd (congrArg sz e29.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref153 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 (node (node (node (node (node (node (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1) (node (node v0 v0) (node v2 v2))) v2) (node (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1) (node v3 v3))) v3) (node (node (node (node (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1) (node (node v0 v0) (node v2 v2))) v2) (node (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1) (node v3 v3))) v3)) (node (node (node v4 v4) (node (node (node (node (node (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1) (node (node v0 v0) (node v2 v2))) v2) (node (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1) (node v3 v3))) v3) (node (node (node (node (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1) (node (node v0 v0) (node v2 v2))) v2) (node (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1) (node v3 v3))) v3))) (node v5 v5))) v5 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := (e5.1).symm
  subst e6
  have e7 := Tr.node.inj e5.2
  have e8 := Tr.node.inj e7.1
  have e9 := Tr.node.inj e8.1
  have e10 := Tr.node.inj e9.1
  exact absurd (congrArg sz e10.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref154 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 (node (node (node (node (node (node (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1) (node (node v0 v0) (node v2 v2))) v2) (node (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1) (node v3 v3))) v3) (node (node (node (node (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1) (node (node v0 v0) (node v2 v2))) v2) (node (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1) (node v3 v3))) v3)) (node (node (node v4 v4) (node (node (node (node (node (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1) (node (node v0 v0) (node v2 v2))) v2) (node (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1) (node v3 v3))) v3) (node (node (node (node (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1) (node (node v0 v0) (node v2 v2))) v2) (node (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1) (node v3 v3))) v3))) (node v5 v5))) v5 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := e3.1
  subst e4
  exact absurd (congrArg sz e3.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tr (Psub.tr (Psub.l _ _)))))))

theorem ref155 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c3 (node (node (node (node (node (node (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1) (node (node v0 v0) (node v2 v2))) v2) (node (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1) (node v3 v3))) v3) (node (node (node (node (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1) (node (node v0 v0) (node v2 v2))) v2) (node (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1) (node v3 v3))) v3)) (node (node (node v4 v4) (node (node (node (node (node (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1) (node (node v0 v0) (node v2 v2))) v2) (node (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1) (node v3 v3))) v3) (node (node (node (node (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1) (node (node v0 v0) (node v2 v2))) v2) (node (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1) (node v3 v3))) v3))) (node v5 v5))) v5 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := Tr.node.inj e6.1
  have e8 := Tr.node.inj e7.1
  have e9 := Tr.node.inj e8.1
  exact absurd (congrArg sz e9.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref156 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c4 (node (node (node (node (node (node (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1) (node (node v0 v0) (node v2 v2))) v2) (node (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1) (node v3 v3))) v3) (node (node (node (node (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1) (node (node v0 v0) (node v2 v2))) v2) (node (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1) (node v3 v3))) v3)) (node (node (node v4 v4) (node (node (node (node (node (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1) (node (node v0 v0) (node v2 v2))) v2) (node (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1) (node v3 v3))) v3) (node (node (node (node (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1) (node (node v0 v0) (node v2 v2))) v2) (node (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1) (node v3 v3))) v3))) (node v5 v5))) v5 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  exact absurd (congrArg sz e5.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.tr (Psub.l _ _))))))))

theorem ref157 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c5 (node (node (node (node (node (node (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1) (node (node v0 v0) (node v2 v2))) v2) (node (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1) (node v3 v3))) v3) (node (node (node (node (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1) (node (node v0 v0) (node v2 v2))) v2) (node (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1) (node v3 v3))) v3)) (node (node (node v4 v4) (node (node (node (node (node (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1) (node (node v0 v0) (node v2 v2))) v2) (node (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1) (node v3 v3))) v3) (node (node (node (node (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1) (node (node v0 v0) (node v2 v2))) v2) (node (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1) (node v3 v3))) v3))) (node v5 v5))) v5 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := e6.1
  subst e7
  have e8 := Tr.node.inj e6.2
  have e9 := Tr.node.inj e8.1
  exact absurd (congrArg sz e9.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref158 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c6 (node (node (node (node (node (node (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1) (node (node v0 v0) (node v2 v2))) v2) (node (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1) (node v3 v3))) v3) (node (node (node (node (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1) (node (node v0 v0) (node v2 v2))) v2) (node (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1) (node v3 v3))) v3)) (node (node (node v4 v4) (node (node (node (node (node (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1) (node (node v0 v0) (node v2 v2))) v2) (node (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1) (node v3 v3))) v3) (node (node (node (node (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1) (node (node v0 v0) (node v2 v2))) v2) (node (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1) (node v3 v3))) v3))) (node v5 v5))) v5 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c6_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := Tr.node.inj e6.1
  have e8 := Tr.node.inj e7.1
  have e9 := e8.1
  subst e9
  have e10 := Tr.node.inj e8.2
  exact absurd (congrArg sz e10.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref159 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c1 (node (node (node (node v0 v0) (node (node (node (node (node (node (node v1 v1) (node (node (node v1 v1) (node v1 v1)) (node v2 v2))) v2) (node (node v1 v1) (node v3 v3))) v3) (node v0 v0)) (node v4 v4))) v4) (node (node (node v0 v0) (node (node (node (node (node (node (node v1 v1) (node (node (node v1 v1) (node v1 v1)) (node v2 v2))) v2) (node (node v1 v1) (node v3 v3))) v3) (node v0 v0)) (node v4 v4))) v4)) (node (node (node (node (node (node (node (node (node (node v1 v1) (node (node (node v1 v1) (node v1 v1)) (node v2 v2))) v2) (node (node v1 v1) (node v3 v3))) v3) (node (node (node (node v1 v1) (node (node (node v1 v1) (node v1 v1)) (node v2 v2))) v2) (node v5 v5))) v5) (node (node (node (node (node (node (node v1 v1) (node (node (node v1 v1) (node v1 v1)) (node v2 v2))) v2) (node (node v1 v1) (node v3 v3))) v3) (node (node (node (node v1 v1) (node (node (node v1 v1) (node v1 v1)) (node v2 v2))) v2) (node v5 v5))) v5)) (node (node (node v0 v0) (node (node (node (node (node (node (node (node v1 v1) (node (node (node v1 v1) (node v1 v1)) (node v2 v2))) v2) (node (node v1 v1) (node v3 v3))) v3) (node (node (node (node v1 v1) (node (node (node v1 v1) (node v1 v1)) (node v2 v2))) v2) (node v5 v5))) v5) (node (node (node (node (node (node (node v1 v1) (node (node (node v1 v1) (node v1 v1)) (node v2 v2))) v2) (node (node v1 v1) (node v3 v3))) v3) (node (node (node (node v1 v1) (node (node (node v1 v1) (node v1 v1)) (node v2 v2))) v2) (node v5 v5))) v5))) (node v6 v6))) v6) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj eb
  have e4 := Tr.node.inj e3.1
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := Tr.node.inj e6.1
  have e8 := Tr.node.inj e7.1
  have e9 := (e8.1).symm
  subst e9
  have e10 := Tr.node.inj e8.2
  have e11 := Tr.node.inj e10.1
  have e12 := Tr.node.inj e11.1
  have e13 := Tr.node.inj e12.1
  have e14 := Tr.node.inj e13.1
  have e15 := Tr.node.inj e14.1
  have e16 := Tr.node.inj e15.1
  have e17 := Tr.node.inj e16.1
  exact absurd (congrArg sz e17.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref160 (v0 v1 : Tr) : ¬ c1 (node v0 v1) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := (e1.2).symm
  subst e3
  exact absurd (congrArg sz eb) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.r _ _)))))))

theorem ref161 (v0 v1 : Tr) : ¬ c1 (node v0 v0) (node v1 v1) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj eb
  have e4 := (e3.1).symm
  subst e4
  exact absurd (congrArg sz e3.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.l _ _)))))

theorem ref162 (v0 v1 : Tr) : ¬ c2 (node v0 v0) (node v1 v1) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj eb
  have e4 := (e3.1).symm
  subst e4
  exact absurd (congrArg sz e3.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.l _ _)))))

theorem ref163 (v0 v1 : Tr) : ¬ c3 (node v0 v0) (node v1 v1) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj eb
  have e4 := (e3.1).symm
  subst e4
  exact absurd (congrArg sz e3.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.l _ _)))))

theorem ref164 (v0 v1 : Tr) : ¬ c4 (node v0 v0) (node v1 v1) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj eb
  have e4 := (e3.1).symm
  subst e4
  exact absurd (congrArg sz e3.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.l _ _)))))

theorem ref165 (v0 v1 : Tr) : ¬ c5 (node v0 v0) (node v1 v1) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj eb
  have e4 := (e3.1).symm
  subst e4
  exact absurd (congrArg sz e3.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.l _ _)))))

theorem ref166 (v0 v1 : Tr) : ¬ c6 (node v0 v0) (node v1 v1) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c6_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj eb
  have e4 := (e3.1).symm
  subst e4
  exact absurd (congrArg sz e3.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.l _ _)))))

theorem ref167 (v0 v1 v2 : Tr) : ¬ c1 (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1) (node (node v0 v0) (node v2 v2)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.l _ _)))))

theorem ref168 (v0 v1 v2 : Tr) : ¬ c2 (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1) (node (node v0 v0) (node v2 v2)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := e3.1
  subst e4
  exact absurd (congrArg sz e3.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref169 (v0 v1 v2 : Tr) : ¬ c3 (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1) (node (node v0 v0) (node v2 v2)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := (e3.1).symm
  subst e4
  have e5 := Tr.node.inj e3.2
  exact absurd (congrArg sz e5.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref170 (v0 v1 v2 : Tr) : ¬ c4 (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1) (node (node v0 v0) (node v2 v2)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := (e3.1).symm
  subst e4
  have e5 := Tr.node.inj e3.2
  exact absurd (congrArg sz e5.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref171 (v0 v1 v2 : Tr) : ¬ c5 (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1) (node (node v0 v0) (node v2 v2)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := (e3.1).symm
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := Tr.node.inj e5.1
  exact absurd (congrArg sz e6.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref172 (v0 v1 v2 : Tr) : ¬ c6 (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1) (node (node v0 v0) (node v2 v2)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c6_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := (e3.1).symm
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := Tr.node.inj e5.1
  have e7 := Tr.node.inj e6.1
  have e8 := Tr.node.inj e7.1
  exact absurd (congrArg sz e8.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref173 (v0 v1 v2 : Tr) : ¬ c1 (node (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1) (node (node v0 v0) (node v2 v2))) v2 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref174 (v0 v1 v2 : Tr) : ¬ c2 (node (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1) (node (node v0 v0) (node v2 v2))) v2 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := e3.1
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := Tr.node.inj e5.1
  have e7 := e6.1
  subst e7
  have e8 := Tr.node.inj e5.2
  have e9 := e8.1
  subst e9
  have e10 := Tr.node.inj e1.2
  have e11 := Tr.node.inj e10.1
  exact absurd (congrArg sz e11.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref175 (v0 v1 v2 : Tr) : ¬ c3 (node (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1) (node (node v0 v0) (node v2 v2))) v2 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e3.2
  have e7 := Tr.node.inj e6.2
  have e8 := e7.1
  subst e8
  have e9 := Tr.node.inj e1.2
  have e10 := Tr.node.inj e9.1
  exact absurd (congrArg sz e10.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref176 (v0 v1 v2 : Tr) : ¬ c4 (node (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1) (node (node v0 v0) (node v2 v2))) v2 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := (e4.1).symm
  subst e5
  exact absurd (congrArg sz e4.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.l _ _)))))

theorem ref177 (v0 v1 v2 : Tr) : ¬ c5 (node (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1) (node (node v0 v0) (node v2 v2))) v2 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := (e4.1).symm
  subst e5
  exact absurd (congrArg sz e4.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.l _ _)))))

theorem ref178 (v0 v1 v2 : Tr) : ¬ c6 (node (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1) (node (node v0 v0) (node v2 v2))) v2 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c6_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := (e4.1).symm
  subst e5
  exact absurd (congrArg sz e4.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.l _ _)))))

theorem ref179 (v0 v1 v2 : Tr) : ¬ c1 (node (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1) (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1)) (node (node (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1) (node (node v0 v0) (node v2 v2))) v2) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj eb
  have e4 := Tr.node.inj e3.1
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := Tr.node.inj e6.1
  exact absurd (congrArg sz e7.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref180 (v0 v1 v2 : Tr) : ¬ c2 (node (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1) (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1)) (node (node (node (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node v1 v1))) v1) (node (node v0 v0) (node v2 v2))) v2) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := e3.1
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := Tr.node.inj e5.1
  have e7 := e6.1
  subst e7
  have e8 := Tr.node.inj e5.2
  have e9 := e8.1
  subst e9
  have e10 := Tr.node.inj eb
  have e11 := Tr.node.inj e10.1
  have e12 := Tr.node.inj e11.1
  have e13 := e12.1
  subst e13
  exact absurd (congrArg sz e12.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.l _ _)))))

theorem ref181 (v0 v1 : Tr) : ¬ c3 (node v0 v1) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := (e1.2).symm
  subst e3
  have e4 := Tr.node.inj eb
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  exact absurd (congrArg sz e6.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref182 (v0 v1 : Tr) : ¬ c4 (node v0 v1) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := (e1.2).symm
  subst e3
  have e4 := Tr.node.inj eb
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := e6.1
  subst e7
  exact absurd (congrArg sz e6.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.l _ _)))))

theorem ref183 (v0 v1 : Tr) : ¬ c5 (node v0 v1) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := (e1.2).symm
  subst e3
  have e4 := Tr.node.inj eb
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := e6.1
  subst e7
  exact absurd (congrArg sz e6.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.l _ _)))))

theorem ref184 (v0 v1 : Tr) : ¬ c6 (node v0 v1) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c6_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := (e1.2).symm
  subst e3
  have e4 := Tr.node.inj eb
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := e6.1
  subst e7
  exact absurd (congrArg sz e6.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.l _ _)))))

theorem ref185 (v0 v1 v2 : Tr) : ¬ c1 (node (node v0 v1) v0) (node v2 v2) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref186 (v0 v1 v2 : Tr) : ¬ c2 (node (node v0 v1) v0) (node v2 v2) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := (e2.1).symm
  subst e3
  have e4 := e2.2
  subst e4
  have e5 := Tr.node.inj e1.2
  exact absurd (congrArg sz e5.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref187 (v0 v1 v2 : Tr) : ¬ c3 (node (node v0 v1) v0) (node v2 v2) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := (e2.1).symm
  subst e3
  have e4 := e2.2
  subst e4
  have e5 := Tr.node.inj e1.2
  have e6 := Tr.node.inj e5.1
  exact absurd (congrArg sz e6.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref188 (v0 v1 v2 : Tr) : ¬ c4 (node (node v0 v1) v0) (node v2 v2) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := (e2.1).symm
  subst e3
  have e4 := e2.2
  subst e4
  have e5 := Tr.node.inj e1.2
  have e6 := Tr.node.inj e5.1
  have e7 := Tr.node.inj e6.1
  exact absurd (congrArg sz e7.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref189 (v0 v1 v2 : Tr) : ¬ c5 (node (node v0 v1) v0) (node v2 v2) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := (e2.1).symm
  subst e3
  have e4 := e2.2
  subst e4
  have e5 := Tr.node.inj e1.2
  have e6 := Tr.node.inj e5.1
  have e7 := Tr.node.inj e6.1
  have e8 := Tr.node.inj e7.1
  exact absurd (congrArg sz e8.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref190 (v0 v1 v2 : Tr) : ¬ c6 (node (node v0 v1) v0) (node v2 v2) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c6_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := (e2.1).symm
  subst e3
  have e4 := e2.2
  subst e4
  have e5 := Tr.node.inj e1.2
  have e6 := Tr.node.inj e5.1
  have e7 := Tr.node.inj e6.1
  have e8 := Tr.node.inj e7.1
  have e9 := Tr.node.inj e8.1
  have e10 := Tr.node.inj e9.1
  exact absurd (congrArg sz e10.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref191 (v0 v1 v2 : Tr) : ¬ c1 v0 (node (node (node v0 v1) v0) (node v2 v2)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := e3.1
  subst e4
  have e5 := Tr.node.inj e3.2
  exact absurd (congrArg sz e5.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref192 (v0 v1 v2 : Tr) : ¬ c2 v0 (node (node (node v0 v1) v0) (node v2 v2)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, ea, eb⟩ := c2_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := e4.1
  subst e5
  have e6 := (e4.2).symm
  subst e6
  have e7 := Tr.node.inj e3.2
  have e8 := Tr.node.inj e7.1
  exact absurd (congrArg sz e8.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref193 (v0 v1 v2 : Tr) : ¬ c3 v0 (node (node (node v0 v1) v0) (node v2 v2)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  exact absurd (congrArg sz e6.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref194 (v0 v1 v2 : Tr) : ¬ c4 v0 (node (node (node v0 v1) v0) (node v2 v2)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c4_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := e4.1
  subst e5
  have e6 := (e4.2).symm
  subst e6
  have e7 := Tr.node.inj e3.2
  have e8 := Tr.node.inj e7.1
  have e9 := Tr.node.inj e8.1
  have e10 := Tr.node.inj e9.1
  exact absurd (congrArg sz e10.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref195 (v0 v1 v2 : Tr) : ¬ c5 v0 (node (node (node v0 v1) v0) (node v2 v2)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c5_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := e4.1
  subst e5
  have e6 := (e4.2).symm
  subst e6
  have e7 := Tr.node.inj e3.2
  have e8 := Tr.node.inj e7.1
  have e9 := Tr.node.inj e8.1
  have e10 := Tr.node.inj e9.1
  have e11 := Tr.node.inj e10.1
  exact absurd (congrArg sz e11.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref196 (v0 v1 v2 : Tr) : ¬ c6 v0 (node (node (node v0 v1) v0) (node v2 v2)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c6_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := e4.1
  subst e5
  have e6 := (e4.2).symm
  subst e6
  have e7 := Tr.node.inj e3.2
  have e8 := Tr.node.inj e7.1
  have e9 := Tr.node.inj e8.1
  have e10 := Tr.node.inj e9.1
  have e11 := Tr.node.inj e10.1
  have e12 := Tr.node.inj e11.1
  have e13 := Tr.node.inj e12.1
  exact absurd (congrArg sz e13.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref197 (v0 v1 v2 : Tr) : ¬ c1 (node v0 (node (node (node v0 v1) v0) (node v2 v2))) v2 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref198 (v0 v1 v2 : Tr) : ¬ c2 (node v0 (node (node (node v0 v1) v0) (node v2 v2))) v2 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref199 (v0 v1 v2 : Tr) : ¬ c3 (node v0 (node (node (node v0 v1) v0) (node v2 v2))) v2 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  exact absurd (congrArg sz e5.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref200 (v0 v1 v2 : Tr) : ¬ c4 (node v0 (node (node (node v0 v1) v0) (node v2 v2))) v2 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  exact absurd (congrArg sz e6.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref201 (v0 v1 v2 : Tr) : ¬ c5 (node v0 (node (node (node v0 v1) v0) (node v2 v2))) v2 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := Tr.node.inj e6.1
  exact absurd (congrArg sz e7.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref202 (v0 v1 v2 : Tr) : ¬ c6 (node v0 (node (node (node v0 v1) v0) (node v2 v2))) v2 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c6_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := Tr.node.inj e6.1
  have e8 := Tr.node.inj e7.1
  have e9 := Tr.node.inj e8.1
  exact absurd (congrArg sz e9.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem op_nf {v0 v1 : Tr} (hv0 : NF v0) (hv1 : NF v1) : NF (op v0 v1) := by
  by_cases hc1 : c1 v0 v1
  · obtain ⟨p1001, p1002, p1003, ea, eb⟩ := c1_elim hc1
    have e1 := (ea).symm
    subst e1
    have e2 := (eb).symm
    subst e2
    rw [op_c1 p1001 p1002 p1003]
    exact (nf_l (nf_l hv1))
  by_cases hc2 : c2 v0 v1
  · obtain ⟨p1004, p1005, p1006, p1007, p1008, ea, eb⟩ := c2_elim hc2
    have e3 := (ea).symm
    subst e3
    have e4 := (eb).symm
    subst e4
    rw [op_c2 p1004 p1005 p1006 p1007 p1008 hc1]
    exact (nf_mk (nf_l (nf_l (nf_l hv1))) (nf_l (nf_l (nf_l hv1))) (nf_c1 (nf_l (nf_l hv1))) (nf_c2 (nf_l (nf_l hv1))) (nf_c3 (nf_l (nf_l hv1))) (nf_c4 (nf_l (nf_l hv1))) (nf_c5 (nf_l (nf_l hv1))) (nf_c6 (nf_l (nf_l hv1))))
  by_cases hc3 : c3 v0 v1
  · obtain ⟨p1009, p1010, p1011, ea, eb⟩ := c3_elim hc3
    have e5 := (ea).symm
    subst e5
    have e6 := (eb).symm
    subst e6
    rw [op_c3 p1009 p1010 p1011 hc1 hc2]
    exact (nf_mk (nf_mk (nf_mk (nf_l (nf_l (nf_l (nf_l hv0)))) (nf_l (nf_l (nf_l (nf_l hv0)))) (nf_c1 (nf_l (nf_l (nf_l hv0)))) (nf_c2 (nf_l (nf_l (nf_l hv0)))) (nf_c3 (nf_l (nf_l (nf_l hv0)))) (nf_c4 (nf_l (nf_l (nf_l hv0)))) (nf_c5 (nf_l (nf_l (nf_l hv0)))) (nf_c6 (nf_l (nf_l (nf_l hv0))))) (nf_mk (nf_mk (nf_mk (nf_l (nf_l (nf_l (nf_l hv0)))) (nf_l (nf_l (nf_l (nf_l hv0)))) (nf_c1 (nf_l (nf_l (nf_l hv0)))) (nf_c2 (nf_l (nf_l (nf_l hv0)))) (nf_c3 (nf_l (nf_l (nf_l hv0)))) (nf_c4 (nf_l (nf_l (nf_l hv0)))) (nf_c5 (nf_l (nf_l (nf_l hv0)))) (nf_c6 (nf_l (nf_l (nf_l hv0))))) (nf_mk (nf_l (nf_l (nf_l (nf_l hv0)))) (nf_l (nf_l (nf_l (nf_l hv0)))) (nf_c1 (nf_l (nf_l (nf_l hv0)))) (nf_c2 (nf_l (nf_l (nf_l hv0)))) (nf_c3 (nf_l (nf_l (nf_l hv0)))) (nf_c4 (nf_l (nf_l (nf_l hv0)))) (nf_c5 (nf_l (nf_l (nf_l hv0)))) (nf_c6 (nf_l (nf_l (nf_l hv0))))) (nf_c1 (nf_l (nf_r (nf_l (nf_l hv0))))) (nf_c2 (nf_l (nf_r (nf_l (nf_l hv0))))) (nf_c3 (nf_l (nf_r (nf_l (nf_l hv0))))) (nf_c4 (nf_l (nf_r (nf_l (nf_l hv0))))) (nf_c5 (nf_l (nf_r (nf_l (nf_l hv0))))) (nf_c6 (nf_l (nf_r (nf_l (nf_l hv0)))))) (nf_mk (nf_l (nf_r (nf_r (nf_l (nf_l hv0))))) (nf_l (nf_r (nf_r (nf_l (nf_l hv0))))) (nf_c1 (nf_r (nf_r (nf_l (nf_l hv0))))) (nf_c2 (nf_r (nf_r (nf_l (nf_l hv0))))) (nf_c3 (nf_r (nf_r (nf_l (nf_l hv0))))) (nf_c4 (nf_r (nf_r (nf_l (nf_l hv0))))) (nf_c5 (nf_r (nf_r (nf_l (nf_l hv0))))) (nf_c6 (nf_r (nf_r (nf_l (nf_l hv0)))))) (nf_c1 (nf_r (nf_l (nf_l hv0)))) (nf_c2 (nf_r (nf_l (nf_l hv0)))) (nf_c3 (nf_r (nf_l (nf_l hv0)))) (nf_c4 (nf_r (nf_l (nf_l hv0)))) (nf_c5 (nf_r (nf_l (nf_l hv0)))) (nf_c6 (nf_r (nf_l (nf_l hv0))))) (nf_c1 (nf_l (nf_l hv0))) (nf_c2 (nf_l (nf_l hv0))) (nf_c3 (nf_l (nf_l hv0))) (nf_c4 (nf_l (nf_l hv0))) (nf_c5 (nf_l (nf_l hv0))) (nf_c6 (nf_l (nf_l hv0)))) (nf_l (nf_r (nf_r (nf_l (nf_l hv0))))) (nf_c1 (nf_l hv0)) (nf_c2 (nf_l hv0)) (nf_c3 (nf_l hv0)) (nf_c4 (nf_l hv0)) (nf_c5 (nf_l hv0)) (nf_c6 (nf_l hv0)))
  by_cases hc4 : c4 v0 v1
  · obtain ⟨p1012, p1013, p1014, p1015, p1016, p1017, ea, eb⟩ := c4_elim hc4
    have e7 := (ea).symm
    subst e7
    have e8 := (eb).symm
    subst e8
    rw [op_c4 p1012 p1013 p1014 p1015 p1016 p1017 hc1 hc2 hc3]
    exact (nf_mk (nf_l (nf_l (nf_l hv1))) (nf_l (nf_l (nf_l hv1))) (nf_c1 (nf_l (nf_l hv1))) (nf_c2 (nf_l (nf_l hv1))) (nf_c3 (nf_l (nf_l hv1))) (nf_c4 (nf_l (nf_l hv1))) (nf_c5 (nf_l (nf_l hv1))) (nf_c6 (nf_l (nf_l hv1))))
  by_cases hc5 : c5 v0 v1
  · obtain ⟨p1018, p1019, p1020, p1021, p1022, p1023, ea, eb⟩ := c5_elim hc5
    have e9 := (ea).symm
    subst e9
    have e10 := (eb).symm
    subst e10
    rw [op_c5 p1018 p1019 p1020 p1021 p1022 p1023 hc1 hc2 hc3 hc4]
    exact (nf_mk (nf_l (nf_l (nf_l hv1))) (nf_l (nf_l (nf_l hv1))) (nf_c1 (nf_l (nf_l hv1))) (nf_c2 (nf_l (nf_l hv1))) (nf_c3 (nf_l (nf_l hv1))) (nf_c4 (nf_l (nf_l hv1))) (nf_c5 (nf_l (nf_l hv1))) (nf_c6 (nf_l (nf_l hv1))))
  by_cases hc6 : c6 v0 v1
  · obtain ⟨p1024, p1025, p1026, p1027, p1028, p1029, ea, eb⟩ := c6_elim hc6
    have e11 := (ea).symm
    subst e11
    have e12 := (eb).symm
    subst e12
    rw [op_c6 p1024 p1025 p1026 p1027 p1028 p1029 hc1 hc2 hc3 hc4 hc5]
    exact (nf_mk (nf_l (nf_l (nf_l hv1))) (nf_l (nf_l (nf_l hv1))) (nf_c1 (nf_l (nf_l hv1))) (nf_c2 (nf_l (nf_l hv1))) (nf_c3 (nf_l (nf_l hv1))) (nf_c4 (nf_l (nf_l hv1))) (nf_c5 (nf_l (nf_l hv1))) (nf_c6 (nf_l (nf_l hv1))))
  rw [op_free hc1 hc2 hc3 hc4 hc5 hc6]
  exact nf_mk hv0 hv1 hc1 hc2 hc3 hc4 hc5 hc6

theorem law (v0 v1 v2 : Tr) (hv0 : NF v0) (hv1 : NF v1) (hv2 : NF v2) : v0 = (op (op v1 v1) (op (op v0 (op (op (op v0 v1) v0) (op v2 v2))) v2)) := by
  have hn13 := ref1 v1
  have hn14 := ref2 v1
  have hn15 := ref3 v1
  have hn16 := ref4 v1
  have hn17 := ref5 v1
  have hn18 := ref6 v1
  rw [op_free hn13 hn14 hn15 hn16 hn17 hn18]
  by_cases hm19 : c1 v0 v1
  · obtain ⟨p1030, p1031, p1032, ea20, eb21⟩ := c1_elim hm19
    have e22 := (ea20).symm
    subst e22
    have e23 := (eb21).symm
    subst e23
    rw [op_c1 p1030 p1031 p1032]
    have hn24 := ref7 p1031 p1030
    have hn25 := ref8 p1031 p1030
    have hn26 := ref9 p1031 p1030
    have hn27 := ref10 p1031 p1030
    have hn28 := ref11 p1031 p1030
    have hn29 := ref12 p1031 p1030
    rw [op_free hn24 hn25 hn26 hn27 hn28 hn29]
    have hn30 := ref1 v2
    have hn31 := ref2 v2
    have hn32 := ref3 v2
    have hn33 := ref4 v2
    have hn34 := ref5 v2
    have hn35 := ref6 v2
    rw [op_free hn30 hn31 hn32 hn33 hn34 hn35]
    have hn36 := ref13 p1031 p1030 v2
    have hn37 := ref14 p1031 p1030 v2
    have hn38 := ref15 p1031 p1030 v2
    have hn39 := ref16 p1031 p1030 v2
    have hn40 := ref17 p1031 p1030 v2
    have hn41 := ref18 p1031 p1030 v2
    rw [op_free hn36 hn37 hn38 hn39 hn40 hn41]
    have hn42 := ref19 p1030 p1031 v2
    have hn43 := ref20 p1030 p1031 v2
    have hn44 := ref21 p1030 p1031 v2
    have hn45 := ref22 p1030 p1031 v2
    have hn46 := ref23 p1030 p1031 v2
    have hn47 := ref24 p1030 p1031 v2
    rw [op_free hn42 hn43 hn44 hn45 hn46 hn47]
    have hn48 := ref25 p1030 p1031 v2
    have hn49 := ref26 p1030 p1031 v2
    have hn50 := ref27 p1030 p1031 v2
    have hn51 := ref28 p1030 p1031 v2
    have hn52 := ref29 p1030 p1031 v2
    have hn53 := ref30 p1030 p1031 v2
    rw [op_free hn48 hn49 hn50 hn51 hn52 hn53]
    have hn54 := ref31 p1031 p1030 p1032 v2
    rw [op_c2 p1031 (node p1031 p1030) p1032 p1030 v2 hn54]
  by_cases hm55 : c2 v0 v1
  · obtain ⟨p1033, p1034, p1035, p1036, p1037, ea56, eb57⟩ := c2_elim hm55
    have e58 := (ea56).symm
    subst e58
    have e59 := (eb57).symm
    subst e59
    rw [op_c2 p1033 p1034 p1035 p1036 p1037 hm19]
    have hn60 := ref32 p1036 p1033 p1034 p1035
    have hn61 := ref33 p1036 p1033 p1034 p1035
    have hn62 := ref34 p1036 p1033 p1034 p1035
    have hn63 := ref35 p1036 p1033 p1034 p1035
    have hn64 := ref36 p1036 p1033 p1034 p1035
    have hn65 := ref37 p1036 p1033 p1034 p1035
    rw [op_free hn60 hn61 hn62 hn63 hn64 hn65]
    have hn66 := ref1 v2
    have hn67 := ref2 v2
    have hn68 := ref3 v2
    have hn69 := ref4 v2
    have hn70 := ref5 v2
    have hn71 := ref6 v2
    rw [op_free hn66 hn67 hn68 hn69 hn70 hn71]
    have hn72 := ref38 p1036 p1033 p1034 p1035 v2
    have hn73 := ref39 p1036 p1033 p1034 p1035 v2
    have hn74 := ref40 p1036 p1033 p1034 p1035 v2
    have hn75 := ref41 p1036 p1033 p1034 p1035 v2
    have hn76 := ref42 p1036 p1033 p1034 p1035 v2
    have hn77 := ref43 p1036 p1033 p1034 p1035 v2
    rw [op_free hn72 hn73 hn74 hn75 hn76 hn77]
    have hn78 := ref44 p1033 p1034 p1035 p1036 v2
    have hn79 := ref45 p1033 p1034 p1035 p1036 v2
    have hn80 := ref46 p1033 p1034 p1035 p1036 v2
    have hn81 := ref47 p1033 p1034 p1035 p1036 v2
    have hn82 := ref48 p1033 p1034 p1035 p1036 v2
    have hn83 := ref49 p1033 p1034 p1035 p1036 v2
    rw [op_free hn78 hn79 hn80 hn81 hn82 hn83]
    have hn84 := ref50 p1033 p1034 p1035 p1036 v2
    have hn85 := ref51 p1033 p1034 p1035 p1036 v2
    have hn86 := ref52 p1033 p1034 p1035 p1036 v2
    have hn87 := ref53 p1033 p1034 p1035 p1036 v2
    have hn88 := ref54 p1033 p1034 p1035 p1036 v2
    have hn89 := ref55 p1033 p1034 p1035 p1036 v2
    rw [op_free hn84 hn85 hn86 hn87 hn88 hn89]
    have hn90 := ref56 p1036 p1033 p1037 p1034 p1035 v2
    rw [op_c2 (node p1036 p1036) p1033 p1037 (node (node p1033 (node (node p1034 p1033) (node p1035 p1035))) p1035) v2 hn90]
  by_cases hm91 : c3 v0 v1
  · obtain ⟨p1038, p1039, p1040, ea92, eb93⟩ := c3_elim hm91
    have e94 := (ea92).symm
    subst e94
    have e95 := (eb93).symm
    subst e95
    rw [op_c3 p1038 p1039 p1040 hm19 hm55]
    have hn96 := ref57 p1038 p1039
    have hn97 := ref58 p1038 p1039
    have hn98 := ref59 p1038 p1039
    have hn99 := ref60 p1038 p1039
    have hn100 := ref61 p1038 p1039
    have hn101 := ref62 p1038 p1039
    rw [op_free hn96 hn97 hn98 hn99 hn100 hn101]
    have hn102 := ref1 v2
    have hn103 := ref2 v2
    have hn104 := ref3 v2
    have hn105 := ref4 v2
    have hn106 := ref5 v2
    have hn107 := ref6 v2
    rw [op_free hn102 hn103 hn104 hn105 hn106 hn107]
    have hn108 := ref63 p1038 p1039 v2
    have hn109 := ref64 p1038 p1039 v2
    have hn110 := ref65 p1038 p1039 v2
    have hn111 := ref66 p1038 p1039 v2
    have hn112 := ref67 p1038 p1039 v2
    have hn113 := ref68 p1038 p1039 v2
    rw [op_free hn108 hn109 hn110 hn111 hn112 hn113]
    have hn114 := ref69 p1038 p1039 v2
    have hn115 := ref70 p1038 p1039 v2
    have hn116 := ref71 p1038 p1039 v2
    have hn117 := ref72 p1038 p1039 v2
    have hn118 := ref73 p1038 p1039 v2
    have hn119 := ref74 p1038 p1039 v2
    rw [op_free hn114 hn115 hn116 hn117 hn118 hn119]
    have hn120 := ref75 p1038 p1039 v2
    have hn121 := ref76 p1038 p1039 v2
    have hn122 := ref77 p1038 p1039 v2
    have hn123 := ref78 p1038 p1039 v2
    have hn124 := ref79 p1038 p1039 v2
    have hn125 := ref80 p1038 p1039 v2
    rw [op_free hn120 hn121 hn122 hn123 hn124 hn125]
    have hn126 := ref81 p1038 p1039 p1040 v2
    have hn127 := ref82 p1038 p1039 p1040 v2
    have hn128 := ref83 p1038 p1039 p1040 v2
    have hn129 := ref84 p1038 p1039 p1040 v2
    rw [op_c5 p1038 (node p1038 p1038) p1039 p1040 (node (node (node p1038 p1038) (node (node (node p1038 p1038) (node p1038 p1038)) (node p1039 p1039))) p1039) v2 hn126 hn127 hn128 hn129]
  by_cases hm130 : c4 v0 v1
  · obtain ⟨p1041, p1042, p1043, p1044, p1045, p1046, ea131, eb132⟩ := c4_elim hm130
    have e133 := (ea131).symm
    subst e133
    have e134 := (eb132).symm
    subst e134
    rw [op_c4 p1041 p1042 p1043 p1044 p1045 p1046 hm19 hm55 hm91]
    have hn135 := ref85 p1045 p1041 p1042 p1043 p1044
    have hn136 := ref86 p1045 p1041 p1042 p1043 p1044
    have hn137 := ref87 p1045 p1041 p1042 p1043 p1044
    have hn138 := ref88 p1045 p1041 p1042 p1043 p1044
    have hn139 := ref89 p1045 p1041 p1042 p1043 p1044
    have hn140 := ref90 p1045 p1041 p1042 p1043 p1044
    rw [op_free hn135 hn136 hn137 hn138 hn139 hn140]
    have hn141 := ref1 v2
    have hn142 := ref2 v2
    have hn143 := ref3 v2
    have hn144 := ref4 v2
    have hn145 := ref5 v2
    have hn146 := ref6 v2
    rw [op_free hn141 hn142 hn143 hn144 hn145 hn146]
    have hn147 := ref91 p1045 p1041 p1042 p1043 p1044 v2
    have hn148 := ref92 p1045 p1041 p1042 p1043 p1044 v2
    have hn149 := ref93 p1045 p1041 p1042 p1043 p1044 v2
    have hn150 := ref94 p1045 p1041 p1042 p1043 p1044 v2
    have hn151 := ref95 p1045 p1041 p1042 p1043 p1044 v2
    have hn152 := ref96 p1045 p1041 p1042 p1043 p1044 v2
    rw [op_free hn147 hn148 hn149 hn150 hn151 hn152]
    have hn153 := ref97 p1041 p1042 p1043 p1044 p1045 v2
    have hn154 := ref98 p1041 p1042 p1043 p1044 p1045 v2
    have hn155 := ref99 p1041 p1042 p1043 p1044 p1045 v2
    have hn156 := ref100 p1041 p1042 p1043 p1044 p1045 v2
    have hn157 := ref101 p1041 p1042 p1043 p1044 p1045 v2
    have hn158 := ref102 p1041 p1042 p1043 p1044 p1045 v2
    rw [op_free hn153 hn154 hn155 hn156 hn157 hn158]
    have hn159 := ref103 p1041 p1042 p1043 p1044 p1045 v2
    have hn160 := ref104 p1041 p1042 p1043 p1044 p1045 v2
    have hn161 := ref105 p1041 p1042 p1043 p1044 p1045 v2
    have hn162 := ref106 p1041 p1042 p1043 p1044 p1045 v2
    have hn163 := ref107 p1041 p1042 p1043 p1044 p1045 v2
    have hn164 := ref108 p1041 p1042 p1043 p1044 p1045 v2
    rw [op_free hn159 hn160 hn161 hn162 hn163 hn164]
    have hn165 := ref109 p1045 p1041 p1042 p1043 p1046 p1044 v2
    rw [op_c2 (node p1045 p1045) (node (node p1041 (node (node (node p1041 p1042) p1041) (node p1043 p1043))) p1043) p1046 (node (node (node (node p1041 (node (node (node p1041 p1042) p1041) (node p1043 p1043))) p1043) (node p1041 (node p1044 p1044))) p1044) v2 hn165]
  by_cases hm166 : c5 v0 v1
  · obtain ⟨p1047, p1048, p1049, p1050, p1051, p1052, ea167, eb168⟩ := c5_elim hm166
    have e169 := (ea167).symm
    subst e169
    have e170 := (eb168).symm
    subst e170
    rw [op_c5 p1047 p1048 p1049 p1050 p1051 p1052 hm19 hm55 hm91 hm130]
    have hn171 := ref110 p1051 p1047 p1048 p1049 p1050
    have hn172 := ref111 p1051 p1047 p1048 p1049 p1050
    have hn173 := ref112 p1051 p1047 p1048 p1049 p1050
    have hn174 := ref113 p1051 p1047 p1048 p1049 p1050
    have hn175 := ref114 p1051 p1047 p1048 p1049 p1050
    have hn176 := ref115 p1051 p1047 p1048 p1049 p1050
    rw [op_free hn171 hn172 hn173 hn174 hn175 hn176]
    have hn177 := ref1 v2
    have hn178 := ref2 v2
    have hn179 := ref3 v2
    have hn180 := ref4 v2
    have hn181 := ref5 v2
    have hn182 := ref6 v2
    rw [op_free hn177 hn178 hn179 hn180 hn181 hn182]
    have hn183 := ref116 p1051 p1047 p1048 p1049 p1050 v2
    have hn184 := ref117 p1051 p1047 p1048 p1049 p1050 v2
    have hn185 := ref118 p1051 p1047 p1048 p1049 p1050 v2
    have hn186 := ref119 p1051 p1047 p1048 p1049 p1050 v2
    have hn187 := ref120 p1051 p1047 p1048 p1049 p1050 v2
    have hn188 := ref121 p1051 p1047 p1048 p1049 p1050 v2
    rw [op_free hn183 hn184 hn185 hn186 hn187 hn188]
    have hn189 := ref122 p1047 p1048 p1049 p1050 p1051 v2
    have hn190 := ref123 p1047 p1048 p1049 p1050 p1051 v2
    have hn191 := ref124 p1047 p1048 p1049 p1050 p1051 v2
    have hn192 := ref125 p1047 p1048 p1049 p1050 p1051 v2
    have hn193 := ref126 p1047 p1048 p1049 p1050 p1051 v2
    have hn194 := ref127 p1047 p1048 p1049 p1050 p1051 v2
    rw [op_free hn189 hn190 hn191 hn192 hn193 hn194]
    have hn195 := ref128 p1047 p1048 p1049 p1050 p1051 v2
    have hn196 := ref129 p1047 p1048 p1049 p1050 p1051 v2
    have hn197 := ref130 p1047 p1048 p1049 p1050 p1051 v2
    have hn198 := ref131 p1047 p1048 p1049 p1050 p1051 v2
    have hn199 := ref132 p1047 p1048 p1049 p1050 p1051 v2
    have hn200 := ref133 p1047 p1048 p1049 p1050 p1051 v2
    rw [op_free hn195 hn196 hn197 hn198 hn199 hn200]
    have hn201 := ref134 p1051 p1047 p1048 p1049 p1052 p1050 v2
    rw [op_c2 (node p1051 p1051) (node (node (node p1047 p1047) (node (node p1048 (node p1047 p1047)) (node p1049 p1049))) p1049) p1052 (node (node (node (node (node p1047 p1047) (node (node p1048 (node p1047 p1047)) (node p1049 p1049))) p1049) (node (node p1047 p1047) (node p1050 p1050))) p1050) v2 hn201]
  by_cases hm202 : c6 v0 v1
  · obtain ⟨p1053, p1054, p1055, p1056, p1057, p1058, ea203, eb204⟩ := c6_elim hm202
    have e205 := (ea203).symm
    subst e205
    have e206 := (eb204).symm
    subst e206
    rw [op_c6 p1053 p1054 p1055 p1056 p1057 p1058 hm19 hm55 hm91 hm130 hm166]
    have hn207 := ref135 p1057 p1053 p1054 p1055 p1056
    have hn208 := ref136 p1057 p1053 p1054 p1055 p1056
    have hn209 := ref137 p1057 p1053 p1054 p1055 p1056
    have hn210 := ref138 p1057 p1053 p1054 p1055 p1056
    have hn211 := ref139 p1057 p1053 p1054 p1055 p1056
    have hn212 := ref140 p1057 p1053 p1054 p1055 p1056
    rw [op_free hn207 hn208 hn209 hn210 hn211 hn212]
    have hn213 := ref1 v2
    have hn214 := ref2 v2
    have hn215 := ref3 v2
    have hn216 := ref4 v2
    have hn217 := ref5 v2
    have hn218 := ref6 v2
    rw [op_free hn213 hn214 hn215 hn216 hn217 hn218]
    have hn219 := ref141 p1057 p1053 p1054 p1055 p1056 v2
    have hn220 := ref142 p1057 p1053 p1054 p1055 p1056 v2
    have hn221 := ref143 p1057 p1053 p1054 p1055 p1056 v2
    have hn222 := ref144 p1057 p1053 p1054 p1055 p1056 v2
    have hn223 := ref145 p1057 p1053 p1054 p1055 p1056 v2
    have hn224 := ref146 p1057 p1053 p1054 p1055 p1056 v2
    rw [op_free hn219 hn220 hn221 hn222 hn223 hn224]
    have hn225 := ref147 p1053 p1054 p1055 p1056 p1057 v2
    have hn226 := ref148 p1053 p1054 p1055 p1056 p1057 v2
    have hn227 := ref149 p1053 p1054 p1055 p1056 p1057 v2
    have hn228 := ref150 p1053 p1054 p1055 p1056 p1057 v2
    have hn229 := ref151 p1053 p1054 p1055 p1056 p1057 v2
    have hn230 := ref152 p1053 p1054 p1055 p1056 p1057 v2
    rw [op_free hn225 hn226 hn227 hn228 hn229 hn230]
    have hn231 := ref153 p1053 p1054 p1055 p1056 p1057 v2
    have hn232 := ref154 p1053 p1054 p1055 p1056 p1057 v2
    have hn233 := ref155 p1053 p1054 p1055 p1056 p1057 v2
    have hn234 := ref156 p1053 p1054 p1055 p1056 p1057 v2
    have hn235 := ref157 p1053 p1054 p1055 p1056 p1057 v2
    have hn236 := ref158 p1053 p1054 p1055 p1056 p1057 v2
    rw [op_free hn231 hn232 hn233 hn234 hn235 hn236]
    have hn237 := ref159 p1057 p1053 p1054 p1055 p1058 p1056 v2
    rw [op_c2 (node p1057 p1057) (node (node (node (node (node p1053 p1053) (node (node (node p1053 p1053) (node p1053 p1053)) (node p1054 p1054))) p1054) (node (node p1053 p1053) (node p1055 p1055))) p1055) p1058 (node (node (node (node (node (node (node p1053 p1053) (node (node (node p1053 p1053) (node p1053 p1053)) (node p1054 p1054))) p1054) (node (node p1053 p1053) (node p1055 p1055))) p1055) (node (node (node (node p1053 p1053) (node (node (node p1053 p1053) (node p1053 p1053)) (node p1054 p1054))) p1054) (node p1056 p1056))) p1056) v2 hn237]
  rw [op_free hm19 hm55 hm91 hm130 hm166 hm202]
  have hn238 := ref160 v0 v1
  by_cases hm239 : c2 (node v0 v1) v0
  · obtain ⟨p1059, p1060, p1061, p1062, p1063, ea240, eb241⟩ := c2_elim hm239
    have e242 := Tr.node.inj ea240
    have e243 := (e242.1).symm
    subst e243
    have e244 := (e242.2).symm
    subst e244
    have e245 := Tr.node.inj eb241
    have e246 := Tr.node.inj e245.1
    have e247 := (e246.1).symm
    subst e247
    have e248 := Tr.node.inj e246.2
    have e249 := Tr.node.inj e248.1
    have e250 := (e249.1).symm
    subst e250
    have e251 := Tr.node.inj e248.2
    have e252 := e251.1
    subst e252
    rw [op_c2 (node p1062 p1062) (node p1062 p1062) p1061 p1062 p1061 hn238]
    have hn253 := ref1 v2
    have hn254 := ref2 v2
    have hn255 := ref3 v2
    have hn256 := ref4 v2
    have hn257 := ref5 v2
    have hn258 := ref6 v2
    rw [op_free hn253 hn254 hn255 hn256 hn257 hn258]
    have hn259 := ref161 p1062 v2
    have hn260 := ref162 p1062 v2
    have hn261 := ref163 p1062 v2
    have hn262 := ref164 p1062 v2
    have hn263 := ref165 p1062 v2
    have hn264 := ref166 p1062 v2
    rw [op_free hn259 hn260 hn261 hn262 hn263 hn264]
    have hn265 := ref167 p1062 p1061 v2
    have hn266 := ref168 p1062 p1061 v2
    have hn267 := ref169 p1062 p1061 v2
    have hn268 := ref170 p1062 p1061 v2
    have hn269 := ref171 p1062 p1061 v2
    have hn270 := ref172 p1062 p1061 v2
    rw [op_free hn265 hn266 hn267 hn268 hn269 hn270]
    have hn271 := ref173 p1062 p1061 v2
    have hn272 := ref174 p1062 p1061 v2
    have hn273 := ref175 p1062 p1061 v2
    have hn274 := ref176 p1062 p1061 v2
    have hn275 := ref177 p1062 p1061 v2
    have hn276 := ref178 p1062 p1061 v2
    rw [op_free hn271 hn272 hn273 hn274 hn275 hn276]
    have hn277 := ref179 p1062 p1061 v2
    have hn278 := ref180 p1062 p1061 v2
    rw [op_c3 p1062 p1061 v2 hn277 hn278]
  have hn279 := ref181 v0 v1
  have hn280 := ref182 v0 v1
  have hn281 := ref183 v0 v1
  have hn282 := ref184 v0 v1
  rw [op_free hn238 hm239 hn279 hn280 hn281 hn282]
  have hn283 := ref1 v2
  have hn284 := ref2 v2
  have hn285 := ref3 v2
  have hn286 := ref4 v2
  have hn287 := ref5 v2
  have hn288 := ref6 v2
  rw [op_free hn283 hn284 hn285 hn286 hn287 hn288]
  have hn289 := ref185 v0 v1 v2
  have hn290 := ref186 v0 v1 v2
  have hn291 := ref187 v0 v1 v2
  have hn292 := ref188 v0 v1 v2
  have hn293 := ref189 v0 v1 v2
  have hn294 := ref190 v0 v1 v2
  rw [op_free hn289 hn290 hn291 hn292 hn293 hn294]
  have hn295 := ref191 v0 v1 v2
  have hn296 := ref192 v0 v1 v2
  have hn297 := ref193 v0 v1 v2
  have hn298 := ref194 v0 v1 v2
  have hn299 := ref195 v0 v1 v2
  have hn300 := ref196 v0 v1 v2
  rw [op_free hn295 hn296 hn297 hn298 hn299 hn300]
  have hn301 := ref197 v0 v1 v2
  have hn302 := ref198 v0 v1 v2
  have hn303 := ref199 v0 v1 v2
  have hn304 := ref200 v0 v1 v2
  have hn305 := ref201 v0 v1 v2
  have hn306 := ref202 v0 v1 v2
  rw [op_free hn301 hn302 hn303 hn304 hn305 hn306]
  rw [op_c1 v1 v0 v2]

abbrev M : Type := {t : Tr // NF t}
def mop (a b : M) : M := ⟨op a.1 b.1, op_nf a.2 b.2⟩
theorem law_M (v0 v1 v2 : M) : v0 = (mop (mop v1 v1) (mop (mop v0 (mop (mop (mop v0 v1) v0) (mop v2 v2))) v2)) :=
  Subtype.ext (law v0.1 v1.1 v2.1 v0.2 v1.2 v2.2)

/-- the model: an infinite magma (a copy of Nat inside) in which  x = (y*y)*((x*(((x*y)*x)*(z*z)))*z)  holds -/
theorem model : ∃ (M : Type) (f : M → M → M) (e : Nat → M), (∀ i j : Nat, e i = e j → i = j) ∧
    ∀ (v0 v1 v2 : M), v0 = (f (f v1 v1) (f (f v0 (f (f (f v0 v1) v0) (f v2 v2))) v2)) :=
  ⟨M, mop, fun i => ⟨leaf i, trivial⟩, fun i j h => Tr.leaf.inj (congrArg Subtype.val h), law_M⟩

end MDLab.TM10.A4f8df4b7e4

#print axioms MDLab.TM10.A4f8df4b7e4.model
