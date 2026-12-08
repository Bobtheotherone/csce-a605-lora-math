/-!
# A term model for  x = ((((y*y)*z)*((y*y)*x))*(x*y))*y  (10 rules; mode nf; the law itself)

Written by p8/leanmodel10.py from an exact completion (p8/kb9.py).  Carrier: the binary trees in normal form (no subterm is an instance of a left side);
product: the first rule whose left side the pair matches, else the node.  Core Lean 4, no imports.
-/

set_option linter.unusedVariables false

namespace MDLab.TM10.A7afd48ccad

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
  rw [op, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_right h5, ite_eq_right h6, ite_eq_right h7, ite_eq_right h8, ite_eq_right h9, ite_eq_right h10]

theorem op_c1 (X0 X1 X2 : Tr)  : op (node (node (node (node X0 X0) X1) (node (node X0 X0) X2)) (node X2 X0)) X0 = X2 := by
  rw [op, if_pos (c1_intro X0 X1 X2)] <;> rfl

theorem op_c2 (X0 X1 X2 X3 : Tr) (h1 : ¬ c1 (node (node (node (node X0 X0) X1) (node (node X0 X0) (node (node (node (node X0 X0) X2) (node (node X0 X0) X3)) (node X3 X0)))) X3) X0) : op (node (node (node (node X0 X0) X1) (node (node X0 X0) (node (node (node (node X0 X0) X2) (node (node X0 X0) X3)) (node X3 X0)))) X3) X0 = (node (node (node (node X0 X0) X2) (node (node X0 X0) X3)) (node X3 X0)) := by
  rw [op, ite_eq_right h1, if_pos (c2_intro X0 X1 X2 X3)] <;> rfl

theorem op_c3 (X0 X1 X2 X3 X4 X5 : Tr) (h1 : ¬ c1 (node (node (node (node X0 X0) X1) (node (node X0 X0) (node (node (node (node X0 X0) X2) (node (node X0 X0) (node (node (node (node X0 X0) X3) (node (node X0 X0) X4)) X5))) X4))) (node (node (node (node X0 X0) X3) (node (node X0 X0) X4)) X5)) X0) (h2 : ¬ c2 (node (node (node (node X0 X0) X1) (node (node X0 X0) (node (node (node (node X0 X0) X2) (node (node X0 X0) (node (node (node (node X0 X0) X3) (node (node X0 X0) X4)) X5))) X4))) (node (node (node (node X0 X0) X3) (node (node X0 X0) X4)) X5)) X0) : op (node (node (node (node X0 X0) X1) (node (node X0 X0) (node (node (node (node X0 X0) X2) (node (node X0 X0) (node (node (node (node X0 X0) X3) (node (node X0 X0) X4)) X5))) X4))) (node (node (node (node X0 X0) X3) (node (node X0 X0) X4)) X5)) X0 = (node (node (node (node X0 X0) X2) (node (node X0 X0) (node (node (node (node X0 X0) X3) (node (node X0 X0) X4)) X5))) X4) := by
  rw [op, ite_eq_right h1, ite_eq_right h2, if_pos (c3_intro X0 X1 X2 X3 X4 X5)] <;> rfl

theorem op_c4 (X0 X1 X2 : Tr) (h1 : ¬ c1 (node (node (node (node X0 X0) X1) (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) (node (node (node (node (node X0 X0) (node X0 X0)) X2) (node (node (node X0 X0) (node X0 X0)) X0)) (node X0 (node X0 X0)))))) (node (node (node (node X0 X0) (node X0 X0)) (node (node (node (node (node X0 X0) (node X0 X0)) X2) (node (node (node X0 X0) (node X0 X0)) X0)) (node X0 (node X0 X0)))) X0)) (node X0 X0)) (h2 : ¬ c2 (node (node (node (node X0 X0) X1) (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) (node (node (node (node (node X0 X0) (node X0 X0)) X2) (node (node (node X0 X0) (node X0 X0)) X0)) (node X0 (node X0 X0)))))) (node (node (node (node X0 X0) (node X0 X0)) (node (node (node (node (node X0 X0) (node X0 X0)) X2) (node (node (node X0 X0) (node X0 X0)) X0)) (node X0 (node X0 X0)))) X0)) (node X0 X0)) (h3 : ¬ c3 (node (node (node (node X0 X0) X1) (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) (node (node (node (node (node X0 X0) (node X0 X0)) X2) (node (node (node X0 X0) (node X0 X0)) X0)) (node X0 (node X0 X0)))))) (node (node (node (node X0 X0) (node X0 X0)) (node (node (node (node (node X0 X0) (node X0 X0)) X2) (node (node (node X0 X0) (node X0 X0)) X0)) (node X0 (node X0 X0)))) X0)) (node X0 X0)) : op (node (node (node (node X0 X0) X1) (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) (node (node (node (node (node X0 X0) (node X0 X0)) X2) (node (node (node X0 X0) (node X0 X0)) X0)) (node X0 (node X0 X0)))))) (node (node (node (node X0 X0) (node X0 X0)) (node (node (node (node (node X0 X0) (node X0 X0)) X2) (node (node (node X0 X0) (node X0 X0)) X0)) (node X0 (node X0 X0)))) X0)) (node X0 X0) = (node (node (node (node (node X0 X0) (node X0 X0)) X2) (node (node (node X0 X0) (node X0 X0)) X0)) (node X0 (node X0 X0))) := by
  rw [op, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, if_pos (c4_intro X0 X1 X2)] <;> rfl

theorem op_c5 (X0 X1 X2 : Tr) (h1 : ¬ c1 (node (node (node (node (node X0 X0) (node X0 X0)) X1) (node (node (node X0 X0) (node X0 X0)) (node (node (node (node (node X0 X0) (node X0 X0)) X2) (node (node (node X0 X0) (node X0 X0)) (node (node X0 X0) (node X0 X0)))) X0))) (node (node X0 X0) (node X0 X0))) (node X0 X0)) (h2 : ¬ c2 (node (node (node (node (node X0 X0) (node X0 X0)) X1) (node (node (node X0 X0) (node X0 X0)) (node (node (node (node (node X0 X0) (node X0 X0)) X2) (node (node (node X0 X0) (node X0 X0)) (node (node X0 X0) (node X0 X0)))) X0))) (node (node X0 X0) (node X0 X0))) (node X0 X0)) (h3 : ¬ c3 (node (node (node (node (node X0 X0) (node X0 X0)) X1) (node (node (node X0 X0) (node X0 X0)) (node (node (node (node (node X0 X0) (node X0 X0)) X2) (node (node (node X0 X0) (node X0 X0)) (node (node X0 X0) (node X0 X0)))) X0))) (node (node X0 X0) (node X0 X0))) (node X0 X0)) (h4 : ¬ c4 (node (node (node (node (node X0 X0) (node X0 X0)) X1) (node (node (node X0 X0) (node X0 X0)) (node (node (node (node (node X0 X0) (node X0 X0)) X2) (node (node (node X0 X0) (node X0 X0)) (node (node X0 X0) (node X0 X0)))) X0))) (node (node X0 X0) (node X0 X0))) (node X0 X0)) : op (node (node (node (node (node X0 X0) (node X0 X0)) X1) (node (node (node X0 X0) (node X0 X0)) (node (node (node (node (node X0 X0) (node X0 X0)) X2) (node (node (node X0 X0) (node X0 X0)) (node (node X0 X0) (node X0 X0)))) X0))) (node (node X0 X0) (node X0 X0))) (node X0 X0) = (node (node (node (node (node X0 X0) (node X0 X0)) X2) (node (node (node X0 X0) (node X0 X0)) (node (node X0 X0) (node X0 X0)))) X0) := by
  rw [op, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, if_pos (c5_intro X0 X1 X2)] <;> rfl

theorem op_c6 (X0 X1 X2 : Tr) (h1 : ¬ c1 (node (node (node (node (node X0 X0) (node X0 X0)) X1) (node (node (node X0 X0) (node X0 X0)) (node (node (node (node X0 X0) X2) (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) (node (node X0 X0) (node X0 X0))))) (node (node (node (node X0 X0) (node X0 X0)) (node (node X0 X0) (node X0 X0))) X0)))) (node (node X0 X0) (node X0 X0))) (node X0 X0)) (h2 : ¬ c2 (node (node (node (node (node X0 X0) (node X0 X0)) X1) (node (node (node X0 X0) (node X0 X0)) (node (node (node (node X0 X0) X2) (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) (node (node X0 X0) (node X0 X0))))) (node (node (node (node X0 X0) (node X0 X0)) (node (node X0 X0) (node X0 X0))) X0)))) (node (node X0 X0) (node X0 X0))) (node X0 X0)) (h3 : ¬ c3 (node (node (node (node (node X0 X0) (node X0 X0)) X1) (node (node (node X0 X0) (node X0 X0)) (node (node (node (node X0 X0) X2) (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) (node (node X0 X0) (node X0 X0))))) (node (node (node (node X0 X0) (node X0 X0)) (node (node X0 X0) (node X0 X0))) X0)))) (node (node X0 X0) (node X0 X0))) (node X0 X0)) (h4 : ¬ c4 (node (node (node (node (node X0 X0) (node X0 X0)) X1) (node (node (node X0 X0) (node X0 X0)) (node (node (node (node X0 X0) X2) (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) (node (node X0 X0) (node X0 X0))))) (node (node (node (node X0 X0) (node X0 X0)) (node (node X0 X0) (node X0 X0))) X0)))) (node (node X0 X0) (node X0 X0))) (node X0 X0)) (h5 : ¬ c5 (node (node (node (node (node X0 X0) (node X0 X0)) X1) (node (node (node X0 X0) (node X0 X0)) (node (node (node (node X0 X0) X2) (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) (node (node X0 X0) (node X0 X0))))) (node (node (node (node X0 X0) (node X0 X0)) (node (node X0 X0) (node X0 X0))) X0)))) (node (node X0 X0) (node X0 X0))) (node X0 X0)) : op (node (node (node (node (node X0 X0) (node X0 X0)) X1) (node (node (node X0 X0) (node X0 X0)) (node (node (node (node X0 X0) X2) (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) (node (node X0 X0) (node X0 X0))))) (node (node (node (node X0 X0) (node X0 X0)) (node (node X0 X0) (node X0 X0))) X0)))) (node (node X0 X0) (node X0 X0))) (node X0 X0) = (node (node (node (node X0 X0) X2) (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) (node (node X0 X0) (node X0 X0))))) (node (node (node (node X0 X0) (node X0 X0)) (node (node X0 X0) (node X0 X0))) X0)) := by
  rw [op, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_right h5, if_pos (c6_intro X0 X1 X2)] <;> rfl

theorem op_c7 (X0 X1 X2 X3 X4 : Tr) (h1 : ¬ c1 (node (node (node (node (node X0 X0) (node X0 X0)) X1) (node (node (node X0 X0) (node X0 X0)) (node (node (node (node (node X0 X0) (node X0 X0)) X2) (node (node (node X0 X0) (node X0 X0)) (node (node (node (node X0 X0) X3) (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) X4))) (node (node (node (node X0 X0) (node X0 X0)) X4) X0)))) X4))) (node (node (node (node X0 X0) X3) (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) X4))) (node (node (node (node X0 X0) (node X0 X0)) X4) X0))) (node X0 X0)) (h2 : ¬ c2 (node (node (node (node (node X0 X0) (node X0 X0)) X1) (node (node (node X0 X0) (node X0 X0)) (node (node (node (node (node X0 X0) (node X0 X0)) X2) (node (node (node X0 X0) (node X0 X0)) (node (node (node (node X0 X0) X3) (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) X4))) (node (node (node (node X0 X0) (node X0 X0)) X4) X0)))) X4))) (node (node (node (node X0 X0) X3) (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) X4))) (node (node (node (node X0 X0) (node X0 X0)) X4) X0))) (node X0 X0)) (h3 : ¬ c3 (node (node (node (node (node X0 X0) (node X0 X0)) X1) (node (node (node X0 X0) (node X0 X0)) (node (node (node (node (node X0 X0) (node X0 X0)) X2) (node (node (node X0 X0) (node X0 X0)) (node (node (node (node X0 X0) X3) (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) X4))) (node (node (node (node X0 X0) (node X0 X0)) X4) X0)))) X4))) (node (node (node (node X0 X0) X3) (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) X4))) (node (node (node (node X0 X0) (node X0 X0)) X4) X0))) (node X0 X0)) (h4 : ¬ c4 (node (node (node (node (node X0 X0) (node X0 X0)) X1) (node (node (node X0 X0) (node X0 X0)) (node (node (node (node (node X0 X0) (node X0 X0)) X2) (node (node (node X0 X0) (node X0 X0)) (node (node (node (node X0 X0) X3) (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) X4))) (node (node (node (node X0 X0) (node X0 X0)) X4) X0)))) X4))) (node (node (node (node X0 X0) X3) (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) X4))) (node (node (node (node X0 X0) (node X0 X0)) X4) X0))) (node X0 X0)) (h5 : ¬ c5 (node (node (node (node (node X0 X0) (node X0 X0)) X1) (node (node (node X0 X0) (node X0 X0)) (node (node (node (node (node X0 X0) (node X0 X0)) X2) (node (node (node X0 X0) (node X0 X0)) (node (node (node (node X0 X0) X3) (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) X4))) (node (node (node (node X0 X0) (node X0 X0)) X4) X0)))) X4))) (node (node (node (node X0 X0) X3) (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) X4))) (node (node (node (node X0 X0) (node X0 X0)) X4) X0))) (node X0 X0)) (h6 : ¬ c6 (node (node (node (node (node X0 X0) (node X0 X0)) X1) (node (node (node X0 X0) (node X0 X0)) (node (node (node (node (node X0 X0) (node X0 X0)) X2) (node (node (node X0 X0) (node X0 X0)) (node (node (node (node X0 X0) X3) (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) X4))) (node (node (node (node X0 X0) (node X0 X0)) X4) X0)))) X4))) (node (node (node (node X0 X0) X3) (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) X4))) (node (node (node (node X0 X0) (node X0 X0)) X4) X0))) (node X0 X0)) : op (node (node (node (node (node X0 X0) (node X0 X0)) X1) (node (node (node X0 X0) (node X0 X0)) (node (node (node (node (node X0 X0) (node X0 X0)) X2) (node (node (node X0 X0) (node X0 X0)) (node (node (node (node X0 X0) X3) (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) X4))) (node (node (node (node X0 X0) (node X0 X0)) X4) X0)))) X4))) (node (node (node (node X0 X0) X3) (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) X4))) (node (node (node (node X0 X0) (node X0 X0)) X4) X0))) (node X0 X0) = (node (node (node (node (node X0 X0) (node X0 X0)) X2) (node (node (node X0 X0) (node X0 X0)) (node (node (node (node X0 X0) X3) (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) X4))) (node (node (node (node X0 X0) (node X0 X0)) X4) X0)))) X4) := by
  rw [op, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_right h5, ite_eq_right h6, if_pos (c7_intro X0 X1 X2 X3 X4)] <;> rfl

theorem op_c8 (X0 X1 X2 X3 : Tr) (h1 : ¬ c1 (node (node (node (node (node X0 X0) (node X0 X0)) X1) (node (node (node X0 X0) (node X0 X0)) (node (node (node (node X0 X0) X2) (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) (node (node (node (node (node X0 X0) (node X0 X0)) X3) (node (node (node X0 X0) (node X0 X0)) X0)) (node X0 (node X0 X0)))))) (node (node (node (node X0 X0) (node X0 X0)) (node (node (node (node (node X0 X0) (node X0 X0)) X3) (node (node (node X0 X0) (node X0 X0)) X0)) (node X0 (node X0 X0)))) X0)))) (node (node (node (node (node X0 X0) (node X0 X0)) X3) (node (node (node X0 X0) (node X0 X0)) X0)) (node X0 (node X0 X0)))) (node X0 X0)) (h2 : ¬ c2 (node (node (node (node (node X0 X0) (node X0 X0)) X1) (node (node (node X0 X0) (node X0 X0)) (node (node (node (node X0 X0) X2) (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) (node (node (node (node (node X0 X0) (node X0 X0)) X3) (node (node (node X0 X0) (node X0 X0)) X0)) (node X0 (node X0 X0)))))) (node (node (node (node X0 X0) (node X0 X0)) (node (node (node (node (node X0 X0) (node X0 X0)) X3) (node (node (node X0 X0) (node X0 X0)) X0)) (node X0 (node X0 X0)))) X0)))) (node (node (node (node (node X0 X0) (node X0 X0)) X3) (node (node (node X0 X0) (node X0 X0)) X0)) (node X0 (node X0 X0)))) (node X0 X0)) (h3 : ¬ c3 (node (node (node (node (node X0 X0) (node X0 X0)) X1) (node (node (node X0 X0) (node X0 X0)) (node (node (node (node X0 X0) X2) (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) (node (node (node (node (node X0 X0) (node X0 X0)) X3) (node (node (node X0 X0) (node X0 X0)) X0)) (node X0 (node X0 X0)))))) (node (node (node (node X0 X0) (node X0 X0)) (node (node (node (node (node X0 X0) (node X0 X0)) X3) (node (node (node X0 X0) (node X0 X0)) X0)) (node X0 (node X0 X0)))) X0)))) (node (node (node (node (node X0 X0) (node X0 X0)) X3) (node (node (node X0 X0) (node X0 X0)) X0)) (node X0 (node X0 X0)))) (node X0 X0)) (h4 : ¬ c4 (node (node (node (node (node X0 X0) (node X0 X0)) X1) (node (node (node X0 X0) (node X0 X0)) (node (node (node (node X0 X0) X2) (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) (node (node (node (node (node X0 X0) (node X0 X0)) X3) (node (node (node X0 X0) (node X0 X0)) X0)) (node X0 (node X0 X0)))))) (node (node (node (node X0 X0) (node X0 X0)) (node (node (node (node (node X0 X0) (node X0 X0)) X3) (node (node (node X0 X0) (node X0 X0)) X0)) (node X0 (node X0 X0)))) X0)))) (node (node (node (node (node X0 X0) (node X0 X0)) X3) (node (node (node X0 X0) (node X0 X0)) X0)) (node X0 (node X0 X0)))) (node X0 X0)) (h5 : ¬ c5 (node (node (node (node (node X0 X0) (node X0 X0)) X1) (node (node (node X0 X0) (node X0 X0)) (node (node (node (node X0 X0) X2) (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) (node (node (node (node (node X0 X0) (node X0 X0)) X3) (node (node (node X0 X0) (node X0 X0)) X0)) (node X0 (node X0 X0)))))) (node (node (node (node X0 X0) (node X0 X0)) (node (node (node (node (node X0 X0) (node X0 X0)) X3) (node (node (node X0 X0) (node X0 X0)) X0)) (node X0 (node X0 X0)))) X0)))) (node (node (node (node (node X0 X0) (node X0 X0)) X3) (node (node (node X0 X0) (node X0 X0)) X0)) (node X0 (node X0 X0)))) (node X0 X0)) (h6 : ¬ c6 (node (node (node (node (node X0 X0) (node X0 X0)) X1) (node (node (node X0 X0) (node X0 X0)) (node (node (node (node X0 X0) X2) (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) (node (node (node (node (node X0 X0) (node X0 X0)) X3) (node (node (node X0 X0) (node X0 X0)) X0)) (node X0 (node X0 X0)))))) (node (node (node (node X0 X0) (node X0 X0)) (node (node (node (node (node X0 X0) (node X0 X0)) X3) (node (node (node X0 X0) (node X0 X0)) X0)) (node X0 (node X0 X0)))) X0)))) (node (node (node (node (node X0 X0) (node X0 X0)) X3) (node (node (node X0 X0) (node X0 X0)) X0)) (node X0 (node X0 X0)))) (node X0 X0)) (h7 : ¬ c7 (node (node (node (node (node X0 X0) (node X0 X0)) X1) (node (node (node X0 X0) (node X0 X0)) (node (node (node (node X0 X0) X2) (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) (node (node (node (node (node X0 X0) (node X0 X0)) X3) (node (node (node X0 X0) (node X0 X0)) X0)) (node X0 (node X0 X0)))))) (node (node (node (node X0 X0) (node X0 X0)) (node (node (node (node (node X0 X0) (node X0 X0)) X3) (node (node (node X0 X0) (node X0 X0)) X0)) (node X0 (node X0 X0)))) X0)))) (node (node (node (node (node X0 X0) (node X0 X0)) X3) (node (node (node X0 X0) (node X0 X0)) X0)) (node X0 (node X0 X0)))) (node X0 X0)) : op (node (node (node (node (node X0 X0) (node X0 X0)) X1) (node (node (node X0 X0) (node X0 X0)) (node (node (node (node X0 X0) X2) (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) (node (node (node (node (node X0 X0) (node X0 X0)) X3) (node (node (node X0 X0) (node X0 X0)) X0)) (node X0 (node X0 X0)))))) (node (node (node (node X0 X0) (node X0 X0)) (node (node (node (node (node X0 X0) (node X0 X0)) X3) (node (node (node X0 X0) (node X0 X0)) X0)) (node X0 (node X0 X0)))) X0)))) (node (node (node (node (node X0 X0) (node X0 X0)) X3) (node (node (node X0 X0) (node X0 X0)) X0)) (node X0 (node X0 X0)))) (node X0 X0) = (node (node (node (node X0 X0) X2) (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) (node (node (node (node (node X0 X0) (node X0 X0)) X3) (node (node (node X0 X0) (node X0 X0)) X0)) (node X0 (node X0 X0)))))) (node (node (node (node X0 X0) (node X0 X0)) (node (node (node (node (node X0 X0) (node X0 X0)) X3) (node (node (node X0 X0) (node X0 X0)) X0)) (node X0 (node X0 X0)))) X0)) := by
  rw [op, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_right h5, ite_eq_right h6, ite_eq_right h7, if_pos (c8_intro X0 X1 X2 X3)] <;> rfl

theorem op_c9 (X0 X1 X2 X3 X4 : Tr) (h1 : ¬ c1 (node (node (node (node (node X0 X0) (node X0 X0)) X1) (node (node (node X0 X0) (node X0 X0)) (node (node (node (node X0 X0) X2) (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) (node (node (node (node (node X0 X0) (node X0 X0)) X3) (node (node (node X0 X0) (node X0 X0)) X0)) X4)))) (node (node (node (node X0 X0) (node X0 X0)) (node (node (node (node (node X0 X0) (node X0 X0)) X3) (node (node (node X0 X0) (node X0 X0)) X0)) X4)) X0)))) (node (node (node (node (node X0 X0) (node X0 X0)) X3) (node (node (node X0 X0) (node X0 X0)) X0)) X4)) (node X0 X0)) (h2 : ¬ c2 (node (node (node (node (node X0 X0) (node X0 X0)) X1) (node (node (node X0 X0) (node X0 X0)) (node (node (node (node X0 X0) X2) (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) (node (node (node (node (node X0 X0) (node X0 X0)) X3) (node (node (node X0 X0) (node X0 X0)) X0)) X4)))) (node (node (node (node X0 X0) (node X0 X0)) (node (node (node (node (node X0 X0) (node X0 X0)) X3) (node (node (node X0 X0) (node X0 X0)) X0)) X4)) X0)))) (node (node (node (node (node X0 X0) (node X0 X0)) X3) (node (node (node X0 X0) (node X0 X0)) X0)) X4)) (node X0 X0)) (h3 : ¬ c3 (node (node (node (node (node X0 X0) (node X0 X0)) X1) (node (node (node X0 X0) (node X0 X0)) (node (node (node (node X0 X0) X2) (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) (node (node (node (node (node X0 X0) (node X0 X0)) X3) (node (node (node X0 X0) (node X0 X0)) X0)) X4)))) (node (node (node (node X0 X0) (node X0 X0)) (node (node (node (node (node X0 X0) (node X0 X0)) X3) (node (node (node X0 X0) (node X0 X0)) X0)) X4)) X0)))) (node (node (node (node (node X0 X0) (node X0 X0)) X3) (node (node (node X0 X0) (node X0 X0)) X0)) X4)) (node X0 X0)) (h4 : ¬ c4 (node (node (node (node (node X0 X0) (node X0 X0)) X1) (node (node (node X0 X0) (node X0 X0)) (node (node (node (node X0 X0) X2) (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) (node (node (node (node (node X0 X0) (node X0 X0)) X3) (node (node (node X0 X0) (node X0 X0)) X0)) X4)))) (node (node (node (node X0 X0) (node X0 X0)) (node (node (node (node (node X0 X0) (node X0 X0)) X3) (node (node (node X0 X0) (node X0 X0)) X0)) X4)) X0)))) (node (node (node (node (node X0 X0) (node X0 X0)) X3) (node (node (node X0 X0) (node X0 X0)) X0)) X4)) (node X0 X0)) (h5 : ¬ c5 (node (node (node (node (node X0 X0) (node X0 X0)) X1) (node (node (node X0 X0) (node X0 X0)) (node (node (node (node X0 X0) X2) (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) (node (node (node (node (node X0 X0) (node X0 X0)) X3) (node (node (node X0 X0) (node X0 X0)) X0)) X4)))) (node (node (node (node X0 X0) (node X0 X0)) (node (node (node (node (node X0 X0) (node X0 X0)) X3) (node (node (node X0 X0) (node X0 X0)) X0)) X4)) X0)))) (node (node (node (node (node X0 X0) (node X0 X0)) X3) (node (node (node X0 X0) (node X0 X0)) X0)) X4)) (node X0 X0)) (h6 : ¬ c6 (node (node (node (node (node X0 X0) (node X0 X0)) X1) (node (node (node X0 X0) (node X0 X0)) (node (node (node (node X0 X0) X2) (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) (node (node (node (node (node X0 X0) (node X0 X0)) X3) (node (node (node X0 X0) (node X0 X0)) X0)) X4)))) (node (node (node (node X0 X0) (node X0 X0)) (node (node (node (node (node X0 X0) (node X0 X0)) X3) (node (node (node X0 X0) (node X0 X0)) X0)) X4)) X0)))) (node (node (node (node (node X0 X0) (node X0 X0)) X3) (node (node (node X0 X0) (node X0 X0)) X0)) X4)) (node X0 X0)) (h7 : ¬ c7 (node (node (node (node (node X0 X0) (node X0 X0)) X1) (node (node (node X0 X0) (node X0 X0)) (node (node (node (node X0 X0) X2) (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) (node (node (node (node (node X0 X0) (node X0 X0)) X3) (node (node (node X0 X0) (node X0 X0)) X0)) X4)))) (node (node (node (node X0 X0) (node X0 X0)) (node (node (node (node (node X0 X0) (node X0 X0)) X3) (node (node (node X0 X0) (node X0 X0)) X0)) X4)) X0)))) (node (node (node (node (node X0 X0) (node X0 X0)) X3) (node (node (node X0 X0) (node X0 X0)) X0)) X4)) (node X0 X0)) (h8 : ¬ c8 (node (node (node (node (node X0 X0) (node X0 X0)) X1) (node (node (node X0 X0) (node X0 X0)) (node (node (node (node X0 X0) X2) (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) (node (node (node (node (node X0 X0) (node X0 X0)) X3) (node (node (node X0 X0) (node X0 X0)) X0)) X4)))) (node (node (node (node X0 X0) (node X0 X0)) (node (node (node (node (node X0 X0) (node X0 X0)) X3) (node (node (node X0 X0) (node X0 X0)) X0)) X4)) X0)))) (node (node (node (node (node X0 X0) (node X0 X0)) X3) (node (node (node X0 X0) (node X0 X0)) X0)) X4)) (node X0 X0)) : op (node (node (node (node (node X0 X0) (node X0 X0)) X1) (node (node (node X0 X0) (node X0 X0)) (node (node (node (node X0 X0) X2) (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) (node (node (node (node (node X0 X0) (node X0 X0)) X3) (node (node (node X0 X0) (node X0 X0)) X0)) X4)))) (node (node (node (node X0 X0) (node X0 X0)) (node (node (node (node (node X0 X0) (node X0 X0)) X3) (node (node (node X0 X0) (node X0 X0)) X0)) X4)) X0)))) (node (node (node (node (node X0 X0) (node X0 X0)) X3) (node (node (node X0 X0) (node X0 X0)) X0)) X4)) (node X0 X0) = (node (node (node (node X0 X0) X2) (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) (node (node (node (node (node X0 X0) (node X0 X0)) X3) (node (node (node X0 X0) (node X0 X0)) X0)) X4)))) (node (node (node (node X0 X0) (node X0 X0)) (node (node (node (node (node X0 X0) (node X0 X0)) X3) (node (node (node X0 X0) (node X0 X0)) X0)) X4)) X0)) := by
  rw [op, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_right h5, ite_eq_right h6, ite_eq_right h7, ite_eq_right h8, if_pos (c9_intro X0 X1 X2 X3 X4)] <;> rfl

theorem op_c10 (X0 X1 X2 X3 : Tr) (h1 : ¬ c1 (node (node (node (node (node X0 X0) (node X0 X0)) X1) (node (node (node X0 X0) (node X0 X0)) (node (node (node (node X0 X0) X2) (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) (node (node (node (node X0 X0) X3) (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) X0))) (node (node (node (node X0 X0) (node X0 X0)) X0) X0))))) (node (node (node (node X0 X0) (node X0 X0)) (node (node (node (node X0 X0) X3) (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) X0))) (node (node (node (node X0 X0) (node X0 X0)) X0) X0))) X0)))) (node (node (node (node X0 X0) X3) (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) X0))) (node (node (node (node X0 X0) (node X0 X0)) X0) X0))) (node X0 X0)) (h2 : ¬ c2 (node (node (node (node (node X0 X0) (node X0 X0)) X1) (node (node (node X0 X0) (node X0 X0)) (node (node (node (node X0 X0) X2) (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) (node (node (node (node X0 X0) X3) (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) X0))) (node (node (node (node X0 X0) (node X0 X0)) X0) X0))))) (node (node (node (node X0 X0) (node X0 X0)) (node (node (node (node X0 X0) X3) (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) X0))) (node (node (node (node X0 X0) (node X0 X0)) X0) X0))) X0)))) (node (node (node (node X0 X0) X3) (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) X0))) (node (node (node (node X0 X0) (node X0 X0)) X0) X0))) (node X0 X0)) (h3 : ¬ c3 (node (node (node (node (node X0 X0) (node X0 X0)) X1) (node (node (node X0 X0) (node X0 X0)) (node (node (node (node X0 X0) X2) (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) (node (node (node (node X0 X0) X3) (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) X0))) (node (node (node (node X0 X0) (node X0 X0)) X0) X0))))) (node (node (node (node X0 X0) (node X0 X0)) (node (node (node (node X0 X0) X3) (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) X0))) (node (node (node (node X0 X0) (node X0 X0)) X0) X0))) X0)))) (node (node (node (node X0 X0) X3) (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) X0))) (node (node (node (node X0 X0) (node X0 X0)) X0) X0))) (node X0 X0)) (h4 : ¬ c4 (node (node (node (node (node X0 X0) (node X0 X0)) X1) (node (node (node X0 X0) (node X0 X0)) (node (node (node (node X0 X0) X2) (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) (node (node (node (node X0 X0) X3) (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) X0))) (node (node (node (node X0 X0) (node X0 X0)) X0) X0))))) (node (node (node (node X0 X0) (node X0 X0)) (node (node (node (node X0 X0) X3) (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) X0))) (node (node (node (node X0 X0) (node X0 X0)) X0) X0))) X0)))) (node (node (node (node X0 X0) X3) (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) X0))) (node (node (node (node X0 X0) (node X0 X0)) X0) X0))) (node X0 X0)) (h5 : ¬ c5 (node (node (node (node (node X0 X0) (node X0 X0)) X1) (node (node (node X0 X0) (node X0 X0)) (node (node (node (node X0 X0) X2) (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) (node (node (node (node X0 X0) X3) (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) X0))) (node (node (node (node X0 X0) (node X0 X0)) X0) X0))))) (node (node (node (node X0 X0) (node X0 X0)) (node (node (node (node X0 X0) X3) (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) X0))) (node (node (node (node X0 X0) (node X0 X0)) X0) X0))) X0)))) (node (node (node (node X0 X0) X3) (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) X0))) (node (node (node (node X0 X0) (node X0 X0)) X0) X0))) (node X0 X0)) (h6 : ¬ c6 (node (node (node (node (node X0 X0) (node X0 X0)) X1) (node (node (node X0 X0) (node X0 X0)) (node (node (node (node X0 X0) X2) (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) (node (node (node (node X0 X0) X3) (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) X0))) (node (node (node (node X0 X0) (node X0 X0)) X0) X0))))) (node (node (node (node X0 X0) (node X0 X0)) (node (node (node (node X0 X0) X3) (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) X0))) (node (node (node (node X0 X0) (node X0 X0)) X0) X0))) X0)))) (node (node (node (node X0 X0) X3) (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) X0))) (node (node (node (node X0 X0) (node X0 X0)) X0) X0))) (node X0 X0)) (h7 : ¬ c7 (node (node (node (node (node X0 X0) (node X0 X0)) X1) (node (node (node X0 X0) (node X0 X0)) (node (node (node (node X0 X0) X2) (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) (node (node (node (node X0 X0) X3) (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) X0))) (node (node (node (node X0 X0) (node X0 X0)) X0) X0))))) (node (node (node (node X0 X0) (node X0 X0)) (node (node (node (node X0 X0) X3) (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) X0))) (node (node (node (node X0 X0) (node X0 X0)) X0) X0))) X0)))) (node (node (node (node X0 X0) X3) (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) X0))) (node (node (node (node X0 X0) (node X0 X0)) X0) X0))) (node X0 X0)) (h8 : ¬ c8 (node (node (node (node (node X0 X0) (node X0 X0)) X1) (node (node (node X0 X0) (node X0 X0)) (node (node (node (node X0 X0) X2) (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) (node (node (node (node X0 X0) X3) (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) X0))) (node (node (node (node X0 X0) (node X0 X0)) X0) X0))))) (node (node (node (node X0 X0) (node X0 X0)) (node (node (node (node X0 X0) X3) (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) X0))) (node (node (node (node X0 X0) (node X0 X0)) X0) X0))) X0)))) (node (node (node (node X0 X0) X3) (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) X0))) (node (node (node (node X0 X0) (node X0 X0)) X0) X0))) (node X0 X0)) (h9 : ¬ c9 (node (node (node (node (node X0 X0) (node X0 X0)) X1) (node (node (node X0 X0) (node X0 X0)) (node (node (node (node X0 X0) X2) (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) (node (node (node (node X0 X0) X3) (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) X0))) (node (node (node (node X0 X0) (node X0 X0)) X0) X0))))) (node (node (node (node X0 X0) (node X0 X0)) (node (node (node (node X0 X0) X3) (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) X0))) (node (node (node (node X0 X0) (node X0 X0)) X0) X0))) X0)))) (node (node (node (node X0 X0) X3) (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) X0))) (node (node (node (node X0 X0) (node X0 X0)) X0) X0))) (node X0 X0)) : op (node (node (node (node (node X0 X0) (node X0 X0)) X1) (node (node (node X0 X0) (node X0 X0)) (node (node (node (node X0 X0) X2) (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) (node (node (node (node X0 X0) X3) (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) X0))) (node (node (node (node X0 X0) (node X0 X0)) X0) X0))))) (node (node (node (node X0 X0) (node X0 X0)) (node (node (node (node X0 X0) X3) (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) X0))) (node (node (node (node X0 X0) (node X0 X0)) X0) X0))) X0)))) (node (node (node (node X0 X0) X3) (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) X0))) (node (node (node (node X0 X0) (node X0 X0)) X0) X0))) (node X0 X0) = (node (node (node (node X0 X0) X2) (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) (node (node (node (node X0 X0) X3) (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) X0))) (node (node (node (node X0 X0) (node X0 X0)) X0) X0))))) (node (node (node (node X0 X0) (node X0 X0)) (node (node (node (node X0 X0) X3) (node (node X0 X0) (node (node (node X0 X0) (node X0 X0)) X0))) (node (node (node (node X0 X0) (node X0 X0)) X0) X0))) X0)) := by
  rw [op, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_right h5, ite_eq_right h6, ite_eq_right h7, ite_eq_right h8, ite_eq_right h9, if_pos (c10_intro X0 X1 X2 X3)] <;> rfl

/-- normal form: no subterm is an instance of a left side -/
def NF : Tr → Prop
  | leaf _ => True
  | node a b => NF a ∧ NF b ∧ ¬ c1 a b ∧ ¬ c2 a b ∧ ¬ c3 a b ∧ ¬ c4 a b ∧ ¬ c5 a b ∧ ¬ c6 a b ∧ ¬ c7 a b ∧ ¬ c8 a b ∧ ¬ c9 a b ∧ ¬ c10 a b

theorem nf_l {a b : Tr} (h : NF (node a b)) : NF a := h.1

theorem nf_r {a b : Tr} (h : NF (node a b)) : NF b := h.2.1

theorem nf_c1 {a b : Tr} (h : NF (node a b)) : ¬ c1 a b := h.2.2.1

theorem nf_c2 {a b : Tr} (h : NF (node a b)) : ¬ c2 a b := h.2.2.2.1

theorem nf_c3 {a b : Tr} (h : NF (node a b)) : ¬ c3 a b := h.2.2.2.2.1

theorem nf_c4 {a b : Tr} (h : NF (node a b)) : ¬ c4 a b := h.2.2.2.2.2.1

theorem nf_c5 {a b : Tr} (h : NF (node a b)) : ¬ c5 a b := h.2.2.2.2.2.2.1

theorem nf_c6 {a b : Tr} (h : NF (node a b)) : ¬ c6 a b := h.2.2.2.2.2.2.2.1

theorem nf_c7 {a b : Tr} (h : NF (node a b)) : ¬ c7 a b := h.2.2.2.2.2.2.2.2.1

theorem nf_c8 {a b : Tr} (h : NF (node a b)) : ¬ c8 a b := h.2.2.2.2.2.2.2.2.2.1

theorem nf_c9 {a b : Tr} (h : NF (node a b)) : ¬ c9 a b := h.2.2.2.2.2.2.2.2.2.2.1

theorem nf_c10 {a b : Tr} (h : NF (node a b)) : ¬ c10 a b := h.2.2.2.2.2.2.2.2.2.2.2

theorem nf_mk {a b : Tr} (ha : NF a) (hb : NF b) (h1 : ¬ c1 a b) (h2 : ¬ c2 a b) (h3 : ¬ c3 a b) (h4 : ¬ c4 a b) (h5 : ¬ c5 a b) (h6 : ¬ c6 a b) (h7 : ¬ c7 a b) (h8 : ¬ c8 a b) (h9 : ¬ c9 a b) (h10 : ¬ c10 a b) : NF (node a b) := by
  unfold NF; exact ⟨ha, hb, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩

attribute [irreducible] op c1 c2 c3 c4 c5 c6 c7 c8 c9 c10

theorem ref1 (v0 : Tr) : ¬ c1 v0 v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := (ea).symm
  subst e1
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref2 (v0 : Tr) : ¬ c2 v0 v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := (ea).symm
  subst e1
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref3 (v0 : Tr) : ¬ c3 v0 v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c3_elim h
  have e1 := (ea).symm
  subst e1
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref4 (v0 : Tr) : ¬ c4 v0 v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c4_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref5 (v0 : Tr) : ¬ c5 v0 v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c5_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref6 (v0 : Tr) : ¬ c6 v0 v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c6_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref7 (v0 : Tr) : ¬ c7 v0 v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, ea, eb⟩ := c7_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref8 (v0 : Tr) : ¬ c8 v0 v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c8_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref9 (v0 : Tr) : ¬ c9 v0 v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, ea, eb⟩ := c9_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref10 (v0 : Tr) : ¬ c10 v0 v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c10_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref11 (v0 v1 : Tr) : ¬ c1 (node v0 v0) v1 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  exact absurd (congrArg sz e3.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref12 (v0 v1 : Tr) : ¬ c2 (node v0 v0) v1 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.tl (Psub.tr (Psub.r _ _)))))))

theorem ref13 (v0 v1 : Tr) : ¬ c3 (node v0 v0) v1 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  exact absurd (congrArg sz e5.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref14 (v0 v1 : Tr) : ¬ c4 (node v0 v0) v1 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  exact absurd (congrArg sz e5.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref15 (v0 v1 : Tr) : ¬ c5 (node v0 v0) v1 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref16 (v0 v1 : Tr) : ¬ c6 (node v0 v0) v1 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c6_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref17 (v0 v1 : Tr) : ¬ c7 (node v0 v0) v1 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, ea, eb⟩ := c7_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := e5.2
  subst e6
  have e7 := (e4.2).symm
  subst e7
  have e8 := Tr.node.inj e3.2
  have e9 := Tr.node.inj e8.1
  have e10 := Tr.node.inj e9.1
  exact absurd (congrArg sz e10.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref18 (v0 v1 : Tr) : ¬ c8 (node v0 v0) v1 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c8_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  exact absurd (congrArg sz e6.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref19 (v0 v1 : Tr) : ¬ c9 (node v0 v0) v1 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, ea, eb⟩ := c9_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  exact absurd (congrArg sz e6.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref20 (v0 v1 : Tr) : ¬ c10 (node v0 v0) v1 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c10_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := e5.2
  subst e6
  have e7 := (e4.2).symm
  subst e7
  have e8 := Tr.node.inj e3.2
  have e9 := Tr.node.inj e8.1
  have e10 := Tr.node.inj e9.1
  exact absurd (congrArg sz e10.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref21 (v0 v1 v2 : Tr) : ¬ c1 (node (node v0 v0) v1) (node (node v0 v0) v2) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := e4.2
  subst e5
  have e6 := (e1.2).symm
  subst e6
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref22 (v0 v1 v2 : Tr) : ¬ c2 (node (node v0 v0) v1) (node (node v0 v0) v2) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := (e4.2).symm
  subst e5
  have e6 := e1.2
  subst e6
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref23 (v0 v1 v2 : Tr) : ¬ c3 (node (node v0 v0) v1) (node (node v0 v0) v2) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := (e4.2).symm
  subst e5
  have e6 := (e1.2).symm
  subst e6
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref24 (v0 v1 v2 : Tr) : ¬ c4 (node (node v0 v0) v1) (node (node v0 v0) v2) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := (e4.2).symm
  subst e5
  have e6 := (e1.2).symm
  subst e6
  have e7 := Tr.node.inj eb
  exact absurd (congrArg sz e7.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref25 (v0 v1 v2 : Tr) : ¬ c5 (node (node v0 v0) v1) (node (node v0 v0) v2) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := (e4.2).symm
  subst e5
  have e6 := (e1.2).symm
  subst e6
  have e7 := Tr.node.inj eb
  exact absurd (congrArg sz e7.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref26 (v0 v1 v2 : Tr) : ¬ c6 (node (node v0 v0) v1) (node (node v0 v0) v2) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c6_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := (e4.2).symm
  subst e5
  have e6 := (e1.2).symm
  subst e6
  have e7 := Tr.node.inj eb
  exact absurd (congrArg sz e7.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref27 (v0 v1 v2 : Tr) : ¬ c7 (node (node v0 v0) v1) (node (node v0 v0) v2) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, ea, eb⟩ := c7_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := (e4.2).symm
  subst e5
  have e6 := (e1.2).symm
  subst e6
  have e7 := Tr.node.inj eb
  exact absurd (congrArg sz e7.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref28 (v0 v1 v2 : Tr) : ¬ c8 (node (node v0 v0) v1) (node (node v0 v0) v2) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c8_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := (e4.2).symm
  subst e5
  have e6 := (e1.2).symm
  subst e6
  have e7 := Tr.node.inj eb
  exact absurd (congrArg sz e7.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref29 (v0 v1 v2 : Tr) : ¬ c9 (node (node v0 v0) v1) (node (node v0 v0) v2) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, ea, eb⟩ := c9_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := (e4.2).symm
  subst e5
  have e6 := (e1.2).symm
  subst e6
  have e7 := Tr.node.inj eb
  exact absurd (congrArg sz e7.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref30 (v0 v1 v2 : Tr) : ¬ c10 (node (node v0 v0) v1) (node (node v0 v0) v2) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c10_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := (e4.2).symm
  subst e5
  have e6 := (e1.2).symm
  subst e6
  have e7 := Tr.node.inj eb
  exact absurd (congrArg sz e7.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref31 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node (node v0 v0) v1) (node (node v0 v0) (node (node (node (node v0 v0) v2) (node (node v0 v0) v3)) (node v3 v0)))) v3 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := (e3.1).symm
  subst e4
  have e5 := e3.2
  subst e5
  have e6 := (e2.2).symm
  subst e6
  have e7 := Tr.node.inj e1.2
  have e8 := e7.1
  subst e8
  exact absurd (congrArg sz e7.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref32 (v0 v1 v2 : Tr) : ¬ c1 (node (node (node (node v0 v0) v1) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v2) (node (node (node v0 v0) (node v0 v0)) v0)) (node v0 (node v0 v0)))))) (node (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v2) (node (node (node v0 v0) (node v0 v0)) v0)) (node v0 (node v0 v0)))) v0)) (node v0 v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := e4.1
  subst e5
  have e6 := e3.2
  subst e6
  have e7 := Tr.node.inj e2.2
  have e8 := e7.2
  subst e8
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref33 (v0 v1 v2 : Tr) : ¬ c2 (node (node (node (node v0 v0) v1) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v2) (node (node (node v0 v0) (node v0 v0)) v0)) (node v0 (node v0 v0)))))) (node (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v2) (node (node (node v0 v0) (node v0 v0)) v0)) (node v0 (node v0 v0)))) v0)) (node v0 v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := e4.1
  subst e5
  have e6 := e3.2
  subst e6
  have e7 := Tr.node.inj e2.2
  have e8 := Tr.node.inj e7.2
  have e9 := Tr.node.inj e8.1
  have e10 := Tr.node.inj e9.1
  exact absurd (congrArg sz e10.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref34 (v0 v1 v2 : Tr) : ¬ c3 (node (node (node (node v0 v0) v1) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v2) (node (node (node v0 v0) (node v0 v0)) v0)) (node v0 (node v0 v0)))))) (node (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v2) (node (node (node v0 v0) (node v0 v0)) v0)) (node v0 (node v0 v0)))) v0)) (node v0 v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := e4.1
  subst e5
  have e6 := e3.2
  subst e6
  have e7 := Tr.node.inj e2.2
  have e8 := Tr.node.inj e7.2
  have e9 := Tr.node.inj e8.1
  have e10 := Tr.node.inj e9.1
  exact absurd (congrArg sz e10.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref35 (v0 v1 v2 v3 : Tr) : ¬ c3 (node (node (node v0 v0) v1) (node (node v0 v0) (node (node (node (node v0 v0) v2) (node (node v0 v0) v3)) (node v3 v0)))) v3 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := (e3.1).symm
  subst e4
  have e5 := e3.2
  subst e5
  have e6 := (e2.2).symm
  subst e6
  have e7 := Tr.node.inj e1.2
  have e8 := Tr.node.inj e7.1
  have e9 := Tr.node.inj e8.1
  exact absurd (congrArg sz e9.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref36 (v0 v1 v2 v3 : Tr) : ¬ c4 (node (node (node v0 v0) v1) (node (node v0 v0) (node (node (node (node v0 v0) v2) (node (node v0 v0) v3)) (node v3 v0)))) v3 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := (e3.1).symm
  subst e4
  have e5 := e3.2
  subst e5
  have e6 := (e2.2).symm
  subst e6
  have e7 := Tr.node.inj e1.2
  have e8 := Tr.node.inj e7.1
  have e9 := Tr.node.inj e8.1
  exact absurd (congrArg sz e9.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref37 (v0 v1 v2 v3 : Tr) : ¬ c5 (node (node (node v0 v0) v1) (node (node v0 v0) (node (node (node (node v0 v0) v2) (node (node v0 v0) v3)) (node v3 v0)))) v3 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := (e3.1).symm
  subst e4
  have e5 := e3.2
  subst e5
  have e6 := (e2.2).symm
  subst e6
  have e7 := Tr.node.inj e1.2
  have e8 := Tr.node.inj e7.1
  exact absurd (congrArg sz e8.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref38 (v0 v1 v2 v3 : Tr) : ¬ c6 (node (node (node v0 v0) v1) (node (node v0 v0) (node (node (node (node v0 v0) v2) (node (node v0 v0) v3)) (node v3 v0)))) v3 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c6_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := (e3.1).symm
  subst e4
  have e5 := e3.2
  subst e5
  have e6 := (e2.2).symm
  subst e6
  have e7 := Tr.node.inj e1.2
  have e8 := Tr.node.inj e7.1
  exact absurd (congrArg sz e8.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref39 (v0 v1 v2 v3 : Tr) : ¬ c7 (node (node (node v0 v0) v1) (node (node v0 v0) (node (node (node (node v0 v0) v2) (node (node v0 v0) v3)) (node v3 v0)))) v3 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, ea, eb⟩ := c7_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := (e3.1).symm
  subst e4
  have e5 := e3.2
  subst e5
  have e6 := (e2.2).symm
  subst e6
  have e7 := Tr.node.inj e1.2
  have e8 := Tr.node.inj e7.1
  have e9 := Tr.node.inj e8.1
  have e10 := e9.2
  subst e10
  have e11 := Tr.node.inj e8.2
  have e12 := Tr.node.inj e11.2
  exact absurd (congrArg sz e12.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref40 (v0 v1 v2 v3 : Tr) : ¬ c8 (node (node (node v0 v0) v1) (node (node v0 v0) (node (node (node (node v0 v0) v2) (node (node v0 v0) v3)) (node v3 v0)))) v3 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c8_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := (e3.1).symm
  subst e4
  have e5 := e3.2
  subst e5
  have e6 := (e2.2).symm
  subst e6
  have e7 := Tr.node.inj e1.2
  have e8 := Tr.node.inj e7.1
  have e9 := Tr.node.inj e8.1
  have e10 := Tr.node.inj e9.1
  exact absurd (congrArg sz e10.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref41 (v0 v1 v2 v3 : Tr) : ¬ c9 (node (node (node v0 v0) v1) (node (node v0 v0) (node (node (node (node v0 v0) v2) (node (node v0 v0) v3)) (node v3 v0)))) v3 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, ea, eb⟩ := c9_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := (e3.1).symm
  subst e4
  have e5 := e3.2
  subst e5
  have e6 := (e2.2).symm
  subst e6
  have e7 := Tr.node.inj e1.2
  have e8 := Tr.node.inj e7.1
  have e9 := Tr.node.inj e8.1
  have e10 := Tr.node.inj e9.1
  exact absurd (congrArg sz e10.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref42 (v0 v1 v2 v3 : Tr) : ¬ c10 (node (node (node v0 v0) v1) (node (node v0 v0) (node (node (node (node v0 v0) v2) (node (node v0 v0) v3)) (node v3 v0)))) v3 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c10_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := (e3.1).symm
  subst e4
  have e5 := e3.2
  subst e5
  have e6 := (e2.2).symm
  subst e6
  have e7 := Tr.node.inj e1.2
  have e8 := Tr.node.inj e7.1
  have e9 := Tr.node.inj e8.1
  have e10 := e9.2
  subst e10
  have e11 := Tr.node.inj e8.2
  have e12 := Tr.node.inj e11.2
  exact absurd (congrArg sz e12.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref43 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node (node (node v0 v0) v1) (node (node v0 v0) (node (node (node (node v0 v0) v2) (node (node v0 v0) v3)) (node v3 v0)))) v3) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := e4.1
  subst e5
  have e6 := e3.2
  subst e6
  have e7 := Tr.node.inj e2.2
  have e8 := e7.2
  subst e8
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.r _ _))))))

theorem ref44 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node (node (node v0 v0) v1) (node (node v0 v0) (node (node (node (node v0 v0) v2) (node (node v0 v0) (node (node (node (node v0 v0) v3) (node (node v0 v0) v4)) (node v4 v0)))) v4))) (node (node (node (node v0 v0) v3) (node (node v0 v0) v4)) (node v4 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := (e3.1).symm
  subst e4
  have e5 := e3.2
  subst e5
  have e6 := (e2.2).symm
  subst e6
  have e7 := Tr.node.inj e1.2
  have e8 := e7.1
  subst e8
  exact absurd (congrArg sz e7.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref45 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node (node (node v0 v0) v1) (node (node v0 v0) (node (node (node (node v0 v0) v2) (node (node v0 v0) (node (node (node (node v0 v0) v3) (node (node v0 v0) v4)) (node v4 v0)))) v4))) (node (node (node (node v0 v0) v3) (node (node v0 v0) v4)) (node v4 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := (e3.1).symm
  subst e4
  have e5 := e3.2
  subst e5
  have e6 := (e2.2).symm
  subst e6
  have e7 := e1.2
  subst e7
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref46 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node (node (node v0 v0) v1) (node (node v0 v0) (node (node (node (node v0 v0) v2) (node (node v0 v0) (node (node (node (node v0 v0) v3) (node (node v0 v0) v4)) (node v4 v0)))) v4))) (node (node (node (node v0 v0) v3) (node (node v0 v0) v4)) (node v4 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := (e3.1).symm
  subst e4
  have e5 := e3.2
  subst e5
  have e6 := (e2.2).symm
  subst e6
  have e7 := Tr.node.inj e1.2
  have e8 := Tr.node.inj e7.1
  have e9 := Tr.node.inj e8.1
  exact absurd (congrArg sz e9.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref47 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node (node (node v0 v0) v1) (node (node v0 v0) (node (node (node (node v0 v0) v2) (node (node v0 v0) (node (node (node (node v0 v0) v3) (node (node v0 v0) v4)) (node v4 v0)))) v4))) (node (node (node (node v0 v0) v3) (node (node v0 v0) v4)) (node v4 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := (e3.1).symm
  subst e4
  have e5 := e3.2
  subst e5
  have e6 := (e2.2).symm
  subst e6
  have e7 := Tr.node.inj e1.2
  have e8 := Tr.node.inj e7.1
  have e9 := Tr.node.inj e8.1
  exact absurd (congrArg sz e9.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref48 (v0 v1 v2 v3 v4 : Tr) : ¬ c5 (node (node (node v0 v0) v1) (node (node v0 v0) (node (node (node (node v0 v0) v2) (node (node v0 v0) (node (node (node (node v0 v0) v3) (node (node v0 v0) v4)) (node v4 v0)))) v4))) (node (node (node (node v0 v0) v3) (node (node v0 v0) v4)) (node v4 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := (e3.1).symm
  subst e4
  have e5 := e3.2
  subst e5
  have e6 := (e2.2).symm
  subst e6
  have e7 := Tr.node.inj e1.2
  have e8 := Tr.node.inj e7.1
  exact absurd (congrArg sz e8.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref49 (v0 v1 v2 v3 v4 : Tr) : ¬ c6 (node (node (node v0 v0) v1) (node (node v0 v0) (node (node (node (node v0 v0) v2) (node (node v0 v0) (node (node (node (node v0 v0) v3) (node (node v0 v0) v4)) (node v4 v0)))) v4))) (node (node (node (node v0 v0) v3) (node (node v0 v0) v4)) (node v4 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c6_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := (e3.1).symm
  subst e4
  have e5 := e3.2
  subst e5
  have e6 := (e2.2).symm
  subst e6
  have e7 := Tr.node.inj e1.2
  have e8 := Tr.node.inj e7.1
  exact absurd (congrArg sz e8.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref50 (v0 v1 v2 v3 v4 : Tr) : ¬ c7 (node (node (node v0 v0) v1) (node (node v0 v0) (node (node (node (node v0 v0) v2) (node (node v0 v0) (node (node (node (node v0 v0) v3) (node (node v0 v0) v4)) (node v4 v0)))) v4))) (node (node (node (node v0 v0) v3) (node (node v0 v0) v4)) (node v4 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, ea, eb⟩ := c7_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := (e3.1).symm
  subst e4
  have e5 := e3.2
  subst e5
  have e6 := (e2.2).symm
  subst e6
  have e7 := Tr.node.inj e1.2
  have e8 := Tr.node.inj e7.1
  have e9 := Tr.node.inj e8.1
  have e10 := e9.2
  subst e10
  have e11 := Tr.node.inj e8.2
  have e12 := Tr.node.inj e11.2
  exact absurd (congrArg sz e12.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref51 (v0 v1 v2 v3 v4 : Tr) : ¬ c8 (node (node (node v0 v0) v1) (node (node v0 v0) (node (node (node (node v0 v0) v2) (node (node v0 v0) (node (node (node (node v0 v0) v3) (node (node v0 v0) v4)) (node v4 v0)))) v4))) (node (node (node (node v0 v0) v3) (node (node v0 v0) v4)) (node v4 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c8_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := (e3.1).symm
  subst e4
  have e5 := e3.2
  subst e5
  have e6 := (e2.2).symm
  subst e6
  have e7 := Tr.node.inj e1.2
  have e8 := Tr.node.inj e7.1
  have e9 := Tr.node.inj e8.1
  have e10 := Tr.node.inj e9.1
  exact absurd (congrArg sz e10.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref52 (v0 v1 v2 v3 v4 : Tr) : ¬ c9 (node (node (node v0 v0) v1) (node (node v0 v0) (node (node (node (node v0 v0) v2) (node (node v0 v0) (node (node (node (node v0 v0) v3) (node (node v0 v0) v4)) (node v4 v0)))) v4))) (node (node (node (node v0 v0) v3) (node (node v0 v0) v4)) (node v4 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, ea, eb⟩ := c9_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := (e3.1).symm
  subst e4
  have e5 := e3.2
  subst e5
  have e6 := (e2.2).symm
  subst e6
  have e7 := Tr.node.inj e1.2
  have e8 := Tr.node.inj e7.1
  have e9 := Tr.node.inj e8.1
  have e10 := Tr.node.inj e9.1
  exact absurd (congrArg sz e10.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref53 (v0 v1 v2 v3 v4 : Tr) : ¬ c10 (node (node (node v0 v0) v1) (node (node v0 v0) (node (node (node (node v0 v0) v2) (node (node v0 v0) (node (node (node (node v0 v0) v3) (node (node v0 v0) v4)) (node v4 v0)))) v4))) (node (node (node (node v0 v0) v3) (node (node v0 v0) v4)) (node v4 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c10_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := (e3.1).symm
  subst e4
  have e5 := e3.2
  subst e5
  have e6 := (e2.2).symm
  subst e6
  have e7 := Tr.node.inj e1.2
  have e8 := Tr.node.inj e7.1
  have e9 := Tr.node.inj e8.1
  have e10 := e9.2
  subst e10
  have e11 := Tr.node.inj e8.2
  have e12 := Tr.node.inj e11.2
  exact absurd (congrArg sz e12.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref54 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node (node (node (node v0 v0) v1) (node (node v0 v0) (node (node (node (node v0 v0) v2) (node (node v0 v0) (node (node (node (node v0 v0) v3) (node (node v0 v0) v4)) (node v4 v0)))) v4))) (node (node (node (node v0 v0) v3) (node (node v0 v0) v4)) (node v4 v0))) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := e4.1
  subst e5
  have e6 := e3.2
  subst e6
  have e7 := Tr.node.inj e2.2
  have e8 := e7.2
  subst e8
  have e9 := Tr.node.inj e1.2
  have e10 := Tr.node.inj e9.1
  have e11 := Tr.node.inj e10.1
  have e12 := Tr.node.inj e11.1
  exact absurd (congrArg sz e12.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref55 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node (node (node (node v0 v0) v1) (node (node v0 v0) (node (node (node (node v0 v0) v2) (node (node v0 v0) (node (node (node (node v0 v0) v3) (node (node v0 v0) v4)) (node v4 v0)))) v4))) (node (node (node (node v0 v0) v3) (node (node v0 v0) v4)) (node v4 v0))) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := e4.1
  subst e5
  have e6 := e3.2
  subst e6
  have e7 := Tr.node.inj e2.2
  have e8 := Tr.node.inj e7.2
  have e9 := Tr.node.inj e8.1
  have e10 := Tr.node.inj e9.1
  have e11 := e10.2
  subst e11
  have e12 := Tr.node.inj e9.2
  have e13 := e12.2
  subst e13
  exact absurd (congrArg sz e8.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.r _ _))))))

theorem ref56 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c1 (node (node (node v0 v0) v1) (node (node v0 v0) (node (node (node (node v0 v0) v2) (node (node v0 v0) (node (node (node (node v0 v0) v3) (node (node v0 v0) (node (node (node (node v0 v0) v4) (node (node v0 v0) v5)) v6))) v5))) (node (node (node (node v0 v0) v4) (node (node v0 v0) v5)) v6)))) (node (node (node (node v0 v0) v3) (node (node v0 v0) (node (node (node (node v0 v0) v4) (node (node v0 v0) v5)) v6))) v5) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := (e3.1).symm
  subst e4
  have e5 := e3.2
  subst e5
  have e6 := (e2.2).symm
  subst e6
  have e7 := Tr.node.inj e1.2
  have e8 := e7.1
  subst e8
  exact absurd (congrArg sz e7.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref57 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c2 (node (node (node v0 v0) v1) (node (node v0 v0) (node (node (node (node v0 v0) v2) (node (node v0 v0) (node (node (node (node v0 v0) v3) (node (node v0 v0) (node (node (node (node v0 v0) v4) (node (node v0 v0) v5)) v6))) v5))) (node (node (node (node v0 v0) v4) (node (node v0 v0) v5)) v6)))) (node (node (node (node v0 v0) v3) (node (node v0 v0) (node (node (node (node v0 v0) v4) (node (node v0 v0) v5)) v6))) v5) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := (e3.1).symm
  subst e4
  have e5 := e3.2
  subst e5
  have e6 := (e2.2).symm
  subst e6
  have e7 := e1.2
  subst e7
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref58 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c3 (node (node (node v0 v0) v1) (node (node v0 v0) (node (node (node (node v0 v0) v2) (node (node v0 v0) (node (node (node (node v0 v0) v3) (node (node v0 v0) (node (node (node (node v0 v0) v4) (node (node v0 v0) v5)) v6))) v5))) (node (node (node (node v0 v0) v4) (node (node v0 v0) v5)) v6)))) (node (node (node (node v0 v0) v3) (node (node v0 v0) (node (node (node (node v0 v0) v4) (node (node v0 v0) v5)) v6))) v5) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := (e3.1).symm
  subst e4
  have e5 := e3.2
  subst e5
  have e6 := (e2.2).symm
  subst e6
  have e7 := Tr.node.inj e1.2
  have e8 := Tr.node.inj e7.1
  have e9 := Tr.node.inj e8.1
  exact absurd (congrArg sz e9.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref59 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c4 (node (node (node v0 v0) v1) (node (node v0 v0) (node (node (node (node v0 v0) v2) (node (node v0 v0) (node (node (node (node v0 v0) v3) (node (node v0 v0) (node (node (node (node v0 v0) v4) (node (node v0 v0) v5)) v6))) v5))) (node (node (node (node v0 v0) v4) (node (node v0 v0) v5)) v6)))) (node (node (node (node v0 v0) v3) (node (node v0 v0) (node (node (node (node v0 v0) v4) (node (node v0 v0) v5)) v6))) v5) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := (e3.1).symm
  subst e4
  have e5 := e3.2
  subst e5
  have e6 := (e2.2).symm
  subst e6
  have e7 := Tr.node.inj e1.2
  have e8 := Tr.node.inj e7.1
  have e9 := Tr.node.inj e8.1
  exact absurd (congrArg sz e9.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref60 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c5 (node (node (node v0 v0) v1) (node (node v0 v0) (node (node (node (node v0 v0) v2) (node (node v0 v0) (node (node (node (node v0 v0) v3) (node (node v0 v0) (node (node (node (node v0 v0) v4) (node (node v0 v0) v5)) v6))) v5))) (node (node (node (node v0 v0) v4) (node (node v0 v0) v5)) v6)))) (node (node (node (node v0 v0) v3) (node (node v0 v0) (node (node (node (node v0 v0) v4) (node (node v0 v0) v5)) v6))) v5) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := (e3.1).symm
  subst e4
  have e5 := e3.2
  subst e5
  have e6 := (e2.2).symm
  subst e6
  have e7 := Tr.node.inj e1.2
  have e8 := Tr.node.inj e7.1
  exact absurd (congrArg sz e8.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref61 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c6 (node (node (node v0 v0) v1) (node (node v0 v0) (node (node (node (node v0 v0) v2) (node (node v0 v0) (node (node (node (node v0 v0) v3) (node (node v0 v0) (node (node (node (node v0 v0) v4) (node (node v0 v0) v5)) v6))) v5))) (node (node (node (node v0 v0) v4) (node (node v0 v0) v5)) v6)))) (node (node (node (node v0 v0) v3) (node (node v0 v0) (node (node (node (node v0 v0) v4) (node (node v0 v0) v5)) v6))) v5) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c6_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := (e3.1).symm
  subst e4
  have e5 := e3.2
  subst e5
  have e6 := (e2.2).symm
  subst e6
  have e7 := Tr.node.inj e1.2
  have e8 := Tr.node.inj e7.1
  exact absurd (congrArg sz e8.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref62 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c7 (node (node (node v0 v0) v1) (node (node v0 v0) (node (node (node (node v0 v0) v2) (node (node v0 v0) (node (node (node (node v0 v0) v3) (node (node v0 v0) (node (node (node (node v0 v0) v4) (node (node v0 v0) v5)) v6))) v5))) (node (node (node (node v0 v0) v4) (node (node v0 v0) v5)) v6)))) (node (node (node (node v0 v0) v3) (node (node v0 v0) (node (node (node (node v0 v0) v4) (node (node v0 v0) v5)) v6))) v5) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, ea, eb⟩ := c7_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := (e3.1).symm
  subst e4
  have e5 := e3.2
  subst e5
  have e6 := (e2.2).symm
  subst e6
  have e7 := Tr.node.inj e1.2
  have e8 := Tr.node.inj e7.1
  have e9 := Tr.node.inj e8.1
  have e10 := e9.2
  subst e10
  have e11 := Tr.node.inj e8.2
  have e12 := Tr.node.inj e11.2
  exact absurd (congrArg sz e12.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref63 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c8 (node (node (node v0 v0) v1) (node (node v0 v0) (node (node (node (node v0 v0) v2) (node (node v0 v0) (node (node (node (node v0 v0) v3) (node (node v0 v0) (node (node (node (node v0 v0) v4) (node (node v0 v0) v5)) v6))) v5))) (node (node (node (node v0 v0) v4) (node (node v0 v0) v5)) v6)))) (node (node (node (node v0 v0) v3) (node (node v0 v0) (node (node (node (node v0 v0) v4) (node (node v0 v0) v5)) v6))) v5) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c8_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := (e3.1).symm
  subst e4
  have e5 := e3.2
  subst e5
  have e6 := (e2.2).symm
  subst e6
  have e7 := Tr.node.inj e1.2
  have e8 := Tr.node.inj e7.1
  have e9 := Tr.node.inj e8.1
  have e10 := Tr.node.inj e9.1
  exact absurd (congrArg sz e10.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref64 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c9 (node (node (node v0 v0) v1) (node (node v0 v0) (node (node (node (node v0 v0) v2) (node (node v0 v0) (node (node (node (node v0 v0) v3) (node (node v0 v0) (node (node (node (node v0 v0) v4) (node (node v0 v0) v5)) v6))) v5))) (node (node (node (node v0 v0) v4) (node (node v0 v0) v5)) v6)))) (node (node (node (node v0 v0) v3) (node (node v0 v0) (node (node (node (node v0 v0) v4) (node (node v0 v0) v5)) v6))) v5) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, ea, eb⟩ := c9_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := (e3.1).symm
  subst e4
  have e5 := e3.2
  subst e5
  have e6 := (e2.2).symm
  subst e6
  have e7 := Tr.node.inj e1.2
  have e8 := Tr.node.inj e7.1
  have e9 := Tr.node.inj e8.1
  have e10 := Tr.node.inj e9.1
  exact absurd (congrArg sz e10.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref65 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c10 (node (node (node v0 v0) v1) (node (node v0 v0) (node (node (node (node v0 v0) v2) (node (node v0 v0) (node (node (node (node v0 v0) v3) (node (node v0 v0) (node (node (node (node v0 v0) v4) (node (node v0 v0) v5)) v6))) v5))) (node (node (node (node v0 v0) v4) (node (node v0 v0) v5)) v6)))) (node (node (node (node v0 v0) v3) (node (node v0 v0) (node (node (node (node v0 v0) v4) (node (node v0 v0) v5)) v6))) v5) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c10_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := (e3.1).symm
  subst e4
  have e5 := e3.2
  subst e5
  have e6 := (e2.2).symm
  subst e6
  have e7 := Tr.node.inj e1.2
  have e8 := Tr.node.inj e7.1
  have e9 := Tr.node.inj e8.1
  have e10 := e9.2
  subst e10
  have e11 := Tr.node.inj e8.2
  have e12 := Tr.node.inj e11.2
  exact absurd (congrArg sz e12.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref66 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c1 (node (node (node (node v0 v0) v1) (node (node v0 v0) (node (node (node (node v0 v0) v2) (node (node v0 v0) (node (node (node (node v0 v0) v3) (node (node v0 v0) (node (node (node (node v0 v0) v4) (node (node v0 v0) v5)) v6))) v5))) (node (node (node (node v0 v0) v4) (node (node v0 v0) v5)) v6)))) (node (node (node (node v0 v0) v3) (node (node v0 v0) (node (node (node (node v0 v0) v4) (node (node v0 v0) v5)) v6))) v5)) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := e4.1
  subst e5
  have e6 := e3.2
  subst e6
  have e7 := Tr.node.inj e2.2
  have e8 := e7.2
  subst e8
  have e9 := Tr.node.inj e1.2
  have e10 := Tr.node.inj e9.1
  have e11 := Tr.node.inj e10.1
  have e12 := Tr.node.inj e11.1
  exact absurd (congrArg sz e12.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref67 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c2 (node (node (node (node v0 v0) v1) (node (node v0 v0) (node (node (node (node v0 v0) v2) (node (node v0 v0) (node (node (node (node v0 v0) v3) (node (node v0 v0) (node (node (node (node v0 v0) v4) (node (node v0 v0) v5)) v6))) v5))) (node (node (node (node v0 v0) v4) (node (node v0 v0) v5)) v6)))) (node (node (node (node v0 v0) v3) (node (node v0 v0) (node (node (node (node v0 v0) v4) (node (node v0 v0) v5)) v6))) v5)) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := e4.1
  subst e5
  have e6 := e3.2
  subst e6
  have e7 := Tr.node.inj e2.2
  have e8 := Tr.node.inj e7.2
  have e9 := Tr.node.inj e8.1
  have e10 := Tr.node.inj e9.1
  have e11 := e10.2
  subst e11
  have e12 := Tr.node.inj e9.2
  have e13 := e12.2
  subst e13
  have e14 := Tr.node.inj e8.2
  have e15 := Tr.node.inj e14.1
  have e16 := Tr.node.inj e15.1
  have e17 := Tr.node.inj e16.1
  exact absurd (congrArg sz e17.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref68 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) v2) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v3) (node (node (node v0 v0) (node v0 v0)) v0)) (node v0 (node v0 v0)))))) (node (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v3) (node (node (node v0 v0) (node v0 v0)) v0)) (node v0 (node v0 v0)))) v0)))) (node (node (node (node (node v0 v0) (node v0 v0)) v3) (node (node (node v0 v0) (node v0 v0)) v0)) (node v0 (node v0 v0))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := e4.1
  subst e5
  have e6 := e3.2
  subst e6
  have e7 := (e2.2).symm
  subst e7
  have e8 := Tr.node.inj e1.2
  have e9 := e8.1
  subst e9
  exact absurd (congrArg sz e8.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref69 (v0 v1 v2 v3 : Tr) : ¬ c2 (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) v2) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v3) (node (node (node v0 v0) (node v0 v0)) v0)) (node v0 (node v0 v0)))))) (node (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v3) (node (node (node v0 v0) (node v0 v0)) v0)) (node v0 (node v0 v0)))) v0)))) (node (node (node (node (node v0 v0) (node v0 v0)) v3) (node (node (node v0 v0) (node v0 v0)) v0)) (node v0 (node v0 v0))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := e4.1
  subst e5
  have e6 := e3.2
  subst e6
  have e7 := (e2.2).symm
  subst e7
  have e8 := e1.2
  subst e8
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref70 (v0 v1 v2 v3 : Tr) : ¬ c3 (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) v2) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v3) (node (node (node v0 v0) (node v0 v0)) v0)) (node v0 (node v0 v0)))))) (node (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v3) (node (node (node v0 v0) (node v0 v0)) v0)) (node v0 (node v0 v0)))) v0)))) (node (node (node (node (node v0 v0) (node v0 v0)) v3) (node (node (node v0 v0) (node v0 v0)) v0)) (node v0 (node v0 v0))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := e4.1
  subst e5
  have e6 := e3.2
  subst e6
  have e7 := (e2.2).symm
  subst e7
  have e8 := Tr.node.inj e1.2
  have e9 := Tr.node.inj e8.1
  have e10 := Tr.node.inj e9.1
  exact absurd (congrArg sz e10.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref71 (v0 v1 v2 v3 : Tr) : ¬ c4 (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) v2) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v3) (node (node (node v0 v0) (node v0 v0)) v0)) (node v0 (node v0 v0)))))) (node (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v3) (node (node (node v0 v0) (node v0 v0)) v0)) (node v0 (node v0 v0)))) v0)))) (node (node (node (node (node v0 v0) (node v0 v0)) v3) (node (node (node v0 v0) (node v0 v0)) v0)) (node v0 (node v0 v0))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := e4.1
  subst e5
  have e6 := e3.2
  subst e6
  have e7 := (e2.2).symm
  subst e7
  have e8 := Tr.node.inj e1.2
  have e9 := Tr.node.inj e8.1
  have e10 := Tr.node.inj e9.1
  exact absurd (congrArg sz e10.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref72 (v0 v1 v2 v3 : Tr) : ¬ c5 (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) v2) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v3) (node (node (node v0 v0) (node v0 v0)) v0)) (node v0 (node v0 v0)))))) (node (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v3) (node (node (node v0 v0) (node v0 v0)) v0)) (node v0 (node v0 v0)))) v0)))) (node (node (node (node (node v0 v0) (node v0 v0)) v3) (node (node (node v0 v0) (node v0 v0)) v0)) (node v0 (node v0 v0))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := (e4.1).symm
  subst e5
  have e6 := e3.2
  subst e6
  have e7 := (e2.2).symm
  subst e7
  have e8 := Tr.node.inj e1.2
  have e9 := Tr.node.inj e8.1
  exact absurd (congrArg sz e9.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref73 (v0 v1 v2 v3 : Tr) : ¬ c6 (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) v2) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v3) (node (node (node v0 v0) (node v0 v0)) v0)) (node v0 (node v0 v0)))))) (node (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v3) (node (node (node v0 v0) (node v0 v0)) v0)) (node v0 (node v0 v0)))) v0)))) (node (node (node (node (node v0 v0) (node v0 v0)) v3) (node (node (node v0 v0) (node v0 v0)) v0)) (node v0 (node v0 v0))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c6_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := (e4.1).symm
  subst e5
  have e6 := e3.2
  subst e6
  have e7 := (e2.2).symm
  subst e7
  have e8 := Tr.node.inj e1.2
  have e9 := Tr.node.inj e8.1
  exact absurd (congrArg sz e9.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref74 (v0 v1 v2 v3 : Tr) : ¬ c7 (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) v2) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v3) (node (node (node v0 v0) (node v0 v0)) v0)) (node v0 (node v0 v0)))))) (node (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v3) (node (node (node v0 v0) (node v0 v0)) v0)) (node v0 (node v0 v0)))) v0)))) (node (node (node (node (node v0 v0) (node v0 v0)) v3) (node (node (node v0 v0) (node v0 v0)) v0)) (node v0 (node v0 v0))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, ea, eb⟩ := c7_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := (e4.1).symm
  subst e5
  have e6 := e3.2
  subst e6
  have e7 := (e2.2).symm
  subst e7
  have e8 := Tr.node.inj e1.2
  have e9 := Tr.node.inj e8.1
  have e10 := Tr.node.inj e9.1
  have e11 := e10.2
  subst e11
  have e12 := Tr.node.inj e9.2
  have e13 := Tr.node.inj e12.2
  exact absurd (congrArg sz e13.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref75 (v0 v1 v2 v3 : Tr) : ¬ c8 (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) v2) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v3) (node (node (node v0 v0) (node v0 v0)) v0)) (node v0 (node v0 v0)))))) (node (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v3) (node (node (node v0 v0) (node v0 v0)) v0)) (node v0 (node v0 v0)))) v0)))) (node (node (node (node (node v0 v0) (node v0 v0)) v3) (node (node (node v0 v0) (node v0 v0)) v0)) (node v0 (node v0 v0))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c8_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := (e4.1).symm
  subst e5
  have e6 := e3.2
  subst e6
  have e7 := (e2.2).symm
  subst e7
  have e8 := Tr.node.inj e1.2
  have e9 := Tr.node.inj e8.1
  have e10 := Tr.node.inj e9.1
  have e11 := Tr.node.inj e10.1
  exact absurd (congrArg sz e11.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref76 (v0 v1 v2 v3 : Tr) : ¬ c9 (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) v2) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v3) (node (node (node v0 v0) (node v0 v0)) v0)) (node v0 (node v0 v0)))))) (node (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v3) (node (node (node v0 v0) (node v0 v0)) v0)) (node v0 (node v0 v0)))) v0)))) (node (node (node (node (node v0 v0) (node v0 v0)) v3) (node (node (node v0 v0) (node v0 v0)) v0)) (node v0 (node v0 v0))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, ea, eb⟩ := c9_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := (e4.1).symm
  subst e5
  have e6 := e3.2
  subst e6
  have e7 := (e2.2).symm
  subst e7
  have e8 := Tr.node.inj e1.2
  have e9 := Tr.node.inj e8.1
  have e10 := Tr.node.inj e9.1
  have e11 := Tr.node.inj e10.1
  exact absurd (congrArg sz e11.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref77 (v0 v1 v2 v3 : Tr) : ¬ c10 (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) v2) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v3) (node (node (node v0 v0) (node v0 v0)) v0)) (node v0 (node v0 v0)))))) (node (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v3) (node (node (node v0 v0) (node v0 v0)) v0)) (node v0 (node v0 v0)))) v0)))) (node (node (node (node (node v0 v0) (node v0 v0)) v3) (node (node (node v0 v0) (node v0 v0)) v0)) (node v0 (node v0 v0))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c10_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := (e4.1).symm
  subst e5
  have e6 := e3.2
  subst e6
  have e7 := (e2.2).symm
  subst e7
  have e8 := Tr.node.inj e1.2
  have e9 := Tr.node.inj e8.1
  have e10 := Tr.node.inj e9.1
  have e11 := e10.2
  subst e11
  have e12 := Tr.node.inj e9.2
  have e13 := Tr.node.inj e12.2
  exact absurd (congrArg sz e13.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref78 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) v2) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v3) (node (node (node v0 v0) (node v0 v0)) v0)) (node v0 (node v0 v0)))))) (node (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v3) (node (node (node v0 v0) (node v0 v0)) v0)) (node v0 (node v0 v0)))) v0)))) (node (node (node (node (node v0 v0) (node v0 v0)) v3) (node (node (node v0 v0) (node v0 v0)) v0)) (node v0 (node v0 v0)))) (node v0 v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := e4.1
  subst e5
  have e6 := e3.2
  subst e6
  have e7 := Tr.node.inj e2.2
  have e8 := e7.2
  subst e8
  have e9 := Tr.node.inj e1.2
  have e10 := Tr.node.inj e9.1
  have e11 := Tr.node.inj e10.1
  have e12 := Tr.node.inj e11.1
  have e13 := e12.2
  subst e13
  exact absurd (congrArg sz e11.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.tl (Psub.tl (Psub.r _ _)))))))

theorem ref79 (v0 v1 v2 v3 : Tr) : ¬ c2 (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) v2) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v3) (node (node (node v0 v0) (node v0 v0)) v0)) (node v0 (node v0 v0)))))) (node (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v3) (node (node (node v0 v0) (node v0 v0)) v0)) (node v0 (node v0 v0)))) v0)))) (node (node (node (node (node v0 v0) (node v0 v0)) v3) (node (node (node v0 v0) (node v0 v0)) v0)) (node v0 (node v0 v0)))) (node v0 v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := e4.1
  subst e5
  have e6 := e3.2
  subst e6
  have e7 := Tr.node.inj e2.2
  have e8 := Tr.node.inj e7.2
  have e9 := Tr.node.inj e8.1
  have e10 := Tr.node.inj e9.1
  have e11 := Tr.node.inj e10.1
  exact absurd (congrArg sz e11.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref80 (v0 v1 v2 v3 : Tr) : ¬ c3 (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) v2) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v3) (node (node (node v0 v0) (node v0 v0)) v0)) (node v0 (node v0 v0)))))) (node (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v3) (node (node (node v0 v0) (node v0 v0)) v0)) (node v0 (node v0 v0)))) v0)))) (node (node (node (node (node v0 v0) (node v0 v0)) v3) (node (node (node v0 v0) (node v0 v0)) v0)) (node v0 (node v0 v0)))) (node v0 v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := e4.1
  subst e5
  have e6 := e3.2
  subst e6
  have e7 := Tr.node.inj e2.2
  have e8 := Tr.node.inj e7.2
  have e9 := Tr.node.inj e8.1
  have e10 := Tr.node.inj e9.1
  have e11 := Tr.node.inj e10.1
  exact absurd (congrArg sz e11.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref81 (v0 v1 v2 v3 : Tr) : ¬ c4 (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) v2) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v3) (node (node (node v0 v0) (node v0 v0)) v0)) (node v0 (node v0 v0)))))) (node (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v3) (node (node (node v0 v0) (node v0 v0)) v0)) (node v0 (node v0 v0)))) v0)))) (node (node (node (node (node v0 v0) (node v0 v0)) v3) (node (node (node v0 v0) (node v0 v0)) v0)) (node v0 (node v0 v0)))) (node v0 v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := e4.1
  subst e5
  have e6 := e3.2
  subst e6
  have e7 := Tr.node.inj e2.2
  have e8 := Tr.node.inj e7.2
  have e9 := Tr.node.inj e8.1
  have e10 := Tr.node.inj e9.1
  have e11 := (e10.2).symm
  subst e11
  have e12 := Tr.node.inj e9.2
  have e13 := Tr.node.inj e12.2
  exact absurd (congrArg sz e13.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref82 (v0 v1 v2 v3 : Tr) : ¬ c5 (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) v2) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v3) (node (node (node v0 v0) (node v0 v0)) v0)) (node v0 (node v0 v0)))))) (node (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v3) (node (node (node v0 v0) (node v0 v0)) v0)) (node v0 (node v0 v0)))) v0)))) (node (node (node (node (node v0 v0) (node v0 v0)) v3) (node (node (node v0 v0) (node v0 v0)) v0)) (node v0 (node v0 v0)))) (node v0 v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  have e7 := e3.2
  subst e7
  have e8 := Tr.node.inj e2.2
  have e9 := Tr.node.inj e8.2
  have e10 := Tr.node.inj e9.1
  have e11 := Tr.node.inj e10.1
  have e12 := Tr.node.inj e11.1
  exact absurd (congrArg sz e12.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref83 (v0 v1 v2 v3 : Tr) : ¬ c6 (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) v2) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v3) (node (node (node v0 v0) (node v0 v0)) v0)) (node v0 (node v0 v0)))))) (node (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v3) (node (node (node v0 v0) (node v0 v0)) v0)) (node v0 (node v0 v0)))) v0)))) (node (node (node (node (node v0 v0) (node v0 v0)) v3) (node (node (node v0 v0) (node v0 v0)) v0)) (node v0 (node v0 v0)))) (node v0 v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c6_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  have e7 := e3.2
  subst e7
  have e8 := Tr.node.inj e2.2
  have e9 := Tr.node.inj e8.2
  have e10 := Tr.node.inj e9.1
  have e11 := Tr.node.inj e10.1
  have e12 := e11.2
  subst e12
  have e13 := Tr.node.inj e10.2
  have e14 := Tr.node.inj e13.2
  have e15 := Tr.node.inj e14.2
  have e16 := Tr.node.inj e15.1
  exact absurd (congrArg sz e16.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref84 (v0 v1 v2 v3 : Tr) : ¬ c7 (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) v2) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v3) (node (node (node v0 v0) (node v0 v0)) v0)) (node v0 (node v0 v0)))))) (node (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v3) (node (node (node v0 v0) (node v0 v0)) v0)) (node v0 (node v0 v0)))) v0)))) (node (node (node (node (node v0 v0) (node v0 v0)) v3) (node (node (node v0 v0) (node v0 v0)) v0)) (node v0 (node v0 v0)))) (node v0 v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, ea, eb⟩ := c7_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  have e7 := e3.2
  subst e7
  have e8 := Tr.node.inj e2.2
  have e9 := Tr.node.inj e8.2
  have e10 := Tr.node.inj e9.1
  have e11 := Tr.node.inj e10.1
  have e12 := Tr.node.inj e11.1
  exact absurd (congrArg sz e12.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref85 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v2) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v3) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))) v0))) (node (node v0 v0) (node v0 v0))))) (node (node (node (node (node v0 v0) (node v0 v0)) v3) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))) v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := e4.1
  subst e5
  have e6 := e3.2
  subst e6
  have e7 := (e2.2).symm
  subst e7
  have e8 := Tr.node.inj e1.2
  have e9 := e8.1
  subst e9
  exact absurd (congrArg sz e8.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref86 (v0 v1 v2 v3 : Tr) : ¬ c2 (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v2) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v3) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))) v0))) (node (node v0 v0) (node v0 v0))))) (node (node (node (node (node v0 v0) (node v0 v0)) v3) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))) v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := e4.1
  subst e5
  have e6 := e3.2
  subst e6
  have e7 := (e2.2).symm
  subst e7
  have e8 := e1.2
  subst e8
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref87 (v0 v1 v2 v3 : Tr) : ¬ c3 (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v2) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v3) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))) v0))) (node (node v0 v0) (node v0 v0))))) (node (node (node (node (node v0 v0) (node v0 v0)) v3) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))) v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := e4.1
  subst e5
  have e6 := e3.2
  subst e6
  have e7 := (e2.2).symm
  subst e7
  have e8 := Tr.node.inj e1.2
  have e9 := Tr.node.inj e8.1
  have e10 := Tr.node.inj e9.1
  exact absurd (congrArg sz e10.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref88 (v0 v1 v2 v3 : Tr) : ¬ c4 (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v2) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v3) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))) v0))) (node (node v0 v0) (node v0 v0))))) (node (node (node (node (node v0 v0) (node v0 v0)) v3) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))) v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := e4.1
  subst e5
  have e6 := e3.2
  subst e6
  have e7 := (e2.2).symm
  subst e7
  have e8 := Tr.node.inj e1.2
  have e9 := Tr.node.inj e8.1
  have e10 := Tr.node.inj e9.1
  exact absurd (congrArg sz e10.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref89 (v0 v1 v2 v3 : Tr) : ¬ c5 (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v2) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v3) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))) v0))) (node (node v0 v0) (node v0 v0))))) (node (node (node (node (node v0 v0) (node v0 v0)) v3) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))) v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := (e4.1).symm
  subst e5
  have e6 := e3.2
  subst e6
  have e7 := (e2.2).symm
  subst e7
  have e8 := Tr.node.inj e1.2
  have e9 := Tr.node.inj e8.1
  exact absurd (congrArg sz e9.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref90 (v0 v1 v2 v3 : Tr) : ¬ c6 (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v2) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v3) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))) v0))) (node (node v0 v0) (node v0 v0))))) (node (node (node (node (node v0 v0) (node v0 v0)) v3) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))) v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c6_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := (e4.1).symm
  subst e5
  have e6 := e3.2
  subst e6
  have e7 := (e2.2).symm
  subst e7
  have e8 := Tr.node.inj e1.2
  have e9 := Tr.node.inj e8.1
  exact absurd (congrArg sz e9.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref91 (v0 v1 v2 v3 : Tr) : ¬ c7 (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v2) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v3) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))) v0))) (node (node v0 v0) (node v0 v0))))) (node (node (node (node (node v0 v0) (node v0 v0)) v3) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))) v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, ea, eb⟩ := c7_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := (e4.1).symm
  subst e5
  have e6 := e3.2
  subst e6
  have e7 := (e2.2).symm
  subst e7
  have e8 := Tr.node.inj e1.2
  have e9 := Tr.node.inj e8.1
  have e10 := Tr.node.inj e9.1
  have e11 := e10.2
  subst e11
  have e12 := Tr.node.inj e9.2
  have e13 := Tr.node.inj e12.2
  exact absurd (congrArg sz e13.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref92 (v0 v1 v2 v3 : Tr) : ¬ c8 (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v2) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v3) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))) v0))) (node (node v0 v0) (node v0 v0))))) (node (node (node (node (node v0 v0) (node v0 v0)) v3) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))) v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c8_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := (e4.1).symm
  subst e5
  have e6 := e3.2
  subst e6
  have e7 := (e2.2).symm
  subst e7
  have e8 := Tr.node.inj e1.2
  have e9 := Tr.node.inj e8.1
  have e10 := Tr.node.inj e9.1
  have e11 := Tr.node.inj e10.1
  exact absurd (congrArg sz e11.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref93 (v0 v1 v2 v3 : Tr) : ¬ c9 (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v2) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v3) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))) v0))) (node (node v0 v0) (node v0 v0))))) (node (node (node (node (node v0 v0) (node v0 v0)) v3) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))) v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, ea, eb⟩ := c9_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := (e4.1).symm
  subst e5
  have e6 := e3.2
  subst e6
  have e7 := (e2.2).symm
  subst e7
  have e8 := Tr.node.inj e1.2
  have e9 := Tr.node.inj e8.1
  have e10 := Tr.node.inj e9.1
  have e11 := Tr.node.inj e10.1
  exact absurd (congrArg sz e11.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref94 (v0 v1 v2 v3 : Tr) : ¬ c10 (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v2) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v3) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))) v0))) (node (node v0 v0) (node v0 v0))))) (node (node (node (node (node v0 v0) (node v0 v0)) v3) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))) v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c10_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := (e4.1).symm
  subst e5
  have e6 := e3.2
  subst e6
  have e7 := (e2.2).symm
  subst e7
  have e8 := Tr.node.inj e1.2
  have e9 := Tr.node.inj e8.1
  have e10 := Tr.node.inj e9.1
  have e11 := e10.2
  subst e11
  have e12 := Tr.node.inj e9.2
  have e13 := Tr.node.inj e12.2
  exact absurd (congrArg sz e13.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref95 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v2) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v3) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))) v0))) (node (node v0 v0) (node v0 v0))))) (node (node (node (node (node v0 v0) (node v0 v0)) v3) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))) v0)) (node v0 v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := e4.1
  subst e5
  have e6 := e3.2
  subst e6
  have e7 := Tr.node.inj e2.2
  have e8 := e7.2
  subst e8
  have e9 := Tr.node.inj e1.2
  have e10 := Tr.node.inj e9.1
  have e11 := Tr.node.inj e10.1
  have e12 := Tr.node.inj e11.1
  have e13 := Tr.node.inj e12.1
  exact absurd (congrArg sz e13.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref96 (v0 v1 v2 v3 : Tr) : ¬ c2 (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v2) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v3) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))) v0))) (node (node v0 v0) (node v0 v0))))) (node (node (node (node (node v0 v0) (node v0 v0)) v3) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))) v0)) (node v0 v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := e4.1
  subst e5
  have e6 := e3.2
  subst e6
  have e7 := Tr.node.inj e2.2
  have e8 := Tr.node.inj e7.2
  have e9 := Tr.node.inj e8.1
  have e10 := Tr.node.inj e9.1
  have e11 := e10.2
  subst e11
  have e12 := Tr.node.inj e9.2
  have e13 := e12.2
  subst e13
  have e14 := Tr.node.inj e8.2
  have e15 := Tr.node.inj e14.1
  exact absurd (congrArg sz e15.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref97 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v2) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) v3) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))))) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) v0)))) (node (node v0 v0) (node v0 v0))))) (node (node (node (node v0 v0) v3) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))))) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := e4.1
  subst e5
  have e6 := e3.2
  subst e6
  have e7 := (e2.2).symm
  subst e7
  have e8 := Tr.node.inj e1.2
  have e9 := e8.1
  subst e9
  exact absurd (congrArg sz e8.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref98 (v0 v1 v2 v3 : Tr) : ¬ c2 (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v2) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) v3) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))))) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) v0)))) (node (node v0 v0) (node v0 v0))))) (node (node (node (node v0 v0) v3) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))))) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := e4.1
  subst e5
  have e6 := e3.2
  subst e6
  have e7 := (e2.2).symm
  subst e7
  have e8 := e1.2
  subst e8
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref99 (v0 v1 v2 v3 : Tr) : ¬ c3 (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v2) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) v3) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))))) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) v0)))) (node (node v0 v0) (node v0 v0))))) (node (node (node (node v0 v0) v3) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))))) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := e4.1
  subst e5
  have e6 := e3.2
  subst e6
  have e7 := (e2.2).symm
  subst e7
  have e8 := Tr.node.inj e1.2
  have e9 := Tr.node.inj e8.1
  have e10 := Tr.node.inj e9.1
  exact absurd (congrArg sz e10.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref100 (v0 v1 v2 v3 : Tr) : ¬ c4 (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v2) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) v3) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))))) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) v0)))) (node (node v0 v0) (node v0 v0))))) (node (node (node (node v0 v0) v3) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))))) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := e4.1
  subst e5
  have e6 := e3.2
  subst e6
  have e7 := (e2.2).symm
  subst e7
  have e8 := Tr.node.inj e1.2
  have e9 := Tr.node.inj e8.1
  have e10 := Tr.node.inj e9.1
  exact absurd (congrArg sz e10.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref101 (v0 v1 v2 v3 : Tr) : ¬ c5 (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v2) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) v3) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))))) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) v0)))) (node (node v0 v0) (node v0 v0))))) (node (node (node (node v0 v0) v3) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))))) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := (e4.1).symm
  subst e5
  have e6 := e3.2
  subst e6
  have e7 := (e2.2).symm
  subst e7
  have e8 := Tr.node.inj e1.2
  have e9 := Tr.node.inj e8.1
  exact absurd (congrArg sz e9.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref102 (v0 v1 v2 v3 : Tr) : ¬ c6 (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v2) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) v3) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))))) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) v0)))) (node (node v0 v0) (node v0 v0))))) (node (node (node (node v0 v0) v3) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))))) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c6_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := (e4.1).symm
  subst e5
  have e6 := e3.2
  subst e6
  have e7 := (e2.2).symm
  subst e7
  have e8 := Tr.node.inj e1.2
  have e9 := Tr.node.inj e8.1
  exact absurd (congrArg sz e9.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref103 (v0 v1 v2 v3 : Tr) : ¬ c7 (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v2) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) v3) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))))) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) v0)))) (node (node v0 v0) (node v0 v0))))) (node (node (node (node v0 v0) v3) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))))) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, ea, eb⟩ := c7_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := (e4.1).symm
  subst e5
  have e6 := e3.2
  subst e6
  have e7 := (e2.2).symm
  subst e7
  have e8 := Tr.node.inj e1.2
  have e9 := Tr.node.inj e8.1
  have e10 := Tr.node.inj e9.1
  have e11 := e10.2
  subst e11
  have e12 := Tr.node.inj e9.2
  have e13 := Tr.node.inj e12.2
  exact absurd (congrArg sz e13.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref104 (v0 v1 v2 v3 : Tr) : ¬ c8 (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v2) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) v3) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))))) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) v0)))) (node (node v0 v0) (node v0 v0))))) (node (node (node (node v0 v0) v3) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))))) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c8_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := (e4.1).symm
  subst e5
  have e6 := e3.2
  subst e6
  have e7 := (e2.2).symm
  subst e7
  have e8 := Tr.node.inj e1.2
  have e9 := Tr.node.inj e8.1
  have e10 := Tr.node.inj e9.1
  have e11 := Tr.node.inj e10.1
  exact absurd (congrArg sz e11.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref105 (v0 v1 v2 v3 : Tr) : ¬ c9 (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v2) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) v3) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))))) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) v0)))) (node (node v0 v0) (node v0 v0))))) (node (node (node (node v0 v0) v3) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))))) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, ea, eb⟩ := c9_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := (e4.1).symm
  subst e5
  have e6 := e3.2
  subst e6
  have e7 := (e2.2).symm
  subst e7
  have e8 := Tr.node.inj e1.2
  have e9 := Tr.node.inj e8.1
  have e10 := Tr.node.inj e9.1
  have e11 := Tr.node.inj e10.1
  exact absurd (congrArg sz e11.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref106 (v0 v1 v2 v3 : Tr) : ¬ c10 (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v2) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) v3) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))))) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) v0)))) (node (node v0 v0) (node v0 v0))))) (node (node (node (node v0 v0) v3) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))))) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c10_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := (e4.1).symm
  subst e5
  have e6 := e3.2
  subst e6
  have e7 := (e2.2).symm
  subst e7
  have e8 := Tr.node.inj e1.2
  have e9 := Tr.node.inj e8.1
  have e10 := Tr.node.inj e9.1
  have e11 := e10.2
  subst e11
  have e12 := Tr.node.inj e9.2
  have e13 := Tr.node.inj e12.2
  exact absurd (congrArg sz e13.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref107 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v2) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) v3) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))))) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) v0)))) (node (node v0 v0) (node v0 v0))))) (node (node (node (node v0 v0) v3) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))))) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) v0))) (node v0 v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := e4.1
  subst e5
  have e6 := e3.2
  subst e6
  have e7 := Tr.node.inj e2.2
  have e8 := e7.2
  subst e8
  have e9 := Tr.node.inj e1.2
  have e10 := Tr.node.inj e9.1
  have e11 := Tr.node.inj e10.1
  have e12 := Tr.node.inj e11.1
  exact absurd (congrArg sz e12.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref108 (v0 v1 v2 v3 : Tr) : ¬ c2 (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v2) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) v3) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))))) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) v0)))) (node (node v0 v0) (node v0 v0))))) (node (node (node (node v0 v0) v3) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))))) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) v0))) (node v0 v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := e4.1
  subst e5
  have e6 := e3.2
  subst e6
  have e7 := Tr.node.inj e2.2
  have e8 := Tr.node.inj e7.2
  have e9 := Tr.node.inj e8.1
  have e10 := Tr.node.inj e9.1
  have e11 := e10.2
  subst e11
  have e12 := Tr.node.inj e9.2
  have e13 := e12.2
  subst e13
  have e14 := Tr.node.inj e8.2
  have e15 := Tr.node.inj e14.1
  exact absurd (congrArg sz e15.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref109 (v0 v1 v2 v3 : Tr) : ¬ c3 (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v2) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) v3) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))))) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) v0)))) (node (node v0 v0) (node v0 v0))))) (node (node (node (node v0 v0) v3) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))))) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) v0))) (node v0 v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := e4.1
  subst e5
  have e6 := e3.2
  subst e6
  have e7 := Tr.node.inj e2.2
  have e8 := Tr.node.inj e7.2
  have e9 := Tr.node.inj e8.1
  have e10 := Tr.node.inj e9.1
  have e11 := e10.2
  subst e11
  have e12 := Tr.node.inj e9.2
  have e13 := Tr.node.inj e12.2
  have e14 := Tr.node.inj e13.1
  have e15 := Tr.node.inj e14.1
  have e16 := Tr.node.inj e15.1
  exact absurd (congrArg sz e16.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref110 (v0 v1 v2 v3 : Tr) : ¬ c4 (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v2) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) v3) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))))) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) v0)))) (node (node v0 v0) (node v0 v0))))) (node (node (node (node v0 v0) v3) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))))) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) v0))) (node v0 v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := e4.1
  subst e5
  have e6 := e3.2
  subst e6
  have e7 := Tr.node.inj e2.2
  have e8 := Tr.node.inj e7.2
  have e9 := Tr.node.inj e8.1
  have e10 := Tr.node.inj e9.1
  have e11 := Tr.node.inj e10.1
  exact absurd (congrArg sz e11.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref111 (v0 v1 v2 v3 : Tr) : ¬ c5 (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v2) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) v3) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))))) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) v0)))) (node (node v0 v0) (node v0 v0))))) (node (node (node (node v0 v0) v3) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))))) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) v0))) (node v0 v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  have e7 := e3.2
  subst e7
  have e8 := Tr.node.inj e2.2
  have e9 := Tr.node.inj e8.2
  have e10 := Tr.node.inj e9.1
  have e11 := Tr.node.inj e10.1
  have e12 := e11.2
  subst e12
  have e13 := Tr.node.inj e10.2
  have e14 := Tr.node.inj e13.2
  have e15 := Tr.node.inj e14.1
  exact absurd (congrArg sz e15.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref112 (v0 v1 v2 v3 : Tr) : ¬ c6 (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v2) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) v3) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))))) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) v0)))) (node (node v0 v0) (node v0 v0))))) (node (node (node (node v0 v0) v3) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))))) (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) v0))) (node v0 v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c6_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  have e7 := e3.2
  subst e7
  have e8 := Tr.node.inj e2.2
  have e9 := Tr.node.inj e8.2
  have e10 := Tr.node.inj e9.1
  have e11 := Tr.node.inj e10.1
  have e12 := Tr.node.inj e11.1
  exact absurd (congrArg sz e12.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref113 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v2) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v3) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) v4) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) v5))) (node (node (node (node v0 v0) (node v0 v0)) v5) v0)))) v5))) (node (node (node (node v0 v0) v4) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) v5))) (node (node (node (node v0 v0) (node v0 v0)) v5) v0))))) (node (node (node (node (node v0 v0) (node v0 v0)) v3) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) v4) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) v5))) (node (node (node (node v0 v0) (node v0 v0)) v5) v0)))) v5) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := e4.1
  subst e5
  have e6 := e3.2
  subst e6
  have e7 := (e2.2).symm
  subst e7
  have e8 := Tr.node.inj e1.2
  have e9 := e8.1
  subst e9
  exact absurd (congrArg sz e8.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref114 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v2) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v3) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) v4) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) v5))) (node (node (node (node v0 v0) (node v0 v0)) v5) v0)))) v5))) (node (node (node (node v0 v0) v4) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) v5))) (node (node (node (node v0 v0) (node v0 v0)) v5) v0))))) (node (node (node (node (node v0 v0) (node v0 v0)) v3) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) v4) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) v5))) (node (node (node (node v0 v0) (node v0 v0)) v5) v0)))) v5) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := e4.1
  subst e5
  have e6 := e3.2
  subst e6
  have e7 := (e2.2).symm
  subst e7
  have e8 := e1.2
  subst e8
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref115 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c3 (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v2) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v3) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) v4) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) v5))) (node (node (node (node v0 v0) (node v0 v0)) v5) v0)))) v5))) (node (node (node (node v0 v0) v4) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) v5))) (node (node (node (node v0 v0) (node v0 v0)) v5) v0))))) (node (node (node (node (node v0 v0) (node v0 v0)) v3) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) v4) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) v5))) (node (node (node (node v0 v0) (node v0 v0)) v5) v0)))) v5) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := e4.1
  subst e5
  have e6 := e3.2
  subst e6
  have e7 := (e2.2).symm
  subst e7
  have e8 := Tr.node.inj e1.2
  have e9 := Tr.node.inj e8.1
  have e10 := Tr.node.inj e9.1
  exact absurd (congrArg sz e10.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref116 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c4 (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v2) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v3) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) v4) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) v5))) (node (node (node (node v0 v0) (node v0 v0)) v5) v0)))) v5))) (node (node (node (node v0 v0) v4) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) v5))) (node (node (node (node v0 v0) (node v0 v0)) v5) v0))))) (node (node (node (node (node v0 v0) (node v0 v0)) v3) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) v4) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) v5))) (node (node (node (node v0 v0) (node v0 v0)) v5) v0)))) v5) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := e4.1
  subst e5
  have e6 := e3.2
  subst e6
  have e7 := (e2.2).symm
  subst e7
  have e8 := Tr.node.inj e1.2
  have e9 := Tr.node.inj e8.1
  have e10 := Tr.node.inj e9.1
  exact absurd (congrArg sz e10.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref117 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c5 (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v2) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v3) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) v4) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) v5))) (node (node (node (node v0 v0) (node v0 v0)) v5) v0)))) v5))) (node (node (node (node v0 v0) v4) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) v5))) (node (node (node (node v0 v0) (node v0 v0)) v5) v0))))) (node (node (node (node (node v0 v0) (node v0 v0)) v3) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) v4) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) v5))) (node (node (node (node v0 v0) (node v0 v0)) v5) v0)))) v5) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := (e4.1).symm
  subst e5
  have e6 := e3.2
  subst e6
  have e7 := (e2.2).symm
  subst e7
  have e8 := Tr.node.inj e1.2
  have e9 := Tr.node.inj e8.1
  exact absurd (congrArg sz e9.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref118 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c6 (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v2) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v3) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) v4) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) v5))) (node (node (node (node v0 v0) (node v0 v0)) v5) v0)))) v5))) (node (node (node (node v0 v0) v4) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) v5))) (node (node (node (node v0 v0) (node v0 v0)) v5) v0))))) (node (node (node (node (node v0 v0) (node v0 v0)) v3) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) v4) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) v5))) (node (node (node (node v0 v0) (node v0 v0)) v5) v0)))) v5) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c6_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := (e4.1).symm
  subst e5
  have e6 := e3.2
  subst e6
  have e7 := (e2.2).symm
  subst e7
  have e8 := Tr.node.inj e1.2
  have e9 := Tr.node.inj e8.1
  exact absurd (congrArg sz e9.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref119 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c7 (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v2) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v3) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) v4) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) v5))) (node (node (node (node v0 v0) (node v0 v0)) v5) v0)))) v5))) (node (node (node (node v0 v0) v4) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) v5))) (node (node (node (node v0 v0) (node v0 v0)) v5) v0))))) (node (node (node (node (node v0 v0) (node v0 v0)) v3) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) v4) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) v5))) (node (node (node (node v0 v0) (node v0 v0)) v5) v0)))) v5) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, ea, eb⟩ := c7_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := (e4.1).symm
  subst e5
  have e6 := e3.2
  subst e6
  have e7 := (e2.2).symm
  subst e7
  have e8 := Tr.node.inj e1.2
  have e9 := Tr.node.inj e8.1
  have e10 := Tr.node.inj e9.1
  have e11 := e10.2
  subst e11
  have e12 := Tr.node.inj e9.2
  have e13 := Tr.node.inj e12.2
  exact absurd (congrArg sz e13.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref120 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c8 (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v2) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v3) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) v4) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) v5))) (node (node (node (node v0 v0) (node v0 v0)) v5) v0)))) v5))) (node (node (node (node v0 v0) v4) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) v5))) (node (node (node (node v0 v0) (node v0 v0)) v5) v0))))) (node (node (node (node (node v0 v0) (node v0 v0)) v3) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) v4) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) v5))) (node (node (node (node v0 v0) (node v0 v0)) v5) v0)))) v5) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c8_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := (e4.1).symm
  subst e5
  have e6 := e3.2
  subst e6
  have e7 := (e2.2).symm
  subst e7
  have e8 := Tr.node.inj e1.2
  have e9 := Tr.node.inj e8.1
  have e10 := Tr.node.inj e9.1
  have e11 := Tr.node.inj e10.1
  exact absurd (congrArg sz e11.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref121 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c9 (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v2) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v3) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) v4) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) v5))) (node (node (node (node v0 v0) (node v0 v0)) v5) v0)))) v5))) (node (node (node (node v0 v0) v4) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) v5))) (node (node (node (node v0 v0) (node v0 v0)) v5) v0))))) (node (node (node (node (node v0 v0) (node v0 v0)) v3) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) v4) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) v5))) (node (node (node (node v0 v0) (node v0 v0)) v5) v0)))) v5) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, ea, eb⟩ := c9_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := (e4.1).symm
  subst e5
  have e6 := e3.2
  subst e6
  have e7 := (e2.2).symm
  subst e7
  have e8 := Tr.node.inj e1.2
  have e9 := Tr.node.inj e8.1
  have e10 := Tr.node.inj e9.1
  have e11 := Tr.node.inj e10.1
  exact absurd (congrArg sz e11.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref122 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c10 (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v2) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v3) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) v4) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) v5))) (node (node (node (node v0 v0) (node v0 v0)) v5) v0)))) v5))) (node (node (node (node v0 v0) v4) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) v5))) (node (node (node (node v0 v0) (node v0 v0)) v5) v0))))) (node (node (node (node (node v0 v0) (node v0 v0)) v3) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) v4) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) v5))) (node (node (node (node v0 v0) (node v0 v0)) v5) v0)))) v5) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c10_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := (e4.1).symm
  subst e5
  have e6 := e3.2
  subst e6
  have e7 := (e2.2).symm
  subst e7
  have e8 := Tr.node.inj e1.2
  have e9 := Tr.node.inj e8.1
  have e10 := Tr.node.inj e9.1
  have e11 := e10.2
  subst e11
  have e12 := Tr.node.inj e9.2
  have e13 := Tr.node.inj e12.2
  exact absurd (congrArg sz e13.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref123 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v2) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v3) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) v4) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) v5))) (node (node (node (node v0 v0) (node v0 v0)) v5) v0)))) v5))) (node (node (node (node v0 v0) v4) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) v5))) (node (node (node (node v0 v0) (node v0 v0)) v5) v0))))) (node (node (node (node (node v0 v0) (node v0 v0)) v3) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) v4) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) v5))) (node (node (node (node v0 v0) (node v0 v0)) v5) v0)))) v5)) (node v0 v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := e4.1
  subst e5
  have e6 := e3.2
  subst e6
  have e7 := Tr.node.inj e2.2
  have e8 := e7.2
  subst e8
  have e9 := Tr.node.inj e1.2
  have e10 := Tr.node.inj e9.1
  have e11 := Tr.node.inj e10.1
  have e12 := Tr.node.inj e11.1
  have e13 := Tr.node.inj e12.1
  exact absurd (congrArg sz e13.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref124 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v2) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v3) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) v4) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) v5))) (node (node (node (node v0 v0) (node v0 v0)) v5) v0)))) v5))) (node (node (node (node v0 v0) v4) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) v5))) (node (node (node (node v0 v0) (node v0 v0)) v5) v0))))) (node (node (node (node (node v0 v0) (node v0 v0)) v3) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) v4) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) v5))) (node (node (node (node v0 v0) (node v0 v0)) v5) v0)))) v5)) (node v0 v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := e4.1
  subst e5
  have e6 := e3.2
  subst e6
  have e7 := Tr.node.inj e2.2
  have e8 := Tr.node.inj e7.2
  have e9 := Tr.node.inj e8.1
  have e10 := Tr.node.inj e9.1
  have e11 := e10.2
  subst e11
  have e12 := Tr.node.inj e9.2
  have e13 := e12.2
  subst e13
  have e14 := Tr.node.inj e8.2
  have e15 := Tr.node.inj e14.1
  have e16 := Tr.node.inj e15.1
  have e17 := Tr.node.inj e16.1
  exact absurd (congrArg sz e17.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref125 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v2) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) v3) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v4) (node (node (node v0 v0) (node v0 v0)) v0)) (node v0 (node v0 v0)))))) (node (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v4) (node (node (node v0 v0) (node v0 v0)) v0)) (node v0 (node v0 v0)))) v0)))) (node (node (node (node (node v0 v0) (node v0 v0)) v4) (node (node (node v0 v0) (node v0 v0)) v0)) (node v0 (node v0 v0)))))) (node (node (node (node v0 v0) v3) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v4) (node (node (node v0 v0) (node v0 v0)) v0)) (node v0 (node v0 v0)))))) (node (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v4) (node (node (node v0 v0) (node v0 v0)) v0)) (node v0 (node v0 v0)))) v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := e4.1
  subst e5
  have e6 := e3.2
  subst e6
  have e7 := (e2.2).symm
  subst e7
  have e8 := Tr.node.inj e1.2
  have e9 := e8.1
  subst e9
  exact absurd (congrArg sz e8.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref126 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v2) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) v3) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v4) (node (node (node v0 v0) (node v0 v0)) v0)) (node v0 (node v0 v0)))))) (node (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v4) (node (node (node v0 v0) (node v0 v0)) v0)) (node v0 (node v0 v0)))) v0)))) (node (node (node (node (node v0 v0) (node v0 v0)) v4) (node (node (node v0 v0) (node v0 v0)) v0)) (node v0 (node v0 v0)))))) (node (node (node (node v0 v0) v3) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v4) (node (node (node v0 v0) (node v0 v0)) v0)) (node v0 (node v0 v0)))))) (node (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v4) (node (node (node v0 v0) (node v0 v0)) v0)) (node v0 (node v0 v0)))) v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := e4.1
  subst e5
  have e6 := e3.2
  subst e6
  have e7 := (e2.2).symm
  subst e7
  have e8 := e1.2
  subst e8
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref127 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v2) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) v3) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v4) (node (node (node v0 v0) (node v0 v0)) v0)) (node v0 (node v0 v0)))))) (node (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v4) (node (node (node v0 v0) (node v0 v0)) v0)) (node v0 (node v0 v0)))) v0)))) (node (node (node (node (node v0 v0) (node v0 v0)) v4) (node (node (node v0 v0) (node v0 v0)) v0)) (node v0 (node v0 v0)))))) (node (node (node (node v0 v0) v3) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v4) (node (node (node v0 v0) (node v0 v0)) v0)) (node v0 (node v0 v0)))))) (node (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v4) (node (node (node v0 v0) (node v0 v0)) v0)) (node v0 (node v0 v0)))) v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := e4.1
  subst e5
  have e6 := e3.2
  subst e6
  have e7 := (e2.2).symm
  subst e7
  have e8 := Tr.node.inj e1.2
  have e9 := Tr.node.inj e8.1
  have e10 := Tr.node.inj e9.1
  exact absurd (congrArg sz e10.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref128 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v2) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) v3) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v4) (node (node (node v0 v0) (node v0 v0)) v0)) (node v0 (node v0 v0)))))) (node (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v4) (node (node (node v0 v0) (node v0 v0)) v0)) (node v0 (node v0 v0)))) v0)))) (node (node (node (node (node v0 v0) (node v0 v0)) v4) (node (node (node v0 v0) (node v0 v0)) v0)) (node v0 (node v0 v0)))))) (node (node (node (node v0 v0) v3) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v4) (node (node (node v0 v0) (node v0 v0)) v0)) (node v0 (node v0 v0)))))) (node (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v4) (node (node (node v0 v0) (node v0 v0)) v0)) (node v0 (node v0 v0)))) v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := e4.1
  subst e5
  have e6 := e3.2
  subst e6
  have e7 := (e2.2).symm
  subst e7
  have e8 := Tr.node.inj e1.2
  have e9 := Tr.node.inj e8.1
  have e10 := Tr.node.inj e9.1
  exact absurd (congrArg sz e10.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref129 (v0 v1 v2 v3 v4 : Tr) : ¬ c5 (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v2) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) v3) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v4) (node (node (node v0 v0) (node v0 v0)) v0)) (node v0 (node v0 v0)))))) (node (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v4) (node (node (node v0 v0) (node v0 v0)) v0)) (node v0 (node v0 v0)))) v0)))) (node (node (node (node (node v0 v0) (node v0 v0)) v4) (node (node (node v0 v0) (node v0 v0)) v0)) (node v0 (node v0 v0)))))) (node (node (node (node v0 v0) v3) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v4) (node (node (node v0 v0) (node v0 v0)) v0)) (node v0 (node v0 v0)))))) (node (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v4) (node (node (node v0 v0) (node v0 v0)) v0)) (node v0 (node v0 v0)))) v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := (e4.1).symm
  subst e5
  have e6 := e3.2
  subst e6
  have e7 := (e2.2).symm
  subst e7
  have e8 := Tr.node.inj e1.2
  have e9 := Tr.node.inj e8.1
  exact absurd (congrArg sz e9.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref130 (v0 v1 v2 v3 v4 : Tr) : ¬ c6 (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v2) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) v3) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v4) (node (node (node v0 v0) (node v0 v0)) v0)) (node v0 (node v0 v0)))))) (node (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v4) (node (node (node v0 v0) (node v0 v0)) v0)) (node v0 (node v0 v0)))) v0)))) (node (node (node (node (node v0 v0) (node v0 v0)) v4) (node (node (node v0 v0) (node v0 v0)) v0)) (node v0 (node v0 v0)))))) (node (node (node (node v0 v0) v3) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v4) (node (node (node v0 v0) (node v0 v0)) v0)) (node v0 (node v0 v0)))))) (node (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v4) (node (node (node v0 v0) (node v0 v0)) v0)) (node v0 (node v0 v0)))) v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c6_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := (e4.1).symm
  subst e5
  have e6 := e3.2
  subst e6
  have e7 := (e2.2).symm
  subst e7
  have e8 := Tr.node.inj e1.2
  have e9 := Tr.node.inj e8.1
  exact absurd (congrArg sz e9.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref131 (v0 v1 v2 v3 v4 : Tr) : ¬ c7 (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v2) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) v3) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v4) (node (node (node v0 v0) (node v0 v0)) v0)) (node v0 (node v0 v0)))))) (node (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v4) (node (node (node v0 v0) (node v0 v0)) v0)) (node v0 (node v0 v0)))) v0)))) (node (node (node (node (node v0 v0) (node v0 v0)) v4) (node (node (node v0 v0) (node v0 v0)) v0)) (node v0 (node v0 v0)))))) (node (node (node (node v0 v0) v3) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v4) (node (node (node v0 v0) (node v0 v0)) v0)) (node v0 (node v0 v0)))))) (node (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v4) (node (node (node v0 v0) (node v0 v0)) v0)) (node v0 (node v0 v0)))) v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, ea, eb⟩ := c7_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := (e4.1).symm
  subst e5
  have e6 := e3.2
  subst e6
  have e7 := (e2.2).symm
  subst e7
  have e8 := Tr.node.inj e1.2
  have e9 := Tr.node.inj e8.1
  have e10 := Tr.node.inj e9.1
  have e11 := e10.2
  subst e11
  have e12 := Tr.node.inj e9.2
  have e13 := Tr.node.inj e12.2
  exact absurd (congrArg sz e13.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref132 (v0 v1 v2 v3 v4 : Tr) : ¬ c8 (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v2) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) v3) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v4) (node (node (node v0 v0) (node v0 v0)) v0)) (node v0 (node v0 v0)))))) (node (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v4) (node (node (node v0 v0) (node v0 v0)) v0)) (node v0 (node v0 v0)))) v0)))) (node (node (node (node (node v0 v0) (node v0 v0)) v4) (node (node (node v0 v0) (node v0 v0)) v0)) (node v0 (node v0 v0)))))) (node (node (node (node v0 v0) v3) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v4) (node (node (node v0 v0) (node v0 v0)) v0)) (node v0 (node v0 v0)))))) (node (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v4) (node (node (node v0 v0) (node v0 v0)) v0)) (node v0 (node v0 v0)))) v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c8_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := (e4.1).symm
  subst e5
  have e6 := e3.2
  subst e6
  have e7 := (e2.2).symm
  subst e7
  have e8 := Tr.node.inj e1.2
  have e9 := Tr.node.inj e8.1
  have e10 := Tr.node.inj e9.1
  have e11 := Tr.node.inj e10.1
  exact absurd (congrArg sz e11.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref133 (v0 v1 v2 v3 v4 : Tr) : ¬ c9 (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v2) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) v3) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v4) (node (node (node v0 v0) (node v0 v0)) v0)) (node v0 (node v0 v0)))))) (node (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v4) (node (node (node v0 v0) (node v0 v0)) v0)) (node v0 (node v0 v0)))) v0)))) (node (node (node (node (node v0 v0) (node v0 v0)) v4) (node (node (node v0 v0) (node v0 v0)) v0)) (node v0 (node v0 v0)))))) (node (node (node (node v0 v0) v3) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v4) (node (node (node v0 v0) (node v0 v0)) v0)) (node v0 (node v0 v0)))))) (node (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v4) (node (node (node v0 v0) (node v0 v0)) v0)) (node v0 (node v0 v0)))) v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, ea, eb⟩ := c9_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := (e4.1).symm
  subst e5
  have e6 := e3.2
  subst e6
  have e7 := (e2.2).symm
  subst e7
  have e8 := Tr.node.inj e1.2
  have e9 := Tr.node.inj e8.1
  have e10 := Tr.node.inj e9.1
  have e11 := Tr.node.inj e10.1
  exact absurd (congrArg sz e11.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref134 (v0 v1 v2 v3 v4 : Tr) : ¬ c10 (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v2) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) v3) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v4) (node (node (node v0 v0) (node v0 v0)) v0)) (node v0 (node v0 v0)))))) (node (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v4) (node (node (node v0 v0) (node v0 v0)) v0)) (node v0 (node v0 v0)))) v0)))) (node (node (node (node (node v0 v0) (node v0 v0)) v4) (node (node (node v0 v0) (node v0 v0)) v0)) (node v0 (node v0 v0)))))) (node (node (node (node v0 v0) v3) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v4) (node (node (node v0 v0) (node v0 v0)) v0)) (node v0 (node v0 v0)))))) (node (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v4) (node (node (node v0 v0) (node v0 v0)) v0)) (node v0 (node v0 v0)))) v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c10_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := (e4.1).symm
  subst e5
  have e6 := e3.2
  subst e6
  have e7 := (e2.2).symm
  subst e7
  have e8 := Tr.node.inj e1.2
  have e9 := Tr.node.inj e8.1
  have e10 := Tr.node.inj e9.1
  have e11 := e10.2
  subst e11
  have e12 := Tr.node.inj e9.2
  have e13 := Tr.node.inj e12.2
  exact absurd (congrArg sz e13.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref135 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v2) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) v3) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v4) (node (node (node v0 v0) (node v0 v0)) v0)) (node v0 (node v0 v0)))))) (node (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v4) (node (node (node v0 v0) (node v0 v0)) v0)) (node v0 (node v0 v0)))) v0)))) (node (node (node (node (node v0 v0) (node v0 v0)) v4) (node (node (node v0 v0) (node v0 v0)) v0)) (node v0 (node v0 v0)))))) (node (node (node (node v0 v0) v3) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v4) (node (node (node v0 v0) (node v0 v0)) v0)) (node v0 (node v0 v0)))))) (node (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v4) (node (node (node v0 v0) (node v0 v0)) v0)) (node v0 (node v0 v0)))) v0))) (node v0 v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := e4.1
  subst e5
  have e6 := e3.2
  subst e6
  have e7 := Tr.node.inj e2.2
  have e8 := e7.2
  subst e8
  have e9 := Tr.node.inj e1.2
  have e10 := Tr.node.inj e9.1
  have e11 := Tr.node.inj e10.1
  have e12 := Tr.node.inj e11.1
  exact absurd (congrArg sz e12.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref136 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v2) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) v3) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v4) (node (node (node v0 v0) (node v0 v0)) v0)) (node v0 (node v0 v0)))))) (node (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v4) (node (node (node v0 v0) (node v0 v0)) v0)) (node v0 (node v0 v0)))) v0)))) (node (node (node (node (node v0 v0) (node v0 v0)) v4) (node (node (node v0 v0) (node v0 v0)) v0)) (node v0 (node v0 v0)))))) (node (node (node (node v0 v0) v3) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v4) (node (node (node v0 v0) (node v0 v0)) v0)) (node v0 (node v0 v0)))))) (node (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v4) (node (node (node v0 v0) (node v0 v0)) v0)) (node v0 (node v0 v0)))) v0))) (node v0 v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := e4.1
  subst e5
  have e6 := e3.2
  subst e6
  have e7 := Tr.node.inj e2.2
  have e8 := Tr.node.inj e7.2
  have e9 := Tr.node.inj e8.1
  have e10 := Tr.node.inj e9.1
  have e11 := e10.2
  subst e11
  have e12 := Tr.node.inj e9.2
  have e13 := e12.2
  subst e13
  have e14 := Tr.node.inj e8.2
  have e15 := Tr.node.inj e14.1
  have e16 := Tr.node.inj e15.1
  have e17 := Tr.node.inj e16.1
  have e18 := e17.2
  subst e18
  exact absurd (congrArg sz e16.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.tl (Psub.tl (Psub.r _ _)))))))

theorem ref137 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v2) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) v3) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v4) (node (node (node v0 v0) (node v0 v0)) v0)) (node v0 (node v0 v0)))))) (node (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v4) (node (node (node v0 v0) (node v0 v0)) v0)) (node v0 (node v0 v0)))) v0)))) (node (node (node (node (node v0 v0) (node v0 v0)) v4) (node (node (node v0 v0) (node v0 v0)) v0)) (node v0 (node v0 v0)))))) (node (node (node (node v0 v0) v3) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v4) (node (node (node v0 v0) (node v0 v0)) v0)) (node v0 (node v0 v0)))))) (node (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v4) (node (node (node v0 v0) (node v0 v0)) v0)) (node v0 (node v0 v0)))) v0))) (node v0 v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := e4.1
  subst e5
  have e6 := e3.2
  subst e6
  have e7 := Tr.node.inj e2.2
  have e8 := Tr.node.inj e7.2
  have e9 := Tr.node.inj e8.1
  have e10 := Tr.node.inj e9.1
  have e11 := e10.2
  subst e11
  have e12 := Tr.node.inj e9.2
  have e13 := Tr.node.inj e12.2
  have e14 := Tr.node.inj e13.1
  have e15 := Tr.node.inj e14.1
  have e16 := Tr.node.inj e15.1
  exact absurd (congrArg sz e16.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref138 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v2) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) v3) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v4) (node (node (node v0 v0) (node v0 v0)) v0)) (node v0 (node v0 v0)))))) (node (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v4) (node (node (node v0 v0) (node v0 v0)) v0)) (node v0 (node v0 v0)))) v0)))) (node (node (node (node (node v0 v0) (node v0 v0)) v4) (node (node (node v0 v0) (node v0 v0)) v0)) (node v0 (node v0 v0)))))) (node (node (node (node v0 v0) v3) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v4) (node (node (node v0 v0) (node v0 v0)) v0)) (node v0 (node v0 v0)))))) (node (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v4) (node (node (node v0 v0) (node v0 v0)) v0)) (node v0 (node v0 v0)))) v0))) (node v0 v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := e4.1
  subst e5
  have e6 := e3.2
  subst e6
  have e7 := Tr.node.inj e2.2
  have e8 := Tr.node.inj e7.2
  have e9 := Tr.node.inj e8.1
  have e10 := Tr.node.inj e9.1
  have e11 := Tr.node.inj e10.1
  exact absurd (congrArg sz e11.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref139 (v0 v1 v2 v3 v4 : Tr) : ¬ c5 (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v2) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) v3) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v4) (node (node (node v0 v0) (node v0 v0)) v0)) (node v0 (node v0 v0)))))) (node (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v4) (node (node (node v0 v0) (node v0 v0)) v0)) (node v0 (node v0 v0)))) v0)))) (node (node (node (node (node v0 v0) (node v0 v0)) v4) (node (node (node v0 v0) (node v0 v0)) v0)) (node v0 (node v0 v0)))))) (node (node (node (node v0 v0) v3) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v4) (node (node (node v0 v0) (node v0 v0)) v0)) (node v0 (node v0 v0)))))) (node (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v4) (node (node (node v0 v0) (node v0 v0)) v0)) (node v0 (node v0 v0)))) v0))) (node v0 v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  have e7 := e3.2
  subst e7
  have e8 := Tr.node.inj e2.2
  have e9 := Tr.node.inj e8.2
  have e10 := Tr.node.inj e9.1
  have e11 := Tr.node.inj e10.1
  have e12 := e11.2
  subst e12
  have e13 := Tr.node.inj e10.2
  have e14 := Tr.node.inj e13.2
  have e15 := Tr.node.inj e14.1
  exact absurd (congrArg sz e15.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref140 (v0 v1 v2 v3 v4 : Tr) : ¬ c6 (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v2) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) v3) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v4) (node (node (node v0 v0) (node v0 v0)) v0)) (node v0 (node v0 v0)))))) (node (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v4) (node (node (node v0 v0) (node v0 v0)) v0)) (node v0 (node v0 v0)))) v0)))) (node (node (node (node (node v0 v0) (node v0 v0)) v4) (node (node (node v0 v0) (node v0 v0)) v0)) (node v0 (node v0 v0)))))) (node (node (node (node v0 v0) v3) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v4) (node (node (node v0 v0) (node v0 v0)) v0)) (node v0 (node v0 v0)))))) (node (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v4) (node (node (node v0 v0) (node v0 v0)) v0)) (node v0 (node v0 v0)))) v0))) (node v0 v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c6_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  have e7 := e3.2
  subst e7
  have e8 := Tr.node.inj e2.2
  have e9 := Tr.node.inj e8.2
  have e10 := Tr.node.inj e9.1
  have e11 := Tr.node.inj e10.1
  have e12 := Tr.node.inj e11.1
  exact absurd (congrArg sz e12.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref141 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v2) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) v3) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v4) (node (node (node v0 v0) (node v0 v0)) v0)) v5)))) (node (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v4) (node (node (node v0 v0) (node v0 v0)) v0)) v5)) v0)))) (node (node (node (node (node v0 v0) (node v0 v0)) v4) (node (node (node v0 v0) (node v0 v0)) v0)) v5)))) (node (node (node (node v0 v0) v3) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v4) (node (node (node v0 v0) (node v0 v0)) v0)) v5)))) (node (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v4) (node (node (node v0 v0) (node v0 v0)) v0)) v5)) v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := e4.1
  subst e5
  have e6 := e3.2
  subst e6
  have e7 := (e2.2).symm
  subst e7
  have e8 := Tr.node.inj e1.2
  have e9 := e8.1
  subst e9
  exact absurd (congrArg sz e8.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref142 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v2) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) v3) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v4) (node (node (node v0 v0) (node v0 v0)) v0)) v5)))) (node (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v4) (node (node (node v0 v0) (node v0 v0)) v0)) v5)) v0)))) (node (node (node (node (node v0 v0) (node v0 v0)) v4) (node (node (node v0 v0) (node v0 v0)) v0)) v5)))) (node (node (node (node v0 v0) v3) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v4) (node (node (node v0 v0) (node v0 v0)) v0)) v5)))) (node (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v4) (node (node (node v0 v0) (node v0 v0)) v0)) v5)) v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := e4.1
  subst e5
  have e6 := e3.2
  subst e6
  have e7 := (e2.2).symm
  subst e7
  have e8 := e1.2
  subst e8
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref143 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c3 (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v2) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) v3) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v4) (node (node (node v0 v0) (node v0 v0)) v0)) v5)))) (node (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v4) (node (node (node v0 v0) (node v0 v0)) v0)) v5)) v0)))) (node (node (node (node (node v0 v0) (node v0 v0)) v4) (node (node (node v0 v0) (node v0 v0)) v0)) v5)))) (node (node (node (node v0 v0) v3) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v4) (node (node (node v0 v0) (node v0 v0)) v0)) v5)))) (node (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v4) (node (node (node v0 v0) (node v0 v0)) v0)) v5)) v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := e4.1
  subst e5
  have e6 := e3.2
  subst e6
  have e7 := (e2.2).symm
  subst e7
  have e8 := Tr.node.inj e1.2
  have e9 := Tr.node.inj e8.1
  have e10 := Tr.node.inj e9.1
  exact absurd (congrArg sz e10.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref144 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c4 (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v2) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) v3) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v4) (node (node (node v0 v0) (node v0 v0)) v0)) v5)))) (node (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v4) (node (node (node v0 v0) (node v0 v0)) v0)) v5)) v0)))) (node (node (node (node (node v0 v0) (node v0 v0)) v4) (node (node (node v0 v0) (node v0 v0)) v0)) v5)))) (node (node (node (node v0 v0) v3) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v4) (node (node (node v0 v0) (node v0 v0)) v0)) v5)))) (node (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v4) (node (node (node v0 v0) (node v0 v0)) v0)) v5)) v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := e4.1
  subst e5
  have e6 := e3.2
  subst e6
  have e7 := (e2.2).symm
  subst e7
  have e8 := Tr.node.inj e1.2
  have e9 := Tr.node.inj e8.1
  have e10 := Tr.node.inj e9.1
  exact absurd (congrArg sz e10.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref145 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c5 (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v2) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) v3) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v4) (node (node (node v0 v0) (node v0 v0)) v0)) v5)))) (node (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v4) (node (node (node v0 v0) (node v0 v0)) v0)) v5)) v0)))) (node (node (node (node (node v0 v0) (node v0 v0)) v4) (node (node (node v0 v0) (node v0 v0)) v0)) v5)))) (node (node (node (node v0 v0) v3) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v4) (node (node (node v0 v0) (node v0 v0)) v0)) v5)))) (node (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v4) (node (node (node v0 v0) (node v0 v0)) v0)) v5)) v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := (e4.1).symm
  subst e5
  have e6 := e3.2
  subst e6
  have e7 := (e2.2).symm
  subst e7
  have e8 := Tr.node.inj e1.2
  have e9 := Tr.node.inj e8.1
  exact absurd (congrArg sz e9.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref146 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c6 (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v2) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) v3) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v4) (node (node (node v0 v0) (node v0 v0)) v0)) v5)))) (node (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v4) (node (node (node v0 v0) (node v0 v0)) v0)) v5)) v0)))) (node (node (node (node (node v0 v0) (node v0 v0)) v4) (node (node (node v0 v0) (node v0 v0)) v0)) v5)))) (node (node (node (node v0 v0) v3) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v4) (node (node (node v0 v0) (node v0 v0)) v0)) v5)))) (node (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v4) (node (node (node v0 v0) (node v0 v0)) v0)) v5)) v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c6_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := (e4.1).symm
  subst e5
  have e6 := e3.2
  subst e6
  have e7 := (e2.2).symm
  subst e7
  have e8 := Tr.node.inj e1.2
  have e9 := Tr.node.inj e8.1
  exact absurd (congrArg sz e9.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref147 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c7 (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v2) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) v3) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v4) (node (node (node v0 v0) (node v0 v0)) v0)) v5)))) (node (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v4) (node (node (node v0 v0) (node v0 v0)) v0)) v5)) v0)))) (node (node (node (node (node v0 v0) (node v0 v0)) v4) (node (node (node v0 v0) (node v0 v0)) v0)) v5)))) (node (node (node (node v0 v0) v3) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v4) (node (node (node v0 v0) (node v0 v0)) v0)) v5)))) (node (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v4) (node (node (node v0 v0) (node v0 v0)) v0)) v5)) v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, ea, eb⟩ := c7_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := (e4.1).symm
  subst e5
  have e6 := e3.2
  subst e6
  have e7 := (e2.2).symm
  subst e7
  have e8 := Tr.node.inj e1.2
  have e9 := Tr.node.inj e8.1
  have e10 := Tr.node.inj e9.1
  have e11 := e10.2
  subst e11
  have e12 := Tr.node.inj e9.2
  have e13 := Tr.node.inj e12.2
  exact absurd (congrArg sz e13.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref148 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c8 (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v2) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) v3) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v4) (node (node (node v0 v0) (node v0 v0)) v0)) v5)))) (node (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v4) (node (node (node v0 v0) (node v0 v0)) v0)) v5)) v0)))) (node (node (node (node (node v0 v0) (node v0 v0)) v4) (node (node (node v0 v0) (node v0 v0)) v0)) v5)))) (node (node (node (node v0 v0) v3) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v4) (node (node (node v0 v0) (node v0 v0)) v0)) v5)))) (node (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v4) (node (node (node v0 v0) (node v0 v0)) v0)) v5)) v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c8_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := (e4.1).symm
  subst e5
  have e6 := e3.2
  subst e6
  have e7 := (e2.2).symm
  subst e7
  have e8 := Tr.node.inj e1.2
  have e9 := Tr.node.inj e8.1
  have e10 := Tr.node.inj e9.1
  have e11 := Tr.node.inj e10.1
  exact absurd (congrArg sz e11.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref149 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c9 (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v2) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) v3) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v4) (node (node (node v0 v0) (node v0 v0)) v0)) v5)))) (node (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v4) (node (node (node v0 v0) (node v0 v0)) v0)) v5)) v0)))) (node (node (node (node (node v0 v0) (node v0 v0)) v4) (node (node (node v0 v0) (node v0 v0)) v0)) v5)))) (node (node (node (node v0 v0) v3) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v4) (node (node (node v0 v0) (node v0 v0)) v0)) v5)))) (node (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v4) (node (node (node v0 v0) (node v0 v0)) v0)) v5)) v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, ea, eb⟩ := c9_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := (e4.1).symm
  subst e5
  have e6 := e3.2
  subst e6
  have e7 := (e2.2).symm
  subst e7
  have e8 := Tr.node.inj e1.2
  have e9 := Tr.node.inj e8.1
  have e10 := Tr.node.inj e9.1
  have e11 := Tr.node.inj e10.1
  exact absurd (congrArg sz e11.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref150 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c10 (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v2) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) v3) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v4) (node (node (node v0 v0) (node v0 v0)) v0)) v5)))) (node (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v4) (node (node (node v0 v0) (node v0 v0)) v0)) v5)) v0)))) (node (node (node (node (node v0 v0) (node v0 v0)) v4) (node (node (node v0 v0) (node v0 v0)) v0)) v5)))) (node (node (node (node v0 v0) v3) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v4) (node (node (node v0 v0) (node v0 v0)) v0)) v5)))) (node (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v4) (node (node (node v0 v0) (node v0 v0)) v0)) v5)) v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c10_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := (e4.1).symm
  subst e5
  have e6 := e3.2
  subst e6
  have e7 := (e2.2).symm
  subst e7
  have e8 := Tr.node.inj e1.2
  have e9 := Tr.node.inj e8.1
  have e10 := Tr.node.inj e9.1
  have e11 := e10.2
  subst e11
  have e12 := Tr.node.inj e9.2
  have e13 := Tr.node.inj e12.2
  exact absurd (congrArg sz e13.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref151 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v2) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) v3) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v4) (node (node (node v0 v0) (node v0 v0)) v0)) v5)))) (node (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v4) (node (node (node v0 v0) (node v0 v0)) v0)) v5)) v0)))) (node (node (node (node (node v0 v0) (node v0 v0)) v4) (node (node (node v0 v0) (node v0 v0)) v0)) v5)))) (node (node (node (node v0 v0) v3) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v4) (node (node (node v0 v0) (node v0 v0)) v0)) v5)))) (node (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v4) (node (node (node v0 v0) (node v0 v0)) v0)) v5)) v0))) (node v0 v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := e4.1
  subst e5
  have e6 := e3.2
  subst e6
  have e7 := Tr.node.inj e2.2
  have e8 := e7.2
  subst e8
  have e9 := Tr.node.inj e1.2
  have e10 := Tr.node.inj e9.1
  have e11 := Tr.node.inj e10.1
  have e12 := Tr.node.inj e11.1
  exact absurd (congrArg sz e12.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref152 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v2) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) v3) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v4) (node (node (node v0 v0) (node v0 v0)) v0)) v5)))) (node (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v4) (node (node (node v0 v0) (node v0 v0)) v0)) v5)) v0)))) (node (node (node (node (node v0 v0) (node v0 v0)) v4) (node (node (node v0 v0) (node v0 v0)) v0)) v5)))) (node (node (node (node v0 v0) v3) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v4) (node (node (node v0 v0) (node v0 v0)) v0)) v5)))) (node (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v4) (node (node (node v0 v0) (node v0 v0)) v0)) v5)) v0))) (node v0 v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := e4.1
  subst e5
  have e6 := e3.2
  subst e6
  have e7 := Tr.node.inj e2.2
  have e8 := Tr.node.inj e7.2
  have e9 := Tr.node.inj e8.1
  have e10 := Tr.node.inj e9.1
  have e11 := e10.2
  subst e11
  have e12 := Tr.node.inj e9.2
  have e13 := e12.2
  subst e13
  have e14 := Tr.node.inj e8.2
  have e15 := Tr.node.inj e14.1
  have e16 := Tr.node.inj e15.1
  have e17 := Tr.node.inj e16.1
  have e18 := e17.2
  subst e18
  exact absurd (congrArg sz e16.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.tl (Psub.tl (Psub.r _ _)))))))

theorem ref153 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c3 (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v2) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) v3) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v4) (node (node (node v0 v0) (node v0 v0)) v0)) v5)))) (node (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v4) (node (node (node v0 v0) (node v0 v0)) v0)) v5)) v0)))) (node (node (node (node (node v0 v0) (node v0 v0)) v4) (node (node (node v0 v0) (node v0 v0)) v0)) v5)))) (node (node (node (node v0 v0) v3) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v4) (node (node (node v0 v0) (node v0 v0)) v0)) v5)))) (node (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v4) (node (node (node v0 v0) (node v0 v0)) v0)) v5)) v0))) (node v0 v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := e4.1
  subst e5
  have e6 := e3.2
  subst e6
  have e7 := Tr.node.inj e2.2
  have e8 := Tr.node.inj e7.2
  have e9 := Tr.node.inj e8.1
  have e10 := Tr.node.inj e9.1
  have e11 := e10.2
  subst e11
  have e12 := Tr.node.inj e9.2
  have e13 := Tr.node.inj e12.2
  have e14 := Tr.node.inj e13.1
  have e15 := Tr.node.inj e14.1
  have e16 := Tr.node.inj e15.1
  exact absurd (congrArg sz e16.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref154 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c4 (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v2) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) v3) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v4) (node (node (node v0 v0) (node v0 v0)) v0)) v5)))) (node (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v4) (node (node (node v0 v0) (node v0 v0)) v0)) v5)) v0)))) (node (node (node (node (node v0 v0) (node v0 v0)) v4) (node (node (node v0 v0) (node v0 v0)) v0)) v5)))) (node (node (node (node v0 v0) v3) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v4) (node (node (node v0 v0) (node v0 v0)) v0)) v5)))) (node (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v4) (node (node (node v0 v0) (node v0 v0)) v0)) v5)) v0))) (node v0 v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := e4.1
  subst e5
  have e6 := e3.2
  subst e6
  have e7 := Tr.node.inj e2.2
  have e8 := Tr.node.inj e7.2
  have e9 := Tr.node.inj e8.1
  have e10 := Tr.node.inj e9.1
  have e11 := Tr.node.inj e10.1
  exact absurd (congrArg sz e11.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref155 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c5 (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v2) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) v3) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v4) (node (node (node v0 v0) (node v0 v0)) v0)) v5)))) (node (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v4) (node (node (node v0 v0) (node v0 v0)) v0)) v5)) v0)))) (node (node (node (node (node v0 v0) (node v0 v0)) v4) (node (node (node v0 v0) (node v0 v0)) v0)) v5)))) (node (node (node (node v0 v0) v3) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v4) (node (node (node v0 v0) (node v0 v0)) v0)) v5)))) (node (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v4) (node (node (node v0 v0) (node v0 v0)) v0)) v5)) v0))) (node v0 v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  have e7 := e3.2
  subst e7
  have e8 := Tr.node.inj e2.2
  have e9 := Tr.node.inj e8.2
  have e10 := Tr.node.inj e9.1
  have e11 := Tr.node.inj e10.1
  have e12 := e11.2
  subst e12
  have e13 := Tr.node.inj e10.2
  have e14 := Tr.node.inj e13.2
  have e15 := Tr.node.inj e14.1
  exact absurd (congrArg sz e15.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref156 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c6 (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v2) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) v3) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v4) (node (node (node v0 v0) (node v0 v0)) v0)) v5)))) (node (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v4) (node (node (node v0 v0) (node v0 v0)) v0)) v5)) v0)))) (node (node (node (node (node v0 v0) (node v0 v0)) v4) (node (node (node v0 v0) (node v0 v0)) v0)) v5)))) (node (node (node (node v0 v0) v3) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v4) (node (node (node v0 v0) (node v0 v0)) v0)) v5)))) (node (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v4) (node (node (node v0 v0) (node v0 v0)) v0)) v5)) v0))) (node v0 v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c6_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  have e7 := e3.2
  subst e7
  have e8 := Tr.node.inj e2.2
  have e9 := Tr.node.inj e8.2
  have e10 := Tr.node.inj e9.1
  have e11 := Tr.node.inj e10.1
  have e12 := Tr.node.inj e11.1
  exact absurd (congrArg sz e12.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref157 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v2) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) v3) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) v4) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) v0))) (node (node (node (node v0 v0) (node v0 v0)) v0) v0))))) (node (node (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) v4) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) v0))) (node (node (node (node v0 v0) (node v0 v0)) v0) v0))) v0)))) (node (node (node (node v0 v0) v4) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) v0))) (node (node (node (node v0 v0) (node v0 v0)) v0) v0))))) (node (node (node (node v0 v0) v3) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) v4) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) v0))) (node (node (node (node v0 v0) (node v0 v0)) v0) v0))))) (node (node (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) v4) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) v0))) (node (node (node (node v0 v0) (node v0 v0)) v0) v0))) v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := e4.1
  subst e5
  have e6 := e3.2
  subst e6
  have e7 := (e2.2).symm
  subst e7
  have e8 := Tr.node.inj e1.2
  have e9 := e8.1
  subst e9
  exact absurd (congrArg sz e8.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref158 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v2) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) v3) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) v4) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) v0))) (node (node (node (node v0 v0) (node v0 v0)) v0) v0))))) (node (node (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) v4) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) v0))) (node (node (node (node v0 v0) (node v0 v0)) v0) v0))) v0)))) (node (node (node (node v0 v0) v4) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) v0))) (node (node (node (node v0 v0) (node v0 v0)) v0) v0))))) (node (node (node (node v0 v0) v3) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) v4) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) v0))) (node (node (node (node v0 v0) (node v0 v0)) v0) v0))))) (node (node (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) v4) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) v0))) (node (node (node (node v0 v0) (node v0 v0)) v0) v0))) v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := e4.1
  subst e5
  have e6 := e3.2
  subst e6
  have e7 := (e2.2).symm
  subst e7
  have e8 := e1.2
  subst e8
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref159 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v2) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) v3) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) v4) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) v0))) (node (node (node (node v0 v0) (node v0 v0)) v0) v0))))) (node (node (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) v4) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) v0))) (node (node (node (node v0 v0) (node v0 v0)) v0) v0))) v0)))) (node (node (node (node v0 v0) v4) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) v0))) (node (node (node (node v0 v0) (node v0 v0)) v0) v0))))) (node (node (node (node v0 v0) v3) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) v4) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) v0))) (node (node (node (node v0 v0) (node v0 v0)) v0) v0))))) (node (node (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) v4) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) v0))) (node (node (node (node v0 v0) (node v0 v0)) v0) v0))) v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := e4.1
  subst e5
  have e6 := e3.2
  subst e6
  have e7 := (e2.2).symm
  subst e7
  have e8 := Tr.node.inj e1.2
  have e9 := Tr.node.inj e8.1
  have e10 := Tr.node.inj e9.1
  exact absurd (congrArg sz e10.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref160 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v2) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) v3) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) v4) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) v0))) (node (node (node (node v0 v0) (node v0 v0)) v0) v0))))) (node (node (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) v4) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) v0))) (node (node (node (node v0 v0) (node v0 v0)) v0) v0))) v0)))) (node (node (node (node v0 v0) v4) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) v0))) (node (node (node (node v0 v0) (node v0 v0)) v0) v0))))) (node (node (node (node v0 v0) v3) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) v4) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) v0))) (node (node (node (node v0 v0) (node v0 v0)) v0) v0))))) (node (node (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) v4) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) v0))) (node (node (node (node v0 v0) (node v0 v0)) v0) v0))) v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := e4.1
  subst e5
  have e6 := e3.2
  subst e6
  have e7 := (e2.2).symm
  subst e7
  have e8 := Tr.node.inj e1.2
  have e9 := Tr.node.inj e8.1
  have e10 := Tr.node.inj e9.1
  exact absurd (congrArg sz e10.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref161 (v0 v1 v2 v3 v4 : Tr) : ¬ c5 (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v2) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) v3) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) v4) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) v0))) (node (node (node (node v0 v0) (node v0 v0)) v0) v0))))) (node (node (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) v4) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) v0))) (node (node (node (node v0 v0) (node v0 v0)) v0) v0))) v0)))) (node (node (node (node v0 v0) v4) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) v0))) (node (node (node (node v0 v0) (node v0 v0)) v0) v0))))) (node (node (node (node v0 v0) v3) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) v4) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) v0))) (node (node (node (node v0 v0) (node v0 v0)) v0) v0))))) (node (node (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) v4) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) v0))) (node (node (node (node v0 v0) (node v0 v0)) v0) v0))) v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := (e4.1).symm
  subst e5
  have e6 := e3.2
  subst e6
  have e7 := (e2.2).symm
  subst e7
  have e8 := Tr.node.inj e1.2
  have e9 := Tr.node.inj e8.1
  exact absurd (congrArg sz e9.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref162 (v0 v1 v2 v3 v4 : Tr) : ¬ c6 (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v2) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) v3) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) v4) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) v0))) (node (node (node (node v0 v0) (node v0 v0)) v0) v0))))) (node (node (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) v4) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) v0))) (node (node (node (node v0 v0) (node v0 v0)) v0) v0))) v0)))) (node (node (node (node v0 v0) v4) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) v0))) (node (node (node (node v0 v0) (node v0 v0)) v0) v0))))) (node (node (node (node v0 v0) v3) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) v4) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) v0))) (node (node (node (node v0 v0) (node v0 v0)) v0) v0))))) (node (node (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) v4) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) v0))) (node (node (node (node v0 v0) (node v0 v0)) v0) v0))) v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c6_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := (e4.1).symm
  subst e5
  have e6 := e3.2
  subst e6
  have e7 := (e2.2).symm
  subst e7
  have e8 := Tr.node.inj e1.2
  have e9 := Tr.node.inj e8.1
  exact absurd (congrArg sz e9.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref163 (v0 v1 v2 v3 v4 : Tr) : ¬ c7 (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v2) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) v3) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) v4) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) v0))) (node (node (node (node v0 v0) (node v0 v0)) v0) v0))))) (node (node (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) v4) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) v0))) (node (node (node (node v0 v0) (node v0 v0)) v0) v0))) v0)))) (node (node (node (node v0 v0) v4) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) v0))) (node (node (node (node v0 v0) (node v0 v0)) v0) v0))))) (node (node (node (node v0 v0) v3) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) v4) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) v0))) (node (node (node (node v0 v0) (node v0 v0)) v0) v0))))) (node (node (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) v4) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) v0))) (node (node (node (node v0 v0) (node v0 v0)) v0) v0))) v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, ea, eb⟩ := c7_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := (e4.1).symm
  subst e5
  have e6 := e3.2
  subst e6
  have e7 := (e2.2).symm
  subst e7
  have e8 := Tr.node.inj e1.2
  have e9 := Tr.node.inj e8.1
  have e10 := Tr.node.inj e9.1
  have e11 := e10.2
  subst e11
  have e12 := Tr.node.inj e9.2
  have e13 := Tr.node.inj e12.2
  exact absurd (congrArg sz e13.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref164 (v0 v1 v2 v3 v4 : Tr) : ¬ c8 (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v2) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) v3) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) v4) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) v0))) (node (node (node (node v0 v0) (node v0 v0)) v0) v0))))) (node (node (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) v4) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) v0))) (node (node (node (node v0 v0) (node v0 v0)) v0) v0))) v0)))) (node (node (node (node v0 v0) v4) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) v0))) (node (node (node (node v0 v0) (node v0 v0)) v0) v0))))) (node (node (node (node v0 v0) v3) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) v4) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) v0))) (node (node (node (node v0 v0) (node v0 v0)) v0) v0))))) (node (node (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) v4) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) v0))) (node (node (node (node v0 v0) (node v0 v0)) v0) v0))) v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c8_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := (e4.1).symm
  subst e5
  have e6 := e3.2
  subst e6
  have e7 := (e2.2).symm
  subst e7
  have e8 := Tr.node.inj e1.2
  have e9 := Tr.node.inj e8.1
  have e10 := Tr.node.inj e9.1
  have e11 := Tr.node.inj e10.1
  exact absurd (congrArg sz e11.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref165 (v0 v1 v2 v3 v4 : Tr) : ¬ c9 (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v2) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) v3) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) v4) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) v0))) (node (node (node (node v0 v0) (node v0 v0)) v0) v0))))) (node (node (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) v4) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) v0))) (node (node (node (node v0 v0) (node v0 v0)) v0) v0))) v0)))) (node (node (node (node v0 v0) v4) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) v0))) (node (node (node (node v0 v0) (node v0 v0)) v0) v0))))) (node (node (node (node v0 v0) v3) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) v4) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) v0))) (node (node (node (node v0 v0) (node v0 v0)) v0) v0))))) (node (node (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) v4) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) v0))) (node (node (node (node v0 v0) (node v0 v0)) v0) v0))) v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, ea, eb⟩ := c9_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := (e4.1).symm
  subst e5
  have e6 := e3.2
  subst e6
  have e7 := (e2.2).symm
  subst e7
  have e8 := Tr.node.inj e1.2
  have e9 := Tr.node.inj e8.1
  have e10 := Tr.node.inj e9.1
  have e11 := Tr.node.inj e10.1
  exact absurd (congrArg sz e11.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref166 (v0 v1 v2 v3 v4 : Tr) : ¬ c10 (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v2) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) v3) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) v4) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) v0))) (node (node (node (node v0 v0) (node v0 v0)) v0) v0))))) (node (node (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) v4) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) v0))) (node (node (node (node v0 v0) (node v0 v0)) v0) v0))) v0)))) (node (node (node (node v0 v0) v4) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) v0))) (node (node (node (node v0 v0) (node v0 v0)) v0) v0))))) (node (node (node (node v0 v0) v3) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) v4) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) v0))) (node (node (node (node v0 v0) (node v0 v0)) v0) v0))))) (node (node (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) v4) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) v0))) (node (node (node (node v0 v0) (node v0 v0)) v0) v0))) v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c10_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := (e4.1).symm
  subst e5
  have e6 := e3.2
  subst e6
  have e7 := (e2.2).symm
  subst e7
  have e8 := Tr.node.inj e1.2
  have e9 := Tr.node.inj e8.1
  have e10 := Tr.node.inj e9.1
  have e11 := e10.2
  subst e11
  have e12 := Tr.node.inj e9.2
  have e13 := Tr.node.inj e12.2
  exact absurd (congrArg sz e13.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref167 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v2) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) v3) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) v4) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) v0))) (node (node (node (node v0 v0) (node v0 v0)) v0) v0))))) (node (node (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) v4) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) v0))) (node (node (node (node v0 v0) (node v0 v0)) v0) v0))) v0)))) (node (node (node (node v0 v0) v4) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) v0))) (node (node (node (node v0 v0) (node v0 v0)) v0) v0))))) (node (node (node (node v0 v0) v3) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) v4) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) v0))) (node (node (node (node v0 v0) (node v0 v0)) v0) v0))))) (node (node (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) v4) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) v0))) (node (node (node (node v0 v0) (node v0 v0)) v0) v0))) v0))) (node v0 v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := e4.1
  subst e5
  have e6 := e3.2
  subst e6
  have e7 := Tr.node.inj e2.2
  have e8 := e7.2
  subst e8
  have e9 := Tr.node.inj e1.2
  have e10 := Tr.node.inj e9.1
  have e11 := Tr.node.inj e10.1
  have e12 := Tr.node.inj e11.1
  exact absurd (congrArg sz e12.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref168 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v2) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) v3) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) v4) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) v0))) (node (node (node (node v0 v0) (node v0 v0)) v0) v0))))) (node (node (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) v4) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) v0))) (node (node (node (node v0 v0) (node v0 v0)) v0) v0))) v0)))) (node (node (node (node v0 v0) v4) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) v0))) (node (node (node (node v0 v0) (node v0 v0)) v0) v0))))) (node (node (node (node v0 v0) v3) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) v4) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) v0))) (node (node (node (node v0 v0) (node v0 v0)) v0) v0))))) (node (node (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) v4) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) v0))) (node (node (node (node v0 v0) (node v0 v0)) v0) v0))) v0))) (node v0 v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := e4.1
  subst e5
  have e6 := e3.2
  subst e6
  have e7 := Tr.node.inj e2.2
  have e8 := Tr.node.inj e7.2
  have e9 := Tr.node.inj e8.1
  have e10 := Tr.node.inj e9.1
  have e11 := e10.2
  subst e11
  have e12 := Tr.node.inj e9.2
  have e13 := e12.2
  subst e13
  have e14 := Tr.node.inj e8.2
  have e15 := Tr.node.inj e14.1
  have e16 := Tr.node.inj e15.1
  have e17 := Tr.node.inj e16.1
  exact absurd (congrArg sz e17.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref169 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v2) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) v3) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) v4) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) v0))) (node (node (node (node v0 v0) (node v0 v0)) v0) v0))))) (node (node (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) v4) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) v0))) (node (node (node (node v0 v0) (node v0 v0)) v0) v0))) v0)))) (node (node (node (node v0 v0) v4) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) v0))) (node (node (node (node v0 v0) (node v0 v0)) v0) v0))))) (node (node (node (node v0 v0) v3) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) v4) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) v0))) (node (node (node (node v0 v0) (node v0 v0)) v0) v0))))) (node (node (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) v4) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) v0))) (node (node (node (node v0 v0) (node v0 v0)) v0) v0))) v0))) (node v0 v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := e4.1
  subst e5
  have e6 := e3.2
  subst e6
  have e7 := Tr.node.inj e2.2
  have e8 := Tr.node.inj e7.2
  have e9 := Tr.node.inj e8.1
  have e10 := Tr.node.inj e9.1
  have e11 := e10.2
  subst e11
  have e12 := Tr.node.inj e9.2
  have e13 := Tr.node.inj e12.2
  have e14 := Tr.node.inj e13.1
  have e15 := Tr.node.inj e14.1
  have e16 := Tr.node.inj e15.1
  exact absurd (congrArg sz e16.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref170 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v2) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) v3) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) v4) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) v0))) (node (node (node (node v0 v0) (node v0 v0)) v0) v0))))) (node (node (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) v4) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) v0))) (node (node (node (node v0 v0) (node v0 v0)) v0) v0))) v0)))) (node (node (node (node v0 v0) v4) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) v0))) (node (node (node (node v0 v0) (node v0 v0)) v0) v0))))) (node (node (node (node v0 v0) v3) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) v4) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) v0))) (node (node (node (node v0 v0) (node v0 v0)) v0) v0))))) (node (node (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) v4) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) v0))) (node (node (node (node v0 v0) (node v0 v0)) v0) v0))) v0))) (node v0 v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := e4.1
  subst e5
  have e6 := e3.2
  subst e6
  have e7 := Tr.node.inj e2.2
  have e8 := Tr.node.inj e7.2
  have e9 := Tr.node.inj e8.1
  have e10 := Tr.node.inj e9.1
  have e11 := Tr.node.inj e10.1
  exact absurd (congrArg sz e11.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref171 (v0 v1 v2 v3 v4 : Tr) : ¬ c5 (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v2) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) v3) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) v4) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) v0))) (node (node (node (node v0 v0) (node v0 v0)) v0) v0))))) (node (node (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) v4) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) v0))) (node (node (node (node v0 v0) (node v0 v0)) v0) v0))) v0)))) (node (node (node (node v0 v0) v4) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) v0))) (node (node (node (node v0 v0) (node v0 v0)) v0) v0))))) (node (node (node (node v0 v0) v3) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) v4) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) v0))) (node (node (node (node v0 v0) (node v0 v0)) v0) v0))))) (node (node (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) v4) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) v0))) (node (node (node (node v0 v0) (node v0 v0)) v0) v0))) v0))) (node v0 v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  have e7 := e3.2
  subst e7
  have e8 := Tr.node.inj e2.2
  have e9 := Tr.node.inj e8.2
  have e10 := Tr.node.inj e9.1
  have e11 := Tr.node.inj e10.1
  have e12 := e11.2
  subst e12
  have e13 := Tr.node.inj e10.2
  have e14 := Tr.node.inj e13.2
  have e15 := Tr.node.inj e14.1
  exact absurd (congrArg sz e15.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref172 (v0 v1 v2 v3 v4 : Tr) : ¬ c6 (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) v2) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) v3) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) v4) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) v0))) (node (node (node (node v0 v0) (node v0 v0)) v0) v0))))) (node (node (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) v4) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) v0))) (node (node (node (node v0 v0) (node v0 v0)) v0) v0))) v0)))) (node (node (node (node v0 v0) v4) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) v0))) (node (node (node (node v0 v0) (node v0 v0)) v0) v0))))) (node (node (node (node v0 v0) v3) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) v4) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) v0))) (node (node (node (node v0 v0) (node v0 v0)) v0) v0))))) (node (node (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) v4) (node (node v0 v0) (node (node (node v0 v0) (node v0 v0)) v0))) (node (node (node (node v0 v0) (node v0 v0)) v0) v0))) v0))) (node v0 v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c6_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  have e7 := e3.2
  subst e7
  have e8 := Tr.node.inj e2.2
  have e9 := Tr.node.inj e8.2
  have e10 := Tr.node.inj e9.1
  have e11 := Tr.node.inj e10.1
  have e12 := Tr.node.inj e11.1
  exact absurd (congrArg sz e12.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref173 (v0 v1 v2 : Tr) : ¬ c1 (node (node (node v0 v0) v1) (node (node v0 v0) v2)) (node v2 v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := (e3.1).symm
  subst e4
  have e5 := e3.2
  subst e5
  have e6 := (e2.2).symm
  subst e6
  have e7 := Tr.node.inj e1.2
  have e8 := e7.1
  subst e8
  have e9 := e7.2
  subst e9
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref174 (v0 v1 v2 : Tr) : ¬ c2 (node (node (node v0 v0) v1) (node (node v0 v0) v2)) (node v2 v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := (e3.1).symm
  subst e4
  have e5 := e3.2
  subst e5
  have e6 := (e2.2).symm
  subst e6
  have e7 := e1.2
  subst e7
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref175 (v0 v1 v2 : Tr) : ¬ c3 (node (node (node v0 v0) v1) (node (node v0 v0) v2)) (node v2 v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := (e3.1).symm
  subst e4
  have e5 := e3.2
  subst e5
  have e6 := (e2.2).symm
  subst e6
  have e7 := Tr.node.inj e1.2
  have e8 := Tr.node.inj e7.1
  have e9 := Tr.node.inj e8.1
  exact absurd (congrArg sz e9.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref176 (v0 v1 v2 : Tr) : ¬ c4 (node (node (node v0 v0) v1) (node (node v0 v0) v2)) (node v2 v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := (e3.1).symm
  subst e4
  have e5 := e3.2
  subst e5
  have e6 := (e2.2).symm
  subst e6
  have e7 := Tr.node.inj e1.2
  have e8 := Tr.node.inj e7.1
  have e9 := Tr.node.inj e8.1
  exact absurd (congrArg sz e9.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref177 (v0 v1 v2 : Tr) : ¬ c5 (node (node (node v0 v0) v1) (node (node v0 v0) v2)) (node v2 v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := (e3.1).symm
  subst e4
  have e5 := e3.2
  subst e5
  have e6 := (e2.2).symm
  subst e6
  have e7 := Tr.node.inj e1.2
  have e8 := Tr.node.inj e7.1
  exact absurd (congrArg sz e8.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref178 (v0 v1 v2 : Tr) : ¬ c6 (node (node (node v0 v0) v1) (node (node v0 v0) v2)) (node v2 v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c6_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := (e3.1).symm
  subst e4
  have e5 := e3.2
  subst e5
  have e6 := (e2.2).symm
  subst e6
  have e7 := Tr.node.inj e1.2
  have e8 := Tr.node.inj e7.1
  exact absurd (congrArg sz e8.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref179 (v0 v1 v2 : Tr) : ¬ c7 (node (node (node v0 v0) v1) (node (node v0 v0) v2)) (node v2 v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, ea, eb⟩ := c7_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := (e3.1).symm
  subst e4
  have e5 := e3.2
  subst e5
  have e6 := (e2.2).symm
  subst e6
  have e7 := Tr.node.inj e1.2
  have e8 := Tr.node.inj e7.1
  have e9 := Tr.node.inj e8.1
  have e10 := e9.2
  subst e10
  have e11 := Tr.node.inj e8.2
  have e12 := Tr.node.inj e11.2
  exact absurd (congrArg sz e12.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref180 (v0 v1 v2 : Tr) : ¬ c8 (node (node (node v0 v0) v1) (node (node v0 v0) v2)) (node v2 v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c8_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := (e3.1).symm
  subst e4
  have e5 := e3.2
  subst e5
  have e6 := (e2.2).symm
  subst e6
  have e7 := Tr.node.inj e1.2
  have e8 := Tr.node.inj e7.1
  have e9 := Tr.node.inj e8.1
  have e10 := Tr.node.inj e9.1
  exact absurd (congrArg sz e10.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref181 (v0 v1 v2 : Tr) : ¬ c9 (node (node (node v0 v0) v1) (node (node v0 v0) v2)) (node v2 v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, ea, eb⟩ := c9_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := (e3.1).symm
  subst e4
  have e5 := e3.2
  subst e5
  have e6 := (e2.2).symm
  subst e6
  have e7 := Tr.node.inj e1.2
  have e8 := Tr.node.inj e7.1
  have e9 := Tr.node.inj e8.1
  have e10 := Tr.node.inj e9.1
  exact absurd (congrArg sz e10.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref182 (v0 v1 v2 : Tr) : ¬ c10 (node (node (node v0 v0) v1) (node (node v0 v0) v2)) (node v2 v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c10_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := (e3.1).symm
  subst e4
  have e5 := e3.2
  subst e5
  have e6 := (e2.2).symm
  subst e6
  have e7 := Tr.node.inj e1.2
  have e8 := Tr.node.inj e7.1
  have e9 := Tr.node.inj e8.1
  have e10 := e9.2
  subst e10
  have e11 := Tr.node.inj e8.2
  have e12 := Tr.node.inj e11.2
  exact absurd (congrArg sz e12.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem op_nf {v0 v1 : Tr} (hv0 : NF v0) (hv1 : NF v1) : NF (op v0 v1) := by
  by_cases hc1 : c1 v0 v1
  · obtain ⟨p1001, p1002, p1003, ea, eb⟩ := c1_elim hc1
    have e1 := (ea).symm
    subst e1
    have e2 := eb
    subst e2
    rw [op_c1 v1 p1002 p1003]
    exact (nf_r (nf_r (nf_l hv0)))
  by_cases hc2 : c2 v0 v1
  · obtain ⟨p1004, p1005, p1006, p1007, ea, eb⟩ := c2_elim hc2
    have e3 := (ea).symm
    subst e3
    have e4 := eb
    subst e4
    rw [op_c2 v1 p1005 p1006 p1007 hc1]
    exact (nf_mk (nf_mk (nf_mk (nf_mk (nf_l (nf_l (nf_l (nf_l hv0)))) (nf_l (nf_l (nf_l (nf_l hv0)))) (nf_c1 (nf_l (nf_l (nf_l hv0)))) (nf_c2 (nf_l (nf_l (nf_l hv0)))) (nf_c3 (nf_l (nf_l (nf_l hv0)))) (nf_c4 (nf_l (nf_l (nf_l hv0)))) (nf_c5 (nf_l (nf_l (nf_l hv0)))) (nf_c6 (nf_l (nf_l (nf_l hv0)))) (nf_c7 (nf_l (nf_l (nf_l hv0)))) (nf_c8 (nf_l (nf_l (nf_l hv0)))) (nf_c9 (nf_l (nf_l (nf_l hv0)))) (nf_c10 (nf_l (nf_l (nf_l hv0))))) (nf_r (nf_l (nf_l (nf_r (nf_r (nf_l hv0)))))) (nf_c1 (nf_l (nf_l (nf_r (nf_r (nf_l hv0)))))) (nf_c2 (nf_l (nf_l (nf_r (nf_r (nf_l hv0)))))) (nf_c3 (nf_l (nf_l (nf_r (nf_r (nf_l hv0)))))) (nf_c4 (nf_l (nf_l (nf_r (nf_r (nf_l hv0)))))) (nf_c5 (nf_l (nf_l (nf_r (nf_r (nf_l hv0)))))) (nf_c6 (nf_l (nf_l (nf_r (nf_r (nf_l hv0)))))) (nf_c7 (nf_l (nf_l (nf_r (nf_r (nf_l hv0)))))) (nf_c8 (nf_l (nf_l (nf_r (nf_r (nf_l hv0)))))) (nf_c9 (nf_l (nf_l (nf_r (nf_r (nf_l hv0)))))) (nf_c10 (nf_l (nf_l (nf_r (nf_r (nf_l hv0))))))) (nf_mk (nf_mk (nf_l (nf_l (nf_l (nf_l hv0)))) (nf_l (nf_l (nf_l (nf_l hv0)))) (nf_c1 (nf_l (nf_l (nf_l hv0)))) (nf_c2 (nf_l (nf_l (nf_l hv0)))) (nf_c3 (nf_l (nf_l (nf_l hv0)))) (nf_c4 (nf_l (nf_l (nf_l hv0)))) (nf_c5 (nf_l (nf_l (nf_l hv0)))) (nf_c6 (nf_l (nf_l (nf_l hv0)))) (nf_c7 (nf_l (nf_l (nf_l hv0)))) (nf_c8 (nf_l (nf_l (nf_l hv0)))) (nf_c9 (nf_l (nf_l (nf_l hv0)))) (nf_c10 (nf_l (nf_l (nf_l hv0))))) (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))) (nf_c1 (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))) (nf_c2 (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))) (nf_c3 (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))) (nf_c4 (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))) (nf_c5 (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))) (nf_c6 (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))) (nf_c7 (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))) (nf_c8 (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))) (nf_c9 (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))) (nf_c10 (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))) (nf_c1 (nf_l (nf_r (nf_r (nf_l hv0))))) (nf_c2 (nf_l (nf_r (nf_r (nf_l hv0))))) (nf_c3 (nf_l (nf_r (nf_r (nf_l hv0))))) (nf_c4 (nf_l (nf_r (nf_r (nf_l hv0))))) (nf_c5 (nf_l (nf_r (nf_r (nf_l hv0))))) (nf_c6 (nf_l (nf_r (nf_r (nf_l hv0))))) (nf_c7 (nf_l (nf_r (nf_r (nf_l hv0))))) (nf_c8 (nf_l (nf_r (nf_r (nf_l hv0))))) (nf_c9 (nf_l (nf_r (nf_r (nf_l hv0))))) (nf_c10 (nf_l (nf_r (nf_r (nf_l hv0)))))) (nf_mk (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))) (nf_l (nf_l (nf_l (nf_l hv0)))) (nf_c1 (nf_r (nf_r (nf_r (nf_l hv0))))) (nf_c2 (nf_r (nf_r (nf_r (nf_l hv0))))) (nf_c3 (nf_r (nf_r (nf_r (nf_l hv0))))) (nf_c4 (nf_r (nf_r (nf_r (nf_l hv0))))) (nf_c5 (nf_r (nf_r (nf_r (nf_l hv0))))) (nf_c6 (nf_r (nf_r (nf_r (nf_l hv0))))) (nf_c7 (nf_r (nf_r (nf_r (nf_l hv0))))) (nf_c8 (nf_r (nf_r (nf_r (nf_l hv0))))) (nf_c9 (nf_r (nf_r (nf_r (nf_l hv0))))) (nf_c10 (nf_r (nf_r (nf_r (nf_l hv0)))))) (nf_c1 (nf_r (nf_r (nf_l hv0)))) (nf_c2 (nf_r (nf_r (nf_l hv0)))) (nf_c3 (nf_r (nf_r (nf_l hv0)))) (nf_c4 (nf_r (nf_r (nf_l hv0)))) (nf_c5 (nf_r (nf_r (nf_l hv0)))) (nf_c6 (nf_r (nf_r (nf_l hv0)))) (nf_c7 (nf_r (nf_r (nf_l hv0)))) (nf_c8 (nf_r (nf_r (nf_l hv0)))) (nf_c9 (nf_r (nf_r (nf_l hv0)))) (nf_c10 (nf_r (nf_r (nf_l hv0)))))
  by_cases hc3 : c3 v0 v1
  · obtain ⟨p1008, p1009, p1010, p1011, p1012, p1013, ea, eb⟩ := c3_elim hc3
    have e5 := (ea).symm
    subst e5
    have e6 := eb
    subst e6
    rw [op_c3 v1 p1009 p1010 p1011 p1012 p1013 hc1 hc2]
    exact (nf_mk (nf_mk (nf_mk (nf_mk (nf_l (nf_l (nf_l (nf_l hv0)))) (nf_l (nf_l (nf_l (nf_l hv0)))) (nf_c1 (nf_l (nf_l (nf_l hv0)))) (nf_c2 (nf_l (nf_l (nf_l hv0)))) (nf_c3 (nf_l (nf_l (nf_l hv0)))) (nf_c4 (nf_l (nf_l (nf_l hv0)))) (nf_c5 (nf_l (nf_l (nf_l hv0)))) (nf_c6 (nf_l (nf_l (nf_l hv0)))) (nf_c7 (nf_l (nf_l (nf_l hv0)))) (nf_c8 (nf_l (nf_l (nf_l hv0)))) (nf_c9 (nf_l (nf_l (nf_l hv0)))) (nf_c10 (nf_l (nf_l (nf_l hv0))))) (nf_r (nf_l (nf_l (nf_r (nf_r (nf_l hv0)))))) (nf_c1 (nf_l (nf_l (nf_r (nf_r (nf_l hv0)))))) (nf_c2 (nf_l (nf_l (nf_r (nf_r (nf_l hv0)))))) (nf_c3 (nf_l (nf_l (nf_r (nf_r (nf_l hv0)))))) (nf_c4 (nf_l (nf_l (nf_r (nf_r (nf_l hv0)))))) (nf_c5 (nf_l (nf_l (nf_r (nf_r (nf_l hv0)))))) (nf_c6 (nf_l (nf_l (nf_r (nf_r (nf_l hv0)))))) (nf_c7 (nf_l (nf_l (nf_r (nf_r (nf_l hv0)))))) (nf_c8 (nf_l (nf_l (nf_r (nf_r (nf_l hv0)))))) (nf_c9 (nf_l (nf_l (nf_r (nf_r (nf_l hv0)))))) (nf_c10 (nf_l (nf_l (nf_r (nf_r (nf_l hv0))))))) (nf_mk (nf_mk (nf_l (nf_l (nf_l (nf_l hv0)))) (nf_l (nf_l (nf_l (nf_l hv0)))) (nf_c1 (nf_l (nf_l (nf_l hv0)))) (nf_c2 (nf_l (nf_l (nf_l hv0)))) (nf_c3 (nf_l (nf_l (nf_l hv0)))) (nf_c4 (nf_l (nf_l (nf_l hv0)))) (nf_c5 (nf_l (nf_l (nf_l hv0)))) (nf_c6 (nf_l (nf_l (nf_l hv0)))) (nf_c7 (nf_l (nf_l (nf_l hv0)))) (nf_c8 (nf_l (nf_l (nf_l hv0)))) (nf_c9 (nf_l (nf_l (nf_l hv0)))) (nf_c10 (nf_l (nf_l (nf_l hv0))))) (nf_mk (nf_mk (nf_mk (nf_mk (nf_l (nf_l (nf_l (nf_l hv0)))) (nf_l (nf_l (nf_l (nf_l hv0)))) (nf_c1 (nf_l (nf_l (nf_l hv0)))) (nf_c2 (nf_l (nf_l (nf_l hv0)))) (nf_c3 (nf_l (nf_l (nf_l hv0)))) (nf_c4 (nf_l (nf_l (nf_l hv0)))) (nf_c5 (nf_l (nf_l (nf_l hv0)))) (nf_c6 (nf_l (nf_l (nf_l hv0)))) (nf_c7 (nf_l (nf_l (nf_l hv0)))) (nf_c8 (nf_l (nf_l (nf_l hv0)))) (nf_c9 (nf_l (nf_l (nf_l hv0)))) (nf_c10 (nf_l (nf_l (nf_l hv0))))) (nf_r (nf_l (nf_l (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))))) (nf_c1 (nf_l (nf_l (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))))) (nf_c2 (nf_l (nf_l (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))))) (nf_c3 (nf_l (nf_l (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))))) (nf_c4 (nf_l (nf_l (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))))) (nf_c5 (nf_l (nf_l (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))))) (nf_c6 (nf_l (nf_l (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))))) (nf_c7 (nf_l (nf_l (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))))) (nf_c8 (nf_l (nf_l (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))))) (nf_c9 (nf_l (nf_l (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))))) (nf_c10 (nf_l (nf_l (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))))) (nf_mk (nf_mk (nf_l (nf_l (nf_l (nf_l hv0)))) (nf_l (nf_l (nf_l (nf_l hv0)))) (nf_c1 (nf_l (nf_l (nf_l hv0)))) (nf_c2 (nf_l (nf_l (nf_l hv0)))) (nf_c3 (nf_l (nf_l (nf_l hv0)))) (nf_c4 (nf_l (nf_l (nf_l hv0)))) (nf_c5 (nf_l (nf_l (nf_l hv0)))) (nf_c6 (nf_l (nf_l (nf_l hv0)))) (nf_c7 (nf_l (nf_l (nf_l hv0)))) (nf_c8 (nf_l (nf_l (nf_l hv0)))) (nf_c9 (nf_l (nf_l (nf_l hv0)))) (nf_c10 (nf_l (nf_l (nf_l hv0))))) (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))))) (nf_c1 (nf_r (nf_l (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))))) (nf_c2 (nf_r (nf_l (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))))) (nf_c3 (nf_r (nf_l (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))))) (nf_c4 (nf_r (nf_l (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))))) (nf_c5 (nf_r (nf_l (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))))) (nf_c6 (nf_r (nf_l (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))))) (nf_c7 (nf_r (nf_l (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))))) (nf_c8 (nf_r (nf_l (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))))) (nf_c9 (nf_r (nf_l (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))))) (nf_c10 (nf_r (nf_l (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))))) (nf_c1 (nf_l (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))) (nf_c2 (nf_l (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))) (nf_c3 (nf_l (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))) (nf_c4 (nf_l (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))) (nf_c5 (nf_l (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))) (nf_c6 (nf_l (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))) (nf_c7 (nf_l (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))) (nf_c8 (nf_l (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))) (nf_c9 (nf_l (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))) (nf_c10 (nf_l (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))))) (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))) (nf_c1 (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))) (nf_c2 (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))) (nf_c3 (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))) (nf_c4 (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))) (nf_c5 (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))) (nf_c6 (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))) (nf_c7 (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))) (nf_c8 (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))) (nf_c9 (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))) (nf_c10 (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))) (nf_c1 (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))) (nf_c2 (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))) (nf_c3 (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))) (nf_c4 (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))) (nf_c5 (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))) (nf_c6 (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))) (nf_c7 (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))) (nf_c8 (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))) (nf_c9 (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))) (nf_c10 (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))) (nf_c1 (nf_l (nf_r (nf_r (nf_l hv0))))) (nf_c2 (nf_l (nf_r (nf_r (nf_l hv0))))) (nf_c3 (nf_l (nf_r (nf_r (nf_l hv0))))) (nf_c4 (nf_l (nf_r (nf_r (nf_l hv0))))) (nf_c5 (nf_l (nf_r (nf_r (nf_l hv0))))) (nf_c6 (nf_l (nf_r (nf_r (nf_l hv0))))) (nf_c7 (nf_l (nf_r (nf_r (nf_l hv0))))) (nf_c8 (nf_l (nf_r (nf_r (nf_l hv0))))) (nf_c9 (nf_l (nf_r (nf_r (nf_l hv0))))) (nf_c10 (nf_l (nf_r (nf_r (nf_l hv0)))))) (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))))) (nf_c1 (nf_r (nf_r (nf_l hv0)))) (nf_c2 (nf_r (nf_r (nf_l hv0)))) (nf_c3 (nf_r (nf_r (nf_l hv0)))) (nf_c4 (nf_r (nf_r (nf_l hv0)))) (nf_c5 (nf_r (nf_r (nf_l hv0)))) (nf_c6 (nf_r (nf_r (nf_l hv0)))) (nf_c7 (nf_r (nf_r (nf_l hv0)))) (nf_c8 (nf_r (nf_r (nf_l hv0)))) (nf_c9 (nf_r (nf_r (nf_l hv0)))) (nf_c10 (nf_r (nf_r (nf_l hv0)))))
  by_cases hc4 : c4 v0 v1
  · obtain ⟨p1014, p1015, p1016, ea, eb⟩ := c4_elim hc4
    have e7 := (ea).symm
    subst e7
    have e8 := (eb).symm
    subst e8
    rw [op_c4 p1014 p1015 p1016 hc1 hc2 hc3]
    exact (nf_mk (nf_mk (nf_mk (nf_mk (nf_mk (nf_l (nf_l (nf_l (nf_l hv0)))) (nf_l (nf_l (nf_l (nf_l hv0)))) (nf_c1 (nf_l (nf_l (nf_l hv0)))) (nf_c2 (nf_l (nf_l (nf_l hv0)))) (nf_c3 (nf_l (nf_l (nf_l hv0)))) (nf_c4 (nf_l (nf_l (nf_l hv0)))) (nf_c5 (nf_l (nf_l (nf_l hv0)))) (nf_c6 (nf_l (nf_l (nf_l hv0)))) (nf_c7 (nf_l (nf_l (nf_l hv0)))) (nf_c8 (nf_l (nf_l (nf_l hv0)))) (nf_c9 (nf_l (nf_l (nf_l hv0)))) (nf_c10 (nf_l (nf_l (nf_l hv0))))) (nf_mk (nf_l (nf_l (nf_l (nf_l hv0)))) (nf_l (nf_l (nf_l (nf_l hv0)))) (nf_c1 (nf_l (nf_l (nf_l hv0)))) (nf_c2 (nf_l (nf_l (nf_l hv0)))) (nf_c3 (nf_l (nf_l (nf_l hv0)))) (nf_c4 (nf_l (nf_l (nf_l hv0)))) (nf_c5 (nf_l (nf_l (nf_l hv0)))) (nf_c6 (nf_l (nf_l (nf_l hv0)))) (nf_c7 (nf_l (nf_l (nf_l hv0)))) (nf_c8 (nf_l (nf_l (nf_l hv0)))) (nf_c9 (nf_l (nf_l (nf_l hv0)))) (nf_c10 (nf_l (nf_l (nf_l hv0))))) (nf_c1 (nf_l (nf_r (nf_r (nf_l hv0))))) (nf_c2 (nf_l (nf_r (nf_r (nf_l hv0))))) (nf_c3 (nf_l (nf_r (nf_r (nf_l hv0))))) (nf_c4 (nf_l (nf_r (nf_r (nf_l hv0))))) (nf_c5 (nf_l (nf_r (nf_r (nf_l hv0))))) (nf_c6 (nf_l (nf_r (nf_r (nf_l hv0))))) (nf_c7 (nf_l (nf_r (nf_r (nf_l hv0))))) (nf_c8 (nf_l (nf_r (nf_r (nf_l hv0))))) (nf_c9 (nf_l (nf_r (nf_r (nf_l hv0))))) (nf_c10 (nf_l (nf_r (nf_r (nf_l hv0)))))) (nf_r (nf_l (nf_l (nf_r (nf_r (nf_r (nf_l hv0))))))) (nf_c1 (nf_l (nf_l (nf_r (nf_r (nf_r (nf_l hv0))))))) (nf_c2 (nf_l (nf_l (nf_r (nf_r (nf_r (nf_l hv0))))))) (nf_c3 (nf_l (nf_l (nf_r (nf_r (nf_r (nf_l hv0))))))) (nf_c4 (nf_l (nf_l (nf_r (nf_r (nf_r (nf_l hv0))))))) (nf_c5 (nf_l (nf_l (nf_r (nf_r (nf_r (nf_l hv0))))))) (nf_c6 (nf_l (nf_l (nf_r (nf_r (nf_r (nf_l hv0))))))) (nf_c7 (nf_l (nf_l (nf_r (nf_r (nf_r (nf_l hv0))))))) (nf_c8 (nf_l (nf_l (nf_r (nf_r (nf_r (nf_l hv0))))))) (nf_c9 (nf_l (nf_l (nf_r (nf_r (nf_r (nf_l hv0))))))) (nf_c10 (nf_l (nf_l (nf_r (nf_r (nf_r (nf_l hv0)))))))) (nf_mk (nf_mk (nf_mk (nf_l (nf_l (nf_l (nf_l hv0)))) (nf_l (nf_l (nf_l (nf_l hv0)))) (nf_c1 (nf_l (nf_l (nf_l hv0)))) (nf_c2 (nf_l (nf_l (nf_l hv0)))) (nf_c3 (nf_l (nf_l (nf_l hv0)))) (nf_c4 (nf_l (nf_l (nf_l hv0)))) (nf_c5 (nf_l (nf_l (nf_l hv0)))) (nf_c6 (nf_l (nf_l (nf_l hv0)))) (nf_c7 (nf_l (nf_l (nf_l hv0)))) (nf_c8 (nf_l (nf_l (nf_l hv0)))) (nf_c9 (nf_l (nf_l (nf_l hv0)))) (nf_c10 (nf_l (nf_l (nf_l hv0))))) (nf_mk (nf_l (nf_l (nf_l (nf_l hv0)))) (nf_l (nf_l (nf_l (nf_l hv0)))) (nf_c1 (nf_l (nf_l (nf_l hv0)))) (nf_c2 (nf_l (nf_l (nf_l hv0)))) (nf_c3 (nf_l (nf_l (nf_l hv0)))) (nf_c4 (nf_l (nf_l (nf_l hv0)))) (nf_c5 (nf_l (nf_l (nf_l hv0)))) (nf_c6 (nf_l (nf_l (nf_l hv0)))) (nf_c7 (nf_l (nf_l (nf_l hv0)))) (nf_c8 (nf_l (nf_l (nf_l hv0)))) (nf_c9 (nf_l (nf_l (nf_l hv0)))) (nf_c10 (nf_l (nf_l (nf_l hv0))))) (nf_c1 (nf_l (nf_r (nf_r (nf_l hv0))))) (nf_c2 (nf_l (nf_r (nf_r (nf_l hv0))))) (nf_c3 (nf_l (nf_r (nf_r (nf_l hv0))))) (nf_c4 (nf_l (nf_r (nf_r (nf_l hv0))))) (nf_c5 (nf_l (nf_r (nf_r (nf_l hv0))))) (nf_c6 (nf_l (nf_r (nf_r (nf_l hv0))))) (nf_c7 (nf_l (nf_r (nf_r (nf_l hv0))))) (nf_c8 (nf_l (nf_r (nf_r (nf_l hv0))))) (nf_c9 (nf_l (nf_r (nf_r (nf_l hv0))))) (nf_c10 (nf_l (nf_r (nf_r (nf_l hv0)))))) (nf_l (nf_l (nf_l (nf_l hv0)))) (nf_c1 (nf_r (nf_l (nf_r (nf_r (nf_r (nf_l hv0))))))) (nf_c2 (nf_r (nf_l (nf_r (nf_r (nf_r (nf_l hv0))))))) (nf_c3 (nf_r (nf_l (nf_r (nf_r (nf_r (nf_l hv0))))))) (nf_c4 (nf_r (nf_l (nf_r (nf_r (nf_r (nf_l hv0))))))) (nf_c5 (nf_r (nf_l (nf_r (nf_r (nf_r (nf_l hv0))))))) (nf_c6 (nf_r (nf_l (nf_r (nf_r (nf_r (nf_l hv0))))))) (nf_c7 (nf_r (nf_l (nf_r (nf_r (nf_r (nf_l hv0))))))) (nf_c8 (nf_r (nf_l (nf_r (nf_r (nf_r (nf_l hv0))))))) (nf_c9 (nf_r (nf_l (nf_r (nf_r (nf_r (nf_l hv0))))))) (nf_c10 (nf_r (nf_l (nf_r (nf_r (nf_r (nf_l hv0)))))))) (nf_c1 (nf_l (nf_r (nf_r (nf_r (nf_l hv0)))))) (nf_c2 (nf_l (nf_r (nf_r (nf_r (nf_l hv0)))))) (nf_c3 (nf_l (nf_r (nf_r (nf_r (nf_l hv0)))))) (nf_c4 (nf_l (nf_r (nf_r (nf_r (nf_l hv0)))))) (nf_c5 (nf_l (nf_r (nf_r (nf_r (nf_l hv0)))))) (nf_c6 (nf_l (nf_r (nf_r (nf_r (nf_l hv0)))))) (nf_c7 (nf_l (nf_r (nf_r (nf_r (nf_l hv0)))))) (nf_c8 (nf_l (nf_r (nf_r (nf_r (nf_l hv0)))))) (nf_c9 (nf_l (nf_r (nf_r (nf_r (nf_l hv0)))))) (nf_c10 (nf_l (nf_r (nf_r (nf_r (nf_l hv0))))))) (nf_mk (nf_l (nf_l (nf_l (nf_l hv0)))) (nf_mk (nf_l (nf_l (nf_l (nf_l hv0)))) (nf_l (nf_l (nf_l (nf_l hv0)))) (nf_c1 (nf_l (nf_l (nf_l hv0)))) (nf_c2 (nf_l (nf_l (nf_l hv0)))) (nf_c3 (nf_l (nf_l (nf_l hv0)))) (nf_c4 (nf_l (nf_l (nf_l hv0)))) (nf_c5 (nf_l (nf_l (nf_l hv0)))) (nf_c6 (nf_l (nf_l (nf_l hv0)))) (nf_c7 (nf_l (nf_l (nf_l hv0)))) (nf_c8 (nf_l (nf_l (nf_l hv0)))) (nf_c9 (nf_l (nf_l (nf_l hv0)))) (nf_c10 (nf_l (nf_l (nf_l hv0))))) (nf_c1 (nf_r (nf_r (nf_r (nf_r (nf_l hv0)))))) (nf_c2 (nf_r (nf_r (nf_r (nf_r (nf_l hv0)))))) (nf_c3 (nf_r (nf_r (nf_r (nf_r (nf_l hv0)))))) (nf_c4 (nf_r (nf_r (nf_r (nf_r (nf_l hv0)))))) (nf_c5 (nf_r (nf_r (nf_r (nf_r (nf_l hv0)))))) (nf_c6 (nf_r (nf_r (nf_r (nf_r (nf_l hv0)))))) (nf_c7 (nf_r (nf_r (nf_r (nf_r (nf_l hv0)))))) (nf_c8 (nf_r (nf_r (nf_r (nf_r (nf_l hv0)))))) (nf_c9 (nf_r (nf_r (nf_r (nf_r (nf_l hv0)))))) (nf_c10 (nf_r (nf_r (nf_r (nf_r (nf_l hv0))))))) (nf_c1 (nf_r (nf_r (nf_r (nf_l hv0))))) (nf_c2 (nf_r (nf_r (nf_r (nf_l hv0))))) (nf_c3 (nf_r (nf_r (nf_r (nf_l hv0))))) (nf_c4 (nf_r (nf_r (nf_r (nf_l hv0))))) (nf_c5 (nf_r (nf_r (nf_r (nf_l hv0))))) (nf_c6 (nf_r (nf_r (nf_r (nf_l hv0))))) (nf_c7 (nf_r (nf_r (nf_r (nf_l hv0))))) (nf_c8 (nf_r (nf_r (nf_r (nf_l hv0))))) (nf_c9 (nf_r (nf_r (nf_r (nf_l hv0))))) (nf_c10 (nf_r (nf_r (nf_r (nf_l hv0))))))
  by_cases hc5 : c5 v0 v1
  · obtain ⟨p1017, p1018, p1019, ea, eb⟩ := c5_elim hc5
    have e9 := (ea).symm
    subst e9
    have e10 := (eb).symm
    subst e10
    rw [op_c5 p1017 p1018 p1019 hc1 hc2 hc3 hc4]
    exact (nf_mk (nf_mk (nf_mk (nf_mk (nf_mk (nf_l (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_l (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c1 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c2 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c3 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c4 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c5 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c6 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c7 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c8 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c9 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c10 (nf_l (nf_l (nf_l (nf_l hv0)))))) (nf_mk (nf_l (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_l (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c1 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c2 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c3 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c4 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c5 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c6 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c7 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c8 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c9 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c10 (nf_l (nf_l (nf_l (nf_l hv0)))))) (nf_c1 (nf_l (nf_l (nf_l hv0)))) (nf_c2 (nf_l (nf_l (nf_l hv0)))) (nf_c3 (nf_l (nf_l (nf_l hv0)))) (nf_c4 (nf_l (nf_l (nf_l hv0)))) (nf_c5 (nf_l (nf_l (nf_l hv0)))) (nf_c6 (nf_l (nf_l (nf_l hv0)))) (nf_c7 (nf_l (nf_l (nf_l hv0)))) (nf_c8 (nf_l (nf_l (nf_l hv0)))) (nf_c9 (nf_l (nf_l (nf_l hv0)))) (nf_c10 (nf_l (nf_l (nf_l hv0))))) (nf_r (nf_l (nf_l (nf_r (nf_r (nf_l hv0)))))) (nf_c1 (nf_l (nf_l (nf_r (nf_r (nf_l hv0)))))) (nf_c2 (nf_l (nf_l (nf_r (nf_r (nf_l hv0)))))) (nf_c3 (nf_l (nf_l (nf_r (nf_r (nf_l hv0)))))) (nf_c4 (nf_l (nf_l (nf_r (nf_r (nf_l hv0)))))) (nf_c5 (nf_l (nf_l (nf_r (nf_r (nf_l hv0)))))) (nf_c6 (nf_l (nf_l (nf_r (nf_r (nf_l hv0)))))) (nf_c7 (nf_l (nf_l (nf_r (nf_r (nf_l hv0)))))) (nf_c8 (nf_l (nf_l (nf_r (nf_r (nf_l hv0)))))) (nf_c9 (nf_l (nf_l (nf_r (nf_r (nf_l hv0)))))) (nf_c10 (nf_l (nf_l (nf_r (nf_r (nf_l hv0))))))) (nf_mk (nf_mk (nf_mk (nf_l (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_l (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c1 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c2 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c3 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c4 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c5 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c6 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c7 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c8 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c9 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c10 (nf_l (nf_l (nf_l (nf_l hv0)))))) (nf_mk (nf_l (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_l (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c1 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c2 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c3 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c4 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c5 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c6 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c7 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c8 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c9 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c10 (nf_l (nf_l (nf_l (nf_l hv0)))))) (nf_c1 (nf_l (nf_l (nf_l hv0)))) (nf_c2 (nf_l (nf_l (nf_l hv0)))) (nf_c3 (nf_l (nf_l (nf_l hv0)))) (nf_c4 (nf_l (nf_l (nf_l hv0)))) (nf_c5 (nf_l (nf_l (nf_l hv0)))) (nf_c6 (nf_l (nf_l (nf_l hv0)))) (nf_c7 (nf_l (nf_l (nf_l hv0)))) (nf_c8 (nf_l (nf_l (nf_l hv0)))) (nf_c9 (nf_l (nf_l (nf_l hv0)))) (nf_c10 (nf_l (nf_l (nf_l hv0))))) (nf_mk (nf_mk (nf_l (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_l (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c1 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c2 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c3 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c4 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c5 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c6 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c7 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c8 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c9 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c10 (nf_l (nf_l (nf_l (nf_l hv0)))))) (nf_mk (nf_l (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_l (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c1 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c2 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c3 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c4 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c5 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c6 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c7 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c8 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c9 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c10 (nf_l (nf_l (nf_l (nf_l hv0)))))) (nf_c1 (nf_l (nf_l (nf_l hv0)))) (nf_c2 (nf_l (nf_l (nf_l hv0)))) (nf_c3 (nf_l (nf_l (nf_l hv0)))) (nf_c4 (nf_l (nf_l (nf_l hv0)))) (nf_c5 (nf_l (nf_l (nf_l hv0)))) (nf_c6 (nf_l (nf_l (nf_l hv0)))) (nf_c7 (nf_l (nf_l (nf_l hv0)))) (nf_c8 (nf_l (nf_l (nf_l hv0)))) (nf_c9 (nf_l (nf_l (nf_l hv0)))) (nf_c10 (nf_l (nf_l (nf_l hv0))))) (nf_c1 (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))) (nf_c2 (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))) (nf_c3 (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))) (nf_c4 (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))) (nf_c5 (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))) (nf_c6 (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))) (nf_c7 (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))) (nf_c8 (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))) (nf_c9 (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))) (nf_c10 (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))) (nf_c1 (nf_l (nf_r (nf_r (nf_l hv0))))) (nf_c2 (nf_l (nf_r (nf_r (nf_l hv0))))) (nf_c3 (nf_l (nf_r (nf_r (nf_l hv0))))) (nf_c4 (nf_l (nf_r (nf_r (nf_l hv0))))) (nf_c5 (nf_l (nf_r (nf_r (nf_l hv0))))) (nf_c6 (nf_l (nf_r (nf_r (nf_l hv0))))) (nf_c7 (nf_l (nf_r (nf_r (nf_l hv0))))) (nf_c8 (nf_l (nf_r (nf_r (nf_l hv0))))) (nf_c9 (nf_l (nf_r (nf_r (nf_l hv0))))) (nf_c10 (nf_l (nf_r (nf_r (nf_l hv0)))))) (nf_l (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c1 (nf_r (nf_r (nf_l hv0)))) (nf_c2 (nf_r (nf_r (nf_l hv0)))) (nf_c3 (nf_r (nf_r (nf_l hv0)))) (nf_c4 (nf_r (nf_r (nf_l hv0)))) (nf_c5 (nf_r (nf_r (nf_l hv0)))) (nf_c6 (nf_r (nf_r (nf_l hv0)))) (nf_c7 (nf_r (nf_r (nf_l hv0)))) (nf_c8 (nf_r (nf_r (nf_l hv0)))) (nf_c9 (nf_r (nf_r (nf_l hv0)))) (nf_c10 (nf_r (nf_r (nf_l hv0)))))
  by_cases hc6 : c6 v0 v1
  · obtain ⟨p1020, p1021, p1022, ea, eb⟩ := c6_elim hc6
    have e11 := (ea).symm
    subst e11
    have e12 := (eb).symm
    subst e12
    rw [op_c6 p1020 p1021 p1022 hc1 hc2 hc3 hc4 hc5]
    exact (nf_mk (nf_mk (nf_mk (nf_mk (nf_l (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_l (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c1 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c2 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c3 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c4 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c5 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c6 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c7 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c8 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c9 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c10 (nf_l (nf_l (nf_l (nf_l hv0)))))) (nf_r (nf_l (nf_l (nf_r (nf_r (nf_l hv0)))))) (nf_c1 (nf_l (nf_l (nf_r (nf_r (nf_l hv0)))))) (nf_c2 (nf_l (nf_l (nf_r (nf_r (nf_l hv0)))))) (nf_c3 (nf_l (nf_l (nf_r (nf_r (nf_l hv0)))))) (nf_c4 (nf_l (nf_l (nf_r (nf_r (nf_l hv0)))))) (nf_c5 (nf_l (nf_l (nf_r (nf_r (nf_l hv0)))))) (nf_c6 (nf_l (nf_l (nf_r (nf_r (nf_l hv0)))))) (nf_c7 (nf_l (nf_l (nf_r (nf_r (nf_l hv0)))))) (nf_c8 (nf_l (nf_l (nf_r (nf_r (nf_l hv0)))))) (nf_c9 (nf_l (nf_l (nf_r (nf_r (nf_l hv0)))))) (nf_c10 (nf_l (nf_l (nf_r (nf_r (nf_l hv0))))))) (nf_mk (nf_mk (nf_l (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_l (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c1 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c2 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c3 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c4 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c5 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c6 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c7 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c8 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c9 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c10 (nf_l (nf_l (nf_l (nf_l hv0)))))) (nf_mk (nf_mk (nf_mk (nf_l (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_l (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c1 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c2 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c3 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c4 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c5 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c6 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c7 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c8 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c9 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c10 (nf_l (nf_l (nf_l (nf_l hv0)))))) (nf_mk (nf_l (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_l (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c1 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c2 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c3 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c4 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c5 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c6 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c7 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c8 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c9 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c10 (nf_l (nf_l (nf_l (nf_l hv0)))))) (nf_c1 (nf_l (nf_l (nf_l hv0)))) (nf_c2 (nf_l (nf_l (nf_l hv0)))) (nf_c3 (nf_l (nf_l (nf_l hv0)))) (nf_c4 (nf_l (nf_l (nf_l hv0)))) (nf_c5 (nf_l (nf_l (nf_l hv0)))) (nf_c6 (nf_l (nf_l (nf_l hv0)))) (nf_c7 (nf_l (nf_l (nf_l hv0)))) (nf_c8 (nf_l (nf_l (nf_l hv0)))) (nf_c9 (nf_l (nf_l (nf_l hv0)))) (nf_c10 (nf_l (nf_l (nf_l hv0))))) (nf_mk (nf_mk (nf_l (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_l (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c1 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c2 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c3 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c4 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c5 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c6 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c7 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c8 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c9 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c10 (nf_l (nf_l (nf_l (nf_l hv0)))))) (nf_mk (nf_l (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_l (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c1 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c2 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c3 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c4 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c5 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c6 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c7 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c8 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c9 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c10 (nf_l (nf_l (nf_l (nf_l hv0)))))) (nf_c1 (nf_l (nf_l (nf_l hv0)))) (nf_c2 (nf_l (nf_l (nf_l hv0)))) (nf_c3 (nf_l (nf_l (nf_l hv0)))) (nf_c4 (nf_l (nf_l (nf_l hv0)))) (nf_c5 (nf_l (nf_l (nf_l hv0)))) (nf_c6 (nf_l (nf_l (nf_l hv0)))) (nf_c7 (nf_l (nf_l (nf_l hv0)))) (nf_c8 (nf_l (nf_l (nf_l hv0)))) (nf_c9 (nf_l (nf_l (nf_l hv0)))) (nf_c10 (nf_l (nf_l (nf_l hv0))))) (nf_c1 (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))) (nf_c2 (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))) (nf_c3 (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))) (nf_c4 (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))) (nf_c5 (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))) (nf_c6 (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))) (nf_c7 (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))) (nf_c8 (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))) (nf_c9 (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))) (nf_c10 (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))) (nf_c1 (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))) (nf_c2 (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))) (nf_c3 (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))) (nf_c4 (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))) (nf_c5 (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))) (nf_c6 (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))) (nf_c7 (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))) (nf_c8 (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))) (nf_c9 (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))) (nf_c10 (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))) (nf_c1 (nf_l (nf_r (nf_r (nf_l hv0))))) (nf_c2 (nf_l (nf_r (nf_r (nf_l hv0))))) (nf_c3 (nf_l (nf_r (nf_r (nf_l hv0))))) (nf_c4 (nf_l (nf_r (nf_r (nf_l hv0))))) (nf_c5 (nf_l (nf_r (nf_r (nf_l hv0))))) (nf_c6 (nf_l (nf_r (nf_r (nf_l hv0))))) (nf_c7 (nf_l (nf_r (nf_r (nf_l hv0))))) (nf_c8 (nf_l (nf_r (nf_r (nf_l hv0))))) (nf_c9 (nf_l (nf_r (nf_r (nf_l hv0))))) (nf_c10 (nf_l (nf_r (nf_r (nf_l hv0)))))) (nf_mk (nf_mk (nf_mk (nf_mk (nf_l (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_l (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c1 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c2 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c3 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c4 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c5 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c6 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c7 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c8 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c9 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c10 (nf_l (nf_l (nf_l (nf_l hv0)))))) (nf_mk (nf_l (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_l (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c1 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c2 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c3 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c4 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c5 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c6 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c7 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c8 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c9 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c10 (nf_l (nf_l (nf_l (nf_l hv0)))))) (nf_c1 (nf_l (nf_l (nf_l hv0)))) (nf_c2 (nf_l (nf_l (nf_l hv0)))) (nf_c3 (nf_l (nf_l (nf_l hv0)))) (nf_c4 (nf_l (nf_l (nf_l hv0)))) (nf_c5 (nf_l (nf_l (nf_l hv0)))) (nf_c6 (nf_l (nf_l (nf_l hv0)))) (nf_c7 (nf_l (nf_l (nf_l hv0)))) (nf_c8 (nf_l (nf_l (nf_l hv0)))) (nf_c9 (nf_l (nf_l (nf_l hv0)))) (nf_c10 (nf_l (nf_l (nf_l hv0))))) (nf_mk (nf_mk (nf_l (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_l (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c1 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c2 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c3 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c4 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c5 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c6 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c7 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c8 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c9 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c10 (nf_l (nf_l (nf_l (nf_l hv0)))))) (nf_mk (nf_l (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_l (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c1 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c2 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c3 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c4 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c5 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c6 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c7 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c8 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c9 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c10 (nf_l (nf_l (nf_l (nf_l hv0)))))) (nf_c1 (nf_l (nf_l (nf_l hv0)))) (nf_c2 (nf_l (nf_l (nf_l hv0)))) (nf_c3 (nf_l (nf_l (nf_l hv0)))) (nf_c4 (nf_l (nf_l (nf_l hv0)))) (nf_c5 (nf_l (nf_l (nf_l hv0)))) (nf_c6 (nf_l (nf_l (nf_l hv0)))) (nf_c7 (nf_l (nf_l (nf_l hv0)))) (nf_c8 (nf_l (nf_l (nf_l hv0)))) (nf_c9 (nf_l (nf_l (nf_l hv0)))) (nf_c10 (nf_l (nf_l (nf_l hv0))))) (nf_c1 (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))) (nf_c2 (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))) (nf_c3 (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))) (nf_c4 (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))) (nf_c5 (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))) (nf_c6 (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))) (nf_c7 (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))) (nf_c8 (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))) (nf_c9 (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))) (nf_c10 (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))) (nf_l (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c1 (nf_r (nf_r (nf_r (nf_l hv0))))) (nf_c2 (nf_r (nf_r (nf_r (nf_l hv0))))) (nf_c3 (nf_r (nf_r (nf_r (nf_l hv0))))) (nf_c4 (nf_r (nf_r (nf_r (nf_l hv0))))) (nf_c5 (nf_r (nf_r (nf_r (nf_l hv0))))) (nf_c6 (nf_r (nf_r (nf_r (nf_l hv0))))) (nf_c7 (nf_r (nf_r (nf_r (nf_l hv0))))) (nf_c8 (nf_r (nf_r (nf_r (nf_l hv0))))) (nf_c9 (nf_r (nf_r (nf_r (nf_l hv0))))) (nf_c10 (nf_r (nf_r (nf_r (nf_l hv0)))))) (nf_c1 (nf_r (nf_r (nf_l hv0)))) (nf_c2 (nf_r (nf_r (nf_l hv0)))) (nf_c3 (nf_r (nf_r (nf_l hv0)))) (nf_c4 (nf_r (nf_r (nf_l hv0)))) (nf_c5 (nf_r (nf_r (nf_l hv0)))) (nf_c6 (nf_r (nf_r (nf_l hv0)))) (nf_c7 (nf_r (nf_r (nf_l hv0)))) (nf_c8 (nf_r (nf_r (nf_l hv0)))) (nf_c9 (nf_r (nf_r (nf_l hv0)))) (nf_c10 (nf_r (nf_r (nf_l hv0)))))
  by_cases hc7 : c7 v0 v1
  · obtain ⟨p1023, p1024, p1025, p1026, p1027, ea, eb⟩ := c7_elim hc7
    have e13 := (ea).symm
    subst e13
    have e14 := (eb).symm
    subst e14
    rw [op_c7 p1023 p1024 p1025 p1026 p1027 hc1 hc2 hc3 hc4 hc5 hc6]
    exact (nf_mk (nf_mk (nf_mk (nf_mk (nf_mk (nf_l (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_l (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c1 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c2 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c3 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c4 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c5 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c6 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c7 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c8 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c9 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c10 (nf_l (nf_l (nf_l (nf_l hv0)))))) (nf_mk (nf_l (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_l (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c1 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c2 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c3 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c4 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c5 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c6 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c7 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c8 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c9 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c10 (nf_l (nf_l (nf_l (nf_l hv0)))))) (nf_c1 (nf_l (nf_l (nf_l hv0)))) (nf_c2 (nf_l (nf_l (nf_l hv0)))) (nf_c3 (nf_l (nf_l (nf_l hv0)))) (nf_c4 (nf_l (nf_l (nf_l hv0)))) (nf_c5 (nf_l (nf_l (nf_l hv0)))) (nf_c6 (nf_l (nf_l (nf_l hv0)))) (nf_c7 (nf_l (nf_l (nf_l hv0)))) (nf_c8 (nf_l (nf_l (nf_l hv0)))) (nf_c9 (nf_l (nf_l (nf_l hv0)))) (nf_c10 (nf_l (nf_l (nf_l hv0))))) (nf_r (nf_l (nf_l (nf_r (nf_r (nf_l hv0)))))) (nf_c1 (nf_l (nf_l (nf_r (nf_r (nf_l hv0)))))) (nf_c2 (nf_l (nf_l (nf_r (nf_r (nf_l hv0)))))) (nf_c3 (nf_l (nf_l (nf_r (nf_r (nf_l hv0)))))) (nf_c4 (nf_l (nf_l (nf_r (nf_r (nf_l hv0)))))) (nf_c5 (nf_l (nf_l (nf_r (nf_r (nf_l hv0)))))) (nf_c6 (nf_l (nf_l (nf_r (nf_r (nf_l hv0)))))) (nf_c7 (nf_l (nf_l (nf_r (nf_r (nf_l hv0)))))) (nf_c8 (nf_l (nf_l (nf_r (nf_r (nf_l hv0)))))) (nf_c9 (nf_l (nf_l (nf_r (nf_r (nf_l hv0)))))) (nf_c10 (nf_l (nf_l (nf_r (nf_r (nf_l hv0))))))) (nf_mk (nf_mk (nf_mk (nf_l (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_l (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c1 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c2 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c3 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c4 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c5 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c6 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c7 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c8 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c9 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c10 (nf_l (nf_l (nf_l (nf_l hv0)))))) (nf_mk (nf_l (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_l (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c1 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c2 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c3 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c4 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c5 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c6 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c7 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c8 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c9 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c10 (nf_l (nf_l (nf_l (nf_l hv0)))))) (nf_c1 (nf_l (nf_l (nf_l hv0)))) (nf_c2 (nf_l (nf_l (nf_l hv0)))) (nf_c3 (nf_l (nf_l (nf_l hv0)))) (nf_c4 (nf_l (nf_l (nf_l hv0)))) (nf_c5 (nf_l (nf_l (nf_l hv0)))) (nf_c6 (nf_l (nf_l (nf_l hv0)))) (nf_c7 (nf_l (nf_l (nf_l hv0)))) (nf_c8 (nf_l (nf_l (nf_l hv0)))) (nf_c9 (nf_l (nf_l (nf_l hv0)))) (nf_c10 (nf_l (nf_l (nf_l hv0))))) (nf_mk (nf_mk (nf_mk (nf_mk (nf_l (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_l (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c1 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c2 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c3 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c4 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c5 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c6 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c7 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c8 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c9 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c10 (nf_l (nf_l (nf_l (nf_l hv0)))))) (nf_r (nf_l (nf_l (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))))) (nf_c1 (nf_l (nf_l (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))))) (nf_c2 (nf_l (nf_l (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))))) (nf_c3 (nf_l (nf_l (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))))) (nf_c4 (nf_l (nf_l (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))))) (nf_c5 (nf_l (nf_l (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))))) (nf_c6 (nf_l (nf_l (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))))) (nf_c7 (nf_l (nf_l (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))))) (nf_c8 (nf_l (nf_l (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))))) (nf_c9 (nf_l (nf_l (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))))) (nf_c10 (nf_l (nf_l (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))))) (nf_mk (nf_mk (nf_l (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_l (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c1 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c2 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c3 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c4 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c5 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c6 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c7 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c8 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c9 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c10 (nf_l (nf_l (nf_l (nf_l hv0)))))) (nf_mk (nf_mk (nf_mk (nf_l (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_l (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c1 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c2 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c3 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c4 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c5 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c6 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c7 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c8 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c9 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c10 (nf_l (nf_l (nf_l (nf_l hv0)))))) (nf_mk (nf_l (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_l (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c1 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c2 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c3 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c4 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c5 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c6 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c7 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c8 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c9 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c10 (nf_l (nf_l (nf_l (nf_l hv0)))))) (nf_c1 (nf_l (nf_l (nf_l hv0)))) (nf_c2 (nf_l (nf_l (nf_l hv0)))) (nf_c3 (nf_l (nf_l (nf_l hv0)))) (nf_c4 (nf_l (nf_l (nf_l hv0)))) (nf_c5 (nf_l (nf_l (nf_l hv0)))) (nf_c6 (nf_l (nf_l (nf_l hv0)))) (nf_c7 (nf_l (nf_l (nf_l hv0)))) (nf_c8 (nf_l (nf_l (nf_l hv0)))) (nf_c9 (nf_l (nf_l (nf_l hv0)))) (nf_c10 (nf_l (nf_l (nf_l hv0))))) (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))))) (nf_c1 (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))))) (nf_c2 (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))))) (nf_c3 (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))))) (nf_c4 (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))))) (nf_c5 (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))))) (nf_c6 (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))))) (nf_c7 (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))))) (nf_c8 (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))))) (nf_c9 (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))))) (nf_c10 (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))))))) (nf_c1 (nf_r (nf_l (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))))) (nf_c2 (nf_r (nf_l (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))))) (nf_c3 (nf_r (nf_l (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))))) (nf_c4 (nf_r (nf_l (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))))) (nf_c5 (nf_r (nf_l (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))))) (nf_c6 (nf_r (nf_l (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))))) (nf_c7 (nf_r (nf_l (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))))) (nf_c8 (nf_r (nf_l (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))))) (nf_c9 (nf_r (nf_l (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))))) (nf_c10 (nf_r (nf_l (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))))) (nf_c1 (nf_l (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))) (nf_c2 (nf_l (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))) (nf_c3 (nf_l (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))) (nf_c4 (nf_l (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))) (nf_c5 (nf_l (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))) (nf_c6 (nf_l (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))) (nf_c7 (nf_l (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))) (nf_c8 (nf_l (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))) (nf_c9 (nf_l (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))) (nf_c10 (nf_l (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))))) (nf_mk (nf_mk (nf_mk (nf_mk (nf_l (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_l (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c1 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c2 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c3 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c4 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c5 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c6 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c7 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c8 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c9 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c10 (nf_l (nf_l (nf_l (nf_l hv0)))))) (nf_mk (nf_l (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_l (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c1 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c2 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c3 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c4 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c5 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c6 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c7 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c8 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c9 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c10 (nf_l (nf_l (nf_l (nf_l hv0)))))) (nf_c1 (nf_l (nf_l (nf_l hv0)))) (nf_c2 (nf_l (nf_l (nf_l hv0)))) (nf_c3 (nf_l (nf_l (nf_l hv0)))) (nf_c4 (nf_l (nf_l (nf_l hv0)))) (nf_c5 (nf_l (nf_l (nf_l hv0)))) (nf_c6 (nf_l (nf_l (nf_l hv0)))) (nf_c7 (nf_l (nf_l (nf_l hv0)))) (nf_c8 (nf_l (nf_l (nf_l hv0)))) (nf_c9 (nf_l (nf_l (nf_l hv0)))) (nf_c10 (nf_l (nf_l (nf_l hv0))))) (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))))) (nf_c1 (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))))) (nf_c2 (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))))) (nf_c3 (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))))) (nf_c4 (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))))) (nf_c5 (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))))) (nf_c6 (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))))) (nf_c7 (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))))) (nf_c8 (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))))) (nf_c9 (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))))) (nf_c10 (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))))))) (nf_l (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c1 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))) (nf_c2 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))) (nf_c3 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))) (nf_c4 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))) (nf_c5 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))) (nf_c6 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))) (nf_c7 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))) (nf_c8 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))) (nf_c9 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))) (nf_c10 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))))) (nf_c1 (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))) (nf_c2 (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))) (nf_c3 (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))) (nf_c4 (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))) (nf_c5 (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))) (nf_c6 (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))) (nf_c7 (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))) (nf_c8 (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))) (nf_c9 (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))) (nf_c10 (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))) (nf_c1 (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))) (nf_c2 (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))) (nf_c3 (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))) (nf_c4 (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))) (nf_c5 (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))) (nf_c6 (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))) (nf_c7 (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))) (nf_c8 (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))) (nf_c9 (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))) (nf_c10 (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))) (nf_c1 (nf_l (nf_r (nf_r (nf_l hv0))))) (nf_c2 (nf_l (nf_r (nf_r (nf_l hv0))))) (nf_c3 (nf_l (nf_r (nf_r (nf_l hv0))))) (nf_c4 (nf_l (nf_r (nf_r (nf_l hv0))))) (nf_c5 (nf_l (nf_r (nf_r (nf_l hv0))))) (nf_c6 (nf_l (nf_r (nf_r (nf_l hv0))))) (nf_c7 (nf_l (nf_r (nf_r (nf_l hv0))))) (nf_c8 (nf_l (nf_r (nf_r (nf_l hv0))))) (nf_c9 (nf_l (nf_r (nf_r (nf_l hv0))))) (nf_c10 (nf_l (nf_r (nf_r (nf_l hv0)))))) (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))))) (nf_c1 (nf_r (nf_r (nf_l hv0)))) (nf_c2 (nf_r (nf_r (nf_l hv0)))) (nf_c3 (nf_r (nf_r (nf_l hv0)))) (nf_c4 (nf_r (nf_r (nf_l hv0)))) (nf_c5 (nf_r (nf_r (nf_l hv0)))) (nf_c6 (nf_r (nf_r (nf_l hv0)))) (nf_c7 (nf_r (nf_r (nf_l hv0)))) (nf_c8 (nf_r (nf_r (nf_l hv0)))) (nf_c9 (nf_r (nf_r (nf_l hv0)))) (nf_c10 (nf_r (nf_r (nf_l hv0)))))
  by_cases hc8 : c8 v0 v1
  · obtain ⟨p1028, p1029, p1030, p1031, ea, eb⟩ := c8_elim hc8
    have e15 := (ea).symm
    subst e15
    have e16 := (eb).symm
    subst e16
    rw [op_c8 p1028 p1029 p1030 p1031 hc1 hc2 hc3 hc4 hc5 hc6 hc7]
    exact (nf_mk (nf_mk (nf_mk (nf_mk (nf_l (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_l (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c1 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c2 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c3 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c4 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c5 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c6 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c7 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c8 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c9 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c10 (nf_l (nf_l (nf_l (nf_l hv0)))))) (nf_r (nf_l (nf_l (nf_r (nf_r (nf_l hv0)))))) (nf_c1 (nf_l (nf_l (nf_r (nf_r (nf_l hv0)))))) (nf_c2 (nf_l (nf_l (nf_r (nf_r (nf_l hv0)))))) (nf_c3 (nf_l (nf_l (nf_r (nf_r (nf_l hv0)))))) (nf_c4 (nf_l (nf_l (nf_r (nf_r (nf_l hv0)))))) (nf_c5 (nf_l (nf_l (nf_r (nf_r (nf_l hv0)))))) (nf_c6 (nf_l (nf_l (nf_r (nf_r (nf_l hv0)))))) (nf_c7 (nf_l (nf_l (nf_r (nf_r (nf_l hv0)))))) (nf_c8 (nf_l (nf_l (nf_r (nf_r (nf_l hv0)))))) (nf_c9 (nf_l (nf_l (nf_r (nf_r (nf_l hv0)))))) (nf_c10 (nf_l (nf_l (nf_r (nf_r (nf_l hv0))))))) (nf_mk (nf_mk (nf_l (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_l (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c1 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c2 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c3 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c4 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c5 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c6 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c7 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c8 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c9 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c10 (nf_l (nf_l (nf_l (nf_l hv0)))))) (nf_mk (nf_mk (nf_mk (nf_l (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_l (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c1 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c2 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c3 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c4 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c5 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c6 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c7 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c8 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c9 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c10 (nf_l (nf_l (nf_l (nf_l hv0)))))) (nf_mk (nf_l (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_l (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c1 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c2 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c3 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c4 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c5 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c6 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c7 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c8 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c9 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c10 (nf_l (nf_l (nf_l (nf_l hv0)))))) (nf_c1 (nf_l (nf_l (nf_l hv0)))) (nf_c2 (nf_l (nf_l (nf_l hv0)))) (nf_c3 (nf_l (nf_l (nf_l hv0)))) (nf_c4 (nf_l (nf_l (nf_l hv0)))) (nf_c5 (nf_l (nf_l (nf_l hv0)))) (nf_c6 (nf_l (nf_l (nf_l hv0)))) (nf_c7 (nf_l (nf_l (nf_l hv0)))) (nf_c8 (nf_l (nf_l (nf_l hv0)))) (nf_c9 (nf_l (nf_l (nf_l hv0)))) (nf_c10 (nf_l (nf_l (nf_l hv0))))) (nf_mk (nf_mk (nf_mk (nf_mk (nf_mk (nf_l (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_l (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c1 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c2 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c3 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c4 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c5 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c6 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c7 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c8 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c9 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c10 (nf_l (nf_l (nf_l (nf_l hv0)))))) (nf_mk (nf_l (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_l (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c1 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c2 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c3 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c4 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c5 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c6 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c7 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c8 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c9 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c10 (nf_l (nf_l (nf_l (nf_l hv0)))))) (nf_c1 (nf_l (nf_l (nf_l hv0)))) (nf_c2 (nf_l (nf_l (nf_l hv0)))) (nf_c3 (nf_l (nf_l (nf_l hv0)))) (nf_c4 (nf_l (nf_l (nf_l hv0)))) (nf_c5 (nf_l (nf_l (nf_l hv0)))) (nf_c6 (nf_l (nf_l (nf_l hv0)))) (nf_c7 (nf_l (nf_l (nf_l hv0)))) (nf_c8 (nf_l (nf_l (nf_l hv0)))) (nf_c9 (nf_l (nf_l (nf_l hv0)))) (nf_c10 (nf_l (nf_l (nf_l hv0))))) (nf_r (nf_l (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))))) (nf_c1 (nf_l (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))))) (nf_c2 (nf_l (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))))) (nf_c3 (nf_l (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))))) (nf_c4 (nf_l (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))))) (nf_c5 (nf_l (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))))) (nf_c6 (nf_l (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))))) (nf_c7 (nf_l (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))))) (nf_c8 (nf_l (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))))) (nf_c9 (nf_l (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))))) (nf_c10 (nf_l (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))))))) (nf_mk (nf_mk (nf_mk (nf_l (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_l (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c1 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c2 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c3 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c4 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c5 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c6 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c7 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c8 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c9 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c10 (nf_l (nf_l (nf_l (nf_l hv0)))))) (nf_mk (nf_l (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_l (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c1 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c2 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c3 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c4 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c5 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c6 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c7 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c8 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c9 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c10 (nf_l (nf_l (nf_l (nf_l hv0)))))) (nf_c1 (nf_l (nf_l (nf_l hv0)))) (nf_c2 (nf_l (nf_l (nf_l hv0)))) (nf_c3 (nf_l (nf_l (nf_l hv0)))) (nf_c4 (nf_l (nf_l (nf_l hv0)))) (nf_c5 (nf_l (nf_l (nf_l hv0)))) (nf_c6 (nf_l (nf_l (nf_l hv0)))) (nf_c7 (nf_l (nf_l (nf_l hv0)))) (nf_c8 (nf_l (nf_l (nf_l hv0)))) (nf_c9 (nf_l (nf_l (nf_l hv0)))) (nf_c10 (nf_l (nf_l (nf_l hv0))))) (nf_l (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c1 (nf_r (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))))) (nf_c2 (nf_r (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))))) (nf_c3 (nf_r (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))))) (nf_c4 (nf_r (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))))) (nf_c5 (nf_r (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))))) (nf_c6 (nf_r (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))))) (nf_c7 (nf_r (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))))) (nf_c8 (nf_r (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))))) (nf_c9 (nf_r (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))))) (nf_c10 (nf_r (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))))))) (nf_c1 (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))))) (nf_c2 (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))))) (nf_c3 (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))))) (nf_c4 (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))))) (nf_c5 (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))))) (nf_c6 (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))))) (nf_c7 (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))))) (nf_c8 (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))))) (nf_c9 (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))))) (nf_c10 (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))))) (nf_mk (nf_l (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_mk (nf_l (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_l (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c1 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c2 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c3 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c4 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c5 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c6 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c7 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c8 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c9 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c10 (nf_l (nf_l (nf_l (nf_l hv0)))))) (nf_c1 (nf_r (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))))) (nf_c2 (nf_r (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))))) (nf_c3 (nf_r (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))))) (nf_c4 (nf_r (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))))) (nf_c5 (nf_r (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))))) (nf_c6 (nf_r (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))))) (nf_c7 (nf_r (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))))) (nf_c8 (nf_r (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))))) (nf_c9 (nf_r (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))))) (nf_c10 (nf_r (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))))) (nf_c1 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))) (nf_c2 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))) (nf_c3 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))) (nf_c4 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))) (nf_c5 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))) (nf_c6 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))) (nf_c7 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))) (nf_c8 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))) (nf_c9 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))) (nf_c10 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))))) (nf_c1 (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))) (nf_c2 (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))) (nf_c3 (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))) (nf_c4 (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))) (nf_c5 (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))) (nf_c6 (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))) (nf_c7 (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))) (nf_c8 (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))) (nf_c9 (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))) (nf_c10 (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))) (nf_c1 (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))) (nf_c2 (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))) (nf_c3 (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))) (nf_c4 (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))) (nf_c5 (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))) (nf_c6 (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))) (nf_c7 (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))) (nf_c8 (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))) (nf_c9 (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))) (nf_c10 (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))) (nf_c1 (nf_l (nf_r (nf_r (nf_l hv0))))) (nf_c2 (nf_l (nf_r (nf_r (nf_l hv0))))) (nf_c3 (nf_l (nf_r (nf_r (nf_l hv0))))) (nf_c4 (nf_l (nf_r (nf_r (nf_l hv0))))) (nf_c5 (nf_l (nf_r (nf_r (nf_l hv0))))) (nf_c6 (nf_l (nf_r (nf_r (nf_l hv0))))) (nf_c7 (nf_l (nf_r (nf_r (nf_l hv0))))) (nf_c8 (nf_l (nf_r (nf_r (nf_l hv0))))) (nf_c9 (nf_l (nf_r (nf_r (nf_l hv0))))) (nf_c10 (nf_l (nf_r (nf_r (nf_l hv0)))))) (nf_mk (nf_mk (nf_mk (nf_mk (nf_l (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_l (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c1 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c2 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c3 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c4 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c5 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c6 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c7 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c8 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c9 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c10 (nf_l (nf_l (nf_l (nf_l hv0)))))) (nf_mk (nf_l (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_l (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c1 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c2 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c3 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c4 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c5 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c6 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c7 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c8 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c9 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c10 (nf_l (nf_l (nf_l (nf_l hv0)))))) (nf_c1 (nf_l (nf_l (nf_l hv0)))) (nf_c2 (nf_l (nf_l (nf_l hv0)))) (nf_c3 (nf_l (nf_l (nf_l hv0)))) (nf_c4 (nf_l (nf_l (nf_l hv0)))) (nf_c5 (nf_l (nf_l (nf_l hv0)))) (nf_c6 (nf_l (nf_l (nf_l hv0)))) (nf_c7 (nf_l (nf_l (nf_l hv0)))) (nf_c8 (nf_l (nf_l (nf_l hv0)))) (nf_c9 (nf_l (nf_l (nf_l hv0)))) (nf_c10 (nf_l (nf_l (nf_l hv0))))) (nf_mk (nf_mk (nf_mk (nf_mk (nf_mk (nf_l (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_l (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c1 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c2 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c3 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c4 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c5 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c6 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c7 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c8 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c9 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c10 (nf_l (nf_l (nf_l (nf_l hv0)))))) (nf_mk (nf_l (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_l (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c1 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c2 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c3 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c4 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c5 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c6 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c7 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c8 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c9 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c10 (nf_l (nf_l (nf_l (nf_l hv0)))))) (nf_c1 (nf_l (nf_l (nf_l hv0)))) (nf_c2 (nf_l (nf_l (nf_l hv0)))) (nf_c3 (nf_l (nf_l (nf_l hv0)))) (nf_c4 (nf_l (nf_l (nf_l hv0)))) (nf_c5 (nf_l (nf_l (nf_l hv0)))) (nf_c6 (nf_l (nf_l (nf_l hv0)))) (nf_c7 (nf_l (nf_l (nf_l hv0)))) (nf_c8 (nf_l (nf_l (nf_l hv0)))) (nf_c9 (nf_l (nf_l (nf_l hv0)))) (nf_c10 (nf_l (nf_l (nf_l hv0))))) (nf_r (nf_l (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))))) (nf_c1 (nf_l (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))))) (nf_c2 (nf_l (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))))) (nf_c3 (nf_l (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))))) (nf_c4 (nf_l (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))))) (nf_c5 (nf_l (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))))) (nf_c6 (nf_l (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))))) (nf_c7 (nf_l (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))))) (nf_c8 (nf_l (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))))) (nf_c9 (nf_l (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))))) (nf_c10 (nf_l (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))))))) (nf_mk (nf_mk (nf_mk (nf_l (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_l (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c1 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c2 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c3 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c4 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c5 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c6 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c7 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c8 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c9 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c10 (nf_l (nf_l (nf_l (nf_l hv0)))))) (nf_mk (nf_l (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_l (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c1 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c2 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c3 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c4 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c5 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c6 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c7 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c8 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c9 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c10 (nf_l (nf_l (nf_l (nf_l hv0)))))) (nf_c1 (nf_l (nf_l (nf_l hv0)))) (nf_c2 (nf_l (nf_l (nf_l hv0)))) (nf_c3 (nf_l (nf_l (nf_l hv0)))) (nf_c4 (nf_l (nf_l (nf_l hv0)))) (nf_c5 (nf_l (nf_l (nf_l hv0)))) (nf_c6 (nf_l (nf_l (nf_l hv0)))) (nf_c7 (nf_l (nf_l (nf_l hv0)))) (nf_c8 (nf_l (nf_l (nf_l hv0)))) (nf_c9 (nf_l (nf_l (nf_l hv0)))) (nf_c10 (nf_l (nf_l (nf_l hv0))))) (nf_l (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c1 (nf_r (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))))) (nf_c2 (nf_r (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))))) (nf_c3 (nf_r (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))))) (nf_c4 (nf_r (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))))) (nf_c5 (nf_r (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))))) (nf_c6 (nf_r (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))))) (nf_c7 (nf_r (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))))) (nf_c8 (nf_r (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))))) (nf_c9 (nf_r (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))))) (nf_c10 (nf_r (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))))))) (nf_c1 (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))))) (nf_c2 (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))))) (nf_c3 (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))))) (nf_c4 (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))))) (nf_c5 (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))))) (nf_c6 (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))))) (nf_c7 (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))))) (nf_c8 (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))))) (nf_c9 (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))))) (nf_c10 (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))))) (nf_mk (nf_l (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_mk (nf_l (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_l (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c1 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c2 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c3 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c4 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c5 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c6 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c7 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c8 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c9 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c10 (nf_l (nf_l (nf_l (nf_l hv0)))))) (nf_c1 (nf_r (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))))) (nf_c2 (nf_r (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))))) (nf_c3 (nf_r (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))))) (nf_c4 (nf_r (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))))) (nf_c5 (nf_r (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))))) (nf_c6 (nf_r (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))))) (nf_c7 (nf_r (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))))) (nf_c8 (nf_r (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))))) (nf_c9 (nf_r (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))))) (nf_c10 (nf_r (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))))) (nf_c1 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))) (nf_c2 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))) (nf_c3 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))) (nf_c4 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))) (nf_c5 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))) (nf_c6 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))) (nf_c7 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))) (nf_c8 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))) (nf_c9 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))) (nf_c10 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))))) (nf_c1 (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))) (nf_c2 (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))) (nf_c3 (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))) (nf_c4 (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))) (nf_c5 (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))) (nf_c6 (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))) (nf_c7 (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))) (nf_c8 (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))) (nf_c9 (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))) (nf_c10 (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))) (nf_l (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c1 (nf_r (nf_r (nf_r (nf_l hv0))))) (nf_c2 (nf_r (nf_r (nf_r (nf_l hv0))))) (nf_c3 (nf_r (nf_r (nf_r (nf_l hv0))))) (nf_c4 (nf_r (nf_r (nf_r (nf_l hv0))))) (nf_c5 (nf_r (nf_r (nf_r (nf_l hv0))))) (nf_c6 (nf_r (nf_r (nf_r (nf_l hv0))))) (nf_c7 (nf_r (nf_r (nf_r (nf_l hv0))))) (nf_c8 (nf_r (nf_r (nf_r (nf_l hv0))))) (nf_c9 (nf_r (nf_r (nf_r (nf_l hv0))))) (nf_c10 (nf_r (nf_r (nf_r (nf_l hv0)))))) (nf_c1 (nf_r (nf_r (nf_l hv0)))) (nf_c2 (nf_r (nf_r (nf_l hv0)))) (nf_c3 (nf_r (nf_r (nf_l hv0)))) (nf_c4 (nf_r (nf_r (nf_l hv0)))) (nf_c5 (nf_r (nf_r (nf_l hv0)))) (nf_c6 (nf_r (nf_r (nf_l hv0)))) (nf_c7 (nf_r (nf_r (nf_l hv0)))) (nf_c8 (nf_r (nf_r (nf_l hv0)))) (nf_c9 (nf_r (nf_r (nf_l hv0)))) (nf_c10 (nf_r (nf_r (nf_l hv0)))))
  by_cases hc9 : c9 v0 v1
  · obtain ⟨p1032, p1033, p1034, p1035, p1036, ea, eb⟩ := c9_elim hc9
    have e17 := (ea).symm
    subst e17
    have e18 := (eb).symm
    subst e18
    rw [op_c9 p1032 p1033 p1034 p1035 p1036 hc1 hc2 hc3 hc4 hc5 hc6 hc7 hc8]
    exact (nf_mk (nf_mk (nf_mk (nf_mk (nf_l (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_l (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c1 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c2 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c3 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c4 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c5 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c6 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c7 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c8 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c9 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c10 (nf_l (nf_l (nf_l (nf_l hv0)))))) (nf_r (nf_l (nf_l (nf_r (nf_r (nf_l hv0)))))) (nf_c1 (nf_l (nf_l (nf_r (nf_r (nf_l hv0)))))) (nf_c2 (nf_l (nf_l (nf_r (nf_r (nf_l hv0)))))) (nf_c3 (nf_l (nf_l (nf_r (nf_r (nf_l hv0)))))) (nf_c4 (nf_l (nf_l (nf_r (nf_r (nf_l hv0)))))) (nf_c5 (nf_l (nf_l (nf_r (nf_r (nf_l hv0)))))) (nf_c6 (nf_l (nf_l (nf_r (nf_r (nf_l hv0)))))) (nf_c7 (nf_l (nf_l (nf_r (nf_r (nf_l hv0)))))) (nf_c8 (nf_l (nf_l (nf_r (nf_r (nf_l hv0)))))) (nf_c9 (nf_l (nf_l (nf_r (nf_r (nf_l hv0)))))) (nf_c10 (nf_l (nf_l (nf_r (nf_r (nf_l hv0))))))) (nf_mk (nf_mk (nf_l (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_l (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c1 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c2 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c3 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c4 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c5 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c6 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c7 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c8 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c9 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c10 (nf_l (nf_l (nf_l (nf_l hv0)))))) (nf_mk (nf_mk (nf_mk (nf_l (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_l (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c1 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c2 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c3 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c4 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c5 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c6 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c7 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c8 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c9 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c10 (nf_l (nf_l (nf_l (nf_l hv0)))))) (nf_mk (nf_l (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_l (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c1 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c2 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c3 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c4 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c5 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c6 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c7 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c8 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c9 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c10 (nf_l (nf_l (nf_l (nf_l hv0)))))) (nf_c1 (nf_l (nf_l (nf_l hv0)))) (nf_c2 (nf_l (nf_l (nf_l hv0)))) (nf_c3 (nf_l (nf_l (nf_l hv0)))) (nf_c4 (nf_l (nf_l (nf_l hv0)))) (nf_c5 (nf_l (nf_l (nf_l hv0)))) (nf_c6 (nf_l (nf_l (nf_l hv0)))) (nf_c7 (nf_l (nf_l (nf_l hv0)))) (nf_c8 (nf_l (nf_l (nf_l hv0)))) (nf_c9 (nf_l (nf_l (nf_l hv0)))) (nf_c10 (nf_l (nf_l (nf_l hv0))))) (nf_mk (nf_mk (nf_mk (nf_mk (nf_mk (nf_l (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_l (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c1 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c2 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c3 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c4 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c5 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c6 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c7 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c8 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c9 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c10 (nf_l (nf_l (nf_l (nf_l hv0)))))) (nf_mk (nf_l (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_l (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c1 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c2 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c3 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c4 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c5 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c6 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c7 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c8 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c9 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c10 (nf_l (nf_l (nf_l (nf_l hv0)))))) (nf_c1 (nf_l (nf_l (nf_l hv0)))) (nf_c2 (nf_l (nf_l (nf_l hv0)))) (nf_c3 (nf_l (nf_l (nf_l hv0)))) (nf_c4 (nf_l (nf_l (nf_l hv0)))) (nf_c5 (nf_l (nf_l (nf_l hv0)))) (nf_c6 (nf_l (nf_l (nf_l hv0)))) (nf_c7 (nf_l (nf_l (nf_l hv0)))) (nf_c8 (nf_l (nf_l (nf_l hv0)))) (nf_c9 (nf_l (nf_l (nf_l hv0)))) (nf_c10 (nf_l (nf_l (nf_l hv0))))) (nf_r (nf_l (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))))) (nf_c1 (nf_l (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))))) (nf_c2 (nf_l (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))))) (nf_c3 (nf_l (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))))) (nf_c4 (nf_l (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))))) (nf_c5 (nf_l (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))))) (nf_c6 (nf_l (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))))) (nf_c7 (nf_l (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))))) (nf_c8 (nf_l (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))))) (nf_c9 (nf_l (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))))) (nf_c10 (nf_l (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))))))) (nf_mk (nf_mk (nf_mk (nf_l (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_l (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c1 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c2 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c3 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c4 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c5 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c6 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c7 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c8 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c9 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c10 (nf_l (nf_l (nf_l (nf_l hv0)))))) (nf_mk (nf_l (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_l (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c1 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c2 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c3 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c4 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c5 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c6 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c7 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c8 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c9 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c10 (nf_l (nf_l (nf_l (nf_l hv0)))))) (nf_c1 (nf_l (nf_l (nf_l hv0)))) (nf_c2 (nf_l (nf_l (nf_l hv0)))) (nf_c3 (nf_l (nf_l (nf_l hv0)))) (nf_c4 (nf_l (nf_l (nf_l hv0)))) (nf_c5 (nf_l (nf_l (nf_l hv0)))) (nf_c6 (nf_l (nf_l (nf_l hv0)))) (nf_c7 (nf_l (nf_l (nf_l hv0)))) (nf_c8 (nf_l (nf_l (nf_l hv0)))) (nf_c9 (nf_l (nf_l (nf_l hv0)))) (nf_c10 (nf_l (nf_l (nf_l hv0))))) (nf_l (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c1 (nf_r (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))))) (nf_c2 (nf_r (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))))) (nf_c3 (nf_r (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))))) (nf_c4 (nf_r (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))))) (nf_c5 (nf_r (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))))) (nf_c6 (nf_r (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))))) (nf_c7 (nf_r (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))))) (nf_c8 (nf_r (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))))) (nf_c9 (nf_r (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))))) (nf_c10 (nf_r (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))))))) (nf_c1 (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))))) (nf_c2 (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))))) (nf_c3 (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))))) (nf_c4 (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))))) (nf_c5 (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))))) (nf_c6 (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))))) (nf_c7 (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))))) (nf_c8 (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))))) (nf_c9 (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))))) (nf_c10 (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))))) (nf_r (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))) (nf_c1 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))) (nf_c2 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))) (nf_c3 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))) (nf_c4 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))) (nf_c5 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))) (nf_c6 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))) (nf_c7 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))) (nf_c8 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))) (nf_c9 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))) (nf_c10 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))))) (nf_c1 (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))) (nf_c2 (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))) (nf_c3 (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))) (nf_c4 (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))) (nf_c5 (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))) (nf_c6 (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))) (nf_c7 (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))) (nf_c8 (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))) (nf_c9 (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))) (nf_c10 (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))) (nf_c1 (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))) (nf_c2 (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))) (nf_c3 (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))) (nf_c4 (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))) (nf_c5 (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))) (nf_c6 (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))) (nf_c7 (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))) (nf_c8 (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))) (nf_c9 (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))) (nf_c10 (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))) (nf_c1 (nf_l (nf_r (nf_r (nf_l hv0))))) (nf_c2 (nf_l (nf_r (nf_r (nf_l hv0))))) (nf_c3 (nf_l (nf_r (nf_r (nf_l hv0))))) (nf_c4 (nf_l (nf_r (nf_r (nf_l hv0))))) (nf_c5 (nf_l (nf_r (nf_r (nf_l hv0))))) (nf_c6 (nf_l (nf_r (nf_r (nf_l hv0))))) (nf_c7 (nf_l (nf_r (nf_r (nf_l hv0))))) (nf_c8 (nf_l (nf_r (nf_r (nf_l hv0))))) (nf_c9 (nf_l (nf_r (nf_r (nf_l hv0))))) (nf_c10 (nf_l (nf_r (nf_r (nf_l hv0)))))) (nf_mk (nf_mk (nf_mk (nf_mk (nf_l (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_l (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c1 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c2 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c3 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c4 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c5 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c6 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c7 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c8 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c9 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c10 (nf_l (nf_l (nf_l (nf_l hv0)))))) (nf_mk (nf_l (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_l (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c1 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c2 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c3 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c4 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c5 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c6 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c7 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c8 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c9 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c10 (nf_l (nf_l (nf_l (nf_l hv0)))))) (nf_c1 (nf_l (nf_l (nf_l hv0)))) (nf_c2 (nf_l (nf_l (nf_l hv0)))) (nf_c3 (nf_l (nf_l (nf_l hv0)))) (nf_c4 (nf_l (nf_l (nf_l hv0)))) (nf_c5 (nf_l (nf_l (nf_l hv0)))) (nf_c6 (nf_l (nf_l (nf_l hv0)))) (nf_c7 (nf_l (nf_l (nf_l hv0)))) (nf_c8 (nf_l (nf_l (nf_l hv0)))) (nf_c9 (nf_l (nf_l (nf_l hv0)))) (nf_c10 (nf_l (nf_l (nf_l hv0))))) (nf_mk (nf_mk (nf_mk (nf_mk (nf_mk (nf_l (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_l (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c1 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c2 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c3 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c4 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c5 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c6 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c7 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c8 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c9 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c10 (nf_l (nf_l (nf_l (nf_l hv0)))))) (nf_mk (nf_l (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_l (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c1 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c2 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c3 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c4 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c5 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c6 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c7 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c8 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c9 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c10 (nf_l (nf_l (nf_l (nf_l hv0)))))) (nf_c1 (nf_l (nf_l (nf_l hv0)))) (nf_c2 (nf_l (nf_l (nf_l hv0)))) (nf_c3 (nf_l (nf_l (nf_l hv0)))) (nf_c4 (nf_l (nf_l (nf_l hv0)))) (nf_c5 (nf_l (nf_l (nf_l hv0)))) (nf_c6 (nf_l (nf_l (nf_l hv0)))) (nf_c7 (nf_l (nf_l (nf_l hv0)))) (nf_c8 (nf_l (nf_l (nf_l hv0)))) (nf_c9 (nf_l (nf_l (nf_l hv0)))) (nf_c10 (nf_l (nf_l (nf_l hv0))))) (nf_r (nf_l (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))))) (nf_c1 (nf_l (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))))) (nf_c2 (nf_l (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))))) (nf_c3 (nf_l (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))))) (nf_c4 (nf_l (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))))) (nf_c5 (nf_l (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))))) (nf_c6 (nf_l (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))))) (nf_c7 (nf_l (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))))) (nf_c8 (nf_l (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))))) (nf_c9 (nf_l (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))))) (nf_c10 (nf_l (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))))))) (nf_mk (nf_mk (nf_mk (nf_l (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_l (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c1 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c2 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c3 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c4 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c5 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c6 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c7 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c8 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c9 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c10 (nf_l (nf_l (nf_l (nf_l hv0)))))) (nf_mk (nf_l (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_l (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c1 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c2 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c3 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c4 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c5 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c6 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c7 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c8 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c9 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c10 (nf_l (nf_l (nf_l (nf_l hv0)))))) (nf_c1 (nf_l (nf_l (nf_l hv0)))) (nf_c2 (nf_l (nf_l (nf_l hv0)))) (nf_c3 (nf_l (nf_l (nf_l hv0)))) (nf_c4 (nf_l (nf_l (nf_l hv0)))) (nf_c5 (nf_l (nf_l (nf_l hv0)))) (nf_c6 (nf_l (nf_l (nf_l hv0)))) (nf_c7 (nf_l (nf_l (nf_l hv0)))) (nf_c8 (nf_l (nf_l (nf_l hv0)))) (nf_c9 (nf_l (nf_l (nf_l hv0)))) (nf_c10 (nf_l (nf_l (nf_l hv0))))) (nf_l (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c1 (nf_r (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))))) (nf_c2 (nf_r (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))))) (nf_c3 (nf_r (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))))) (nf_c4 (nf_r (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))))) (nf_c5 (nf_r (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))))) (nf_c6 (nf_r (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))))) (nf_c7 (nf_r (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))))) (nf_c8 (nf_r (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))))) (nf_c9 (nf_r (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))))) (nf_c10 (nf_r (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))))))) (nf_c1 (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))))) (nf_c2 (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))))) (nf_c3 (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))))) (nf_c4 (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))))) (nf_c5 (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))))) (nf_c6 (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))))) (nf_c7 (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))))) (nf_c8 (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))))) (nf_c9 (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))))) (nf_c10 (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))))) (nf_r (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))) (nf_c1 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))) (nf_c2 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))) (nf_c3 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))) (nf_c4 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))) (nf_c5 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))) (nf_c6 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))) (nf_c7 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))) (nf_c8 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))) (nf_c9 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))) (nf_c10 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))))) (nf_c1 (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))) (nf_c2 (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))) (nf_c3 (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))) (nf_c4 (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))) (nf_c5 (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))) (nf_c6 (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))) (nf_c7 (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))) (nf_c8 (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))) (nf_c9 (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))) (nf_c10 (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))) (nf_l (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c1 (nf_r (nf_r (nf_r (nf_l hv0))))) (nf_c2 (nf_r (nf_r (nf_r (nf_l hv0))))) (nf_c3 (nf_r (nf_r (nf_r (nf_l hv0))))) (nf_c4 (nf_r (nf_r (nf_r (nf_l hv0))))) (nf_c5 (nf_r (nf_r (nf_r (nf_l hv0))))) (nf_c6 (nf_r (nf_r (nf_r (nf_l hv0))))) (nf_c7 (nf_r (nf_r (nf_r (nf_l hv0))))) (nf_c8 (nf_r (nf_r (nf_r (nf_l hv0))))) (nf_c9 (nf_r (nf_r (nf_r (nf_l hv0))))) (nf_c10 (nf_r (nf_r (nf_r (nf_l hv0)))))) (nf_c1 (nf_r (nf_r (nf_l hv0)))) (nf_c2 (nf_r (nf_r (nf_l hv0)))) (nf_c3 (nf_r (nf_r (nf_l hv0)))) (nf_c4 (nf_r (nf_r (nf_l hv0)))) (nf_c5 (nf_r (nf_r (nf_l hv0)))) (nf_c6 (nf_r (nf_r (nf_l hv0)))) (nf_c7 (nf_r (nf_r (nf_l hv0)))) (nf_c8 (nf_r (nf_r (nf_l hv0)))) (nf_c9 (nf_r (nf_r (nf_l hv0)))) (nf_c10 (nf_r (nf_r (nf_l hv0)))))
  by_cases hc10 : c10 v0 v1
  · obtain ⟨p1037, p1038, p1039, p1040, ea, eb⟩ := c10_elim hc10
    have e19 := (ea).symm
    subst e19
    have e20 := (eb).symm
    subst e20
    rw [op_c10 p1037 p1038 p1039 p1040 hc1 hc2 hc3 hc4 hc5 hc6 hc7 hc8 hc9]
    exact (nf_mk (nf_mk (nf_mk (nf_mk (nf_l (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_l (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c1 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c2 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c3 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c4 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c5 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c6 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c7 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c8 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c9 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c10 (nf_l (nf_l (nf_l (nf_l hv0)))))) (nf_r (nf_l (nf_l (nf_r (nf_r (nf_l hv0)))))) (nf_c1 (nf_l (nf_l (nf_r (nf_r (nf_l hv0)))))) (nf_c2 (nf_l (nf_l (nf_r (nf_r (nf_l hv0)))))) (nf_c3 (nf_l (nf_l (nf_r (nf_r (nf_l hv0)))))) (nf_c4 (nf_l (nf_l (nf_r (nf_r (nf_l hv0)))))) (nf_c5 (nf_l (nf_l (nf_r (nf_r (nf_l hv0)))))) (nf_c6 (nf_l (nf_l (nf_r (nf_r (nf_l hv0)))))) (nf_c7 (nf_l (nf_l (nf_r (nf_r (nf_l hv0)))))) (nf_c8 (nf_l (nf_l (nf_r (nf_r (nf_l hv0)))))) (nf_c9 (nf_l (nf_l (nf_r (nf_r (nf_l hv0)))))) (nf_c10 (nf_l (nf_l (nf_r (nf_r (nf_l hv0))))))) (nf_mk (nf_mk (nf_l (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_l (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c1 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c2 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c3 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c4 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c5 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c6 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c7 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c8 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c9 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c10 (nf_l (nf_l (nf_l (nf_l hv0)))))) (nf_mk (nf_mk (nf_mk (nf_l (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_l (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c1 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c2 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c3 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c4 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c5 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c6 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c7 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c8 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c9 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c10 (nf_l (nf_l (nf_l (nf_l hv0)))))) (nf_mk (nf_l (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_l (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c1 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c2 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c3 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c4 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c5 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c6 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c7 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c8 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c9 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c10 (nf_l (nf_l (nf_l (nf_l hv0)))))) (nf_c1 (nf_l (nf_l (nf_l hv0)))) (nf_c2 (nf_l (nf_l (nf_l hv0)))) (nf_c3 (nf_l (nf_l (nf_l hv0)))) (nf_c4 (nf_l (nf_l (nf_l hv0)))) (nf_c5 (nf_l (nf_l (nf_l hv0)))) (nf_c6 (nf_l (nf_l (nf_l hv0)))) (nf_c7 (nf_l (nf_l (nf_l hv0)))) (nf_c8 (nf_l (nf_l (nf_l hv0)))) (nf_c9 (nf_l (nf_l (nf_l hv0)))) (nf_c10 (nf_l (nf_l (nf_l hv0))))) (nf_mk (nf_mk (nf_mk (nf_mk (nf_l (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_l (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c1 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c2 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c3 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c4 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c5 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c6 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c7 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c8 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c9 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c10 (nf_l (nf_l (nf_l (nf_l hv0)))))) (nf_r (nf_l (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))))) (nf_c1 (nf_l (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))))) (nf_c2 (nf_l (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))))) (nf_c3 (nf_l (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))))) (nf_c4 (nf_l (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))))) (nf_c5 (nf_l (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))))) (nf_c6 (nf_l (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))))) (nf_c7 (nf_l (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))))) (nf_c8 (nf_l (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))))) (nf_c9 (nf_l (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))))) (nf_c10 (nf_l (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))))))) (nf_mk (nf_mk (nf_l (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_l (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c1 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c2 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c3 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c4 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c5 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c6 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c7 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c8 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c9 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c10 (nf_l (nf_l (nf_l (nf_l hv0)))))) (nf_mk (nf_mk (nf_mk (nf_l (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_l (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c1 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c2 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c3 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c4 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c5 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c6 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c7 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c8 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c9 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c10 (nf_l (nf_l (nf_l (nf_l hv0)))))) (nf_mk (nf_l (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_l (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c1 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c2 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c3 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c4 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c5 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c6 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c7 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c8 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c9 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c10 (nf_l (nf_l (nf_l (nf_l hv0)))))) (nf_c1 (nf_l (nf_l (nf_l hv0)))) (nf_c2 (nf_l (nf_l (nf_l hv0)))) (nf_c3 (nf_l (nf_l (nf_l hv0)))) (nf_c4 (nf_l (nf_l (nf_l hv0)))) (nf_c5 (nf_l (nf_l (nf_l hv0)))) (nf_c6 (nf_l (nf_l (nf_l hv0)))) (nf_c7 (nf_l (nf_l (nf_l hv0)))) (nf_c8 (nf_l (nf_l (nf_l hv0)))) (nf_c9 (nf_l (nf_l (nf_l hv0)))) (nf_c10 (nf_l (nf_l (nf_l hv0))))) (nf_l (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c1 (nf_r (nf_r (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))))))) (nf_c2 (nf_r (nf_r (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))))))) (nf_c3 (nf_r (nf_r (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))))))) (nf_c4 (nf_r (nf_r (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))))))) (nf_c5 (nf_r (nf_r (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))))))) (nf_c6 (nf_r (nf_r (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))))))) (nf_c7 (nf_r (nf_r (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))))))) (nf_c8 (nf_r (nf_r (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))))))) (nf_c9 (nf_r (nf_r (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))))))) (nf_c10 (nf_r (nf_r (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))))))) (nf_c1 (nf_r (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))))) (nf_c2 (nf_r (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))))) (nf_c3 (nf_r (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))))) (nf_c4 (nf_r (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))))) (nf_c5 (nf_r (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))))) (nf_c6 (nf_r (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))))) (nf_c7 (nf_r (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))))) (nf_c8 (nf_r (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))))) (nf_c9 (nf_r (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))))) (nf_c10 (nf_r (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))))))) (nf_c1 (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))))) (nf_c2 (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))))) (nf_c3 (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))))) (nf_c4 (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))))) (nf_c5 (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))))) (nf_c6 (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))))) (nf_c7 (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))))) (nf_c8 (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))))) (nf_c9 (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))))) (nf_c10 (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))))) (nf_mk (nf_mk (nf_mk (nf_mk (nf_l (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_l (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c1 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c2 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c3 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c4 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c5 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c6 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c7 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c8 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c9 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c10 (nf_l (nf_l (nf_l (nf_l hv0)))))) (nf_mk (nf_l (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_l (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c1 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c2 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c3 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c4 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c5 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c6 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c7 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c8 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c9 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c10 (nf_l (nf_l (nf_l (nf_l hv0)))))) (nf_c1 (nf_l (nf_l (nf_l hv0)))) (nf_c2 (nf_l (nf_l (nf_l hv0)))) (nf_c3 (nf_l (nf_l (nf_l hv0)))) (nf_c4 (nf_l (nf_l (nf_l hv0)))) (nf_c5 (nf_l (nf_l (nf_l hv0)))) (nf_c6 (nf_l (nf_l (nf_l hv0)))) (nf_c7 (nf_l (nf_l (nf_l hv0)))) (nf_c8 (nf_l (nf_l (nf_l hv0)))) (nf_c9 (nf_l (nf_l (nf_l hv0)))) (nf_c10 (nf_l (nf_l (nf_l hv0))))) (nf_l (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c1 (nf_r (nf_r (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))))))) (nf_c2 (nf_r (nf_r (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))))))) (nf_c3 (nf_r (nf_r (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))))))) (nf_c4 (nf_r (nf_r (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))))))) (nf_c5 (nf_r (nf_r (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))))))) (nf_c6 (nf_r (nf_r (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))))))) (nf_c7 (nf_r (nf_r (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))))))) (nf_c8 (nf_r (nf_r (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))))))) (nf_c9 (nf_r (nf_r (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))))))) (nf_c10 (nf_r (nf_r (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))))))) (nf_l (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c1 (nf_r (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))))) (nf_c2 (nf_r (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))))) (nf_c3 (nf_r (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))))) (nf_c4 (nf_r (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))))) (nf_c5 (nf_r (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))))) (nf_c6 (nf_r (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))))) (nf_c7 (nf_r (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))))) (nf_c8 (nf_r (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))))) (nf_c9 (nf_r (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))))) (nf_c10 (nf_r (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))))) (nf_c1 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))) (nf_c2 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))) (nf_c3 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))) (nf_c4 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))) (nf_c5 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))) (nf_c6 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))) (nf_c7 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))) (nf_c8 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))) (nf_c9 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))) (nf_c10 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))))) (nf_c1 (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))) (nf_c2 (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))) (nf_c3 (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))) (nf_c4 (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))) (nf_c5 (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))) (nf_c6 (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))) (nf_c7 (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))) (nf_c8 (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))) (nf_c9 (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))) (nf_c10 (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))) (nf_c1 (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))) (nf_c2 (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))) (nf_c3 (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))) (nf_c4 (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))) (nf_c5 (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))) (nf_c6 (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))) (nf_c7 (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))) (nf_c8 (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))) (nf_c9 (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))) (nf_c10 (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))) (nf_c1 (nf_l (nf_r (nf_r (nf_l hv0))))) (nf_c2 (nf_l (nf_r (nf_r (nf_l hv0))))) (nf_c3 (nf_l (nf_r (nf_r (nf_l hv0))))) (nf_c4 (nf_l (nf_r (nf_r (nf_l hv0))))) (nf_c5 (nf_l (nf_r (nf_r (nf_l hv0))))) (nf_c6 (nf_l (nf_r (nf_r (nf_l hv0))))) (nf_c7 (nf_l (nf_r (nf_r (nf_l hv0))))) (nf_c8 (nf_l (nf_r (nf_r (nf_l hv0))))) (nf_c9 (nf_l (nf_r (nf_r (nf_l hv0))))) (nf_c10 (nf_l (nf_r (nf_r (nf_l hv0)))))) (nf_mk (nf_mk (nf_mk (nf_mk (nf_l (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_l (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c1 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c2 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c3 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c4 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c5 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c6 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c7 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c8 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c9 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c10 (nf_l (nf_l (nf_l (nf_l hv0)))))) (nf_mk (nf_l (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_l (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c1 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c2 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c3 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c4 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c5 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c6 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c7 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c8 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c9 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c10 (nf_l (nf_l (nf_l (nf_l hv0)))))) (nf_c1 (nf_l (nf_l (nf_l hv0)))) (nf_c2 (nf_l (nf_l (nf_l hv0)))) (nf_c3 (nf_l (nf_l (nf_l hv0)))) (nf_c4 (nf_l (nf_l (nf_l hv0)))) (nf_c5 (nf_l (nf_l (nf_l hv0)))) (nf_c6 (nf_l (nf_l (nf_l hv0)))) (nf_c7 (nf_l (nf_l (nf_l hv0)))) (nf_c8 (nf_l (nf_l (nf_l hv0)))) (nf_c9 (nf_l (nf_l (nf_l hv0)))) (nf_c10 (nf_l (nf_l (nf_l hv0))))) (nf_mk (nf_mk (nf_mk (nf_mk (nf_l (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_l (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c1 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c2 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c3 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c4 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c5 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c6 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c7 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c8 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c9 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c10 (nf_l (nf_l (nf_l (nf_l hv0)))))) (nf_r (nf_l (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))))) (nf_c1 (nf_l (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))))) (nf_c2 (nf_l (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))))) (nf_c3 (nf_l (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))))) (nf_c4 (nf_l (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))))) (nf_c5 (nf_l (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))))) (nf_c6 (nf_l (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))))) (nf_c7 (nf_l (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))))) (nf_c8 (nf_l (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))))) (nf_c9 (nf_l (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))))) (nf_c10 (nf_l (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))))))) (nf_mk (nf_mk (nf_l (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_l (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c1 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c2 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c3 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c4 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c5 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c6 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c7 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c8 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c9 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c10 (nf_l (nf_l (nf_l (nf_l hv0)))))) (nf_mk (nf_mk (nf_mk (nf_l (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_l (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c1 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c2 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c3 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c4 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c5 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c6 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c7 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c8 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c9 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c10 (nf_l (nf_l (nf_l (nf_l hv0)))))) (nf_mk (nf_l (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_l (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c1 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c2 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c3 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c4 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c5 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c6 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c7 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c8 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c9 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c10 (nf_l (nf_l (nf_l (nf_l hv0)))))) (nf_c1 (nf_l (nf_l (nf_l hv0)))) (nf_c2 (nf_l (nf_l (nf_l hv0)))) (nf_c3 (nf_l (nf_l (nf_l hv0)))) (nf_c4 (nf_l (nf_l (nf_l hv0)))) (nf_c5 (nf_l (nf_l (nf_l hv0)))) (nf_c6 (nf_l (nf_l (nf_l hv0)))) (nf_c7 (nf_l (nf_l (nf_l hv0)))) (nf_c8 (nf_l (nf_l (nf_l hv0)))) (nf_c9 (nf_l (nf_l (nf_l hv0)))) (nf_c10 (nf_l (nf_l (nf_l hv0))))) (nf_l (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c1 (nf_r (nf_r (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))))))) (nf_c2 (nf_r (nf_r (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))))))) (nf_c3 (nf_r (nf_r (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))))))) (nf_c4 (nf_r (nf_r (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))))))) (nf_c5 (nf_r (nf_r (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))))))) (nf_c6 (nf_r (nf_r (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))))))) (nf_c7 (nf_r (nf_r (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))))))) (nf_c8 (nf_r (nf_r (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))))))) (nf_c9 (nf_r (nf_r (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))))))) (nf_c10 (nf_r (nf_r (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))))))) (nf_c1 (nf_r (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))))) (nf_c2 (nf_r (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))))) (nf_c3 (nf_r (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))))) (nf_c4 (nf_r (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))))) (nf_c5 (nf_r (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))))) (nf_c6 (nf_r (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))))) (nf_c7 (nf_r (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))))) (nf_c8 (nf_r (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))))) (nf_c9 (nf_r (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))))) (nf_c10 (nf_r (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))))))) (nf_c1 (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))))) (nf_c2 (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))))) (nf_c3 (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))))) (nf_c4 (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))))) (nf_c5 (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))))) (nf_c6 (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))))) (nf_c7 (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))))) (nf_c8 (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))))) (nf_c9 (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))))) (nf_c10 (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))))) (nf_mk (nf_mk (nf_mk (nf_mk (nf_l (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_l (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c1 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c2 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c3 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c4 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c5 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c6 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c7 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c8 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c9 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c10 (nf_l (nf_l (nf_l (nf_l hv0)))))) (nf_mk (nf_l (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_l (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c1 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c2 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c3 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c4 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c5 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c6 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c7 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c8 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c9 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c10 (nf_l (nf_l (nf_l (nf_l hv0)))))) (nf_c1 (nf_l (nf_l (nf_l hv0)))) (nf_c2 (nf_l (nf_l (nf_l hv0)))) (nf_c3 (nf_l (nf_l (nf_l hv0)))) (nf_c4 (nf_l (nf_l (nf_l hv0)))) (nf_c5 (nf_l (nf_l (nf_l hv0)))) (nf_c6 (nf_l (nf_l (nf_l hv0)))) (nf_c7 (nf_l (nf_l (nf_l hv0)))) (nf_c8 (nf_l (nf_l (nf_l hv0)))) (nf_c9 (nf_l (nf_l (nf_l hv0)))) (nf_c10 (nf_l (nf_l (nf_l hv0))))) (nf_l (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c1 (nf_r (nf_r (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))))))) (nf_c2 (nf_r (nf_r (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))))))) (nf_c3 (nf_r (nf_r (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))))))) (nf_c4 (nf_r (nf_r (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))))))) (nf_c5 (nf_r (nf_r (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))))))) (nf_c6 (nf_r (nf_r (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))))))) (nf_c7 (nf_r (nf_r (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))))))) (nf_c8 (nf_r (nf_r (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))))))) (nf_c9 (nf_r (nf_r (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))))))) (nf_c10 (nf_r (nf_r (nf_l (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))))))) (nf_l (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c1 (nf_r (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))))) (nf_c2 (nf_r (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))))) (nf_c3 (nf_r (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))))) (nf_c4 (nf_r (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))))) (nf_c5 (nf_r (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))))) (nf_c6 (nf_r (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))))) (nf_c7 (nf_r (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))))) (nf_c8 (nf_r (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))))) (nf_c9 (nf_r (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))))) (nf_c10 (nf_r (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))))) (nf_c1 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))) (nf_c2 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))) (nf_c3 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))) (nf_c4 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))) (nf_c5 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))) (nf_c6 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))) (nf_c7 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))) (nf_c8 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))) (nf_c9 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))) (nf_c10 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))))) (nf_c1 (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))) (nf_c2 (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))) (nf_c3 (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))) (nf_c4 (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))) (nf_c5 (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))) (nf_c6 (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))) (nf_c7 (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))) (nf_c8 (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))) (nf_c9 (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))) (nf_c10 (nf_r (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))) (nf_l (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c1 (nf_r (nf_r (nf_r (nf_l hv0))))) (nf_c2 (nf_r (nf_r (nf_r (nf_l hv0))))) (nf_c3 (nf_r (nf_r (nf_r (nf_l hv0))))) (nf_c4 (nf_r (nf_r (nf_r (nf_l hv0))))) (nf_c5 (nf_r (nf_r (nf_r (nf_l hv0))))) (nf_c6 (nf_r (nf_r (nf_r (nf_l hv0))))) (nf_c7 (nf_r (nf_r (nf_r (nf_l hv0))))) (nf_c8 (nf_r (nf_r (nf_r (nf_l hv0))))) (nf_c9 (nf_r (nf_r (nf_r (nf_l hv0))))) (nf_c10 (nf_r (nf_r (nf_r (nf_l hv0)))))) (nf_c1 (nf_r (nf_r (nf_l hv0)))) (nf_c2 (nf_r (nf_r (nf_l hv0)))) (nf_c3 (nf_r (nf_r (nf_l hv0)))) (nf_c4 (nf_r (nf_r (nf_l hv0)))) (nf_c5 (nf_r (nf_r (nf_l hv0)))) (nf_c6 (nf_r (nf_r (nf_l hv0)))) (nf_c7 (nf_r (nf_r (nf_l hv0)))) (nf_c8 (nf_r (nf_r (nf_l hv0)))) (nf_c9 (nf_r (nf_r (nf_l hv0)))) (nf_c10 (nf_r (nf_r (nf_l hv0)))))
  rw [op_free hc1 hc2 hc3 hc4 hc5 hc6 hc7 hc8 hc9 hc10]
  exact nf_mk hv0 hv1 hc1 hc2 hc3 hc4 hc5 hc6 hc7 hc8 hc9 hc10

theorem law (v0 v1 v2 : Tr) (hv0 : NF v0) (hv1 : NF v1) (hv2 : NF v2) : v0 = (op (op (op (op (op v1 v1) v2) (op (op v1 v1) v0)) (op v0 v1)) v1) := by
  have hn21 := ref1 v1
  have hn22 := ref2 v1
  have hn23 := ref3 v1
  have hn24 := ref4 v1
  have hn25 := ref5 v1
  have hn26 := ref6 v1
  have hn27 := ref7 v1
  have hn28 := ref8 v1
  have hn29 := ref9 v1
  have hn30 := ref10 v1
  rw [op_free hn21 hn22 hn23 hn24 hn25 hn26 hn27 hn28 hn29 hn30]
  have hn31 := ref11 v1 v2
  have hn32 := ref12 v1 v2
  have hn33 := ref13 v1 v2
  have hn34 := ref14 v1 v2
  have hn35 := ref15 v1 v2
  have hn36 := ref16 v1 v2
  have hn37 := ref17 v1 v2
  have hn38 := ref18 v1 v2
  have hn39 := ref19 v1 v2
  have hn40 := ref20 v1 v2
  rw [op_free hn31 hn32 hn33 hn34 hn35 hn36 hn37 hn38 hn39 hn40]
  have hn41 := ref11 v1 v0
  have hn42 := ref12 v1 v0
  have hn43 := ref13 v1 v0
  have hn44 := ref14 v1 v0
  have hn45 := ref15 v1 v0
  have hn46 := ref16 v1 v0
  have hn47 := ref17 v1 v0
  have hn48 := ref18 v1 v0
  have hn49 := ref19 v1 v0
  have hn50 := ref20 v1 v0
  rw [op_free hn41 hn42 hn43 hn44 hn45 hn46 hn47 hn48 hn49 hn50]
  have hn51 := ref21 v1 v2 v0
  have hn52 := ref22 v1 v2 v0
  have hn53 := ref23 v1 v2 v0
  have hn54 := ref24 v1 v2 v0
  have hn55 := ref25 v1 v2 v0
  have hn56 := ref26 v1 v2 v0
  have hn57 := ref27 v1 v2 v0
  have hn58 := ref28 v1 v2 v0
  have hn59 := ref29 v1 v2 v0
  have hn60 := ref30 v1 v2 v0
  rw [op_free hn51 hn52 hn53 hn54 hn55 hn56 hn57 hn58 hn59 hn60]
  by_cases hm61 : c1 v0 v1
  · obtain ⟨p1041, p1042, p1043, ea62, eb63⟩ := c1_elim hm61
    have e64 := (ea62).symm
    subst e64
    have e65 := eb63
    subst e65
    rw [op_c1 v1 p1042 p1043]
    have hn66 := ref31 v1 v2 p1042 p1043
    by_cases hm67 : c2 (node (node (node v1 v1) v2) (node (node v1 v1) (node (node (node (node v1 v1) p1042) (node (node v1 v1) p1043)) (node p1043 v1)))) p1043
    · obtain ⟨p1044, p1045, p1046, p1047, ea68, eb69⟩ := c2_elim hm67
      have e70 := Tr.node.inj ea68
      have e71 := Tr.node.inj e70.1
      have e72 := Tr.node.inj e71.1
      have e73 := (e72.1).symm
      subst e73
      have e74 := e72.2
      subst e74
      have e75 := (e71.2).symm
      subst e75
      have e76 := e70.2
      subst e76
      have e77 := eb69
      subst e77
      rw [op_c2 p1043 (node p1043 p1043) p1046 (node (node (node p1043 p1043) (node p1043 p1043)) (node (node (node (node (node p1043 p1043) (node p1043 p1043)) p1042) (node (node (node p1043 p1043) (node p1043 p1043)) p1043)) (node p1043 (node p1043 p1043)))) hn66]
      have hn78 := ref32 p1043 p1046 p1042
      have hn79 := ref33 p1043 p1046 p1042
      have hn80 := ref34 p1043 p1046 p1042
      rw [op_c4 p1043 p1046 p1042 hn78 hn79 hn80]
    have hn81 := ref35 v1 v2 p1042 p1043
    have hn82 := ref36 v1 v2 p1042 p1043
    have hn83 := ref37 v1 v2 p1042 p1043
    have hn84 := ref38 v1 v2 p1042 p1043
    have hn85 := ref39 v1 v2 p1042 p1043
    have hn86 := ref40 v1 v2 p1042 p1043
    have hn87 := ref41 v1 v2 p1042 p1043
    have hn88 := ref42 v1 v2 p1042 p1043
    rw [op_free hn66 hm67 hn81 hn82 hn83 hn84 hn85 hn86 hn87 hn88]
    have hn89 := ref43 v1 v2 p1042 p1043
    rw [op_c2 v1 v2 p1042 p1043 hn89]
  by_cases hm90 : c2 v0 v1
  · obtain ⟨p1048, p1049, p1050, p1051, ea91, eb92⟩ := c2_elim hm90
    have e93 := (ea91).symm
    subst e93
    have e94 := eb92
    subst e94
    rw [op_c2 v1 p1049 p1050 p1051 hm61]
    have hn95 := ref44 v1 v2 p1049 p1050 p1051
    have hn96 := ref45 v1 v2 p1049 p1050 p1051
    have hn97 := ref46 v1 v2 p1049 p1050 p1051
    have hn98 := ref47 v1 v2 p1049 p1050 p1051
    have hn99 := ref48 v1 v2 p1049 p1050 p1051
    have hn100 := ref49 v1 v2 p1049 p1050 p1051
    have hn101 := ref50 v1 v2 p1049 p1050 p1051
    have hn102 := ref51 v1 v2 p1049 p1050 p1051
    have hn103 := ref52 v1 v2 p1049 p1050 p1051
    have hn104 := ref53 v1 v2 p1049 p1050 p1051
    rw [op_free hn95 hn96 hn97 hn98 hn99 hn100 hn101 hn102 hn103 hn104]
    have hn105 := ref54 v1 v2 p1049 p1050 p1051
    have hn106 := ref55 v1 v2 p1049 p1050 p1051
    rw [op_c3 v1 v2 p1049 p1050 p1051 (node p1051 v1) hn105 hn106]
  by_cases hm107 : c3 v0 v1
  · obtain ⟨p1052, p1053, p1054, p1055, p1056, p1057, ea108, eb109⟩ := c3_elim hm107
    have e110 := (ea108).symm
    subst e110
    have e111 := eb109
    subst e111
    rw [op_c3 v1 p1053 p1054 p1055 p1056 p1057 hm61 hm90]
    have hn112 := ref56 v1 v2 p1053 p1054 p1055 p1056 p1057
    have hn113 := ref57 v1 v2 p1053 p1054 p1055 p1056 p1057
    have hn114 := ref58 v1 v2 p1053 p1054 p1055 p1056 p1057
    have hn115 := ref59 v1 v2 p1053 p1054 p1055 p1056 p1057
    have hn116 := ref60 v1 v2 p1053 p1054 p1055 p1056 p1057
    have hn117 := ref61 v1 v2 p1053 p1054 p1055 p1056 p1057
    have hn118 := ref62 v1 v2 p1053 p1054 p1055 p1056 p1057
    have hn119 := ref63 v1 v2 p1053 p1054 p1055 p1056 p1057
    have hn120 := ref64 v1 v2 p1053 p1054 p1055 p1056 p1057
    have hn121 := ref65 v1 v2 p1053 p1054 p1055 p1056 p1057
    rw [op_free hn112 hn113 hn114 hn115 hn116 hn117 hn118 hn119 hn120 hn121]
    have hn122 := ref66 v1 v2 p1053 p1054 p1055 p1056 p1057
    have hn123 := ref67 v1 v2 p1053 p1054 p1055 p1056 p1057
    rw [op_c3 v1 v2 p1053 p1054 (node (node (node (node v1 v1) p1055) (node (node v1 v1) p1056)) p1057) p1056 hn122 hn123]
  by_cases hm124 : c4 v0 v1
  · obtain ⟨p1058, p1059, p1060, ea125, eb126⟩ := c4_elim hm124
    have e127 := (ea125).symm
    subst e127
    have e128 := (eb126).symm
    subst e128
    rw [op_c4 p1058 p1059 p1060 hm61 hm90 hm107]
    have hn129 := ref68 p1058 v2 p1059 p1060
    have hn130 := ref69 p1058 v2 p1059 p1060
    have hn131 := ref70 p1058 v2 p1059 p1060
    have hn132 := ref71 p1058 v2 p1059 p1060
    have hn133 := ref72 p1058 v2 p1059 p1060
    have hn134 := ref73 p1058 v2 p1059 p1060
    have hn135 := ref74 p1058 v2 p1059 p1060
    have hn136 := ref75 p1058 v2 p1059 p1060
    have hn137 := ref76 p1058 v2 p1059 p1060
    have hn138 := ref77 p1058 v2 p1059 p1060
    rw [op_free hn129 hn130 hn131 hn132 hn133 hn134 hn135 hn136 hn137 hn138]
    have hn139 := ref78 p1058 v2 p1059 p1060
    have hn140 := ref79 p1058 v2 p1059 p1060
    have hn141 := ref80 p1058 v2 p1059 p1060
    have hn142 := ref81 p1058 v2 p1059 p1060
    have hn143 := ref82 p1058 v2 p1059 p1060
    have hn144 := ref83 p1058 v2 p1059 p1060
    have hn145 := ref84 p1058 v2 p1059 p1060
    rw [op_c8 p1058 v2 p1059 p1060 hn139 hn140 hn141 hn142 hn143 hn144 hn145]
  by_cases hm146 : c5 v0 v1
  · obtain ⟨p1061, p1062, p1063, ea147, eb148⟩ := c5_elim hm146
    have e149 := (ea147).symm
    subst e149
    have e150 := (eb148).symm
    subst e150
    rw [op_c5 p1061 p1062 p1063 hm61 hm90 hm107 hm124]
    have hn151 := ref85 p1061 v2 p1062 p1063
    have hn152 := ref86 p1061 v2 p1062 p1063
    have hn153 := ref87 p1061 v2 p1062 p1063
    have hn154 := ref88 p1061 v2 p1062 p1063
    have hn155 := ref89 p1061 v2 p1062 p1063
    have hn156 := ref90 p1061 v2 p1062 p1063
    have hn157 := ref91 p1061 v2 p1062 p1063
    have hn158 := ref92 p1061 v2 p1062 p1063
    have hn159 := ref93 p1061 v2 p1062 p1063
    have hn160 := ref94 p1061 v2 p1062 p1063
    rw [op_free hn151 hn152 hn153 hn154 hn155 hn156 hn157 hn158 hn159 hn160]
    have hn161 := ref95 p1061 v2 p1062 p1063
    have hn162 := ref96 p1061 v2 p1062 p1063
    rw [op_c3 (node p1061 p1061) v2 p1062 p1063 (node (node p1061 p1061) (node p1061 p1061)) p1061 hn161 hn162]
  by_cases hm163 : c6 v0 v1
  · obtain ⟨p1064, p1065, p1066, ea164, eb165⟩ := c6_elim hm163
    have e166 := (ea164).symm
    subst e166
    have e167 := (eb165).symm
    subst e167
    rw [op_c6 p1064 p1065 p1066 hm61 hm90 hm107 hm124 hm146]
    have hn168 := ref97 p1064 v2 p1065 p1066
    have hn169 := ref98 p1064 v2 p1065 p1066
    have hn170 := ref99 p1064 v2 p1065 p1066
    have hn171 := ref100 p1064 v2 p1065 p1066
    have hn172 := ref101 p1064 v2 p1065 p1066
    have hn173 := ref102 p1064 v2 p1065 p1066
    have hn174 := ref103 p1064 v2 p1065 p1066
    have hn175 := ref104 p1064 v2 p1065 p1066
    have hn176 := ref105 p1064 v2 p1065 p1066
    have hn177 := ref106 p1064 v2 p1065 p1066
    rw [op_free hn168 hn169 hn170 hn171 hn172 hn173 hn174 hn175 hn176 hn177]
    have hn178 := ref107 p1064 v2 p1065 p1066
    have hn179 := ref108 p1064 v2 p1065 p1066
    have hn180 := ref109 p1064 v2 p1065 p1066
    have hn181 := ref110 p1064 v2 p1065 p1066
    have hn182 := ref111 p1064 v2 p1065 p1066
    have hn183 := ref112 p1064 v2 p1065 p1066
    rw [op_c7 p1064 v2 p1065 p1066 (node (node p1064 p1064) (node p1064 p1064)) hn178 hn179 hn180 hn181 hn182 hn183]
  by_cases hm184 : c7 v0 v1
  · obtain ⟨p1067, p1068, p1069, p1070, p1071, ea185, eb186⟩ := c7_elim hm184
    have e187 := (ea185).symm
    subst e187
    have e188 := (eb186).symm
    subst e188
    rw [op_c7 p1067 p1068 p1069 p1070 p1071 hm61 hm90 hm107 hm124 hm146 hm163]
    have hn189 := ref113 p1067 v2 p1068 p1069 p1070 p1071
    have hn190 := ref114 p1067 v2 p1068 p1069 p1070 p1071
    have hn191 := ref115 p1067 v2 p1068 p1069 p1070 p1071
    have hn192 := ref116 p1067 v2 p1068 p1069 p1070 p1071
    have hn193 := ref117 p1067 v2 p1068 p1069 p1070 p1071
    have hn194 := ref118 p1067 v2 p1068 p1069 p1070 p1071
    have hn195 := ref119 p1067 v2 p1068 p1069 p1070 p1071
    have hn196 := ref120 p1067 v2 p1068 p1069 p1070 p1071
    have hn197 := ref121 p1067 v2 p1068 p1069 p1070 p1071
    have hn198 := ref122 p1067 v2 p1068 p1069 p1070 p1071
    rw [op_free hn189 hn190 hn191 hn192 hn193 hn194 hn195 hn196 hn197 hn198]
    have hn199 := ref123 p1067 v2 p1068 p1069 p1070 p1071
    have hn200 := ref124 p1067 v2 p1068 p1069 p1070 p1071
    rw [op_c3 (node p1067 p1067) v2 p1068 p1069 (node (node (node (node p1067 p1067) p1070) (node (node p1067 p1067) (node (node (node p1067 p1067) (node p1067 p1067)) p1071))) (node (node (node (node p1067 p1067) (node p1067 p1067)) p1071) p1067)) p1071 hn199 hn200]
  by_cases hm201 : c8 v0 v1
  · obtain ⟨p1072, p1073, p1074, p1075, ea202, eb203⟩ := c8_elim hm201
    have e204 := (ea202).symm
    subst e204
    have e205 := (eb203).symm
    subst e205
    rw [op_c8 p1072 p1073 p1074 p1075 hm61 hm90 hm107 hm124 hm146 hm163 hm184]
    have hn206 := ref125 p1072 v2 p1073 p1074 p1075
    have hn207 := ref126 p1072 v2 p1073 p1074 p1075
    have hn208 := ref127 p1072 v2 p1073 p1074 p1075
    have hn209 := ref128 p1072 v2 p1073 p1074 p1075
    have hn210 := ref129 p1072 v2 p1073 p1074 p1075
    have hn211 := ref130 p1072 v2 p1073 p1074 p1075
    have hn212 := ref131 p1072 v2 p1073 p1074 p1075
    have hn213 := ref132 p1072 v2 p1073 p1074 p1075
    have hn214 := ref133 p1072 v2 p1073 p1074 p1075
    have hn215 := ref134 p1072 v2 p1073 p1074 p1075
    rw [op_free hn206 hn207 hn208 hn209 hn210 hn211 hn212 hn213 hn214 hn215]
    have hn216 := ref135 p1072 v2 p1073 p1074 p1075
    have hn217 := ref136 p1072 v2 p1073 p1074 p1075
    have hn218 := ref137 p1072 v2 p1073 p1074 p1075
    have hn219 := ref138 p1072 v2 p1073 p1074 p1075
    have hn220 := ref139 p1072 v2 p1073 p1074 p1075
    have hn221 := ref140 p1072 v2 p1073 p1074 p1075
    rw [op_c7 p1072 v2 p1073 p1074 (node (node (node (node (node p1072 p1072) (node p1072 p1072)) p1075) (node (node (node p1072 p1072) (node p1072 p1072)) p1072)) (node p1072 (node p1072 p1072))) hn216 hn217 hn218 hn219 hn220 hn221]
  by_cases hm222 : c9 v0 v1
  · obtain ⟨p1076, p1077, p1078, p1079, p1080, ea223, eb224⟩ := c9_elim hm222
    have e225 := (ea223).symm
    subst e225
    have e226 := (eb224).symm
    subst e226
    rw [op_c9 p1076 p1077 p1078 p1079 p1080 hm61 hm90 hm107 hm124 hm146 hm163 hm184 hm201]
    have hn227 := ref141 p1076 v2 p1077 p1078 p1079 p1080
    have hn228 := ref142 p1076 v2 p1077 p1078 p1079 p1080
    have hn229 := ref143 p1076 v2 p1077 p1078 p1079 p1080
    have hn230 := ref144 p1076 v2 p1077 p1078 p1079 p1080
    have hn231 := ref145 p1076 v2 p1077 p1078 p1079 p1080
    have hn232 := ref146 p1076 v2 p1077 p1078 p1079 p1080
    have hn233 := ref147 p1076 v2 p1077 p1078 p1079 p1080
    have hn234 := ref148 p1076 v2 p1077 p1078 p1079 p1080
    have hn235 := ref149 p1076 v2 p1077 p1078 p1079 p1080
    have hn236 := ref150 p1076 v2 p1077 p1078 p1079 p1080
    rw [op_free hn227 hn228 hn229 hn230 hn231 hn232 hn233 hn234 hn235 hn236]
    have hn237 := ref151 p1076 v2 p1077 p1078 p1079 p1080
    have hn238 := ref152 p1076 v2 p1077 p1078 p1079 p1080
    have hn239 := ref153 p1076 v2 p1077 p1078 p1079 p1080
    have hn240 := ref154 p1076 v2 p1077 p1078 p1079 p1080
    have hn241 := ref155 p1076 v2 p1077 p1078 p1079 p1080
    have hn242 := ref156 p1076 v2 p1077 p1078 p1079 p1080
    rw [op_c7 p1076 v2 p1077 p1078 (node (node (node (node (node p1076 p1076) (node p1076 p1076)) p1079) (node (node (node p1076 p1076) (node p1076 p1076)) p1076)) p1080) hn237 hn238 hn239 hn240 hn241 hn242]
  by_cases hm243 : c10 v0 v1
  · obtain ⟨p1081, p1082, p1083, p1084, ea244, eb245⟩ := c10_elim hm243
    have e246 := (ea244).symm
    subst e246
    have e247 := (eb245).symm
    subst e247
    rw [op_c10 p1081 p1082 p1083 p1084 hm61 hm90 hm107 hm124 hm146 hm163 hm184 hm201 hm222]
    have hn248 := ref157 p1081 v2 p1082 p1083 p1084
    have hn249 := ref158 p1081 v2 p1082 p1083 p1084
    have hn250 := ref159 p1081 v2 p1082 p1083 p1084
    have hn251 := ref160 p1081 v2 p1082 p1083 p1084
    have hn252 := ref161 p1081 v2 p1082 p1083 p1084
    have hn253 := ref162 p1081 v2 p1082 p1083 p1084
    have hn254 := ref163 p1081 v2 p1082 p1083 p1084
    have hn255 := ref164 p1081 v2 p1082 p1083 p1084
    have hn256 := ref165 p1081 v2 p1082 p1083 p1084
    have hn257 := ref166 p1081 v2 p1082 p1083 p1084
    rw [op_free hn248 hn249 hn250 hn251 hn252 hn253 hn254 hn255 hn256 hn257]
    have hn258 := ref167 p1081 v2 p1082 p1083 p1084
    have hn259 := ref168 p1081 v2 p1082 p1083 p1084
    have hn260 := ref169 p1081 v2 p1082 p1083 p1084
    have hn261 := ref170 p1081 v2 p1082 p1083 p1084
    have hn262 := ref171 p1081 v2 p1082 p1083 p1084
    have hn263 := ref172 p1081 v2 p1082 p1083 p1084
    rw [op_c7 p1081 v2 p1082 p1083 (node (node (node (node p1081 p1081) p1084) (node (node p1081 p1081) (node (node (node p1081 p1081) (node p1081 p1081)) p1081))) (node (node (node (node p1081 p1081) (node p1081 p1081)) p1081) p1081)) hn258 hn259 hn260 hn261 hn262 hn263]
  rw [op_free hm61 hm90 hm107 hm124 hm146 hm163 hm184 hm201 hm222 hm243]
  have hn264 := ref173 v1 v2 v0
  have hn265 := ref174 v1 v2 v0
  have hn266 := ref175 v1 v2 v0
  have hn267 := ref176 v1 v2 v0
  have hn268 := ref177 v1 v2 v0
  have hn269 := ref178 v1 v2 v0
  have hn270 := ref179 v1 v2 v0
  have hn271 := ref180 v1 v2 v0
  have hn272 := ref181 v1 v2 v0
  have hn273 := ref182 v1 v2 v0
  rw [op_free hn264 hn265 hn266 hn267 hn268 hn269 hn270 hn271 hn272 hn273]
  rw [op_c1 v1 v2 v0]

abbrev M : Type := {t : Tr // NF t}
def mop (a b : M) : M := ⟨op a.1 b.1, op_nf a.2 b.2⟩
theorem law_M (v0 v1 v2 : M) : v0 = (mop (mop (mop (mop (mop v1 v1) v2) (mop (mop v1 v1) v0)) (mop v0 v1)) v1) :=
  Subtype.ext (law v0.1 v1.1 v2.1 v0.2 v1.2 v2.2)

/-- the model: an infinite magma (a copy of Nat inside) in which  x = ((((y*y)*z)*((y*y)*x))*(x*y))*y  holds -/
theorem model : ∃ (M : Type) (f : M → M → M) (e : Nat → M), (∀ i j : Nat, e i = e j → i = j) ∧
    ∀ (v0 v1 v2 : M), v0 = (f (f (f (f (f v1 v1) v2) (f (f v1 v1) v0)) (f v0 v1)) v1) :=
  ⟨M, mop, fun i => ⟨leaf i, trivial⟩, fun i j h => Tr.leaf.inj (congrArg Subtype.val h), law_M⟩

end MDLab.TM10.A7afd48ccad

#print axioms MDLab.TM10.A7afd48ccad.model
