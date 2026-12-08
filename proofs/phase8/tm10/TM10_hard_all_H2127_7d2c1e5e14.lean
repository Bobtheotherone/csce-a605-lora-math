/-!
# A term model for  x = (y*((((x*x)*y)*(z*x))*x))*y  (6 rules; mode nf; the law itself)

Written by p8/leanmodel10.py from an exact completion (p8/kb9.py).  Carrier: the binary trees in normal form (no subterm is an instance of a left side);
product: the first rule whose left side the pair matches, else the node.  Core Lean 4, no imports.
-/

set_option linter.unusedVariables false

namespace MDLab.TM10.A7d2c1e5e14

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

/-- rule 1:  (node X0 (node (node (node (node X1 X1) X0) (node X2 X1)) X1)) * X0  ->  X1 -/
def c1 (a b : Tr) : Prop := a = (node (l a) (node (node (node (node (l (l (l (l (r a))))) (l (l (l (l (r a)))))) (l a)) (node (l (r (l (r a)))) (l (l (l (l (r a))))))) (l (l (l (l (r a))))))) ∧ b = (l a)

instance (a b : Tr) : Decidable (c1 a b) := by unfold c1; exact inferInstance

theorem c1_elim {a b : Tr} (h : c1 a b) : ∃ X0 X1 X2, a = (node X0 (node (node (node (node X1 X1) X0) (node X2 X1)) X1)) ∧ b = X0 :=
  ⟨(l a), (l (l (l (l (r a))))), (l (r (l (r a)))), h.1, h.2⟩

theorem c1_intro (X0 X1 X2 : Tr) : c1 (node X0 (node (node (node (node X1 X1) X0) (node X2 X1)) X1)) X0 := by
  simp [c1, l, r]

/-- rule 2:  (node X0 (node (node (node (node X1 X1) X0) X2) X1)) * X0  ->  X1 -/
def c2 (a b : Tr) : Prop := a = (node (l a) (node (node (node (node (l (l (l (l (r a))))) (l (l (l (l (r a)))))) (l a)) (r (l (r a)))) (l (l (l (l (r a))))))) ∧ b = (l a)

instance (a b : Tr) : Decidable (c2 a b) := by unfold c2; exact inferInstance

theorem c2_elim {a b : Tr} (h : c2 a b) : ∃ X0 X1 X2, a = (node X0 (node (node (node (node X1 X1) X0) X2) X1)) ∧ b = X0 :=
  ⟨(l a), (l (l (l (l (r a))))), (r (l (r a))), h.1, h.2⟩

theorem c2_intro (X0 X1 X2 : Tr) : c2 (node X0 (node (node (node (node X1 X1) X0) X2) X1)) X0 := by
  simp [c2, l, r]

/-- rule 3:  (node (node (node (node (node X0 X0) (node X1 X1)) X2) X0) (node X0 X1)) * (node (node (node (node X0 X0) (node X1 X1)) X2) X0)  ->  X1 -/
def c3 (a b : Tr) : Prop := a = (node (node (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (l (r (l (l (l a))))) (l (r (l (l (l a))))))) (r (l (l a)))) (l (l (l (l (l a)))))) (node (l (l (l (l (l a))))) (l (r (l (l (l a))))))) ∧ b = (node (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (l (r (l (l (l a))))) (l (r (l (l (l a))))))) (r (l (l a)))) (l (l (l (l (l a))))))

instance (a b : Tr) : Decidable (c3 a b) := by unfold c3; exact inferInstance

theorem c3_elim {a b : Tr} (h : c3 a b) : ∃ X0 X1 X2, a = (node (node (node (node (node X0 X0) (node X1 X1)) X2) X0) (node X0 X1)) ∧ b = (node (node (node (node X0 X0) (node X1 X1)) X2) X0) :=
  ⟨(l (l (l (l (l a))))), (l (r (l (l (l a))))), (r (l (l a))), h.1, h.2⟩

theorem c3_intro (X0 X1 X2 : Tr) : c3 (node (node (node (node (node X0 X0) (node X1 X1)) X2) X0) (node X0 X1)) (node (node (node (node X0 X0) (node X1 X1)) X2) X0) := by
  simp [c3, l, r]

/-- rule 4:  (node (node (node (node (node (node X0 (node (node (node (node X1 X1) X0) X2) X1)) (node X0 (node (node (node (node X1 X1) X0) X2) X1))) (node X0 X0)) X3) (node X0 (node (node (node (node X1 X1) X0) X2) X1))) X1) * (node (node (node (node (node X0 (node (node (node (node X1 X1) X0) X2) X1)) (node X0 (node (node (node (node X1 X1) X0) X2) X1))) (node X0 X0)) X3) (node X0 (node (node (node (node X1 X1) X0) X2) X1)))  ->  X0 -/
def c4 (a b : Tr) : Prop := a = (node (node (node (node (node (node (l (l (l (l (l (l a)))))) (node (node (node (node (l (l (l (l (r (l (l (l (l (l a)))))))))) (l (l (l (l (r (l (l (l (l (l a))))))))))) (l (l (l (l (l (l a))))))) (r (l (r (l (l (l (l (l a))))))))) (l (l (l (l (r (l (l (l (l (l a)))))))))))) (node (l (l (l (l (l (l a)))))) (node (node (node (node (l (l (l (l (r (l (l (l (l (l a)))))))))) (l (l (l (l (r (l (l (l (l (l a))))))))))) (l (l (l (l (l (l a))))))) (r (l (r (l (l (l (l (l a))))))))) (l (l (l (l (r (l (l (l (l (l a))))))))))))) (node (l (l (l (l (l (l a)))))) (l (l (l (l (l (l a)))))))) (r (l (l a)))) (node (l (l (l (l (l (l a)))))) (node (node (node (node (l (l (l (l (r (l (l (l (l (l a)))))))))) (l (l (l (l (r (l (l (l (l (l a))))))))))) (l (l (l (l (l (l a))))))) (r (l (r (l (l (l (l (l a))))))))) (l (l (l (l (r (l (l (l (l (l a))))))))))))) (l (l (l (l (r (l (l (l (l (l a))))))))))) ∧ b = (node (node (node (node (node (l (l (l (l (l (l a)))))) (node (node (node (node (l (l (l (l (r (l (l (l (l (l a)))))))))) (l (l (l (l (r (l (l (l (l (l a))))))))))) (l (l (l (l (l (l a))))))) (r (l (r (l (l (l (l (l a))))))))) (l (l (l (l (r (l (l (l (l (l a)))))))))))) (node (l (l (l (l (l (l a)))))) (node (node (node (node (l (l (l (l (r (l (l (l (l (l a)))))))))) (l (l (l (l (r (l (l (l (l (l a))))))))))) (l (l (l (l (l (l a))))))) (r (l (r (l (l (l (l (l a))))))))) (l (l (l (l (r (l (l (l (l (l a))))))))))))) (node (l (l (l (l (l (l a)))))) (l (l (l (l (l (l a)))))))) (r (l (l a)))) (node (l (l (l (l (l (l a)))))) (node (node (node (node (l (l (l (l (r (l (l (l (l (l a)))))))))) (l (l (l (l (r (l (l (l (l (l a))))))))))) (l (l (l (l (l (l a))))))) (r (l (r (l (l (l (l (l a))))))))) (l (l (l (l (r (l (l (l (l (l a)))))))))))))

instance (a b : Tr) : Decidable (c4 a b) := by unfold c4; exact inferInstance

theorem c4_elim {a b : Tr} (h : c4 a b) : ∃ X0 X1 X2 X3, a = (node (node (node (node (node (node X0 (node (node (node (node X1 X1) X0) X2) X1)) (node X0 (node (node (node (node X1 X1) X0) X2) X1))) (node X0 X0)) X3) (node X0 (node (node (node (node X1 X1) X0) X2) X1))) X1) ∧ b = (node (node (node (node (node X0 (node (node (node (node X1 X1) X0) X2) X1)) (node X0 (node (node (node (node X1 X1) X0) X2) X1))) (node X0 X0)) X3) (node X0 (node (node (node (node X1 X1) X0) X2) X1))) :=
  ⟨(l (l (l (l (l (l a)))))), (l (l (l (l (r (l (l (l (l (l a)))))))))), (r (l (r (l (l (l (l (l a)))))))), (r (l (l a))), h.1, h.2⟩

theorem c4_intro (X0 X1 X2 X3 : Tr) : c4 (node (node (node (node (node (node X0 (node (node (node (node X1 X1) X0) X2) X1)) (node X0 (node (node (node (node X1 X1) X0) X2) X1))) (node X0 X0)) X3) (node X0 (node (node (node (node X1 X1) X0) X2) X1))) X1) (node (node (node (node (node X0 (node (node (node (node X1 X1) X0) X2) X1)) (node X0 (node (node (node (node X1 X1) X0) X2) X1))) (node X0 X0)) X3) (node X0 (node (node (node (node X1 X1) X0) X2) X1))) := by
  simp [c4, l, r]

/-- rule 5:  (node (node (node (node (node (node (node (node (node (node X0 X0) (node X1 X1)) X2) X0) X3) (node (node (node (node (node X0 X0) (node X1 X1)) X2) X0) X3)) (node (node (node (node (node X0 X0) (node X1 X1)) X2) X0) (node (node (node (node X0 X0) (node X1 X1)) X2) X0))) X4) (node (node (node (node (node X0 X0) (node X1 X1)) X2) X0) X3)) X1) * (node (node (node (node (node (node (node (node (node X0 X0) (node X1 X1)) X2) X0) X3) (node (node (node (node (node X0 X0) (node X1 X1)) X2) X0) X3)) (node (node (node (node (node X0 X0) (node X1 X1)) X2) X0) (node (node (node (node X0 X0) (node X1 X1)) X2) X0))) X4) (node (node (node (node (node X0 X0) (node X1 X1)) X2) X0) X3))  ->  (node (node (node (node X0 X0) (node X1 X1)) X2) X0) -/
def c5 (a b : Tr) : Prop := a = (node (node (node (node (node (node (node (node (node (node (l (l (l (l (l (l (l (l (l (l a)))))))))) (l (l (l (l (l (l (l (l (l (l a))))))))))) (node (l (r (l (l (l (l (l (l (l (l a)))))))))) (l (r (l (l (l (l (l (l (l (l a)))))))))))) (r (l (l (l (l (l (l (l a))))))))) (l (l (l (l (l (l (l (l (l (l a))))))))))) (r (l (l (l (l (l a))))))) (node (node (node (node (node (l (l (l (l (l (l (l (l (l (l a)))))))))) (l (l (l (l (l (l (l (l (l (l a))))))))))) (node (l (r (l (l (l (l (l (l (l (l a)))))))))) (l (r (l (l (l (l (l (l (l (l a)))))))))))) (r (l (l (l (l (l (l (l a))))))))) (l (l (l (l (l (l (l (l (l (l a))))))))))) (r (l (l (l (l (l a)))))))) (node (node (node (node (node (l (l (l (l (l (l (l (l (l (l a)))))))))) (l (l (l (l (l (l (l (l (l (l a))))))))))) (node (l (r (l (l (l (l (l (l (l (l a)))))))))) (l (r (l (l (l (l (l (l (l (l a)))))))))))) (r (l (l (l (l (l (l (l a))))))))) (l (l (l (l (l (l (l (l (l (l a))))))))))) (node (node (node (node (l (l (l (l (l (l (l (l (l (l a)))))))))) (l (l (l (l (l (l (l (l (l (l a))))))))))) (node (l (r (l (l (l (l (l (l (l (l a)))))))))) (l (r (l (l (l (l (l (l (l (l a)))))))))))) (r (l (l (l (l (l (l (l a))))))))) (l (l (l (l (l (l (l (l (l (l a))))))))))))) (r (l (l a)))) (node (node (node (node (node (l (l (l (l (l (l (l (l (l (l a)))))))))) (l (l (l (l (l (l (l (l (l (l a))))))))))) (node (l (r (l (l (l (l (l (l (l (l a)))))))))) (l (r (l (l (l (l (l (l (l (l a)))))))))))) (r (l (l (l (l (l (l (l a))))))))) (l (l (l (l (l (l (l (l (l (l a))))))))))) (r (l (l (l (l (l a)))))))) (l (r (l (l (l (l (l (l (l (l a))))))))))) ∧ b = (node (node (node (node (node (node (node (node (node (l (l (l (l (l (l (l (l (l (l a)))))))))) (l (l (l (l (l (l (l (l (l (l a))))))))))) (node (l (r (l (l (l (l (l (l (l (l a)))))))))) (l (r (l (l (l (l (l (l (l (l a)))))))))))) (r (l (l (l (l (l (l (l a))))))))) (l (l (l (l (l (l (l (l (l (l a))))))))))) (r (l (l (l (l (l a))))))) (node (node (node (node (node (l (l (l (l (l (l (l (l (l (l a)))))))))) (l (l (l (l (l (l (l (l (l (l a))))))))))) (node (l (r (l (l (l (l (l (l (l (l a)))))))))) (l (r (l (l (l (l (l (l (l (l a)))))))))))) (r (l (l (l (l (l (l (l a))))))))) (l (l (l (l (l (l (l (l (l (l a))))))))))) (r (l (l (l (l (l a)))))))) (node (node (node (node (node (l (l (l (l (l (l (l (l (l (l a)))))))))) (l (l (l (l (l (l (l (l (l (l a))))))))))) (node (l (r (l (l (l (l (l (l (l (l a)))))))))) (l (r (l (l (l (l (l (l (l (l a)))))))))))) (r (l (l (l (l (l (l (l a))))))))) (l (l (l (l (l (l (l (l (l (l a))))))))))) (node (node (node (node (l (l (l (l (l (l (l (l (l (l a)))))))))) (l (l (l (l (l (l (l (l (l (l a))))))))))) (node (l (r (l (l (l (l (l (l (l (l a)))))))))) (l (r (l (l (l (l (l (l (l (l a)))))))))))) (r (l (l (l (l (l (l (l a))))))))) (l (l (l (l (l (l (l (l (l (l a))))))))))))) (r (l (l a)))) (node (node (node (node (node (l (l (l (l (l (l (l (l (l (l a)))))))))) (l (l (l (l (l (l (l (l (l (l a))))))))))) (node (l (r (l (l (l (l (l (l (l (l a)))))))))) (l (r (l (l (l (l (l (l (l (l a)))))))))))) (r (l (l (l (l (l (l (l a))))))))) (l (l (l (l (l (l (l (l (l (l a))))))))))) (r (l (l (l (l (l a))))))))

instance (a b : Tr) : Decidable (c5 a b) := by unfold c5; exact inferInstance

theorem c5_elim {a b : Tr} (h : c5 a b) : ∃ X0 X1 X2 X3 X4, a = (node (node (node (node (node (node (node (node (node (node X0 X0) (node X1 X1)) X2) X0) X3) (node (node (node (node (node X0 X0) (node X1 X1)) X2) X0) X3)) (node (node (node (node (node X0 X0) (node X1 X1)) X2) X0) (node (node (node (node X0 X0) (node X1 X1)) X2) X0))) X4) (node (node (node (node (node X0 X0) (node X1 X1)) X2) X0) X3)) X1) ∧ b = (node (node (node (node (node (node (node (node (node X0 X0) (node X1 X1)) X2) X0) X3) (node (node (node (node (node X0 X0) (node X1 X1)) X2) X0) X3)) (node (node (node (node (node X0 X0) (node X1 X1)) X2) X0) (node (node (node (node X0 X0) (node X1 X1)) X2) X0))) X4) (node (node (node (node (node X0 X0) (node X1 X1)) X2) X0) X3)) :=
  ⟨(l (l (l (l (l (l (l (l (l (l a)))))))))), (l (r (l (l (l (l (l (l (l (l a)))))))))), (r (l (l (l (l (l (l (l a)))))))), (r (l (l (l (l (l a)))))), (r (l (l a))), h.1, h.2⟩

theorem c5_intro (X0 X1 X2 X3 X4 : Tr) : c5 (node (node (node (node (node (node (node (node (node (node X0 X0) (node X1 X1)) X2) X0) X3) (node (node (node (node (node X0 X0) (node X1 X1)) X2) X0) X3)) (node (node (node (node (node X0 X0) (node X1 X1)) X2) X0) (node (node (node (node X0 X0) (node X1 X1)) X2) X0))) X4) (node (node (node (node (node X0 X0) (node X1 X1)) X2) X0) X3)) X1) (node (node (node (node (node (node (node (node (node X0 X0) (node X1 X1)) X2) X0) X3) (node (node (node (node (node X0 X0) (node X1 X1)) X2) X0) X3)) (node (node (node (node (node X0 X0) (node X1 X1)) X2) X0) (node (node (node (node X0 X0) (node X1 X1)) X2) X0))) X4) (node (node (node (node (node X0 X0) (node X1 X1)) X2) X0) X3)) := by
  simp [c5, l, r]

/-- rule 6:  (node (node (node (node (node X0 X0) (node (node (node (node (node (node X0 X0) (node X0 X0)) (node X1 X1)) X0) (node X0 X0)) (node (node (node (node (node X0 X0) (node X0 X0)) (node X1 X1)) X0) (node X0 X0)))) X2) X0) X1) * (node (node (node (node X0 X0) (node (node (node (node (node (node X0 X0) (node X0 X0)) (node X1 X1)) X0) (node X0 X0)) (node (node (node (node (node X0 X0) (node X0 X0)) (node X1 X1)) X0) (node X0 X0)))) X2) X0)  ->  (node (node (node (node (node X0 X0) (node X0 X0)) (node X1 X1)) X0) (node X0 X0)) -/
def c6 (a b : Tr) : Prop := a = (node (node (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (node (node (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (l (l (l (l (l a))))) (l (l (l (l (l a))))))) (node (l (r (l (l (l (r (l (l (l a))))))))) (l (r (l (l (l (r (l (l (l a))))))))))) (l (l (l (l (l a)))))) (node (l (l (l (l (l a))))) (l (l (l (l (l a))))))) (node (node (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (l (l (l (l (l a))))) (l (l (l (l (l a))))))) (node (l (r (l (l (l (r (l (l (l a))))))))) (l (r (l (l (l (r (l (l (l a))))))))))) (l (l (l (l (l a)))))) (node (l (l (l (l (l a))))) (l (l (l (l (l a))))))))) (r (l (l a)))) (l (l (l (l (l a)))))) (l (r (l (l (l (r (l (l (l a)))))))))) ∧ b = (node (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (node (node (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (l (l (l (l (l a))))) (l (l (l (l (l a))))))) (node (l (r (l (l (l (r (l (l (l a))))))))) (l (r (l (l (l (r (l (l (l a))))))))))) (l (l (l (l (l a)))))) (node (l (l (l (l (l a))))) (l (l (l (l (l a))))))) (node (node (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (l (l (l (l (l a))))) (l (l (l (l (l a))))))) (node (l (r (l (l (l (r (l (l (l a))))))))) (l (r (l (l (l (r (l (l (l a))))))))))) (l (l (l (l (l a)))))) (node (l (l (l (l (l a))))) (l (l (l (l (l a))))))))) (r (l (l a)))) (l (l (l (l (l a))))))

instance (a b : Tr) : Decidable (c6 a b) := by unfold c6; exact inferInstance

theorem c6_elim {a b : Tr} (h : c6 a b) : ∃ X0 X1 X2, a = (node (node (node (node (node X0 X0) (node (node (node (node (node (node X0 X0) (node X0 X0)) (node X1 X1)) X0) (node X0 X0)) (node (node (node (node (node X0 X0) (node X0 X0)) (node X1 X1)) X0) (node X0 X0)))) X2) X0) X1) ∧ b = (node (node (node (node X0 X0) (node (node (node (node (node (node X0 X0) (node X0 X0)) (node X1 X1)) X0) (node X0 X0)) (node (node (node (node (node X0 X0) (node X0 X0)) (node X1 X1)) X0) (node X0 X0)))) X2) X0) :=
  ⟨(l (l (l (l (l a))))), (l (r (l (l (l (r (l (l (l a))))))))), (r (l (l a))), h.1, h.2⟩

theorem c6_intro (X0 X1 X2 : Tr) : c6 (node (node (node (node (node X0 X0) (node (node (node (node (node (node X0 X0) (node X0 X0)) (node X1 X1)) X0) (node X0 X0)) (node (node (node (node (node X0 X0) (node X0 X0)) (node X1 X1)) X0) (node X0 X0)))) X2) X0) X1) (node (node (node (node X0 X0) (node (node (node (node (node (node X0 X0) (node X0 X0)) (node X1 X1)) X0) (node X0 X0)) (node (node (node (node (node X0 X0) (node X0 X0)) (node X1 X1)) X0) (node X0 X0)))) X2) X0) := by
  simp [c6, l, r]

def op (a b : Tr) : Tr := if c1 a b then (l (l (l (l (r a))))) else if c2 a b then (l (l (l (l (r a))))) else if c3 a b then (l (r (l (l (l a))))) else if c4 a b then (l (l (l (l (l (l a)))))) else if c5 a b then (node (node (node (node (l (l (l (l (l (l (l (l (l (l a)))))))))) (l (l (l (l (l (l (l (l (l (l a))))))))))) (node (l (r (l (l (l (l (l (l (l (l a)))))))))) (l (r (l (l (l (l (l (l (l (l a)))))))))))) (r (l (l (l (l (l (l (l a))))))))) (l (l (l (l (l (l (l (l (l (l a))))))))))) else if c6 a b then (node (node (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (l (l (l (l (l a))))) (l (l (l (l (l a))))))) (node (l (r (l (l (l (r (l (l (l a))))))))) (l (r (l (l (l (r (l (l (l a))))))))))) (l (l (l (l (l a)))))) (node (l (l (l (l (l a))))) (l (l (l (l (l a))))))) else node a b

theorem op_free {a b : Tr} (h1 : ¬ c1 a b) (h2 : ¬ c2 a b) (h3 : ¬ c3 a b) (h4 : ¬ c4 a b) (h5 : ¬ c5 a b) (h6 : ¬ c6 a b) : op a b = node a b := by
  rw [op, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_right h5, ite_eq_right h6]

theorem op_c1 (X0 X1 X2 : Tr)  : op (node X0 (node (node (node (node X1 X1) X0) (node X2 X1)) X1)) X0 = X1 := by
  rw [op, if_pos (c1_intro X0 X1 X2)] <;> rfl

theorem op_c2 (X0 X1 X2 : Tr) (h1 : ¬ c1 (node X0 (node (node (node (node X1 X1) X0) X2) X1)) X0) : op (node X0 (node (node (node (node X1 X1) X0) X2) X1)) X0 = X1 := by
  rw [op, ite_eq_right h1, if_pos (c2_intro X0 X1 X2)] <;> rfl

theorem op_c3 (X0 X1 X2 : Tr) (h1 : ¬ c1 (node (node (node (node (node X0 X0) (node X1 X1)) X2) X0) (node X0 X1)) (node (node (node (node X0 X0) (node X1 X1)) X2) X0)) (h2 : ¬ c2 (node (node (node (node (node X0 X0) (node X1 X1)) X2) X0) (node X0 X1)) (node (node (node (node X0 X0) (node X1 X1)) X2) X0)) : op (node (node (node (node (node X0 X0) (node X1 X1)) X2) X0) (node X0 X1)) (node (node (node (node X0 X0) (node X1 X1)) X2) X0) = X1 := by
  rw [op, ite_eq_right h1, ite_eq_right h2, if_pos (c3_intro X0 X1 X2)] <;> rfl

theorem op_c4 (X0 X1 X2 X3 : Tr) (h1 : ¬ c1 (node (node (node (node (node (node X0 (node (node (node (node X1 X1) X0) X2) X1)) (node X0 (node (node (node (node X1 X1) X0) X2) X1))) (node X0 X0)) X3) (node X0 (node (node (node (node X1 X1) X0) X2) X1))) X1) (node (node (node (node (node X0 (node (node (node (node X1 X1) X0) X2) X1)) (node X0 (node (node (node (node X1 X1) X0) X2) X1))) (node X0 X0)) X3) (node X0 (node (node (node (node X1 X1) X0) X2) X1)))) (h2 : ¬ c2 (node (node (node (node (node (node X0 (node (node (node (node X1 X1) X0) X2) X1)) (node X0 (node (node (node (node X1 X1) X0) X2) X1))) (node X0 X0)) X3) (node X0 (node (node (node (node X1 X1) X0) X2) X1))) X1) (node (node (node (node (node X0 (node (node (node (node X1 X1) X0) X2) X1)) (node X0 (node (node (node (node X1 X1) X0) X2) X1))) (node X0 X0)) X3) (node X0 (node (node (node (node X1 X1) X0) X2) X1)))) (h3 : ¬ c3 (node (node (node (node (node (node X0 (node (node (node (node X1 X1) X0) X2) X1)) (node X0 (node (node (node (node X1 X1) X0) X2) X1))) (node X0 X0)) X3) (node X0 (node (node (node (node X1 X1) X0) X2) X1))) X1) (node (node (node (node (node X0 (node (node (node (node X1 X1) X0) X2) X1)) (node X0 (node (node (node (node X1 X1) X0) X2) X1))) (node X0 X0)) X3) (node X0 (node (node (node (node X1 X1) X0) X2) X1)))) : op (node (node (node (node (node (node X0 (node (node (node (node X1 X1) X0) X2) X1)) (node X0 (node (node (node (node X1 X1) X0) X2) X1))) (node X0 X0)) X3) (node X0 (node (node (node (node X1 X1) X0) X2) X1))) X1) (node (node (node (node (node X0 (node (node (node (node X1 X1) X0) X2) X1)) (node X0 (node (node (node (node X1 X1) X0) X2) X1))) (node X0 X0)) X3) (node X0 (node (node (node (node X1 X1) X0) X2) X1))) = X0 := by
  rw [op, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, if_pos (c4_intro X0 X1 X2 X3)] <;> rfl

theorem op_c5 (X0 X1 X2 X3 X4 : Tr) (h1 : ¬ c1 (node (node (node (node (node (node (node (node (node (node X0 X0) (node X1 X1)) X2) X0) X3) (node (node (node (node (node X0 X0) (node X1 X1)) X2) X0) X3)) (node (node (node (node (node X0 X0) (node X1 X1)) X2) X0) (node (node (node (node X0 X0) (node X1 X1)) X2) X0))) X4) (node (node (node (node (node X0 X0) (node X1 X1)) X2) X0) X3)) X1) (node (node (node (node (node (node (node (node (node X0 X0) (node X1 X1)) X2) X0) X3) (node (node (node (node (node X0 X0) (node X1 X1)) X2) X0) X3)) (node (node (node (node (node X0 X0) (node X1 X1)) X2) X0) (node (node (node (node X0 X0) (node X1 X1)) X2) X0))) X4) (node (node (node (node (node X0 X0) (node X1 X1)) X2) X0) X3))) (h2 : ¬ c2 (node (node (node (node (node (node (node (node (node (node X0 X0) (node X1 X1)) X2) X0) X3) (node (node (node (node (node X0 X0) (node X1 X1)) X2) X0) X3)) (node (node (node (node (node X0 X0) (node X1 X1)) X2) X0) (node (node (node (node X0 X0) (node X1 X1)) X2) X0))) X4) (node (node (node (node (node X0 X0) (node X1 X1)) X2) X0) X3)) X1) (node (node (node (node (node (node (node (node (node X0 X0) (node X1 X1)) X2) X0) X3) (node (node (node (node (node X0 X0) (node X1 X1)) X2) X0) X3)) (node (node (node (node (node X0 X0) (node X1 X1)) X2) X0) (node (node (node (node X0 X0) (node X1 X1)) X2) X0))) X4) (node (node (node (node (node X0 X0) (node X1 X1)) X2) X0) X3))) (h3 : ¬ c3 (node (node (node (node (node (node (node (node (node (node X0 X0) (node X1 X1)) X2) X0) X3) (node (node (node (node (node X0 X0) (node X1 X1)) X2) X0) X3)) (node (node (node (node (node X0 X0) (node X1 X1)) X2) X0) (node (node (node (node X0 X0) (node X1 X1)) X2) X0))) X4) (node (node (node (node (node X0 X0) (node X1 X1)) X2) X0) X3)) X1) (node (node (node (node (node (node (node (node (node X0 X0) (node X1 X1)) X2) X0) X3) (node (node (node (node (node X0 X0) (node X1 X1)) X2) X0) X3)) (node (node (node (node (node X0 X0) (node X1 X1)) X2) X0) (node (node (node (node X0 X0) (node X1 X1)) X2) X0))) X4) (node (node (node (node (node X0 X0) (node X1 X1)) X2) X0) X3))) (h4 : ¬ c4 (node (node (node (node (node (node (node (node (node (node X0 X0) (node X1 X1)) X2) X0) X3) (node (node (node (node (node X0 X0) (node X1 X1)) X2) X0) X3)) (node (node (node (node (node X0 X0) (node X1 X1)) X2) X0) (node (node (node (node X0 X0) (node X1 X1)) X2) X0))) X4) (node (node (node (node (node X0 X0) (node X1 X1)) X2) X0) X3)) X1) (node (node (node (node (node (node (node (node (node X0 X0) (node X1 X1)) X2) X0) X3) (node (node (node (node (node X0 X0) (node X1 X1)) X2) X0) X3)) (node (node (node (node (node X0 X0) (node X1 X1)) X2) X0) (node (node (node (node X0 X0) (node X1 X1)) X2) X0))) X4) (node (node (node (node (node X0 X0) (node X1 X1)) X2) X0) X3))) : op (node (node (node (node (node (node (node (node (node (node X0 X0) (node X1 X1)) X2) X0) X3) (node (node (node (node (node X0 X0) (node X1 X1)) X2) X0) X3)) (node (node (node (node (node X0 X0) (node X1 X1)) X2) X0) (node (node (node (node X0 X0) (node X1 X1)) X2) X0))) X4) (node (node (node (node (node X0 X0) (node X1 X1)) X2) X0) X3)) X1) (node (node (node (node (node (node (node (node (node X0 X0) (node X1 X1)) X2) X0) X3) (node (node (node (node (node X0 X0) (node X1 X1)) X2) X0) X3)) (node (node (node (node (node X0 X0) (node X1 X1)) X2) X0) (node (node (node (node X0 X0) (node X1 X1)) X2) X0))) X4) (node (node (node (node (node X0 X0) (node X1 X1)) X2) X0) X3)) = (node (node (node (node X0 X0) (node X1 X1)) X2) X0) := by
  rw [op, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, if_pos (c5_intro X0 X1 X2 X3 X4)] <;> rfl

theorem op_c6 (X0 X1 X2 : Tr) (h1 : ¬ c1 (node (node (node (node (node X0 X0) (node (node (node (node (node (node X0 X0) (node X0 X0)) (node X1 X1)) X0) (node X0 X0)) (node (node (node (node (node X0 X0) (node X0 X0)) (node X1 X1)) X0) (node X0 X0)))) X2) X0) X1) (node (node (node (node X0 X0) (node (node (node (node (node (node X0 X0) (node X0 X0)) (node X1 X1)) X0) (node X0 X0)) (node (node (node (node (node X0 X0) (node X0 X0)) (node X1 X1)) X0) (node X0 X0)))) X2) X0)) (h2 : ¬ c2 (node (node (node (node (node X0 X0) (node (node (node (node (node (node X0 X0) (node X0 X0)) (node X1 X1)) X0) (node X0 X0)) (node (node (node (node (node X0 X0) (node X0 X0)) (node X1 X1)) X0) (node X0 X0)))) X2) X0) X1) (node (node (node (node X0 X0) (node (node (node (node (node (node X0 X0) (node X0 X0)) (node X1 X1)) X0) (node X0 X0)) (node (node (node (node (node X0 X0) (node X0 X0)) (node X1 X1)) X0) (node X0 X0)))) X2) X0)) (h3 : ¬ c3 (node (node (node (node (node X0 X0) (node (node (node (node (node (node X0 X0) (node X0 X0)) (node X1 X1)) X0) (node X0 X0)) (node (node (node (node (node X0 X0) (node X0 X0)) (node X1 X1)) X0) (node X0 X0)))) X2) X0) X1) (node (node (node (node X0 X0) (node (node (node (node (node (node X0 X0) (node X0 X0)) (node X1 X1)) X0) (node X0 X0)) (node (node (node (node (node X0 X0) (node X0 X0)) (node X1 X1)) X0) (node X0 X0)))) X2) X0)) (h4 : ¬ c4 (node (node (node (node (node X0 X0) (node (node (node (node (node (node X0 X0) (node X0 X0)) (node X1 X1)) X0) (node X0 X0)) (node (node (node (node (node X0 X0) (node X0 X0)) (node X1 X1)) X0) (node X0 X0)))) X2) X0) X1) (node (node (node (node X0 X0) (node (node (node (node (node (node X0 X0) (node X0 X0)) (node X1 X1)) X0) (node X0 X0)) (node (node (node (node (node X0 X0) (node X0 X0)) (node X1 X1)) X0) (node X0 X0)))) X2) X0)) (h5 : ¬ c5 (node (node (node (node (node X0 X0) (node (node (node (node (node (node X0 X0) (node X0 X0)) (node X1 X1)) X0) (node X0 X0)) (node (node (node (node (node X0 X0) (node X0 X0)) (node X1 X1)) X0) (node X0 X0)))) X2) X0) X1) (node (node (node (node X0 X0) (node (node (node (node (node (node X0 X0) (node X0 X0)) (node X1 X1)) X0) (node X0 X0)) (node (node (node (node (node X0 X0) (node X0 X0)) (node X1 X1)) X0) (node X0 X0)))) X2) X0)) : op (node (node (node (node (node X0 X0) (node (node (node (node (node (node X0 X0) (node X0 X0)) (node X1 X1)) X0) (node X0 X0)) (node (node (node (node (node X0 X0) (node X0 X0)) (node X1 X1)) X0) (node X0 X0)))) X2) X0) X1) (node (node (node (node X0 X0) (node (node (node (node (node (node X0 X0) (node X0 X0)) (node X1 X1)) X0) (node X0 X0)) (node (node (node (node (node X0 X0) (node X0 X0)) (node X1 X1)) X0) (node X0 X0)))) X2) X0) = (node (node (node (node (node X0 X0) (node X0 X0)) (node X1 X1)) X0) (node X0 X0)) := by
  rw [op, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_right h5, if_pos (c6_intro X0 X1 X2)] <;> rfl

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
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref2 (v0 : Tr) : ¬ c2 v0 v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := (ea).symm
  subst e1
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref3 (v0 : Tr) : ¬ c3 v0 v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  exact absurd (congrArg sz e5.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref4 (v0 : Tr) : ¬ c4 v0 v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  exact absurd (congrArg sz e6.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref5 (v0 : Tr) : ¬ c5 v0 v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, ea, eb⟩ := c5_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := Tr.node.inj e6.1
  have e8 := Tr.node.inj e7.1
  have e9 := Tr.node.inj e8.1
  have e10 := Tr.node.inj e9.1
  exact absurd (congrArg sz e10.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref6 (v0 : Tr) : ¬ c6 v0 v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c6_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  exact absurd (congrArg sz e5.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref7 (v0 v1 : Tr) : ¬ c1 (node v0 v0) v1 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.r _ _)))))

theorem ref8 (v0 v1 : Tr) : ¬ c2 (node v0 v0) v1 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.r _ _)))))

theorem ref9 (v0 v1 : Tr) : ¬ c3 (node v0 v0) v1 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref10 (v0 v1 : Tr) : ¬ c4 (node v0 v0) v1 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))))))

theorem ref11 (v0 v1 : Tr) : ¬ c5 (node v0 v0) v1 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _)))))))))))

theorem ref12 (v0 v1 : Tr) : ¬ c6 (node v0 v0) v1 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c6_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _))))))))))

theorem ref13 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) (node v2 v1)) v1)) (node v0 (node (node (node (node v1 v1) v0) (node v2 v1)) v1))) (node v0 v0)) (node v3 (node v0 (node (node (node (node v1 v1) v0) (node v2 v1)) v1)))) (node v0 (node (node (node (node v1 v1) v0) (node v2 v1)) v1))) v1 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))

theorem ref14 (v0 v1 v2 v3 : Tr) : ¬ c2 (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) (node v2 v1)) v1)) (node v0 (node (node (node (node v1 v1) v0) (node v2 v1)) v1))) (node v0 v0)) (node v3 (node v0 (node (node (node (node v1 v1) v0) (node v2 v1)) v1)))) (node v0 (node (node (node (node v1 v1) v0) (node v2 v1)) v1))) v1 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))

theorem ref15 (v0 v1 v2 v3 : Tr) : ¬ c3 (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) (node v2 v1)) v1)) (node v0 (node (node (node (node v1 v1) v0) (node v2 v1)) v1))) (node v0 v0)) (node v3 (node v0 (node (node (node (node v1 v1) v0) (node v2 v1)) v1)))) (node v0 (node (node (node (node v1 v1) v0) (node v2 v1)) v1))) v1 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  exact absurd (congrArg sz e5.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.r _ _)))))

theorem ref16 (v0 v1 v2 v3 : Tr) : ¬ c4 (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) (node v2 v1)) v1)) (node v0 (node (node (node (node v1 v1) v0) (node v2 v1)) v1))) (node v0 v0)) (node v3 (node v0 (node (node (node (node v1 v1) v0) (node v2 v1)) v1)))) (node v0 (node (node (node (node v1 v1) v0) (node v2 v1)) v1))) v1 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := (e5.1).symm
  subst e6
  have e7 := Tr.node.inj e5.2
  exact absurd (congrArg sz e7.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.l _ _)))))

theorem ref17 (v0 v1 v2 v3 : Tr) : ¬ c5 (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) (node v2 v1)) v1)) (node v0 (node (node (node (node v1 v1) v0) (node v2 v1)) v1))) (node v0 v0)) (node v3 (node v0 (node (node (node (node v1 v1) v0) (node v2 v1)) v1)))) (node v0 (node (node (node (node v1 v1) v0) (node v2 v1)) v1))) v1 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := (e5.1).symm
  subst e6
  have e7 := Tr.node.inj e5.2
  have e8 := Tr.node.inj e7.1
  have e9 := Tr.node.inj e8.1
  have e10 := Tr.node.inj e9.1
  have e11 := (e10.1).symm
  subst e11
  have e12 := Tr.node.inj e10.2
  have e13 := e12.1
  subst e13
  exact absurd (congrArg sz e9.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.r _ _)))))

theorem ref18 (v0 v1 v2 v3 : Tr) : ¬ c6 (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) (node v2 v1)) v1)) (node v0 (node (node (node (node v1 v1) v0) (node v2 v1)) v1))) (node v0 v0)) (node v3 (node v0 (node (node (node (node v1 v1) v0) (node v2 v1)) v1)))) (node v0 (node (node (node (node v1 v1) v0) (node v2 v1)) v1))) v1 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c6_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  exact absurd (congrArg sz e5.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.r _ _)))))

theorem ref19 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) (node v2 v1)) v1)) (node v0 (node (node (node (node v1 v1) v0) (node v2 v1)) v1))) (node v0 v0)) (node v3 (node v0 (node (node (node (node v1 v1) v0) (node v2 v1)) v1)))) (node v0 (node (node (node (node v1 v1) v0) (node v2 v1)) v1))) v1) (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) (node v2 v1)) v1)) (node v0 (node (node (node (node v1 v1) v0) (node v2 v1)) v1))) (node v0 v0)) (node v3 (node v0 (node (node (node (node v1 v1) v0) (node v2 v1)) v1)))) (node v0 (node (node (node (node v1 v1) v0) (node v2 v1)) v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))))))))

theorem ref20 (v0 v1 v2 v3 : Tr) : ¬ c2 (node (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) (node v2 v1)) v1)) (node v0 (node (node (node (node v1 v1) v0) (node v2 v1)) v1))) (node v0 v0)) (node v3 (node v0 (node (node (node (node v1 v1) v0) (node v2 v1)) v1)))) (node v0 (node (node (node (node v1 v1) v0) (node v2 v1)) v1))) v1) (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) (node v2 v1)) v1)) (node v0 (node (node (node (node v1 v1) v0) (node v2 v1)) v1))) (node v0 v0)) (node v3 (node v0 (node (node (node (node v1 v1) v0) (node v2 v1)) v1)))) (node v0 (node (node (node (node v1 v1) v0) (node v2 v1)) v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))))))))

theorem ref21 (v0 v1 v2 v3 : Tr) : ¬ c3 (node (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) (node v2 v1)) v1)) (node v0 (node (node (node (node v1 v1) v0) (node v2 v1)) v1))) (node v0 v0)) (node v3 (node v0 (node (node (node (node v1 v1) v0) (node v2 v1)) v1)))) (node v0 (node (node (node (node v1 v1) v0) (node v2 v1)) v1))) v1) (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) (node v2 v1)) v1)) (node v0 (node (node (node (node v1 v1) v0) (node v2 v1)) v1))) (node v0 v0)) (node v3 (node v0 (node (node (node (node v1 v1) v0) (node v2 v1)) v1)))) (node v0 (node (node (node (node v1 v1) v0) (node v2 v1)) v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  have e7 := Tr.node.inj e4.2
  have e8 := e7.1
  subst e8
  have e9 := e3.2
  subst e9
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))

theorem ref22 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) v2) v1)) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node v0 v0)) (node v3 (node v0 (node (node (node (node v1 v1) v0) v2) v1)))) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) v1 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))

theorem ref23 (v0 v1 v2 v3 : Tr) : ¬ c2 (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) v2) v1)) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node v0 v0)) (node v3 (node v0 (node (node (node (node v1 v1) v0) v2) v1)))) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) v1 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))

theorem ref24 (v0 v1 v2 v3 : Tr) : ¬ c3 (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) v2) v1)) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node v0 v0)) (node v3 (node v0 (node (node (node (node v1 v1) v0) v2) v1)))) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) v1 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  exact absurd (congrArg sz e5.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.r _ _)))))

theorem ref25 (v0 v1 v2 v3 : Tr) : ¬ c4 (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) v2) v1)) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node v0 v0)) (node v3 (node v0 (node (node (node (node v1 v1) v0) v2) v1)))) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) v1 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := (e5.1).symm
  subst e6
  have e7 := Tr.node.inj e5.2
  exact absurd (congrArg sz e7.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.l _ _)))))

theorem ref26 (v0 v1 v2 v3 : Tr) : ¬ c5 (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) v2) v1)) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node v0 v0)) (node v3 (node v0 (node (node (node (node v1 v1) v0) v2) v1)))) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) v1 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := (e5.1).symm
  subst e6
  have e7 := Tr.node.inj e5.2
  have e8 := Tr.node.inj e7.1
  have e9 := Tr.node.inj e8.1
  have e10 := Tr.node.inj e9.1
  have e11 := (e10.1).symm
  subst e11
  have e12 := Tr.node.inj e10.2
  have e13 := e12.1
  subst e13
  exact absurd (congrArg sz e9.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.r _ _)))))

theorem ref27 (v0 v1 v2 v3 : Tr) : ¬ c6 (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) v2) v1)) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node v0 v0)) (node v3 (node v0 (node (node (node (node v1 v1) v0) v2) v1)))) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) v1 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c6_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  exact absurd (congrArg sz e5.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.r _ _)))))

theorem ref28 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) v2) v1)) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node v0 v0)) (node v3 (node v0 (node (node (node (node v1 v1) v0) v2) v1)))) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) v1) (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) v2) v1)) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node v0 v0)) (node v3 (node v0 (node (node (node (node v1 v1) v0) v2) v1)))) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))))))))

theorem ref29 (v0 v1 v2 v3 : Tr) : ¬ c2 (node (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) v2) v1)) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node v0 v0)) (node v3 (node v0 (node (node (node (node v1 v1) v0) v2) v1)))) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) v1) (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) v2) v1)) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node v0 v0)) (node v3 (node v0 (node (node (node (node v1 v1) v0) v2) v1)))) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))))))))

theorem ref30 (v0 v1 v2 v3 : Tr) : ¬ c3 (node (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) v2) v1)) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node v0 v0)) (node v3 (node v0 (node (node (node (node v1 v1) v0) v2) v1)))) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) v1) (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) v2) v1)) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node v0 v0)) (node v3 (node v0 (node (node (node (node v1 v1) v0) v2) v1)))) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  have e7 := Tr.node.inj e4.2
  have e8 := e7.1
  subst e8
  have e9 := e3.2
  subst e9
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))

theorem ref31 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node v0 v1)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node v0 v1))) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) (node v3 (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node v0 v1)))) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node v0 v1))) v1 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := e6.1
  subst e7
  have e8 := Tr.node.inj e6.2
  have e9 := (e8.1).symm
  subst e9
  exact absurd (congrArg sz e5.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.r _ _))))))))

theorem ref32 (v0 v1 v2 v3 : Tr) : ¬ c2 (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node v0 v1)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node v0 v1))) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) (node v3 (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node v0 v1)))) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node v0 v1))) v1 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := e6.1
  subst e7
  have e8 := Tr.node.inj e6.2
  have e9 := (e8.1).symm
  subst e9
  exact absurd (congrArg sz e5.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.r _ _))))))))

theorem ref33 (v0 v1 v2 v3 : Tr) : ¬ c3 (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node v0 v1)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node v0 v1))) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) (node v3 (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node v0 v1)))) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node v0 v1))) v1 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  have e7 := Tr.node.inj e5.2
  exact absurd (congrArg sz e7.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref34 (v0 v1 v2 v3 : Tr) : ¬ c4 (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node v0 v1)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node v0 v1))) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) (node v3 (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node v0 v1)))) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node v0 v1))) v1 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := e6.1
  subst e7
  exact absurd (congrArg sz e6.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _))))))))

theorem ref35 (v0 v1 v2 v3 : Tr) : ¬ c5 (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node v0 v1)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node v0 v1))) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) (node v3 (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node v0 v1)))) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node v0 v1))) v1 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := Tr.node.inj e6.1
  have e8 := Tr.node.inj e7.1
  have e9 := Tr.node.inj e8.1
  have e10 := (e9.1).symm
  subst e10
  have e11 := Tr.node.inj e9.2
  have e12 := e11.1
  subst e12
  have e13 := e8.2
  subst e13
  have e14 := e7.2
  subst e14
  have e15 := e6.2
  subst e15
  have e16 := Tr.node.inj e5.2
  have e17 := Tr.node.inj e16.1
  exact absurd (congrArg sz e17.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref36 (v0 v1 v2 v3 : Tr) : ¬ c6 (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node v0 v1)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node v0 v1))) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) (node v3 (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node v0 v1)))) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node v0 v1))) v1 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c6_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  have e7 := Tr.node.inj e5.2
  exact absurd (congrArg sz e7.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref37 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node v0 v1)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node v0 v1))) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) (node v3 (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node v0 v1)))) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node v0 v1))) v1) (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node v0 v1)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node v0 v1))) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) (node v3 (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node v0 v1)))) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node v0 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _))))))))))))))

theorem ref38 (v0 v1 v2 v3 : Tr) : ¬ c2 (node (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node v0 v1)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node v0 v1))) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) (node v3 (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node v0 v1)))) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node v0 v1))) v1) (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node v0 v1)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node v0 v1))) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) (node v3 (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node v0 v1)))) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node v0 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _))))))))))))))

theorem ref39 (v0 v1 v2 v3 : Tr) : ¬ c3 (node (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node v0 v1)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node v0 v1))) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) (node v3 (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node v0 v1)))) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node v0 v1))) v1) (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node v0 v1)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node v0 v1))) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) (node v3 (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node v0 v1)))) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node v0 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  have e7 := Tr.node.inj e4.2
  have e8 := e7.1
  subst e8
  have e9 := e3.2
  subst e9
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _))))))))

theorem ref40 (v0 v1 v2 v3 : Tr) : ¬ c4 (node (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node v0 v1)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node v0 v1))) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) (node v3 (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node v0 v1)))) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node v0 v1))) v1) (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node v0 v1)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node v0 v1))) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) (node v3 (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node v0 v1)))) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node v0 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := e6.1
  subst e7
  have e8 := Tr.node.inj e6.2
  exact absurd (congrArg sz e8.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))

theorem ref41 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node (node (node (node (node (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) v2) v1)) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node v0 v0)) v3) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) v1) (node (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) v2) v1)) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node v0 v0)) v3) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) v1)) (node (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) v2) v1)) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node v0 v0)) v3) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) v2) v1)) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node v0 v0)) v3) (node v0 (node (node (node (node v1 v1) v0) v2) v1))))) (node v4 (node (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) v2) v1)) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node v0 v0)) v3) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) v1))) (node (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) v2) v1)) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node v0 v0)) v3) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) v1)) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := e6.1
  subst e7
  have e8 := Tr.node.inj e6.2
  exact absurd (congrArg sz e8.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref42 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node (node (node (node (node (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) v2) v1)) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node v0 v0)) v3) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) v1) (node (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) v2) v1)) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node v0 v0)) v3) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) v1)) (node (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) v2) v1)) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node v0 v0)) v3) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) v2) v1)) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node v0 v0)) v3) (node v0 (node (node (node (node v1 v1) v0) v2) v1))))) (node v4 (node (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) v2) v1)) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node v0 v0)) v3) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) v1))) (node (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) v2) v1)) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node v0 v0)) v3) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) v1)) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := e6.1
  subst e7
  have e8 := Tr.node.inj e6.2
  exact absurd (congrArg sz e8.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref43 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node (node (node (node (node (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) v2) v1)) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node v0 v0)) v3) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) v1) (node (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) v2) v1)) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node v0 v0)) v3) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) v1)) (node (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) v2) v1)) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node v0 v0)) v3) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) v2) v1)) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node v0 v0)) v3) (node v0 (node (node (node (node v1 v1) v0) v2) v1))))) (node v4 (node (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) v2) v1)) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node v0 v0)) v3) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) v1))) (node (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) v2) v1)) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node v0 v0)) v3) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) v1)) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  exact absurd (congrArg sz e5.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))))))

theorem ref44 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node (node (node (node (node (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) v2) v1)) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node v0 v0)) v3) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) v1) (node (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) v2) v1)) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node v0 v0)) v3) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) v1)) (node (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) v2) v1)) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node v0 v0)) v3) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) v2) v1)) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node v0 v0)) v3) (node v0 (node (node (node (node v1 v1) v0) v2) v1))))) (node v4 (node (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) v2) v1)) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node v0 v0)) v3) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) v1))) (node (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) v2) v1)) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node v0 v0)) v3) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) v1)) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := e6.1
  subst e7
  have e8 := Tr.node.inj e6.2
  exact absurd (congrArg sz e8.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))

theorem ref45 (v0 v1 v2 v3 v4 : Tr) : ¬ c5 (node (node (node (node (node (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) v2) v1)) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node v0 v0)) v3) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) v1) (node (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) v2) v1)) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node v0 v0)) v3) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) v1)) (node (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) v2) v1)) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node v0 v0)) v3) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) v2) v1)) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node v0 v0)) v3) (node v0 (node (node (node (node v1 v1) v0) v2) v1))))) (node v4 (node (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) v2) v1)) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node v0 v0)) v3) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) v1))) (node (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) v2) v1)) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node v0 v0)) v3) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) v1)) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := Tr.node.inj e6.1
  have e8 := Tr.node.inj e7.1
  have e9 := Tr.node.inj e8.1
  have e10 := Tr.node.inj e9.1
  have e11 := e10.1
  subst e11
  exact absurd (congrArg sz e10.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.r _ _)))))

theorem ref46 (v0 v1 v2 v3 v4 : Tr) : ¬ c6 (node (node (node (node (node (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) v2) v1)) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node v0 v0)) v3) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) v1) (node (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) v2) v1)) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node v0 v0)) v3) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) v1)) (node (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) v2) v1)) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node v0 v0)) v3) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) v2) v1)) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node v0 v0)) v3) (node v0 (node (node (node (node v1 v1) v0) v2) v1))))) (node v4 (node (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) v2) v1)) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node v0 v0)) v3) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) v1))) (node (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) v2) v1)) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node v0 v0)) v3) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) v1)) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c6_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  exact absurd (congrArg sz e5.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))))))

theorem ref47 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node (node (node (node (node (node (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) v2) v1)) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node v0 v0)) v3) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) v1) (node (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) v2) v1)) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node v0 v0)) v3) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) v1)) (node (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) v2) v1)) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node v0 v0)) v3) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) v2) v1)) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node v0 v0)) v3) (node v0 (node (node (node (node v1 v1) v0) v2) v1))))) (node v4 (node (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) v2) v1)) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node v0 v0)) v3) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) v1))) (node (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) v2) v1)) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node v0 v0)) v3) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) v1)) v0) (node (node (node (node (node (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) v2) v1)) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node v0 v0)) v3) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) v1) (node (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) v2) v1)) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node v0 v0)) v3) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) v1)) (node (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) v2) v1)) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node v0 v0)) v3) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) v2) v1)) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node v0 v0)) v3) (node v0 (node (node (node (node v1 v1) v0) v2) v1))))) (node v4 (node (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) v2) v1)) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node v0 v0)) v3) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) v1))) (node (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) v2) v1)) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node v0 v0)) v3) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) v1)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))))))))))

theorem ref48 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node (node (node (node (node (node (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) v2) v1)) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node v0 v0)) v3) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) v1) (node (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) v2) v1)) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node v0 v0)) v3) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) v1)) (node (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) v2) v1)) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node v0 v0)) v3) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) v2) v1)) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node v0 v0)) v3) (node v0 (node (node (node (node v1 v1) v0) v2) v1))))) (node v4 (node (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) v2) v1)) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node v0 v0)) v3) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) v1))) (node (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) v2) v1)) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node v0 v0)) v3) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) v1)) v0) (node (node (node (node (node (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) v2) v1)) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node v0 v0)) v3) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) v1) (node (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) v2) v1)) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node v0 v0)) v3) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) v1)) (node (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) v2) v1)) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node v0 v0)) v3) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) v2) v1)) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node v0 v0)) v3) (node v0 (node (node (node (node v1 v1) v0) v2) v1))))) (node v4 (node (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) v2) v1)) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node v0 v0)) v3) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) v1))) (node (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) v2) v1)) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node v0 v0)) v3) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) v1)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))))))))))

theorem ref49 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node (node (node (node (node (node (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) v2) v1)) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node v0 v0)) v3) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) v1) (node (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) v2) v1)) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node v0 v0)) v3) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) v1)) (node (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) v2) v1)) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node v0 v0)) v3) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) v2) v1)) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node v0 v0)) v3) (node v0 (node (node (node (node v1 v1) v0) v2) v1))))) (node v4 (node (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) v2) v1)) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node v0 v0)) v3) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) v1))) (node (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) v2) v1)) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node v0 v0)) v3) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) v1)) v0) (node (node (node (node (node (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) v2) v1)) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node v0 v0)) v3) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) v1) (node (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) v2) v1)) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node v0 v0)) v3) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) v1)) (node (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) v2) v1)) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node v0 v0)) v3) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) v2) v1)) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node v0 v0)) v3) (node v0 (node (node (node (node v1 v1) v0) v2) v1))))) (node v4 (node (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) v2) v1)) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node v0 v0)) v3) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) v1))) (node (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) v2) v1)) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node v0 v0)) v3) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) v1)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  have e7 := Tr.node.inj e4.2
  have e8 := e7.1
  subst e8
  have e9 := e3.2
  subst e9
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))))

theorem ref50 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node (node (node (node (node (node (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) v2) v1)) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node v0 v0)) v3) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) v1) (node (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) v2) v1)) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node v0 v0)) v3) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) v1)) (node (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) v2) v1)) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node v0 v0)) v3) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) v2) v1)) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node v0 v0)) v3) (node v0 (node (node (node (node v1 v1) v0) v2) v1))))) (node v4 (node (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) v2) v1)) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node v0 v0)) v3) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) v1))) (node (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) v2) v1)) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node v0 v0)) v3) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) v1)) v0) (node (node (node (node (node (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) v2) v1)) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node v0 v0)) v3) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) v1) (node (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) v2) v1)) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node v0 v0)) v3) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) v1)) (node (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) v2) v1)) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node v0 v0)) v3) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) v2) v1)) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node v0 v0)) v3) (node v0 (node (node (node (node v1 v1) v0) v2) v1))))) (node v4 (node (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) v2) v1)) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node v0 v0)) v3) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) v1))) (node (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) v2) v1)) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node v0 v0)) v3) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) v1)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := e6.1
  subst e7
  exact absurd (congrArg sz e6.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))))))))

theorem ref51 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 (node (node (node (node (node (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) v4) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) v1) (node (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) v4) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) v1)) (node (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) v4) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) v4) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)))) (node v5 (node (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) v4) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) v1))) (node (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) v4) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) v1)) (node (node (node (node v0 v0) (node v1 v1)) v2) v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := e6.1
  subst e7
  have e8 := Tr.node.inj e6.2
  have e9 := Tr.node.inj e8.1
  have e10 := Tr.node.inj e9.1
  have e11 := Tr.node.inj e10.1
  have e12 := Tr.node.inj e11.1
  exact absurd (congrArg sz e12.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref52 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 (node (node (node (node (node (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) v4) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) v1) (node (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) v4) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) v1)) (node (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) v4) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) v4) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)))) (node v5 (node (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) v4) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) v1))) (node (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) v4) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) v1)) (node (node (node (node v0 v0) (node v1 v1)) v2) v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := e6.1
  subst e7
  have e8 := Tr.node.inj e6.2
  have e9 := Tr.node.inj e8.1
  have e10 := Tr.node.inj e9.1
  have e11 := Tr.node.inj e10.1
  have e12 := Tr.node.inj e11.1
  exact absurd (congrArg sz e12.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref53 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c3 (node (node (node (node (node (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) v4) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) v1) (node (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) v4) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) v1)) (node (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) v4) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) v4) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)))) (node v5 (node (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) v4) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) v1))) (node (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) v4) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) v1)) (node (node (node (node v0 v0) (node v1 v1)) v2) v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  exact absurd (congrArg sz e5.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _)))))))))))

theorem ref54 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c4 (node (node (node (node (node (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) v4) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) v1) (node (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) v4) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) v1)) (node (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) v4) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) v4) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)))) (node v5 (node (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) v4) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) v1))) (node (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) v4) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) v1)) (node (node (node (node v0 v0) (node v1 v1)) v2) v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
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
  have e10 := Tr.node.inj e9.1
  have e11 := Tr.node.inj e10.1
  have e12 := e11.1
  subst e12
  have e13 := Tr.node.inj e11.2
  have e14 := (e13.1).symm
  subst e14
  exact absurd (congrArg sz e10.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.r _ _))))))))

theorem ref55 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c5 (node (node (node (node (node (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) v4) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) v1) (node (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) v4) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) v1)) (node (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) v4) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) v4) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)))) (node v5 (node (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) v4) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) v1))) (node (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) v4) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) v1)) (node (node (node (node v0 v0) (node v1 v1)) v2) v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := Tr.node.inj e6.1
  have e8 := Tr.node.inj e7.1
  have e9 := Tr.node.inj e8.1
  have e10 := Tr.node.inj e9.1
  have e11 := e10.1
  subst e11
  have e12 := (e10.2).symm
  subst e12
  have e13 := Tr.node.inj e9.2
  have e14 := e13.1
  subst e14
  have e15 := e8.2
  subst e15
  have e16 := (e7.2).symm
  subst e16
  have e17 := e6.2
  subst e17
  exact absurd (congrArg sz e5.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _)))))))))))

theorem ref56 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c6 (node (node (node (node (node (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) v4) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) v1) (node (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) v4) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) v1)) (node (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) v4) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) v4) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)))) (node v5 (node (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) v4) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) v1))) (node (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) v4) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) v1)) (node (node (node (node v0 v0) (node v1 v1)) v2) v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c6_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  exact absurd (congrArg sz e5.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _)))))))))))

theorem ref57 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 (node (node (node (node (node (node (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) v4) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) v1) (node (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) v4) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) v1)) (node (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) v4) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) v4) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)))) (node v5 (node (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) v4) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) v1))) (node (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) v4) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) v1)) (node (node (node (node v0 v0) (node v1 v1)) v2) v0)) (node (node (node (node (node (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) v4) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) v1) (node (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) v4) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) v1)) (node (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) v4) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) v4) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)))) (node v5 (node (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) v4) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) v1))) (node (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) v4) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) v1)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := e6.1
  subst e7
  have e8 := Tr.node.inj e5.2
  exact absurd (congrArg sz e8.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _)))))))))))))))

theorem ref58 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 (node (node (node (node (node (node (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) v4) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) v1) (node (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) v4) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) v1)) (node (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) v4) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) v4) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)))) (node v5 (node (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) v4) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) v1))) (node (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) v4) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) v1)) (node (node (node (node v0 v0) (node v1 v1)) v2) v0)) (node (node (node (node (node (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) v4) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) v1) (node (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) v4) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) v1)) (node (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) v4) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) v4) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)))) (node v5 (node (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) v4) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) v1))) (node (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) v4) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) v1)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := e6.1
  subst e7
  have e8 := Tr.node.inj e5.2
  exact absurd (congrArg sz e8.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _)))))))))))))))

theorem ref59 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c3 (node (node (node (node (node (node (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) v4) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) v1) (node (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) v4) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) v1)) (node (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) v4) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) v4) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)))) (node v5 (node (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) v4) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) v1))) (node (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) v4) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) v1)) (node (node (node (node v0 v0) (node v1 v1)) v2) v0)) (node (node (node (node (node (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) v4) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) v1) (node (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) v4) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) v1)) (node (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) v4) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) v4) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)))) (node v5 (node (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) v4) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) v1))) (node (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) v4) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) v1)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  have e7 := Tr.node.inj e4.2
  have e8 := e7.1
  subst e8
  have e9 := e3.2
  subst e9
  have e10 := Tr.node.inj e1.2
  have e11 := Tr.node.inj e10.1
  have e12 := Tr.node.inj e11.1
  have e13 := Tr.node.inj e12.1
  exact absurd (congrArg sz e13.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))))

theorem ref60 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c4 (node (node (node (node (node (node (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) v4) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) v1) (node (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) v4) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) v1)) (node (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) v4) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) v4) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)))) (node v5 (node (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) v4) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) v1))) (node (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) v4) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) v1)) (node (node (node (node v0 v0) (node v1 v1)) v2) v0)) (node (node (node (node (node (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) v4) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) v1) (node (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) v4) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) v1)) (node (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) v4) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) v4) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)))) (node v5 (node (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) v4) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) v1))) (node (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) v4) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) v1)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := e6.1
  subst e7
  exact absurd (congrArg sz e6.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _))))))))))))))

theorem ref61 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node (node (node (node (node (node (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)))) v2) v0) v1) (node (node (node (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)))) v2) v0) v1)) (node (node (node (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)))) v2) v0) (node (node (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)))) v2) v0))) (node v3 (node (node (node (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)))) v2) v0) v1))) (node (node (node (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)))) v2) v0) v1)) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := e6.1
  subst e7
  have e8 := Tr.node.inj e6.2
  exact absurd (congrArg sz e8.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref62 (v0 v1 v2 v3 : Tr) : ¬ c2 (node (node (node (node (node (node (node (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)))) v2) v0) v1) (node (node (node (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)))) v2) v0) v1)) (node (node (node (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)))) v2) v0) (node (node (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)))) v2) v0))) (node v3 (node (node (node (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)))) v2) v0) v1))) (node (node (node (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)))) v2) v0) v1)) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := e6.1
  subst e7
  have e8 := Tr.node.inj e6.2
  exact absurd (congrArg sz e8.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref63 (v0 v1 v2 v3 : Tr) : ¬ c3 (node (node (node (node (node (node (node (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)))) v2) v0) v1) (node (node (node (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)))) v2) v0) v1)) (node (node (node (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)))) v2) v0) (node (node (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)))) v2) v0))) (node v3 (node (node (node (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)))) v2) v0) v1))) (node (node (node (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)))) v2) v0) v1)) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  exact absurd (congrArg sz e5.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _))))))))))

theorem ref64 (v0 v1 v2 v3 : Tr) : ¬ c4 (node (node (node (node (node (node (node (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)))) v2) v0) v1) (node (node (node (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)))) v2) v0) v1)) (node (node (node (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)))) v2) v0) (node (node (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)))) v2) v0))) (node v3 (node (node (node (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)))) v2) v0) v1))) (node (node (node (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)))) v2) v0) v1)) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := e6.1
  subst e7
  exact absurd (congrArg sz e6.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _))))))))

theorem ref65 (v0 v1 v2 v3 : Tr) : ¬ c5 (node (node (node (node (node (node (node (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)))) v2) v0) v1) (node (node (node (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)))) v2) v0) v1)) (node (node (node (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)))) v2) v0) (node (node (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)))) v2) v0))) (node v3 (node (node (node (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)))) v2) v0) v1))) (node (node (node (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)))) v2) v0) v1)) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := Tr.node.inj e6.1
  have e8 := Tr.node.inj e7.1
  have e9 := Tr.node.inj e8.1
  have e10 := (e9.1).symm
  subst e10
  have e11 := Tr.node.inj e9.2
  have e12 := e11.1
  subst e12
  have e13 := e8.2
  subst e13
  have e14 := e7.2
  subst e14
  have e15 := e6.2
  subst e15
  exact absurd (congrArg sz e5.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _))))))))))

theorem ref66 (v0 v1 v2 v3 : Tr) : ¬ c6 (node (node (node (node (node (node (node (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)))) v2) v0) v1) (node (node (node (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)))) v2) v0) v1)) (node (node (node (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)))) v2) v0) (node (node (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)))) v2) v0))) (node v3 (node (node (node (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)))) v2) v0) v1))) (node (node (node (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)))) v2) v0) v1)) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c6_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  exact absurd (congrArg sz e5.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _))))))))))

theorem ref67 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node (node (node (node (node (node (node (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)))) v2) v0) v1) (node (node (node (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)))) v2) v0) v1)) (node (node (node (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)))) v2) v0) (node (node (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)))) v2) v0))) (node v3 (node (node (node (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)))) v2) v0) v1))) (node (node (node (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)))) v2) v0) v1)) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0))) (node (node (node (node (node (node (node (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)))) v2) v0) v1) (node (node (node (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)))) v2) v0) v1)) (node (node (node (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)))) v2) v0) (node (node (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)))) v2) v0))) (node v3 (node (node (node (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)))) v2) v0) v1))) (node (node (node (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)))) v2) v0) v1)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := e6.1
  subst e7
  have e8 := Tr.node.inj e5.2
  exact absurd (congrArg sz e8.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _))))))))))))))

theorem ref68 (v0 v1 v2 v3 : Tr) : ¬ c2 (node (node (node (node (node (node (node (node (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)))) v2) v0) v1) (node (node (node (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)))) v2) v0) v1)) (node (node (node (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)))) v2) v0) (node (node (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)))) v2) v0))) (node v3 (node (node (node (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)))) v2) v0) v1))) (node (node (node (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)))) v2) v0) v1)) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0))) (node (node (node (node (node (node (node (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)))) v2) v0) v1) (node (node (node (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)))) v2) v0) v1)) (node (node (node (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)))) v2) v0) (node (node (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)))) v2) v0))) (node v3 (node (node (node (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)))) v2) v0) v1))) (node (node (node (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)))) v2) v0) v1)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := e6.1
  subst e7
  have e8 := Tr.node.inj e5.2
  exact absurd (congrArg sz e8.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _))))))))))))))

theorem ref69 (v0 v1 v2 v3 : Tr) : ¬ c3 (node (node (node (node (node (node (node (node (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)))) v2) v0) v1) (node (node (node (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)))) v2) v0) v1)) (node (node (node (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)))) v2) v0) (node (node (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)))) v2) v0))) (node v3 (node (node (node (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)))) v2) v0) v1))) (node (node (node (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)))) v2) v0) v1)) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0))) (node (node (node (node (node (node (node (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)))) v2) v0) v1) (node (node (node (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)))) v2) v0) v1)) (node (node (node (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)))) v2) v0) (node (node (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)))) v2) v0))) (node v3 (node (node (node (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)))) v2) v0) v1))) (node (node (node (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)))) v2) v0) v1)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  have e7 := Tr.node.inj e4.2
  have e8 := e7.1
  subst e8
  have e9 := e3.2
  subst e9
  have e10 := Tr.node.inj e1.2
  have e11 := Tr.node.inj e10.1
  have e12 := Tr.node.inj e11.1
  have e13 := Tr.node.inj e12.1
  have e14 := Tr.node.inj e13.1
  exact absurd (congrArg sz e14.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref70 (v0 v1 v2 v3 : Tr) : ¬ c4 (node (node (node (node (node (node (node (node (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)))) v2) v0) v1) (node (node (node (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)))) v2) v0) v1)) (node (node (node (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)))) v2) v0) (node (node (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)))) v2) v0))) (node v3 (node (node (node (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)))) v2) v0) v1))) (node (node (node (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)))) v2) v0) v1)) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0))) (node (node (node (node (node (node (node (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)))) v2) v0) v1) (node (node (node (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)))) v2) v0) v1)) (node (node (node (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)))) v2) v0) (node (node (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)))) v2) v0))) (node v3 (node (node (node (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)))) v2) v0) v1))) (node (node (node (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)))) v2) v0) v1)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := e6.1
  subst e7
  exact absurd (congrArg sz e6.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _)))))))))))))

theorem ref71 (v0 v1 v2 : Tr) : ¬ c1 (node (node (node (node v0 v0) (node v1 v1)) (node v2 v0)) v0) (node v0 v1) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _))))))))

theorem ref72 (v0 v1 v2 : Tr) : ¬ c2 (node (node (node (node v0 v0) (node v1 v1)) (node v2 v0)) v0) (node v0 v1) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _))))))))

theorem ref73 (v0 v1 v2 : Tr) : ¬ c3 (node (node (node (node v0 v0) (node v1 v1)) (node v2 v0)) v0) (node v0 v1) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := (e4.1).symm
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := e6.1
  subst e7
  have e8 := e3.2
  subst e8
  exact absurd (congrArg sz e2.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref74 (v0 v1 v2 : Tr) : ¬ c4 (node (node (node (node v0 v0) (node v1 v1)) (node v2 v0)) v0) (node v0 v1) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := (e4.1).symm
  subst e5
  have e6 := Tr.node.inj e4.2
  exact absurd (congrArg sz e6.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref75 (v0 v1 v2 : Tr) : ¬ c5 (node (node (node (node v0 v0) (node v1 v1)) (node v2 v0)) v0) (node v0 v1) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := (e4.1).symm
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := Tr.node.inj e6.1
  have e8 := Tr.node.inj e7.1
  have e9 := Tr.node.inj e8.1
  have e10 := Tr.node.inj e9.1
  exact absurd (congrArg sz e10.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref76 (v0 v1 v2 : Tr) : ¬ c6 (node (node (node (node v0 v0) (node v1 v1)) (node v2 v0)) v0) (node v0 v1) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c6_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := (e4.1).symm
  subst e5
  have e6 := Tr.node.inj e4.2
  exact absurd (congrArg sz e6.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref77 (v0 v1 v2 : Tr) : ¬ c1 (node (node (node (node (node v0 v0) (node v1 v1)) (node v2 v0)) v0) (node v0 v1)) (node (node (node (node v0 v0) (node v1 v1)) (node v2 v0)) v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))

theorem ref78 (v0 v1 v2 : Tr) : ¬ c2 (node (node (node (node (node v0 v0) (node v1 v1)) (node v2 v0)) v0) (node v0 v1)) (node (node (node (node v0 v0) (node v1 v1)) (node v2 v0)) v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))

theorem ref79 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) (node v2 v1)) v1)) (node v0 (node (node (node (node v1 v1) v0) (node v2 v1)) v1))) (node v0 v0)) v3) (node v0 (node (node (node (node v1 v1) v0) (node v2 v1)) v1))) v1 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))

theorem ref80 (v0 v1 v2 v3 : Tr) : ¬ c2 (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) (node v2 v1)) v1)) (node v0 (node (node (node (node v1 v1) v0) (node v2 v1)) v1))) (node v0 v0)) v3) (node v0 (node (node (node (node v1 v1) v0) (node v2 v1)) v1))) v1 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))

theorem ref81 (v0 v1 v2 v3 : Tr) : ¬ c3 (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) (node v2 v1)) v1)) (node v0 (node (node (node (node v1 v1) v0) (node v2 v1)) v1))) (node v0 v0)) v3) (node v0 (node (node (node (node v1 v1) v0) (node v2 v1)) v1))) v1 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  exact absurd (congrArg sz e5.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.r _ _)))))

theorem ref82 (v0 v1 v2 v3 : Tr) : ¬ c4 (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) (node v2 v1)) v1)) (node v0 (node (node (node (node v1 v1) v0) (node v2 v1)) v1))) (node v0 v0)) v3) (node v0 (node (node (node (node v1 v1) v0) (node v2 v1)) v1))) v1 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := (e5.1).symm
  subst e6
  have e7 := Tr.node.inj e5.2
  exact absurd (congrArg sz e7.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.l _ _)))))

theorem ref83 (v0 v1 v2 v3 : Tr) : ¬ c5 (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) (node v2 v1)) v1)) (node v0 (node (node (node (node v1 v1) v0) (node v2 v1)) v1))) (node v0 v0)) v3) (node v0 (node (node (node (node v1 v1) v0) (node v2 v1)) v1))) v1 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := (e5.1).symm
  subst e6
  have e7 := Tr.node.inj e5.2
  have e8 := Tr.node.inj e7.1
  have e9 := Tr.node.inj e8.1
  have e10 := Tr.node.inj e9.1
  have e11 := (e10.1).symm
  subst e11
  have e12 := Tr.node.inj e10.2
  have e13 := e12.1
  subst e13
  exact absurd (congrArg sz e9.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.r _ _)))))

theorem ref84 (v0 v1 v2 v3 : Tr) : ¬ c6 (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) (node v2 v1)) v1)) (node v0 (node (node (node (node v1 v1) v0) (node v2 v1)) v1))) (node v0 v0)) v3) (node v0 (node (node (node (node v1 v1) v0) (node v2 v1)) v1))) v1 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c6_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  exact absurd (congrArg sz e5.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.r _ _)))))

theorem ref85 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) (node v2 v1)) v1)) (node v0 (node (node (node (node v1 v1) v0) (node v2 v1)) v1))) (node v0 v0)) v3) (node v0 (node (node (node (node v1 v1) v0) (node v2 v1)) v1))) v1) (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) (node v2 v1)) v1)) (node v0 (node (node (node (node v1 v1) v0) (node v2 v1)) v1))) (node v0 v0)) v3) (node v0 (node (node (node (node v1 v1) v0) (node v2 v1)) v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))))))))

theorem ref86 (v0 v1 v2 v3 : Tr) : ¬ c2 (node (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) (node v2 v1)) v1)) (node v0 (node (node (node (node v1 v1) v0) (node v2 v1)) v1))) (node v0 v0)) v3) (node v0 (node (node (node (node v1 v1) v0) (node v2 v1)) v1))) v1) (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) (node v2 v1)) v1)) (node v0 (node (node (node (node v1 v1) v0) (node v2 v1)) v1))) (node v0 v0)) v3) (node v0 (node (node (node (node v1 v1) v0) (node v2 v1)) v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))))))))

theorem ref87 (v0 v1 v2 v3 : Tr) : ¬ c3 (node (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) (node v2 v1)) v1)) (node v0 (node (node (node (node v1 v1) v0) (node v2 v1)) v1))) (node v0 v0)) v3) (node v0 (node (node (node (node v1 v1) v0) (node v2 v1)) v1))) v1) (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) (node v2 v1)) v1)) (node v0 (node (node (node (node v1 v1) v0) (node v2 v1)) v1))) (node v0 v0)) v3) (node v0 (node (node (node (node v1 v1) v0) (node v2 v1)) v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  have e7 := Tr.node.inj e4.2
  have e8 := e7.1
  subst e8
  have e9 := e3.2
  subst e9
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))

theorem ref88 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) v2) v1)) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node v0 v0)) v3) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) v1 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))

theorem ref89 (v0 v1 v2 v3 : Tr) : ¬ c2 (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) v2) v1)) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node v0 v0)) v3) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) v1 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))

theorem ref90 (v0 v1 v2 v3 : Tr) : ¬ c3 (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) v2) v1)) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node v0 v0)) v3) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) v1 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  exact absurd (congrArg sz e5.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.r _ _)))))

theorem ref91 (v0 v1 v2 v3 : Tr) : ¬ c4 (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) v2) v1)) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node v0 v0)) v3) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) v1 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := (e5.1).symm
  subst e6
  have e7 := Tr.node.inj e5.2
  exact absurd (congrArg sz e7.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.l _ _)))))

theorem ref92 (v0 v1 v2 v3 : Tr) : ¬ c5 (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) v2) v1)) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node v0 v0)) v3) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) v1 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := (e5.1).symm
  subst e6
  have e7 := Tr.node.inj e5.2
  have e8 := Tr.node.inj e7.1
  have e9 := Tr.node.inj e8.1
  have e10 := Tr.node.inj e9.1
  have e11 := (e10.1).symm
  subst e11
  have e12 := Tr.node.inj e10.2
  have e13 := e12.1
  subst e13
  exact absurd (congrArg sz e9.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.r _ _)))))

theorem ref93 (v0 v1 v2 v3 : Tr) : ¬ c6 (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) v2) v1)) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node v0 v0)) v3) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) v1 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c6_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  exact absurd (congrArg sz e5.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.r _ _)))))

theorem ref94 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) v2) v1)) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node v0 v0)) v3) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) v1) (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) v2) v1)) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node v0 v0)) v3) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))))))))

theorem ref95 (v0 v1 v2 v3 : Tr) : ¬ c2 (node (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) v2) v1)) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node v0 v0)) v3) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) v1) (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) v2) v1)) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node v0 v0)) v3) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))))))))

theorem ref96 (v0 v1 v2 v3 : Tr) : ¬ c3 (node (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) v2) v1)) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node v0 v0)) v3) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) v1) (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) v2) v1)) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node v0 v0)) v3) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  have e7 := Tr.node.inj e4.2
  have e8 := e7.1
  subst e8
  have e9 := e3.2
  subst e9
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))

theorem ref97 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node v0 v1)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node v0 v1))) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) v3) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node v0 v1))) v1 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := e6.1
  subst e7
  have e8 := Tr.node.inj e6.2
  have e9 := (e8.1).symm
  subst e9
  exact absurd (congrArg sz e5.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.r _ _))))))))

theorem ref98 (v0 v1 v2 v3 : Tr) : ¬ c2 (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node v0 v1)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node v0 v1))) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) v3) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node v0 v1))) v1 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := e6.1
  subst e7
  have e8 := Tr.node.inj e6.2
  have e9 := (e8.1).symm
  subst e9
  exact absurd (congrArg sz e5.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.r _ _))))))))

theorem ref99 (v0 v1 v2 v3 : Tr) : ¬ c3 (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node v0 v1)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node v0 v1))) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) v3) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node v0 v1))) v1 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  have e7 := Tr.node.inj e5.2
  exact absurd (congrArg sz e7.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref100 (v0 v1 v2 v3 : Tr) : ¬ c4 (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node v0 v1)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node v0 v1))) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) v3) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node v0 v1))) v1 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := e6.1
  subst e7
  exact absurd (congrArg sz e6.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _))))))))

theorem ref101 (v0 v1 v2 v3 : Tr) : ¬ c5 (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node v0 v1)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node v0 v1))) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) v3) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node v0 v1))) v1 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := Tr.node.inj e6.1
  have e8 := Tr.node.inj e7.1
  have e9 := Tr.node.inj e8.1
  have e10 := (e9.1).symm
  subst e10
  have e11 := Tr.node.inj e9.2
  have e12 := e11.1
  subst e12
  have e13 := e8.2
  subst e13
  have e14 := e7.2
  subst e14
  have e15 := e6.2
  subst e15
  have e16 := Tr.node.inj e5.2
  have e17 := Tr.node.inj e16.1
  exact absurd (congrArg sz e17.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref102 (v0 v1 v2 v3 : Tr) : ¬ c6 (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node v0 v1)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node v0 v1))) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) v3) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node v0 v1))) v1 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c6_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  have e7 := Tr.node.inj e5.2
  exact absurd (congrArg sz e7.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref103 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node v0 v1)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node v0 v1))) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) v3) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node v0 v1))) v1) (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node v0 v1)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node v0 v1))) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) v3) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node v0 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _))))))))))))))

theorem ref104 (v0 v1 v2 v3 : Tr) : ¬ c2 (node (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node v0 v1)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node v0 v1))) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) v3) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node v0 v1))) v1) (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node v0 v1)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node v0 v1))) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) v3) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node v0 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _))))))))))))))

theorem ref105 (v0 v1 v2 v3 : Tr) : ¬ c3 (node (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node v0 v1)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node v0 v1))) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) v3) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node v0 v1))) v1) (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node v0 v1)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node v0 v1))) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) v3) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node v0 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  have e7 := Tr.node.inj e4.2
  have e8 := e7.1
  subst e8
  have e9 := e3.2
  subst e9
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _))))))))

theorem ref106 (v0 v1 v2 v3 : Tr) : ¬ c4 (node (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node v0 v1)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node v0 v1))) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) v3) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node v0 v1))) v1) (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node v0 v1)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node v0 v1))) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) v3) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node v0 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := e6.1
  subst e7
  have e8 := Tr.node.inj e6.2
  exact absurd (congrArg sz e8.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))

theorem ref107 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node (node (node (node (node (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) v2) v1)) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node v0 v0)) v3) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) v1) (node (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) v2) v1)) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node v0 v0)) v3) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) v1)) (node (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) v2) v1)) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node v0 v0)) v3) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) v2) v1)) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node v0 v0)) v3) (node v0 (node (node (node (node v1 v1) v0) v2) v1))))) v4) (node (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) v2) v1)) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node v0 v0)) v3) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) v1)) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := e6.1
  subst e7
  have e8 := Tr.node.inj e6.2
  exact absurd (congrArg sz e8.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref108 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node (node (node (node (node (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) v2) v1)) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node v0 v0)) v3) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) v1) (node (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) v2) v1)) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node v0 v0)) v3) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) v1)) (node (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) v2) v1)) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node v0 v0)) v3) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) v2) v1)) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node v0 v0)) v3) (node v0 (node (node (node (node v1 v1) v0) v2) v1))))) v4) (node (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) v2) v1)) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node v0 v0)) v3) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) v1)) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := e6.1
  subst e7
  have e8 := Tr.node.inj e6.2
  exact absurd (congrArg sz e8.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref109 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node (node (node (node (node (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) v2) v1)) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node v0 v0)) v3) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) v1) (node (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) v2) v1)) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node v0 v0)) v3) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) v1)) (node (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) v2) v1)) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node v0 v0)) v3) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) v2) v1)) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node v0 v0)) v3) (node v0 (node (node (node (node v1 v1) v0) v2) v1))))) v4) (node (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) v2) v1)) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node v0 v0)) v3) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) v1)) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  exact absurd (congrArg sz e5.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))))))

theorem ref110 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node (node (node (node (node (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) v2) v1)) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node v0 v0)) v3) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) v1) (node (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) v2) v1)) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node v0 v0)) v3) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) v1)) (node (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) v2) v1)) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node v0 v0)) v3) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) v2) v1)) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node v0 v0)) v3) (node v0 (node (node (node (node v1 v1) v0) v2) v1))))) v4) (node (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) v2) v1)) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node v0 v0)) v3) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) v1)) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := e6.1
  subst e7
  have e8 := Tr.node.inj e6.2
  exact absurd (congrArg sz e8.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))

theorem ref111 (v0 v1 v2 v3 v4 : Tr) : ¬ c5 (node (node (node (node (node (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) v2) v1)) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node v0 v0)) v3) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) v1) (node (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) v2) v1)) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node v0 v0)) v3) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) v1)) (node (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) v2) v1)) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node v0 v0)) v3) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) v2) v1)) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node v0 v0)) v3) (node v0 (node (node (node (node v1 v1) v0) v2) v1))))) v4) (node (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) v2) v1)) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node v0 v0)) v3) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) v1)) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := Tr.node.inj e6.1
  have e8 := Tr.node.inj e7.1
  have e9 := Tr.node.inj e8.1
  have e10 := Tr.node.inj e9.1
  have e11 := e10.1
  subst e11
  exact absurd (congrArg sz e10.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.r _ _)))))

theorem ref112 (v0 v1 v2 v3 v4 : Tr) : ¬ c6 (node (node (node (node (node (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) v2) v1)) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node v0 v0)) v3) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) v1) (node (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) v2) v1)) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node v0 v0)) v3) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) v1)) (node (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) v2) v1)) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node v0 v0)) v3) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) v2) v1)) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node v0 v0)) v3) (node v0 (node (node (node (node v1 v1) v0) v2) v1))))) v4) (node (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) v2) v1)) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node v0 v0)) v3) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) v1)) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c6_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  exact absurd (congrArg sz e5.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))))))

theorem ref113 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node (node (node (node (node (node (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) v2) v1)) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node v0 v0)) v3) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) v1) (node (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) v2) v1)) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node v0 v0)) v3) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) v1)) (node (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) v2) v1)) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node v0 v0)) v3) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) v2) v1)) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node v0 v0)) v3) (node v0 (node (node (node (node v1 v1) v0) v2) v1))))) v4) (node (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) v2) v1)) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node v0 v0)) v3) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) v1)) v0) (node (node (node (node (node (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) v2) v1)) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node v0 v0)) v3) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) v1) (node (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) v2) v1)) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node v0 v0)) v3) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) v1)) (node (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) v2) v1)) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node v0 v0)) v3) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) v2) v1)) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node v0 v0)) v3) (node v0 (node (node (node (node v1 v1) v0) v2) v1))))) v4) (node (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) v2) v1)) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node v0 v0)) v3) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) v1)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))))))))))

theorem ref114 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node (node (node (node (node (node (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) v2) v1)) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node v0 v0)) v3) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) v1) (node (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) v2) v1)) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node v0 v0)) v3) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) v1)) (node (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) v2) v1)) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node v0 v0)) v3) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) v2) v1)) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node v0 v0)) v3) (node v0 (node (node (node (node v1 v1) v0) v2) v1))))) v4) (node (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) v2) v1)) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node v0 v0)) v3) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) v1)) v0) (node (node (node (node (node (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) v2) v1)) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node v0 v0)) v3) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) v1) (node (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) v2) v1)) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node v0 v0)) v3) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) v1)) (node (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) v2) v1)) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node v0 v0)) v3) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) v2) v1)) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node v0 v0)) v3) (node v0 (node (node (node (node v1 v1) v0) v2) v1))))) v4) (node (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) v2) v1)) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node v0 v0)) v3) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) v1)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))))))))))

theorem ref115 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node (node (node (node (node (node (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) v2) v1)) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node v0 v0)) v3) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) v1) (node (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) v2) v1)) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node v0 v0)) v3) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) v1)) (node (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) v2) v1)) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node v0 v0)) v3) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) v2) v1)) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node v0 v0)) v3) (node v0 (node (node (node (node v1 v1) v0) v2) v1))))) v4) (node (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) v2) v1)) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node v0 v0)) v3) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) v1)) v0) (node (node (node (node (node (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) v2) v1)) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node v0 v0)) v3) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) v1) (node (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) v2) v1)) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node v0 v0)) v3) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) v1)) (node (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) v2) v1)) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node v0 v0)) v3) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) v2) v1)) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node v0 v0)) v3) (node v0 (node (node (node (node v1 v1) v0) v2) v1))))) v4) (node (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) v2) v1)) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node v0 v0)) v3) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) v1)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  have e7 := Tr.node.inj e4.2
  have e8 := e7.1
  subst e8
  have e9 := e3.2
  subst e9
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))))

theorem ref116 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node (node (node (node (node (node (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) v2) v1)) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node v0 v0)) v3) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) v1) (node (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) v2) v1)) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node v0 v0)) v3) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) v1)) (node (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) v2) v1)) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node v0 v0)) v3) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) v2) v1)) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node v0 v0)) v3) (node v0 (node (node (node (node v1 v1) v0) v2) v1))))) v4) (node (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) v2) v1)) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node v0 v0)) v3) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) v1)) v0) (node (node (node (node (node (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) v2) v1)) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node v0 v0)) v3) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) v1) (node (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) v2) v1)) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node v0 v0)) v3) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) v1)) (node (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) v2) v1)) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node v0 v0)) v3) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) v2) v1)) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node v0 v0)) v3) (node v0 (node (node (node (node v1 v1) v0) v2) v1))))) v4) (node (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) v2) v1)) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node v0 v0)) v3) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) v1)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := e6.1
  subst e7
  exact absurd (congrArg sz e6.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))))))))

theorem ref117 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 (node (node (node (node (node (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) v4) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) v1) (node (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) v4) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) v1)) (node (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) v4) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) v4) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)))) v5) (node (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) v4) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) v1)) (node (node (node (node v0 v0) (node v1 v1)) v2) v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := e6.1
  subst e7
  have e8 := Tr.node.inj e6.2
  have e9 := Tr.node.inj e8.1
  have e10 := Tr.node.inj e9.1
  have e11 := Tr.node.inj e10.1
  have e12 := Tr.node.inj e11.1
  exact absurd (congrArg sz e12.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref118 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 (node (node (node (node (node (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) v4) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) v1) (node (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) v4) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) v1)) (node (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) v4) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) v4) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)))) v5) (node (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) v4) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) v1)) (node (node (node (node v0 v0) (node v1 v1)) v2) v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := e6.1
  subst e7
  have e8 := Tr.node.inj e6.2
  have e9 := Tr.node.inj e8.1
  have e10 := Tr.node.inj e9.1
  have e11 := Tr.node.inj e10.1
  have e12 := Tr.node.inj e11.1
  exact absurd (congrArg sz e12.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref119 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c3 (node (node (node (node (node (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) v4) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) v1) (node (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) v4) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) v1)) (node (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) v4) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) v4) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)))) v5) (node (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) v4) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) v1)) (node (node (node (node v0 v0) (node v1 v1)) v2) v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  exact absurd (congrArg sz e5.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _)))))))))))

theorem ref120 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c4 (node (node (node (node (node (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) v4) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) v1) (node (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) v4) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) v1)) (node (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) v4) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) v4) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)))) v5) (node (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) v4) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) v1)) (node (node (node (node v0 v0) (node v1 v1)) v2) v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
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
  have e10 := Tr.node.inj e9.1
  have e11 := Tr.node.inj e10.1
  have e12 := e11.1
  subst e12
  have e13 := Tr.node.inj e11.2
  have e14 := (e13.1).symm
  subst e14
  exact absurd (congrArg sz e10.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.r _ _))))))))

theorem ref121 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c5 (node (node (node (node (node (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) v4) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) v1) (node (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) v4) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) v1)) (node (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) v4) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) v4) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)))) v5) (node (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) v4) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) v1)) (node (node (node (node v0 v0) (node v1 v1)) v2) v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := Tr.node.inj e6.1
  have e8 := Tr.node.inj e7.1
  have e9 := Tr.node.inj e8.1
  have e10 := Tr.node.inj e9.1
  have e11 := e10.1
  subst e11
  have e12 := (e10.2).symm
  subst e12
  have e13 := Tr.node.inj e9.2
  have e14 := e13.1
  subst e14
  have e15 := e8.2
  subst e15
  have e16 := (e7.2).symm
  subst e16
  have e17 := e6.2
  subst e17
  exact absurd (congrArg sz e5.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _)))))))))))

theorem ref122 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c6 (node (node (node (node (node (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) v4) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) v1) (node (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) v4) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) v1)) (node (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) v4) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) v4) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)))) v5) (node (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) v4) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) v1)) (node (node (node (node v0 v0) (node v1 v1)) v2) v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c6_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  exact absurd (congrArg sz e5.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _)))))))))))

theorem ref123 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 (node (node (node (node (node (node (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) v4) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) v1) (node (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) v4) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) v1)) (node (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) v4) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) v4) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)))) v5) (node (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) v4) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) v1)) (node (node (node (node v0 v0) (node v1 v1)) v2) v0)) (node (node (node (node (node (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) v4) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) v1) (node (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) v4) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) v1)) (node (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) v4) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) v4) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)))) v5) (node (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) v4) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) v1)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := e6.1
  subst e7
  have e8 := Tr.node.inj e5.2
  exact absurd (congrArg sz e8.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _)))))))))))))))

theorem ref124 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 (node (node (node (node (node (node (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) v4) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) v1) (node (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) v4) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) v1)) (node (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) v4) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) v4) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)))) v5) (node (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) v4) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) v1)) (node (node (node (node v0 v0) (node v1 v1)) v2) v0)) (node (node (node (node (node (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) v4) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) v1) (node (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) v4) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) v1)) (node (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) v4) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) v4) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)))) v5) (node (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) v4) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) v1)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := e6.1
  subst e7
  have e8 := Tr.node.inj e5.2
  exact absurd (congrArg sz e8.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _)))))))))))))))

theorem ref125 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c3 (node (node (node (node (node (node (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) v4) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) v1) (node (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) v4) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) v1)) (node (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) v4) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) v4) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)))) v5) (node (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) v4) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) v1)) (node (node (node (node v0 v0) (node v1 v1)) v2) v0)) (node (node (node (node (node (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) v4) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) v1) (node (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) v4) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) v1)) (node (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) v4) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) v4) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)))) v5) (node (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) v4) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) v1)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  have e7 := Tr.node.inj e4.2
  have e8 := e7.1
  subst e8
  have e9 := e3.2
  subst e9
  have e10 := Tr.node.inj e1.2
  have e11 := Tr.node.inj e10.1
  have e12 := Tr.node.inj e11.1
  have e13 := Tr.node.inj e12.1
  exact absurd (congrArg sz e13.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))))

theorem ref126 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c4 (node (node (node (node (node (node (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) v4) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) v1) (node (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) v4) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) v1)) (node (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) v4) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) v4) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)))) v5) (node (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) v4) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) v1)) (node (node (node (node v0 v0) (node v1 v1)) v2) v0)) (node (node (node (node (node (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) v4) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) v1) (node (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) v4) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) v1)) (node (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) v4) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) v4) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)))) v5) (node (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) v4) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) v1)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := e6.1
  subst e7
  exact absurd (congrArg sz e6.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _))))))))))))))

theorem ref127 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node (node (node (node (node (node (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)))) v2) v0) v1) (node (node (node (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)))) v2) v0) v1)) (node (node (node (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)))) v2) v0) (node (node (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)))) v2) v0))) v3) (node (node (node (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)))) v2) v0) v1)) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := e6.1
  subst e7
  have e8 := Tr.node.inj e6.2
  exact absurd (congrArg sz e8.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref128 (v0 v1 v2 v3 : Tr) : ¬ c2 (node (node (node (node (node (node (node (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)))) v2) v0) v1) (node (node (node (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)))) v2) v0) v1)) (node (node (node (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)))) v2) v0) (node (node (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)))) v2) v0))) v3) (node (node (node (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)))) v2) v0) v1)) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := e6.1
  subst e7
  have e8 := Tr.node.inj e6.2
  exact absurd (congrArg sz e8.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref129 (v0 v1 v2 v3 : Tr) : ¬ c3 (node (node (node (node (node (node (node (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)))) v2) v0) v1) (node (node (node (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)))) v2) v0) v1)) (node (node (node (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)))) v2) v0) (node (node (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)))) v2) v0))) v3) (node (node (node (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)))) v2) v0) v1)) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  exact absurd (congrArg sz e5.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _))))))))))

theorem ref130 (v0 v1 v2 v3 : Tr) : ¬ c4 (node (node (node (node (node (node (node (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)))) v2) v0) v1) (node (node (node (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)))) v2) v0) v1)) (node (node (node (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)))) v2) v0) (node (node (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)))) v2) v0))) v3) (node (node (node (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)))) v2) v0) v1)) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := e6.1
  subst e7
  exact absurd (congrArg sz e6.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _))))))))

theorem ref131 (v0 v1 v2 v3 : Tr) : ¬ c5 (node (node (node (node (node (node (node (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)))) v2) v0) v1) (node (node (node (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)))) v2) v0) v1)) (node (node (node (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)))) v2) v0) (node (node (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)))) v2) v0))) v3) (node (node (node (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)))) v2) v0) v1)) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := Tr.node.inj e6.1
  have e8 := Tr.node.inj e7.1
  have e9 := Tr.node.inj e8.1
  have e10 := (e9.1).symm
  subst e10
  have e11 := Tr.node.inj e9.2
  have e12 := e11.1
  subst e12
  have e13 := e8.2
  subst e13
  have e14 := e7.2
  subst e14
  have e15 := e6.2
  subst e15
  exact absurd (congrArg sz e5.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _))))))))))

theorem ref132 (v0 v1 v2 v3 : Tr) : ¬ c6 (node (node (node (node (node (node (node (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)))) v2) v0) v1) (node (node (node (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)))) v2) v0) v1)) (node (node (node (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)))) v2) v0) (node (node (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)))) v2) v0))) v3) (node (node (node (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)))) v2) v0) v1)) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c6_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  exact absurd (congrArg sz e5.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _))))))))))

theorem ref133 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node (node (node (node (node (node (node (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)))) v2) v0) v1) (node (node (node (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)))) v2) v0) v1)) (node (node (node (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)))) v2) v0) (node (node (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)))) v2) v0))) v3) (node (node (node (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)))) v2) v0) v1)) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0))) (node (node (node (node (node (node (node (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)))) v2) v0) v1) (node (node (node (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)))) v2) v0) v1)) (node (node (node (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)))) v2) v0) (node (node (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)))) v2) v0))) v3) (node (node (node (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)))) v2) v0) v1)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := e6.1
  subst e7
  have e8 := Tr.node.inj e5.2
  exact absurd (congrArg sz e8.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _))))))))))))))

theorem ref134 (v0 v1 v2 v3 : Tr) : ¬ c2 (node (node (node (node (node (node (node (node (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)))) v2) v0) v1) (node (node (node (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)))) v2) v0) v1)) (node (node (node (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)))) v2) v0) (node (node (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)))) v2) v0))) v3) (node (node (node (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)))) v2) v0) v1)) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0))) (node (node (node (node (node (node (node (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)))) v2) v0) v1) (node (node (node (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)))) v2) v0) v1)) (node (node (node (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)))) v2) v0) (node (node (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)))) v2) v0))) v3) (node (node (node (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)))) v2) v0) v1)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := e6.1
  subst e7
  have e8 := Tr.node.inj e5.2
  exact absurd (congrArg sz e8.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _))))))))))))))

theorem ref135 (v0 v1 v2 v3 : Tr) : ¬ c3 (node (node (node (node (node (node (node (node (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)))) v2) v0) v1) (node (node (node (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)))) v2) v0) v1)) (node (node (node (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)))) v2) v0) (node (node (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)))) v2) v0))) v3) (node (node (node (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)))) v2) v0) v1)) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0))) (node (node (node (node (node (node (node (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)))) v2) v0) v1) (node (node (node (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)))) v2) v0) v1)) (node (node (node (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)))) v2) v0) (node (node (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)))) v2) v0))) v3) (node (node (node (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)))) v2) v0) v1)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  have e7 := Tr.node.inj e4.2
  have e8 := e7.1
  subst e8
  have e9 := e3.2
  subst e9
  have e10 := Tr.node.inj e1.2
  have e11 := Tr.node.inj e10.1
  have e12 := Tr.node.inj e11.1
  have e13 := Tr.node.inj e12.1
  have e14 := Tr.node.inj e13.1
  exact absurd (congrArg sz e14.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref136 (v0 v1 v2 v3 : Tr) : ¬ c4 (node (node (node (node (node (node (node (node (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)))) v2) v0) v1) (node (node (node (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)))) v2) v0) v1)) (node (node (node (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)))) v2) v0) (node (node (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)))) v2) v0))) v3) (node (node (node (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)))) v2) v0) v1)) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0))) (node (node (node (node (node (node (node (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)))) v2) v0) v1) (node (node (node (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)))) v2) v0) v1)) (node (node (node (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)))) v2) v0) (node (node (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)))) v2) v0))) v3) (node (node (node (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)))) v2) v0) v1)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := e6.1
  subst e7
  exact absurd (congrArg sz e6.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _)))))))))))))

theorem ref137 (v0 v1 v2 : Tr) : ¬ c1 (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node v0 v1) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _))))))))

theorem ref138 (v0 v1 v2 : Tr) : ¬ c2 (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node v0 v1) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _))))))))

theorem ref139 (v0 v1 v2 : Tr) : ¬ c3 (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node v0 v1) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := (e4.1).symm
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := e6.1
  subst e7
  have e8 := e3.2
  subst e8
  have e9 := e2.2
  subst e9
  have e10 := Tr.node.inj eb
  have e11 := Tr.node.inj e10.1
  exact absurd (congrArg sz e11.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref140 (v0 v1 v2 : Tr) : ¬ c4 (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node v0 v1) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := (e4.1).symm
  subst e5
  have e6 := Tr.node.inj e4.2
  exact absurd (congrArg sz e6.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref141 (v0 v1 v2 : Tr) : ¬ c5 (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node v0 v1) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := (e4.1).symm
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := Tr.node.inj e6.1
  have e8 := Tr.node.inj e7.1
  have e9 := Tr.node.inj e8.1
  have e10 := Tr.node.inj e9.1
  exact absurd (congrArg sz e10.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref142 (v0 v1 v2 : Tr) : ¬ c6 (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node v0 v1) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c6_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := (e4.1).symm
  subst e5
  have e6 := Tr.node.inj e4.2
  exact absurd (congrArg sz e6.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref143 (v0 v1 v2 : Tr) : ¬ c1 (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node v0 v1)) (node (node (node (node v0 v0) (node v1 v1)) v2) v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))

theorem ref144 (v0 v1 v2 : Tr) : ¬ c2 (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node v0 v1)) (node (node (node (node v0 v0) (node v1 v1)) v2) v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))

theorem ref145 (v0 v1 v2 : Tr) : ¬ c3 (node (node v0 v0) v1) v2 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := (e2.1).symm
  subst e3
  exact absurd (congrArg sz e2.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref146 (v0 v1 v2 : Tr) : ¬ c4 (node (node v0 v0) v1) v2 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref147 (v0 v1 v2 : Tr) : ¬ c5 (node (node v0 v0) v1) v2 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := Tr.node.inj e6.1
  have e8 := Tr.node.inj e7.1
  exact absurd (congrArg sz e8.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref148 (v0 v1 v2 : Tr) : ¬ c6 (node (node v0 v0) v1) v2 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c6_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := (e2.1).symm
  subst e3
  exact absurd (congrArg sz e2.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref149 (v0 v1 v2 : Tr) : ¬ c1 (node (node (node v0 v0) v1) v2) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := (e1.2).symm
  subst e3
  exact absurd (congrArg sz eb) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref150 (v0 v1 v2 : Tr) : ¬ c2 (node (node (node v0 v0) v1) v2) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := (e1.2).symm
  subst e3
  exact absurd (congrArg sz eb) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref151 (v0 v1 v2 : Tr) : ¬ c3 (node (node (node v0 v0) v1) v2) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := (e3.1).symm
  subst e4
  have e5 := e3.2
  subst e5
  have e6 := e2.2
  subst e6
  have e7 := (e1.2).symm
  subst e7
  have e8 := Tr.node.inj eb
  have e9 := Tr.node.inj e8.1
  exact absurd (congrArg sz e9.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref152 (v0 v1 v2 : Tr) : ¬ c4 (node (node (node v0 v0) v1) v2) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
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
  have e8 := Tr.node.inj eb
  have e9 := Tr.node.inj e8.1
  have e10 := Tr.node.inj e9.1
  exact absurd (congrArg sz e10.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref153 (v0 v1 v2 : Tr) : ¬ c5 (node (node (node v0 v0) v1) v2) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, ea, eb⟩ := c5_elim h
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
  have e8 := Tr.node.inj eb
  have e9 := Tr.node.inj e8.1
  have e10 := Tr.node.inj e9.1
  have e11 := Tr.node.inj e10.1
  have e12 := Tr.node.inj e11.1
  have e13 := Tr.node.inj e12.1
  have e14 := Tr.node.inj e13.1
  exact absurd (congrArg sz e14.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref154 (v0 v1 v2 : Tr) : ¬ c6 (node (node (node v0 v0) v1) v2) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c6_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := (e3.1).symm
  subst e4
  have e5 := e3.2
  subst e5
  have e6 := e2.2
  subst e6
  have e7 := e1.2
  subst e7
  have e8 := Tr.node.inj eb
  have e9 := Tr.node.inj e8.1
  exact absurd (congrArg sz e9.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref155 (v0 v1 v2 : Tr) : ¬ c1 v0 (node (node (node (node v1 v1) v0) v2) v1) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := (ea).symm
  subst e1
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _))))))

theorem ref156 (v0 v1 v2 : Tr) : ¬ c2 v0 (node (node (node (node v1 v1) v0) v2) v1) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := (ea).symm
  subst e1
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _))))))

theorem ref157 (v0 v1 v2 : Tr) : ¬ c3 v0 (node (node (node (node v1 v1) v0) v2) v1) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  have e7 := Tr.node.inj e4.2
  exact absurd (congrArg sz e7.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _))))))

theorem ref158 (v0 v1 v2 : Tr) : ¬ c4 v0 (node (node (node (node v1 v1) v0) v2) v1) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := (e5.1).symm
  subst e6
  have e7 := Tr.node.inj e4.2
  exact absurd (congrArg sz e7.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref159 (v0 v1 v2 : Tr) : ¬ c5 v0 (node (node (node (node v1 v1) v0) v2) v1) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, ea, eb⟩ := c5_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := (e5.1).symm
  subst e6
  have e7 := Tr.node.inj e4.2
  have e8 := Tr.node.inj e7.1
  have e9 := Tr.node.inj e8.1
  have e10 := Tr.node.inj e9.1
  have e11 := Tr.node.inj e10.1
  exact absurd (congrArg sz e11.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref160 (v0 v1 v2 : Tr) : ¬ c6 v0 (node (node (node (node v1 v1) v0) v2) v1) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c6_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  have e7 := Tr.node.inj e4.2
  have e8 := Tr.node.inj e7.1
  have e9 := Tr.node.inj e8.1
  have e10 := Tr.node.inj e9.1
  have e11 := Tr.node.inj e10.1
  exact absurd (congrArg sz e11.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref161 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0)) v3) v1 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := (e1.2).symm
  subst e3
  exact absurd (congrArg sz eb) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _)))))))

theorem ref162 (v0 v1 v2 v3 : Tr) : ¬ c2 (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0)) v3) v1 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := (e1.2).symm
  subst e3
  exact absurd (congrArg sz eb) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _)))))))

theorem ref163 (v0 v1 v2 v3 : Tr) : ¬ c3 (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0)) v3) v1 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  have e7 := Tr.node.inj e5.2
  have e8 := (e7.1).symm
  subst e8
  have e9 := (e4.2).symm
  subst e9
  have e10 := e3.2
  subst e10
  have e11 := Tr.node.inj e2.2
  exact absurd (congrArg sz e11.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref164 (v0 v1 v2 v3 : Tr) : ¬ c4 (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0)) v3) v1 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := e6.1
  subst e7
  exact absurd (congrArg sz e6.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.r _ _)))))

theorem ref165 (v0 v1 v2 v3 : Tr) : ¬ c5 (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0)) v3) v1 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := (e6.1).symm
  subst e7
  have e8 := e6.2
  subst e8
  have e9 := Tr.node.inj e5.2
  have e10 := (e9.1).symm
  subst e10
  have e11 := (e4.2).symm
  subst e11
  have e12 := e3.2
  subst e12
  have e13 := Tr.node.inj e2.2
  have e14 := Tr.node.inj e13.1
  have e15 := Tr.node.inj e14.1
  have e16 := Tr.node.inj e15.1
  have e17 := Tr.node.inj e16.1
  exact absurd (congrArg sz e17.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref166 (v0 v1 v2 v3 : Tr) : ¬ c6 (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0)) v3) v1 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c6_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  have e7 := Tr.node.inj e5.2
  have e8 := (e7.1).symm
  subst e8
  have e9 := (e4.2).symm
  subst e9
  have e10 := e3.2
  subst e10
  have e11 := Tr.node.inj e2.2
  exact absurd (congrArg sz e11.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref167 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0)) v3) v1) (node (node (node (node v0 v0) (node v1 v1)) v2) v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _)))))))))))

theorem ref168 (v0 v1 v2 v3 : Tr) : ¬ c2 (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0)) v3) v1) (node (node (node (node v0 v0) (node v1 v1)) v2) v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _)))))))))))

theorem ref169 (v0 v1 v2 v3 : Tr) : ¬ c3 (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0)) v3) v1) (node (node (node (node v0 v0) (node v1 v1)) v2) v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  have e7 := (e5.2).symm
  subst e7
  have e8 := (e4.2).symm
  subst e8
  have e9 := e3.2
  subst e9
  have e10 := (e2.2).symm
  subst e10
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.l _ _)))))

theorem ref170 (v0 v1 v2 v3 : Tr) : ¬ c4 (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0)) v3) v1) (node (node (node (node v0 v0) (node v1 v1)) v2) v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := e6.1
  subst e7
  have e8 := Tr.node.inj e6.2
  have e9 := (e8.1).symm
  subst e9
  exact absurd (congrArg sz e8.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref171 (v0 v1 v2 v3 : Tr) : ¬ c5 (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0)) v3) v1) (node (node (node (node v0 v0) (node v1 v1)) v2) v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := Tr.node.inj e6.1
  have e8 := (e7.1).symm
  subst e8
  exact absurd (congrArg sz e7.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref172 (v0 v1 v2 v3 : Tr) : ¬ c6 (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0)) v3) v1) (node (node (node (node v0 v0) (node v1 v1)) v2) v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c6_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  have e7 := (e5.2).symm
  subst e7
  exact absurd (congrArg sz e4.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))))

theorem ref173 (v0 v1 v2 v3 : Tr) : ¬ c1 v0 (node (node (node (node (node (node (node (node v1 v1) (node v2 v2)) v3) v1) (node (node (node (node v1 v1) (node v2 v2)) v3) v1)) v0) v2) (node (node (node (node v1 v1) (node v2 v2)) v3) v1)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := (ea).symm
  subst e1
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _))))))

theorem ref174 (v0 v1 v2 v3 : Tr) : ¬ c2 v0 (node (node (node (node (node (node (node (node v1 v1) (node v2 v2)) v3) v1) (node (node (node (node v1 v1) (node v2 v2)) v3) v1)) v0) v2) (node (node (node (node v1 v1) (node v2 v2)) v3) v1)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := (ea).symm
  subst e1
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _))))))

theorem ref175 (v0 v1 v2 v3 : Tr) : ¬ c3 v0 (node (node (node (node (node (node (node (node v1 v1) (node v2 v2)) v3) v1) (node (node (node (node v1 v1) (node v2 v2)) v3) v1)) v0) v2) (node (node (node (node v1 v1) (node v2 v2)) v3) v1)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  have e7 := Tr.node.inj e4.2
  exact absurd (congrArg sz e7.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _))))))

theorem ref176 (v0 v1 v2 v3 : Tr) : ¬ c4 v0 (node (node (node (node (node (node (node (node v1 v1) (node v2 v2)) v3) v1) (node (node (node (node v1 v1) (node v2 v2)) v3) v1)) v0) v2) (node (node (node (node v1 v1) (node v2 v2)) v3) v1)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := e6.1
  subst e7
  exact absurd (congrArg sz e6.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _))))))))

theorem ref177 (v0 v1 v2 v3 : Tr) : ¬ c5 v0 (node (node (node (node (node (node (node (node v1 v1) (node v2 v2)) v3) v1) (node (node (node (node v1 v1) (node v2 v2)) v3) v1)) v0) v2) (node (node (node (node v1 v1) (node v2 v2)) v3) v1)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, ea, eb⟩ := c5_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := Tr.node.inj e6.1
  have e8 := Tr.node.inj e7.1
  have e9 := Tr.node.inj e8.1
  have e10 := (e9.1).symm
  subst e10
  have e11 := Tr.node.inj e9.2
  have e12 := e11.1
  subst e12
  have e13 := e8.2
  subst e13
  have e14 := e7.2
  subst e14
  have e15 := e6.2
  subst e15
  have e16 := Tr.node.inj e4.2
  have e17 := Tr.node.inj e16.1
  have e18 := Tr.node.inj e17.1
  have e19 := Tr.node.inj e18.1
  have e20 := Tr.node.inj e19.1
  exact absurd (congrArg sz e20.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref178 (v0 v1 v2 v3 : Tr) : ¬ c6 v0 (node (node (node (node (node (node (node (node v1 v1) (node v2 v2)) v3) v1) (node (node (node (node v1 v1) (node v2 v2)) v3) v1)) v0) v2) (node (node (node (node v1 v1) (node v2 v2)) v3) v1)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c6_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  have e7 := Tr.node.inj e4.2
  have e8 := Tr.node.inj e7.1
  have e9 := Tr.node.inj e8.1
  have e10 := Tr.node.inj e9.1
  have e11 := Tr.node.inj e10.1
  have e12 := Tr.node.inj e11.1
  have e13 := Tr.node.inj e12.1
  have e14 := Tr.node.inj e13.1
  have e15 := Tr.node.inj e14.1
  exact absurd (congrArg sz e15.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref179 (v0 v1 v2 v3 : Tr) : ¬ c1 (node v0 (node (node (node (node (node (node (node (node v1 v1) (node v2 v2)) v3) v1) (node (node (node (node v1 v1) (node v2 v2)) v3) v1)) v0) v2) (node (node (node (node v1 v1) (node v2 v2)) v3) v1))) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := e6.1
  subst e7
  exact absurd (congrArg sz e4.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _)))))))

theorem ref180 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node (node (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) v2) v1)) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node v0 v0)) v3) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) v2) v1)) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node v0 v0)) v3) (node v0 (node (node (node (node v1 v1) v0) v2) v1)))) v4) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := (e1.2).symm
  subst e3
  exact absurd (congrArg sz eb) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))

theorem ref181 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node (node (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) v2) v1)) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node v0 v0)) v3) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) v2) v1)) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node v0 v0)) v3) (node v0 (node (node (node (node v1 v1) v0) v2) v1)))) v4) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := (e1.2).symm
  subst e3
  exact absurd (congrArg sz eb) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))

theorem ref182 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node (node (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) v2) v1)) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node v0 v0)) v3) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) v2) v1)) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node v0 v0)) v3) (node v0 (node (node (node (node v1 v1) v0) v2) v1)))) v4) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  have e7 := Tr.node.inj e5.2
  exact absurd (congrArg sz e7.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref183 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node (node (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) v2) v1)) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node v0 v0)) v3) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) v2) v1)) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node v0 v0)) v3) (node v0 (node (node (node (node v1 v1) v0) v2) v1)))) v4) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := e6.1
  subst e7
  have e8 := Tr.node.inj e6.2
  exact absurd (congrArg sz e8.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.l _ _)))))

theorem ref184 (v0 v1 v2 v3 v4 : Tr) : ¬ c5 (node (node (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) v2) v1)) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node v0 v0)) v3) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) v2) v1)) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node v0 v0)) v3) (node v0 (node (node (node (node v1 v1) v0) v2) v1)))) v4) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := Tr.node.inj e6.1
  have e8 := (e7.1).symm
  subst e8
  exact absurd (congrArg sz e7.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _))))))))

theorem ref185 (v0 v1 v2 v3 v4 : Tr) : ¬ c6 (node (node (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) v2) v1)) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node v0 v0)) v3) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) v2) v1)) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node v0 v0)) v3) (node v0 (node (node (node (node v1 v1) v0) v2) v1)))) v4) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c6_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  have e7 := Tr.node.inj e5.2
  exact absurd (congrArg sz e7.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref186 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node (node (node (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) v2) v1)) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node v0 v0)) v3) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) v2) v1)) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node v0 v0)) v3) (node v0 (node (node (node (node v1 v1) v0) v2) v1)))) v4) v0) (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) v2) v1)) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node v0 v0)) v3) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))))))

theorem ref187 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node (node (node (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) v2) v1)) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node v0 v0)) v3) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) v2) v1)) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node v0 v0)) v3) (node v0 (node (node (node (node v1 v1) v0) v2) v1)))) v4) v0) (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) v2) v1)) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node v0 v0)) v3) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))))))

theorem ref188 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node (node (node (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) v2) v1)) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node v0 v0)) v3) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) v2) v1)) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node v0 v0)) v3) (node v0 (node (node (node (node v1 v1) v0) v2) v1)))) v4) v0) (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) v2) v1)) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node v0 v0)) v3) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  have e7 := (e5.2).symm
  subst e7
  have e8 := Tr.node.inj e4.2
  have e9 := e8.1
  subst e9
  exact absurd (congrArg sz e8.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.r _ _)))))

theorem ref189 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node (node (node (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) v2) v1)) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node v0 v0)) v3) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) v2) v1)) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node v0 v0)) v3) (node v0 (node (node (node (node v1 v1) v0) v2) v1)))) v4) v0) (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) v2) v1)) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node v0 v0)) v3) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := e6.1
  subst e7
  have e8 := Tr.node.inj e6.2
  exact absurd (congrArg sz e8.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref190 (v0 v1 v2 v3 v4 : Tr) : ¬ c5 (node (node (node (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) v2) v1)) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node v0 v0)) v3) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) v2) v1)) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node v0 v0)) v3) (node v0 (node (node (node (node v1 v1) v0) v2) v1)))) v4) v0) (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) v2) v1)) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node v0 v0)) v3) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := Tr.node.inj e6.1
  have e8 := Tr.node.inj e7.1
  have e9 := (e8.1).symm
  subst e9
  have e10 := e8.2
  subst e10
  exact absurd (congrArg sz e7.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref191 (v0 v1 v2 v3 v4 : Tr) : ¬ c6 (node (node (node (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) v2) v1)) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node v0 v0)) v3) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) v2) v1)) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node v0 v0)) v3) (node v0 (node (node (node (node v1 v1) v0) v2) v1)))) v4) v0) (node (node (node (node (node v0 (node (node (node (node v1 v1) v0) v2) v1)) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) (node v0 v0)) v3) (node v0 (node (node (node (node v1 v1) v0) v2) v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c6_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  have e7 := (e5.2).symm
  subst e7
  have e8 := Tr.node.inj e4.2
  exact absurd (congrArg sz e8.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))))

theorem ref192 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 v0 (node (node (node (node (node (node (node (node (node v1 (node (node (node (node v2 v2) v1) v3) v2)) (node v1 (node (node (node (node v2 v2) v1) v3) v2))) (node v1 v1)) v4) (node v1 (node (node (node (node v2 v2) v1) v3) v2))) (node (node (node (node (node v1 (node (node (node (node v2 v2) v1) v3) v2)) (node v1 (node (node (node (node v2 v2) v1) v3) v2))) (node v1 v1)) v4) (node v1 (node (node (node (node v2 v2) v1) v3) v2)))) v0) v1) (node (node (node (node (node v1 (node (node (node (node v2 v2) v1) v3) v2)) (node v1 (node (node (node (node v2 v2) v1) v3) v2))) (node v1 v1)) v4) (node v1 (node (node (node (node v2 v2) v1) v3) v2)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := (ea).symm
  subst e1
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _))))))

theorem ref193 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 v0 (node (node (node (node (node (node (node (node (node v1 (node (node (node (node v2 v2) v1) v3) v2)) (node v1 (node (node (node (node v2 v2) v1) v3) v2))) (node v1 v1)) v4) (node v1 (node (node (node (node v2 v2) v1) v3) v2))) (node (node (node (node (node v1 (node (node (node (node v2 v2) v1) v3) v2)) (node v1 (node (node (node (node v2 v2) v1) v3) v2))) (node v1 v1)) v4) (node v1 (node (node (node (node v2 v2) v1) v3) v2)))) v0) v1) (node (node (node (node (node v1 (node (node (node (node v2 v2) v1) v3) v2)) (node v1 (node (node (node (node v2 v2) v1) v3) v2))) (node v1 v1)) v4) (node v1 (node (node (node (node v2 v2) v1) v3) v2)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := (ea).symm
  subst e1
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _))))))

theorem ref194 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 v0 (node (node (node (node (node (node (node (node (node v1 (node (node (node (node v2 v2) v1) v3) v2)) (node v1 (node (node (node (node v2 v2) v1) v3) v2))) (node v1 v1)) v4) (node v1 (node (node (node (node v2 v2) v1) v3) v2))) (node (node (node (node (node v1 (node (node (node (node v2 v2) v1) v3) v2)) (node v1 (node (node (node (node v2 v2) v1) v3) v2))) (node v1 v1)) v4) (node v1 (node (node (node (node v2 v2) v1) v3) v2)))) v0) v1) (node (node (node (node (node v1 (node (node (node (node v2 v2) v1) v3) v2)) (node v1 (node (node (node (node v2 v2) v1) v3) v2))) (node v1 v1)) v4) (node v1 (node (node (node (node v2 v2) v1) v3) v2)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  have e7 := Tr.node.inj e4.2
  exact absurd (congrArg sz e7.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _))))))

theorem ref195 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 v0 (node (node (node (node (node (node (node (node (node v1 (node (node (node (node v2 v2) v1) v3) v2)) (node v1 (node (node (node (node v2 v2) v1) v3) v2))) (node v1 v1)) v4) (node v1 (node (node (node (node v2 v2) v1) v3) v2))) (node (node (node (node (node v1 (node (node (node (node v2 v2) v1) v3) v2)) (node v1 (node (node (node (node v2 v2) v1) v3) v2))) (node v1 v1)) v4) (node v1 (node (node (node (node v2 v2) v1) v3) v2)))) v0) v1) (node (node (node (node (node v1 (node (node (node (node v2 v2) v1) v3) v2)) (node v1 (node (node (node (node v2 v2) v1) v3) v2))) (node v1 v1)) v4) (node v1 (node (node (node (node v2 v2) v1) v3) v2)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := e6.1
  subst e7
  have e8 := Tr.node.inj e6.2
  exact absurd (congrArg sz e8.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))

theorem ref196 (v0 v1 v2 v3 v4 : Tr) : ¬ c5 v0 (node (node (node (node (node (node (node (node (node v1 (node (node (node (node v2 v2) v1) v3) v2)) (node v1 (node (node (node (node v2 v2) v1) v3) v2))) (node v1 v1)) v4) (node v1 (node (node (node (node v2 v2) v1) v3) v2))) (node (node (node (node (node v1 (node (node (node (node v2 v2) v1) v3) v2)) (node v1 (node (node (node (node v2 v2) v1) v3) v2))) (node v1 v1)) v4) (node v1 (node (node (node (node v2 v2) v1) v3) v2)))) v0) v1) (node (node (node (node (node v1 (node (node (node (node v2 v2) v1) v3) v2)) (node v1 (node (node (node (node v2 v2) v1) v3) v2))) (node v1 v1)) v4) (node v1 (node (node (node (node v2 v2) v1) v3) v2)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, ea, eb⟩ := c5_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := Tr.node.inj e6.1
  have e8 := Tr.node.inj e7.1
  have e9 := Tr.node.inj e8.1
  have e10 := Tr.node.inj e9.1
  have e11 := e10.1
  subst e11
  exact absurd (congrArg sz e10.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.r _ _)))))

theorem ref197 (v0 v1 v2 v3 v4 : Tr) : ¬ c6 v0 (node (node (node (node (node (node (node (node (node v1 (node (node (node (node v2 v2) v1) v3) v2)) (node v1 (node (node (node (node v2 v2) v1) v3) v2))) (node v1 v1)) v4) (node v1 (node (node (node (node v2 v2) v1) v3) v2))) (node (node (node (node (node v1 (node (node (node (node v2 v2) v1) v3) v2)) (node v1 (node (node (node (node v2 v2) v1) v3) v2))) (node v1 v1)) v4) (node v1 (node (node (node (node v2 v2) v1) v3) v2)))) v0) v1) (node (node (node (node (node v1 (node (node (node (node v2 v2) v1) v3) v2)) (node v1 (node (node (node (node v2 v2) v1) v3) v2))) (node v1 v1)) v4) (node v1 (node (node (node (node v2 v2) v1) v3) v2)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c6_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  have e7 := Tr.node.inj e4.2
  have e8 := Tr.node.inj e7.1
  have e9 := Tr.node.inj e8.1
  have e10 := Tr.node.inj e9.1
  have e11 := Tr.node.inj e10.1
  have e12 := Tr.node.inj e11.1
  have e13 := Tr.node.inj e12.1
  have e14 := Tr.node.inj e13.1
  have e15 := Tr.node.inj e14.1
  have e16 := Tr.node.inj e15.1
  exact absurd (congrArg sz e16.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref198 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node v0 (node (node (node (node (node (node (node (node (node v1 (node (node (node (node v2 v2) v1) v3) v2)) (node v1 (node (node (node (node v2 v2) v1) v3) v2))) (node v1 v1)) v4) (node v1 (node (node (node (node v2 v2) v1) v3) v2))) (node (node (node (node (node v1 (node (node (node (node v2 v2) v1) v3) v2)) (node v1 (node (node (node (node v2 v2) v1) v3) v2))) (node v1 v1)) v4) (node v1 (node (node (node (node v2 v2) v1) v3) v2)))) v0) v1) (node (node (node (node (node v1 (node (node (node (node v2 v2) v1) v3) v2)) (node v1 (node (node (node (node v2 v2) v1) v3) v2))) (node v1 v1)) v4) (node v1 (node (node (node (node v2 v2) v1) v3) v2))))) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := e6.1
  subst e7
  exact absurd (congrArg sz e4.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))

theorem ref199 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 (node (node (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) v4) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) v4) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3))) v5) (node (node (node (node v0 v0) (node v1 v1)) v2) v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := (e1.2).symm
  subst e3
  have e4 := Tr.node.inj eb
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := Tr.node.inj e6.1
  exact absurd (congrArg sz e7.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))

theorem ref200 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 (node (node (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) v4) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) v4) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3))) v5) (node (node (node (node v0 v0) (node v1 v1)) v2) v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := (e1.2).symm
  subst e3
  have e4 := Tr.node.inj eb
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := Tr.node.inj e6.1
  exact absurd (congrArg sz e7.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))

theorem ref201 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c3 (node (node (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) v4) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) v4) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3))) v5) (node (node (node (node v0 v0) (node v1 v1)) v2) v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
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
  have e10 := Tr.node.inj e9.1
  have e11 := Tr.node.inj e10.1
  exact absurd (congrArg sz e11.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref202 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c4 (node (node (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) v4) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) v4) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3))) v5) (node (node (node (node v0 v0) (node v1 v1)) v2) v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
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
  have e10 := Tr.node.inj e9.1
  have e11 := Tr.node.inj e10.1
  have e12 := e11.1
  subst e12
  have e13 := Tr.node.inj e11.2
  have e14 := (e13.1).symm
  subst e14
  exact absurd (congrArg sz e10.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.r _ _)))))

theorem ref203 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c5 (node (node (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) v4) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) v4) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3))) v5) (node (node (node (node v0 v0) (node v1 v1)) v2) v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := Tr.node.inj e6.1
  have e8 := Tr.node.inj e7.1
  have e9 := Tr.node.inj e8.1
  have e10 := Tr.node.inj e9.1
  have e11 := e10.1
  subst e11
  have e12 := Tr.node.inj e10.2
  have e13 := (e12.1).symm
  subst e13
  have e14 := (e9.2).symm
  subst e14
  have e15 := e8.2
  subst e15
  have e16 := (e7.2).symm
  subst e16
  have e17 := e6.2
  subst e17
  have e18 := Tr.node.inj e5.2
  have e19 := Tr.node.inj e18.1
  have e20 := Tr.node.inj e19.1
  have e21 := Tr.node.inj e20.1
  have e22 := Tr.node.inj e21.1
  exact absurd (congrArg sz e22.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref204 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c6 (node (node (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) v4) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) v4) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3))) v5) (node (node (node (node v0 v0) (node v1 v1)) v2) v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c6_elim h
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
  have e10 := Tr.node.inj e9.1
  have e11 := Tr.node.inj e10.1
  exact absurd (congrArg sz e11.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref205 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 (node (node (node (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) v4) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) v4) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3))) v5) (node (node (node (node v0 v0) (node v1 v1)) v2) v0)) (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) v4) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := e6.1
  subst e7
  have e8 := Tr.node.inj e5.2
  exact absurd (congrArg sz e8.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _))))))))))))

theorem ref206 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 (node (node (node (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) v4) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) v4) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3))) v5) (node (node (node (node v0 v0) (node v1 v1)) v2) v0)) (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) v4) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := e6.1
  subst e7
  have e8 := Tr.node.inj e5.2
  exact absurd (congrArg sz e8.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _))))))))))))

theorem ref207 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c3 (node (node (node (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) v4) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) v4) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3))) v5) (node (node (node (node v0 v0) (node v1 v1)) v2) v0)) (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) v4) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  have e7 := (e5.2).symm
  subst e7
  have e8 := Tr.node.inj e4.2
  have e9 := e8.1
  subst e9
  have e10 := (e8.2).symm
  subst e10
  have e11 := e3.2
  subst e11
  have e12 := (e2.2).symm
  subst e12
  have e13 := Tr.node.inj e1.2
  have e14 := Tr.node.inj e13.1
  have e15 := Tr.node.inj e14.1
  have e16 := Tr.node.inj e15.1
  exact absurd (congrArg sz e16.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref208 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c4 (node (node (node (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) v4) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) v4) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3))) v5) (node (node (node (node v0 v0) (node v1 v1)) v2) v0)) (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) v4) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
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
  have e10 := Tr.node.inj e9.1
  have e11 := Tr.node.inj e10.1
  have e12 := e11.1
  subst e12
  have e13 := Tr.node.inj e11.2
  have e14 := (e13.1).symm
  subst e14
  exact absurd (congrArg sz e10.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.r _ _))))))

theorem ref209 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c5 (node (node (node (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) v4) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) v4) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3))) v5) (node (node (node (node v0 v0) (node v1 v1)) v2) v0)) (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) v4) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := Tr.node.inj e6.1
  have e8 := Tr.node.inj e7.1
  have e9 := Tr.node.inj e8.1
  have e10 := Tr.node.inj e9.1
  have e11 := e10.1
  subst e11
  have e12 := (e10.2).symm
  subst e12
  have e13 := (e9.2).symm
  subst e13
  have e14 := e8.2
  subst e14
  have e15 := Tr.node.inj e7.2
  have e16 := Tr.node.inj e15.1
  have e17 := Tr.node.inj e16.1
  exact absurd (congrArg sz e17.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref210 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c6 (node (node (node (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) v4) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) v4) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3))) v5) (node (node (node (node v0 v0) (node v1 v1)) v2) v0)) (node (node (node (node (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) (node (node (node (node v0 v0) (node v1 v1)) v2) v0))) v4) (node (node (node (node (node v0 v0) (node v1 v1)) v2) v0) v3)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c6_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  have e7 := (e5.2).symm
  subst e7
  have e8 := Tr.node.inj e4.2
  have e9 := Tr.node.inj e8.1
  have e10 := Tr.node.inj e9.1
  have e11 := Tr.node.inj e10.1
  have e12 := Tr.node.inj e11.1
  exact absurd (congrArg sz e12.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))))

theorem ref211 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 v0 (node (node (node (node (node (node (node (node (node (node (node (node (node v1 v1) (node v2 v2)) v3) v1) v4) (node (node (node (node (node v1 v1) (node v2 v2)) v3) v1) v4)) (node (node (node (node (node v1 v1) (node v2 v2)) v3) v1) (node (node (node (node v1 v1) (node v2 v2)) v3) v1))) v5) (node (node (node (node (node v1 v1) (node v2 v2)) v3) v1) v4)) (node (node (node (node (node (node (node (node (node v1 v1) (node v2 v2)) v3) v1) v4) (node (node (node (node (node v1 v1) (node v2 v2)) v3) v1) v4)) (node (node (node (node (node v1 v1) (node v2 v2)) v3) v1) (node (node (node (node v1 v1) (node v2 v2)) v3) v1))) v5) (node (node (node (node (node v1 v1) (node v2 v2)) v3) v1) v4))) v0) (node (node (node (node v1 v1) (node v2 v2)) v3) v1)) (node (node (node (node (node (node (node (node (node v1 v1) (node v2 v2)) v3) v1) v4) (node (node (node (node (node v1 v1) (node v2 v2)) v3) v1) v4)) (node (node (node (node (node v1 v1) (node v2 v2)) v3) v1) (node (node (node (node v1 v1) (node v2 v2)) v3) v1))) v5) (node (node (node (node (node v1 v1) (node v2 v2)) v3) v1) v4))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := (ea).symm
  subst e1
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _))))))

theorem ref212 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 v0 (node (node (node (node (node (node (node (node (node (node (node (node (node v1 v1) (node v2 v2)) v3) v1) v4) (node (node (node (node (node v1 v1) (node v2 v2)) v3) v1) v4)) (node (node (node (node (node v1 v1) (node v2 v2)) v3) v1) (node (node (node (node v1 v1) (node v2 v2)) v3) v1))) v5) (node (node (node (node (node v1 v1) (node v2 v2)) v3) v1) v4)) (node (node (node (node (node (node (node (node (node v1 v1) (node v2 v2)) v3) v1) v4) (node (node (node (node (node v1 v1) (node v2 v2)) v3) v1) v4)) (node (node (node (node (node v1 v1) (node v2 v2)) v3) v1) (node (node (node (node v1 v1) (node v2 v2)) v3) v1))) v5) (node (node (node (node (node v1 v1) (node v2 v2)) v3) v1) v4))) v0) (node (node (node (node v1 v1) (node v2 v2)) v3) v1)) (node (node (node (node (node (node (node (node (node v1 v1) (node v2 v2)) v3) v1) v4) (node (node (node (node (node v1 v1) (node v2 v2)) v3) v1) v4)) (node (node (node (node (node v1 v1) (node v2 v2)) v3) v1) (node (node (node (node v1 v1) (node v2 v2)) v3) v1))) v5) (node (node (node (node (node v1 v1) (node v2 v2)) v3) v1) v4))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := (ea).symm
  subst e1
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _))))))

theorem ref213 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c3 v0 (node (node (node (node (node (node (node (node (node (node (node (node (node v1 v1) (node v2 v2)) v3) v1) v4) (node (node (node (node (node v1 v1) (node v2 v2)) v3) v1) v4)) (node (node (node (node (node v1 v1) (node v2 v2)) v3) v1) (node (node (node (node v1 v1) (node v2 v2)) v3) v1))) v5) (node (node (node (node (node v1 v1) (node v2 v2)) v3) v1) v4)) (node (node (node (node (node (node (node (node (node v1 v1) (node v2 v2)) v3) v1) v4) (node (node (node (node (node v1 v1) (node v2 v2)) v3) v1) v4)) (node (node (node (node (node v1 v1) (node v2 v2)) v3) v1) (node (node (node (node v1 v1) (node v2 v2)) v3) v1))) v5) (node (node (node (node (node v1 v1) (node v2 v2)) v3) v1) v4))) v0) (node (node (node (node v1 v1) (node v2 v2)) v3) v1)) (node (node (node (node (node (node (node (node (node v1 v1) (node v2 v2)) v3) v1) v4) (node (node (node (node (node v1 v1) (node v2 v2)) v3) v1) v4)) (node (node (node (node (node v1 v1) (node v2 v2)) v3) v1) (node (node (node (node v1 v1) (node v2 v2)) v3) v1))) v5) (node (node (node (node (node v1 v1) (node v2 v2)) v3) v1) v4))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  have e7 := Tr.node.inj e4.2
  exact absurd (congrArg sz e7.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _))))))

theorem ref214 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c4 v0 (node (node (node (node (node (node (node (node (node (node (node (node (node v1 v1) (node v2 v2)) v3) v1) v4) (node (node (node (node (node v1 v1) (node v2 v2)) v3) v1) v4)) (node (node (node (node (node v1 v1) (node v2 v2)) v3) v1) (node (node (node (node v1 v1) (node v2 v2)) v3) v1))) v5) (node (node (node (node (node v1 v1) (node v2 v2)) v3) v1) v4)) (node (node (node (node (node (node (node (node (node v1 v1) (node v2 v2)) v3) v1) v4) (node (node (node (node (node v1 v1) (node v2 v2)) v3) v1) v4)) (node (node (node (node (node v1 v1) (node v2 v2)) v3) v1) (node (node (node (node v1 v1) (node v2 v2)) v3) v1))) v5) (node (node (node (node (node v1 v1) (node v2 v2)) v3) v1) v4))) v0) (node (node (node (node v1 v1) (node v2 v2)) v3) v1)) (node (node (node (node (node (node (node (node (node v1 v1) (node v2 v2)) v3) v1) v4) (node (node (node (node (node v1 v1) (node v2 v2)) v3) v1) v4)) (node (node (node (node (node v1 v1) (node v2 v2)) v3) v1) (node (node (node (node v1 v1) (node v2 v2)) v3) v1))) v5) (node (node (node (node (node v1 v1) (node v2 v2)) v3) v1) v4))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := e6.1
  subst e7
  have e8 := Tr.node.inj e6.2
  have e9 := Tr.node.inj e8.1
  have e10 := Tr.node.inj e9.1
  have e11 := Tr.node.inj e10.1
  have e12 := e11.1
  subst e12
  have e13 := Tr.node.inj e11.2
  have e14 := (e13.1).symm
  subst e14
  exact absurd (congrArg sz e10.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.r _ _))))))))

theorem ref215 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c5 v0 (node (node (node (node (node (node (node (node (node (node (node (node (node v1 v1) (node v2 v2)) v3) v1) v4) (node (node (node (node (node v1 v1) (node v2 v2)) v3) v1) v4)) (node (node (node (node (node v1 v1) (node v2 v2)) v3) v1) (node (node (node (node v1 v1) (node v2 v2)) v3) v1))) v5) (node (node (node (node (node v1 v1) (node v2 v2)) v3) v1) v4)) (node (node (node (node (node (node (node (node (node v1 v1) (node v2 v2)) v3) v1) v4) (node (node (node (node (node v1 v1) (node v2 v2)) v3) v1) v4)) (node (node (node (node (node v1 v1) (node v2 v2)) v3) v1) (node (node (node (node v1 v1) (node v2 v2)) v3) v1))) v5) (node (node (node (node (node v1 v1) (node v2 v2)) v3) v1) v4))) v0) (node (node (node (node v1 v1) (node v2 v2)) v3) v1)) (node (node (node (node (node (node (node (node (node v1 v1) (node v2 v2)) v3) v1) v4) (node (node (node (node (node v1 v1) (node v2 v2)) v3) v1) v4)) (node (node (node (node (node v1 v1) (node v2 v2)) v3) v1) (node (node (node (node v1 v1) (node v2 v2)) v3) v1))) v5) (node (node (node (node (node v1 v1) (node v2 v2)) v3) v1) v4))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, ea, eb⟩ := c5_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := Tr.node.inj e6.1
  have e8 := Tr.node.inj e7.1
  have e9 := Tr.node.inj e8.1
  have e10 := Tr.node.inj e9.1
  have e11 := e10.1
  subst e11
  have e12 := (e10.2).symm
  subst e12
  have e13 := Tr.node.inj e9.2
  have e14 := e13.1
  subst e14
  have e15 := e8.2
  subst e15
  have e16 := (e7.2).symm
  subst e16
  have e17 := e6.2
  subst e17
  have e18 := Tr.node.inj e4.2
  have e19 := Tr.node.inj e18.1
  have e20 := Tr.node.inj e19.1
  have e21 := Tr.node.inj e20.1
  have e22 := Tr.node.inj e21.1
  have e23 := Tr.node.inj e22.1
  have e24 := Tr.node.inj e23.1
  have e25 := Tr.node.inj e24.1
  have e26 := Tr.node.inj e25.1
  exact absurd (congrArg sz e26.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref216 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c6 v0 (node (node (node (node (node (node (node (node (node (node (node (node (node v1 v1) (node v2 v2)) v3) v1) v4) (node (node (node (node (node v1 v1) (node v2 v2)) v3) v1) v4)) (node (node (node (node (node v1 v1) (node v2 v2)) v3) v1) (node (node (node (node v1 v1) (node v2 v2)) v3) v1))) v5) (node (node (node (node (node v1 v1) (node v2 v2)) v3) v1) v4)) (node (node (node (node (node (node (node (node (node v1 v1) (node v2 v2)) v3) v1) v4) (node (node (node (node (node v1 v1) (node v2 v2)) v3) v1) v4)) (node (node (node (node (node v1 v1) (node v2 v2)) v3) v1) (node (node (node (node v1 v1) (node v2 v2)) v3) v1))) v5) (node (node (node (node (node v1 v1) (node v2 v2)) v3) v1) v4))) v0) (node (node (node (node v1 v1) (node v2 v2)) v3) v1)) (node (node (node (node (node (node (node (node (node v1 v1) (node v2 v2)) v3) v1) v4) (node (node (node (node (node v1 v1) (node v2 v2)) v3) v1) v4)) (node (node (node (node (node v1 v1) (node v2 v2)) v3) v1) (node (node (node (node v1 v1) (node v2 v2)) v3) v1))) v5) (node (node (node (node (node v1 v1) (node v2 v2)) v3) v1) v4))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c6_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  have e7 := Tr.node.inj e4.2
  have e8 := Tr.node.inj e7.1
  have e9 := Tr.node.inj e8.1
  have e10 := Tr.node.inj e9.1
  have e11 := Tr.node.inj e10.1
  have e12 := Tr.node.inj e11.1
  have e13 := Tr.node.inj e12.1
  have e14 := Tr.node.inj e13.1
  have e15 := Tr.node.inj e14.1
  have e16 := Tr.node.inj e15.1
  have e17 := Tr.node.inj e16.1
  have e18 := Tr.node.inj e17.1
  have e19 := Tr.node.inj e18.1
  have e20 := Tr.node.inj e19.1
  exact absurd (congrArg sz e20.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref217 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 (node v0 (node (node (node (node (node (node (node (node (node (node (node (node (node v1 v1) (node v2 v2)) v3) v1) v4) (node (node (node (node (node v1 v1) (node v2 v2)) v3) v1) v4)) (node (node (node (node (node v1 v1) (node v2 v2)) v3) v1) (node (node (node (node v1 v1) (node v2 v2)) v3) v1))) v5) (node (node (node (node (node v1 v1) (node v2 v2)) v3) v1) v4)) (node (node (node (node (node (node (node (node (node v1 v1) (node v2 v2)) v3) v1) v4) (node (node (node (node (node v1 v1) (node v2 v2)) v3) v1) v4)) (node (node (node (node (node v1 v1) (node v2 v2)) v3) v1) (node (node (node (node v1 v1) (node v2 v2)) v3) v1))) v5) (node (node (node (node (node v1 v1) (node v2 v2)) v3) v1) v4))) v0) (node (node (node (node v1 v1) (node v2 v2)) v3) v1)) (node (node (node (node (node (node (node (node (node v1 v1) (node v2 v2)) v3) v1) v4) (node (node (node (node (node v1 v1) (node v2 v2)) v3) v1) v4)) (node (node (node (node (node v1 v1) (node v2 v2)) v3) v1) (node (node (node (node v1 v1) (node v2 v2)) v3) v1))) v5) (node (node (node (node (node v1 v1) (node v2 v2)) v3) v1) v4)))) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := e6.1
  subst e7
  have e8 := Tr.node.inj e4.2
  have e9 := e8.1
  subst e9
  exact absurd (congrArg sz e8.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))))))

theorem ref218 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node (node (node (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)))) v2) v0) (node (node (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)))) v2) v0)) v3) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := (e1.2).symm
  subst e3
  have e4 := Tr.node.inj eb
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := Tr.node.inj e6.1
  have e8 := Tr.node.inj e7.2
  exact absurd (congrArg sz e8.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref219 (v0 v1 v2 v3 : Tr) : ¬ c2 (node (node (node (node (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)))) v2) v0) (node (node (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)))) v2) v0)) v3) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := (e1.2).symm
  subst e3
  have e4 := Tr.node.inj eb
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := Tr.node.inj e6.1
  have e8 := Tr.node.inj e7.2
  exact absurd (congrArg sz e8.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref220 (v0 v1 v2 v3 : Tr) : ¬ c3 (node (node (node (node (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)))) v2) v0) (node (node (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)))) v2) v0)) v3) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  have e7 := Tr.node.inj e5.2
  exact absurd (congrArg sz e7.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref221 (v0 v1 v2 v3 : Tr) : ¬ c4 (node (node (node (node (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)))) v2) v0) (node (node (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)))) v2) v0)) v3) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := e6.1
  subst e7
  exact absurd (congrArg sz e6.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.r _ _)))))

theorem ref222 (v0 v1 v2 v3 : Tr) : ¬ c5 (node (node (node (node (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)))) v2) v0) (node (node (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)))) v2) v0)) v3) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := (e6.1).symm
  subst e7
  have e8 := e6.2
  subst e8
  have e9 := Tr.node.inj e5.2
  have e10 := Tr.node.inj e9.1
  have e11 := Tr.node.inj e10.1
  have e12 := Tr.node.inj e11.1
  have e13 := Tr.node.inj e12.1
  exact absurd (congrArg sz e13.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref223 (v0 v1 v2 v3 : Tr) : ¬ c6 (node (node (node (node (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)))) v2) v0) (node (node (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)))) v2) v0)) v3) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c6_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  have e7 := Tr.node.inj e5.2
  exact absurd (congrArg sz e7.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref224 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node (node (node (node (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)))) v2) v0) (node (node (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)))) v2) v0)) v3) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0))) (node (node (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)))) v2) v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := e6.1
  subst e7
  have e8 := Tr.node.inj e5.2
  exact absurd (congrArg sz e8.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _)))))))))))

theorem ref225 (v0 v1 v2 v3 : Tr) : ¬ c2 (node (node (node (node (node (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)))) v2) v0) (node (node (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)))) v2) v0)) v3) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0))) (node (node (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)))) v2) v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := e6.1
  subst e7
  have e8 := Tr.node.inj e5.2
  exact absurd (congrArg sz e8.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _)))))))))))

theorem ref226 (v0 v1 v2 v3 : Tr) : ¬ c3 (node (node (node (node (node (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)))) v2) v0) (node (node (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)))) v2) v0)) v3) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0))) (node (node (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)))) v2) v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  have e7 := (e5.2).symm
  subst e7
  have e8 := (e4.2).symm
  subst e8
  have e9 := e3.2
  subst e9
  have e10 := (e2.2).symm
  subst e10
  have e11 := Tr.node.inj e1.2
  have e12 := Tr.node.inj e11.1
  have e13 := Tr.node.inj e12.1
  have e14 := Tr.node.inj e13.1
  exact absurd (congrArg sz e14.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref227 (v0 v1 v2 v3 : Tr) : ¬ c4 (node (node (node (node (node (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)))) v2) v0) (node (node (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)))) v2) v0)) v3) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0))) (node (node (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)))) v2) v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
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
  have e10 := Tr.node.inj e9.1
  have e11 := Tr.node.inj e10.1
  have e12 := e11.1
  subst e12
  have e13 := Tr.node.inj e11.2
  have e14 := (e13.1).symm
  subst e14
  exact absurd (congrArg sz e10.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref228 (v0 v1 v2 v3 : Tr) : ¬ c5 (node (node (node (node (node (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)))) v2) v0) (node (node (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)))) v2) v0)) v3) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0))) (node (node (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)))) v2) v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := Tr.node.inj e6.1
  have e8 := (e7.1).symm
  subst e8
  exact absurd (congrArg sz e7.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref229 (v0 v1 v2 v3 : Tr) : ¬ c6 (node (node (node (node (node (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)))) v2) v0) (node (node (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)))) v2) v0)) v3) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0))) (node (node (node (node v0 v0) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)) (node (node (node (node (node v0 v0) (node v0 v0)) (node v1 v1)) v0) (node v0 v0)))) v2) v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c6_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  have e7 := (e5.2).symm
  subst e7
  exact absurd (congrArg sz e4.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))))

theorem ref230 (v0 v1 v2 v3 : Tr) : ¬ c1 v0 (node (node (node (node (node (node (node (node v1 v1) (node (node (node (node (node (node v1 v1) (node v1 v1)) (node v2 v2)) v1) (node v1 v1)) (node (node (node (node (node v1 v1) (node v1 v1)) (node v2 v2)) v1) (node v1 v1)))) v3) v1) (node (node (node (node v1 v1) (node (node (node (node (node (node v1 v1) (node v1 v1)) (node v2 v2)) v1) (node v1 v1)) (node (node (node (node (node v1 v1) (node v1 v1)) (node v2 v2)) v1) (node v1 v1)))) v3) v1)) v0) (node (node (node (node (node v1 v1) (node v1 v1)) (node v2 v2)) v1) (node v1 v1))) (node (node (node (node v1 v1) (node (node (node (node (node (node v1 v1) (node v1 v1)) (node v2 v2)) v1) (node v1 v1)) (node (node (node (node (node v1 v1) (node v1 v1)) (node v2 v2)) v1) (node v1 v1)))) v3) v1)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := (ea).symm
  subst e1
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _))))))

theorem ref231 (v0 v1 v2 v3 : Tr) : ¬ c2 v0 (node (node (node (node (node (node (node (node v1 v1) (node (node (node (node (node (node v1 v1) (node v1 v1)) (node v2 v2)) v1) (node v1 v1)) (node (node (node (node (node v1 v1) (node v1 v1)) (node v2 v2)) v1) (node v1 v1)))) v3) v1) (node (node (node (node v1 v1) (node (node (node (node (node (node v1 v1) (node v1 v1)) (node v2 v2)) v1) (node v1 v1)) (node (node (node (node (node v1 v1) (node v1 v1)) (node v2 v2)) v1) (node v1 v1)))) v3) v1)) v0) (node (node (node (node (node v1 v1) (node v1 v1)) (node v2 v2)) v1) (node v1 v1))) (node (node (node (node v1 v1) (node (node (node (node (node (node v1 v1) (node v1 v1)) (node v2 v2)) v1) (node v1 v1)) (node (node (node (node (node v1 v1) (node v1 v1)) (node v2 v2)) v1) (node v1 v1)))) v3) v1)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := (ea).symm
  subst e1
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _))))))

theorem ref232 (v0 v1 v2 v3 : Tr) : ¬ c3 v0 (node (node (node (node (node (node (node (node v1 v1) (node (node (node (node (node (node v1 v1) (node v1 v1)) (node v2 v2)) v1) (node v1 v1)) (node (node (node (node (node v1 v1) (node v1 v1)) (node v2 v2)) v1) (node v1 v1)))) v3) v1) (node (node (node (node v1 v1) (node (node (node (node (node (node v1 v1) (node v1 v1)) (node v2 v2)) v1) (node v1 v1)) (node (node (node (node (node v1 v1) (node v1 v1)) (node v2 v2)) v1) (node v1 v1)))) v3) v1)) v0) (node (node (node (node (node v1 v1) (node v1 v1)) (node v2 v2)) v1) (node v1 v1))) (node (node (node (node v1 v1) (node (node (node (node (node (node v1 v1) (node v1 v1)) (node v2 v2)) v1) (node v1 v1)) (node (node (node (node (node v1 v1) (node v1 v1)) (node v2 v2)) v1) (node v1 v1)))) v3) v1)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  have e7 := Tr.node.inj e4.2
  exact absurd (congrArg sz e7.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _))))))

theorem ref233 (v0 v1 v2 v3 : Tr) : ¬ c4 v0 (node (node (node (node (node (node (node (node v1 v1) (node (node (node (node (node (node v1 v1) (node v1 v1)) (node v2 v2)) v1) (node v1 v1)) (node (node (node (node (node v1 v1) (node v1 v1)) (node v2 v2)) v1) (node v1 v1)))) v3) v1) (node (node (node (node v1 v1) (node (node (node (node (node (node v1 v1) (node v1 v1)) (node v2 v2)) v1) (node v1 v1)) (node (node (node (node (node v1 v1) (node v1 v1)) (node v2 v2)) v1) (node v1 v1)))) v3) v1)) v0) (node (node (node (node (node v1 v1) (node v1 v1)) (node v2 v2)) v1) (node v1 v1))) (node (node (node (node v1 v1) (node (node (node (node (node (node v1 v1) (node v1 v1)) (node v2 v2)) v1) (node v1 v1)) (node (node (node (node (node v1 v1) (node v1 v1)) (node v2 v2)) v1) (node v1 v1)))) v3) v1)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := e6.1
  subst e7
  exact absurd (congrArg sz e6.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _))))))))

theorem ref234 (v0 v1 v2 v3 : Tr) : ¬ c5 v0 (node (node (node (node (node (node (node (node v1 v1) (node (node (node (node (node (node v1 v1) (node v1 v1)) (node v2 v2)) v1) (node v1 v1)) (node (node (node (node (node v1 v1) (node v1 v1)) (node v2 v2)) v1) (node v1 v1)))) v3) v1) (node (node (node (node v1 v1) (node (node (node (node (node (node v1 v1) (node v1 v1)) (node v2 v2)) v1) (node v1 v1)) (node (node (node (node (node v1 v1) (node v1 v1)) (node v2 v2)) v1) (node v1 v1)))) v3) v1)) v0) (node (node (node (node (node v1 v1) (node v1 v1)) (node v2 v2)) v1) (node v1 v1))) (node (node (node (node v1 v1) (node (node (node (node (node (node v1 v1) (node v1 v1)) (node v2 v2)) v1) (node v1 v1)) (node (node (node (node (node v1 v1) (node v1 v1)) (node v2 v2)) v1) (node v1 v1)))) v3) v1)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, ea, eb⟩ := c5_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := Tr.node.inj e6.1
  have e8 := Tr.node.inj e7.1
  have e9 := Tr.node.inj e8.1
  have e10 := (e9.1).symm
  subst e10
  have e11 := Tr.node.inj e9.2
  have e12 := e11.1
  subst e12
  have e13 := e8.2
  subst e13
  have e14 := e7.2
  subst e14
  have e15 := e6.2
  subst e15
  have e16 := Tr.node.inj e4.2
  have e17 := Tr.node.inj e16.1
  have e18 := Tr.node.inj e17.1
  have e19 := Tr.node.inj e18.1
  have e20 := Tr.node.inj e19.1
  exact absurd (congrArg sz e20.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref235 (v0 v1 v2 v3 : Tr) : ¬ c6 v0 (node (node (node (node (node (node (node (node v1 v1) (node (node (node (node (node (node v1 v1) (node v1 v1)) (node v2 v2)) v1) (node v1 v1)) (node (node (node (node (node v1 v1) (node v1 v1)) (node v2 v2)) v1) (node v1 v1)))) v3) v1) (node (node (node (node v1 v1) (node (node (node (node (node (node v1 v1) (node v1 v1)) (node v2 v2)) v1) (node v1 v1)) (node (node (node (node (node v1 v1) (node v1 v1)) (node v2 v2)) v1) (node v1 v1)))) v3) v1)) v0) (node (node (node (node (node v1 v1) (node v1 v1)) (node v2 v2)) v1) (node v1 v1))) (node (node (node (node v1 v1) (node (node (node (node (node (node v1 v1) (node v1 v1)) (node v2 v2)) v1) (node v1 v1)) (node (node (node (node (node v1 v1) (node v1 v1)) (node v2 v2)) v1) (node v1 v1)))) v3) v1)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c6_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  have e7 := Tr.node.inj e4.2
  have e8 := Tr.node.inj e7.1
  have e9 := Tr.node.inj e8.1
  have e10 := Tr.node.inj e9.1
  have e11 := Tr.node.inj e10.1
  have e12 := Tr.node.inj e11.1
  have e13 := Tr.node.inj e12.1
  have e14 := Tr.node.inj e13.1
  have e15 := Tr.node.inj e14.1
  exact absurd (congrArg sz e15.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref236 (v0 v1 v2 v3 : Tr) : ¬ c1 (node v0 (node (node (node (node (node (node (node (node v1 v1) (node (node (node (node (node (node v1 v1) (node v1 v1)) (node v2 v2)) v1) (node v1 v1)) (node (node (node (node (node v1 v1) (node v1 v1)) (node v2 v2)) v1) (node v1 v1)))) v3) v1) (node (node (node (node v1 v1) (node (node (node (node (node (node v1 v1) (node v1 v1)) (node v2 v2)) v1) (node v1 v1)) (node (node (node (node (node v1 v1) (node v1 v1)) (node v2 v2)) v1) (node v1 v1)))) v3) v1)) v0) (node (node (node (node (node v1 v1) (node v1 v1)) (node v2 v2)) v1) (node v1 v1))) (node (node (node (node v1 v1) (node (node (node (node (node (node v1 v1) (node v1 v1)) (node v2 v2)) v1) (node v1 v1)) (node (node (node (node (node v1 v1) (node v1 v1)) (node v2 v2)) v1) (node v1 v1)))) v3) v1))) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := e6.1
  subst e7
  have e8 := Tr.node.inj e4.2
  have e9 := e8.1
  subst e9
  have e10 := Tr.node.inj e8.2
  exact absurd (congrArg sz e10.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref237 (v0 v1 v2 : Tr) : ¬ c3 (node (node v0 v0) v1) (node v2 v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := (e2.1).symm
  subst e3
  exact absurd (congrArg sz e2.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref238 (v0 v1 v2 : Tr) : ¬ c4 (node (node v0 v0) v1) (node v2 v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref239 (v0 v1 v2 : Tr) : ¬ c5 (node (node v0 v0) v1) (node v2 v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := Tr.node.inj e6.1
  have e8 := Tr.node.inj e7.1
  exact absurd (congrArg sz e8.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref240 (v0 v1 v2 : Tr) : ¬ c6 (node (node v0 v0) v1) (node v2 v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c6_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := (e2.1).symm
  subst e3
  exact absurd (congrArg sz e2.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref241 (v0 v1 v2 : Tr) : ¬ c1 (node (node (node v0 v0) v1) (node v2 v0)) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := (e3.1).symm
  subst e4
  have e5 := e3.2
  subst e5
  exact absurd (congrArg sz eb) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref242 (v0 v1 v2 : Tr) : ¬ c2 (node (node (node v0 v0) v1) (node v2 v0)) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := (e3.1).symm
  subst e4
  have e5 := e3.2
  subst e5
  exact absurd (congrArg sz eb) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref243 (v0 v1 v2 : Tr) : ¬ c3 (node (node (node v0 v0) v1) (node v2 v0)) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := (e3.1).symm
  subst e4
  have e5 := e3.2
  subst e5
  have e6 := e2.2
  subst e6
  have e7 := Tr.node.inj e1.2
  have e8 := (e7.1).symm
  subst e8
  exact absurd (congrArg sz e7.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref244 (v0 v1 v2 : Tr) : ¬ c4 (node (node (node v0 v0) v1) (node v2 v0)) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := (e3.1).symm
  subst e4
  have e5 := e3.2
  subst e5
  have e6 := (e2.2).symm
  subst e6
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))))

theorem ref245 (v0 v1 v2 : Tr) : ¬ c5 (node (node (node v0 v0) v1) (node v2 v0)) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := (e3.1).symm
  subst e4
  have e5 := e3.2
  subst e5
  have e6 := (e2.2).symm
  subst e6
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _))))))))))

theorem ref246 (v0 v1 v2 : Tr) : ¬ c6 (node (node (node v0 v0) v1) (node v2 v0)) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c6_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := (e3.1).symm
  subst e4
  have e5 := e3.2
  subst e5
  have e6 := e2.2
  subst e6
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _)))))))))

theorem ref247 (v0 v1 v2 : Tr) : ¬ c1 v0 (node (node (node (node v1 v1) v0) (node v2 v1)) v1) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := (ea).symm
  subst e1
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _))))))

theorem ref248 (v0 v1 v2 : Tr) : ¬ c2 v0 (node (node (node (node v1 v1) v0) (node v2 v1)) v1) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := (ea).symm
  subst e1
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _))))))

theorem ref249 (v0 v1 v2 : Tr) : ¬ c3 v0 (node (node (node (node v1 v1) v0) (node v2 v1)) v1) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  have e7 := Tr.node.inj e4.2
  exact absurd (congrArg sz e7.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _))))))

theorem ref250 (v0 v1 v2 : Tr) : ¬ c4 v0 (node (node (node (node v1 v1) v0) (node v2 v1)) v1) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := (e5.1).symm
  subst e6
  have e7 := Tr.node.inj e4.2
  exact absurd (congrArg sz e7.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref251 (v0 v1 v2 : Tr) : ¬ c5 v0 (node (node (node (node v1 v1) v0) (node v2 v1)) v1) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, ea, eb⟩ := c5_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := (e5.1).symm
  subst e6
  have e7 := Tr.node.inj e4.2
  have e8 := Tr.node.inj e7.1
  have e9 := Tr.node.inj e8.1
  have e10 := Tr.node.inj e9.1
  have e11 := Tr.node.inj e10.1
  exact absurd (congrArg sz e11.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref252 (v0 v1 v2 : Tr) : ¬ c6 v0 (node (node (node (node v1 v1) v0) (node v2 v1)) v1) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c6_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  have e7 := Tr.node.inj e4.2
  have e8 := Tr.node.inj e7.1
  have e9 := Tr.node.inj e8.1
  have e10 := Tr.node.inj e9.1
  have e11 := Tr.node.inj e10.1
  exact absurd (congrArg sz e11.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem op_nf {v0 v1 : Tr} (hv0 : NF v0) (hv1 : NF v1) : NF (op v0 v1) := by
  by_cases hc1 : c1 v0 v1
  · obtain ⟨p1001, p1002, p1003, ea, eb⟩ := c1_elim hc1
    have e1 := (ea).symm
    subst e1
    have e2 := eb
    subst e2
    rw [op_c1 v1 p1002 p1003]
    exact (nf_l (nf_l (nf_l (nf_l (nf_r hv0)))))
  by_cases hc2 : c2 v0 v1
  · obtain ⟨p1004, p1005, p1006, ea, eb⟩ := c2_elim hc2
    have e3 := (ea).symm
    subst e3
    have e4 := eb
    subst e4
    rw [op_c2 v1 p1005 p1006 hc1]
    exact (nf_l (nf_l (nf_l (nf_l (nf_r hv0)))))
  by_cases hc3 : c3 v0 v1
  · obtain ⟨p1007, p1008, p1009, ea, eb⟩ := c3_elim hc3
    have e5 := (ea).symm
    subst e5
    have e6 := (eb).symm
    subst e6
    rw [op_c3 p1007 p1008 p1009 hc1 hc2]
    exact (nf_l (nf_r (nf_l (nf_l (nf_l hv0)))))
  by_cases hc4 : c4 v0 v1
  · obtain ⟨p1010, p1011, p1012, p1013, ea, eb⟩ := c4_elim hc4
    have e7 := (ea).symm
    subst e7
    have e8 := (eb).symm
    subst e8
    rw [op_c4 p1010 p1011 p1012 p1013 hc1 hc2 hc3]
    exact (nf_l (nf_l (nf_l (nf_l (nf_l (nf_l hv0))))))
  by_cases hc5 : c5 v0 v1
  · obtain ⟨p1014, p1015, p1016, p1017, p1018, ea, eb⟩ := c5_elim hc5
    have e9 := (ea).symm
    subst e9
    have e10 := (eb).symm
    subst e10
    rw [op_c5 p1014 p1015 p1016 p1017 p1018 hc1 hc2 hc3 hc4]
    exact (nf_mk (nf_mk (nf_mk (nf_mk (nf_l (nf_l (nf_l (nf_l (nf_l (nf_l (nf_l (nf_l (nf_l (nf_l hv0)))))))))) (nf_l (nf_l (nf_l (nf_l (nf_l (nf_l (nf_l (nf_l (nf_l (nf_l hv0)))))))))) (nf_c1 (nf_l (nf_l (nf_l (nf_l (nf_l (nf_l (nf_l (nf_l (nf_l hv0)))))))))) (nf_c2 (nf_l (nf_l (nf_l (nf_l (nf_l (nf_l (nf_l (nf_l (nf_l hv0)))))))))) (nf_c3 (nf_l (nf_l (nf_l (nf_l (nf_l (nf_l (nf_l (nf_l (nf_l hv0)))))))))) (nf_c4 (nf_l (nf_l (nf_l (nf_l (nf_l (nf_l (nf_l (nf_l (nf_l hv0)))))))))) (nf_c5 (nf_l (nf_l (nf_l (nf_l (nf_l (nf_l (nf_l (nf_l (nf_l hv0)))))))))) (nf_c6 (nf_l (nf_l (nf_l (nf_l (nf_l (nf_l (nf_l (nf_l (nf_l hv0))))))))))) (nf_mk (nf_l (nf_r (nf_l (nf_l (nf_l (nf_l (nf_l (nf_l (nf_l (nf_l hv0)))))))))) (nf_l (nf_r (nf_l (nf_l (nf_l (nf_l (nf_l (nf_l (nf_l (nf_l hv0)))))))))) (nf_c1 (nf_r (nf_l (nf_l (nf_l (nf_l (nf_l (nf_l (nf_l (nf_l hv0)))))))))) (nf_c2 (nf_r (nf_l (nf_l (nf_l (nf_l (nf_l (nf_l (nf_l (nf_l hv0)))))))))) (nf_c3 (nf_r (nf_l (nf_l (nf_l (nf_l (nf_l (nf_l (nf_l (nf_l hv0)))))))))) (nf_c4 (nf_r (nf_l (nf_l (nf_l (nf_l (nf_l (nf_l (nf_l (nf_l hv0)))))))))) (nf_c5 (nf_r (nf_l (nf_l (nf_l (nf_l (nf_l (nf_l (nf_l (nf_l hv0)))))))))) (nf_c6 (nf_r (nf_l (nf_l (nf_l (nf_l (nf_l (nf_l (nf_l (nf_l hv0))))))))))) (nf_c1 (nf_l (nf_l (nf_l (nf_l (nf_l (nf_l (nf_l (nf_l hv0))))))))) (nf_c2 (nf_l (nf_l (nf_l (nf_l (nf_l (nf_l (nf_l (nf_l hv0))))))))) (nf_c3 (nf_l (nf_l (nf_l (nf_l (nf_l (nf_l (nf_l (nf_l hv0))))))))) (nf_c4 (nf_l (nf_l (nf_l (nf_l (nf_l (nf_l (nf_l (nf_l hv0))))))))) (nf_c5 (nf_l (nf_l (nf_l (nf_l (nf_l (nf_l (nf_l (nf_l hv0))))))))) (nf_c6 (nf_l (nf_l (nf_l (nf_l (nf_l (nf_l (nf_l (nf_l hv0)))))))))) (nf_r (nf_l (nf_l (nf_l (nf_l (nf_l (nf_l (nf_l hv0)))))))) (nf_c1 (nf_l (nf_l (nf_l (nf_l (nf_l (nf_l (nf_l hv0)))))))) (nf_c2 (nf_l (nf_l (nf_l (nf_l (nf_l (nf_l (nf_l hv0)))))))) (nf_c3 (nf_l (nf_l (nf_l (nf_l (nf_l (nf_l (nf_l hv0)))))))) (nf_c4 (nf_l (nf_l (nf_l (nf_l (nf_l (nf_l (nf_l hv0)))))))) (nf_c5 (nf_l (nf_l (nf_l (nf_l (nf_l (nf_l (nf_l hv0)))))))) (nf_c6 (nf_l (nf_l (nf_l (nf_l (nf_l (nf_l (nf_l hv0))))))))) (nf_l (nf_l (nf_l (nf_l (nf_l (nf_l (nf_l (nf_l (nf_l (nf_l hv0)))))))))) (nf_c1 (nf_l (nf_l (nf_l (nf_l (nf_l (nf_l hv0))))))) (nf_c2 (nf_l (nf_l (nf_l (nf_l (nf_l (nf_l hv0))))))) (nf_c3 (nf_l (nf_l (nf_l (nf_l (nf_l (nf_l hv0))))))) (nf_c4 (nf_l (nf_l (nf_l (nf_l (nf_l (nf_l hv0))))))) (nf_c5 (nf_l (nf_l (nf_l (nf_l (nf_l (nf_l hv0))))))) (nf_c6 (nf_l (nf_l (nf_l (nf_l (nf_l (nf_l hv0))))))))
  by_cases hc6 : c6 v0 v1
  · obtain ⟨p1019, p1020, p1021, ea, eb⟩ := c6_elim hc6
    have e11 := (ea).symm
    subst e11
    have e12 := (eb).symm
    subst e12
    rw [op_c6 p1019 p1020 p1021 hc1 hc2 hc3 hc4 hc5]
    exact (nf_mk (nf_mk (nf_mk (nf_mk (nf_mk (nf_l (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_l (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c1 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c2 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c3 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c4 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c5 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c6 (nf_l (nf_l (nf_l (nf_l hv0)))))) (nf_mk (nf_l (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_l (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c1 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c2 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c3 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c4 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c5 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c6 (nf_l (nf_l (nf_l (nf_l hv0)))))) (nf_c1 (nf_l (nf_l (nf_l (nf_l (nf_r (nf_l (nf_l (nf_l hv0))))))))) (nf_c2 (nf_l (nf_l (nf_l (nf_l (nf_r (nf_l (nf_l (nf_l hv0))))))))) (nf_c3 (nf_l (nf_l (nf_l (nf_l (nf_r (nf_l (nf_l (nf_l hv0))))))))) (nf_c4 (nf_l (nf_l (nf_l (nf_l (nf_r (nf_l (nf_l (nf_l hv0))))))))) (nf_c5 (nf_l (nf_l (nf_l (nf_l (nf_r (nf_l (nf_l (nf_l hv0))))))))) (nf_c6 (nf_l (nf_l (nf_l (nf_l (nf_r (nf_l (nf_l (nf_l hv0)))))))))) (nf_mk (nf_l (nf_r (nf_l (nf_l (nf_l (nf_r (nf_l (nf_l (nf_l hv0))))))))) (nf_l (nf_r (nf_l (nf_l (nf_l (nf_r (nf_l (nf_l (nf_l hv0))))))))) (nf_c1 (nf_r (nf_l (nf_l (nf_l (nf_r (nf_l (nf_l (nf_l hv0))))))))) (nf_c2 (nf_r (nf_l (nf_l (nf_l (nf_r (nf_l (nf_l (nf_l hv0))))))))) (nf_c3 (nf_r (nf_l (nf_l (nf_l (nf_r (nf_l (nf_l (nf_l hv0))))))))) (nf_c4 (nf_r (nf_l (nf_l (nf_l (nf_r (nf_l (nf_l (nf_l hv0))))))))) (nf_c5 (nf_r (nf_l (nf_l (nf_l (nf_r (nf_l (nf_l (nf_l hv0))))))))) (nf_c6 (nf_r (nf_l (nf_l (nf_l (nf_r (nf_l (nf_l (nf_l hv0)))))))))) (nf_c1 (nf_l (nf_l (nf_l (nf_r (nf_l (nf_l (nf_l hv0)))))))) (nf_c2 (nf_l (nf_l (nf_l (nf_r (nf_l (nf_l (nf_l hv0)))))))) (nf_c3 (nf_l (nf_l (nf_l (nf_r (nf_l (nf_l (nf_l hv0)))))))) (nf_c4 (nf_l (nf_l (nf_l (nf_r (nf_l (nf_l (nf_l hv0)))))))) (nf_c5 (nf_l (nf_l (nf_l (nf_r (nf_l (nf_l (nf_l hv0)))))))) (nf_c6 (nf_l (nf_l (nf_l (nf_r (nf_l (nf_l (nf_l hv0))))))))) (nf_l (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c1 (nf_l (nf_l (nf_r (nf_l (nf_l (nf_l hv0))))))) (nf_c2 (nf_l (nf_l (nf_r (nf_l (nf_l (nf_l hv0))))))) (nf_c3 (nf_l (nf_l (nf_r (nf_l (nf_l (nf_l hv0))))))) (nf_c4 (nf_l (nf_l (nf_r (nf_l (nf_l (nf_l hv0))))))) (nf_c5 (nf_l (nf_l (nf_r (nf_l (nf_l (nf_l hv0))))))) (nf_c6 (nf_l (nf_l (nf_r (nf_l (nf_l (nf_l hv0)))))))) (nf_mk (nf_l (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_l (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c1 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c2 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c3 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c4 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c5 (nf_l (nf_l (nf_l (nf_l hv0))))) (nf_c6 (nf_l (nf_l (nf_l (nf_l hv0)))))) (nf_c1 (nf_l (nf_r (nf_l (nf_l (nf_l hv0)))))) (nf_c2 (nf_l (nf_r (nf_l (nf_l (nf_l hv0)))))) (nf_c3 (nf_l (nf_r (nf_l (nf_l (nf_l hv0)))))) (nf_c4 (nf_l (nf_r (nf_l (nf_l (nf_l hv0)))))) (nf_c5 (nf_l (nf_r (nf_l (nf_l (nf_l hv0)))))) (nf_c6 (nf_l (nf_r (nf_l (nf_l (nf_l hv0)))))))
  rw [op_free hc1 hc2 hc3 hc4 hc5 hc6]
  exact nf_mk hv0 hv1 hc1 hc2 hc3 hc4 hc5 hc6

theorem law (v0 v1 v2 : Tr) (hv0 : NF v0) (hv1 : NF v1) (hv2 : NF v2) : v0 = (op (op v1 (op (op (op (op v0 v0) v1) (op v2 v0)) v0)) v1) := by
  have hn13 := ref1 v0
  have hn14 := ref2 v0
  have hn15 := ref3 v0
  have hn16 := ref4 v0
  have hn17 := ref5 v0
  have hn18 := ref6 v0
  rw [op_free hn13 hn14 hn15 hn16 hn17 hn18]
  have hn19 := ref7 v0 v1
  have hn20 := ref8 v0 v1
  have hn21 := ref9 v0 v1
  have hn22 := ref10 v0 v1
  have hn23 := ref11 v0 v1
  have hn24 := ref12 v0 v1
  rw [op_free hn19 hn20 hn21 hn22 hn23 hn24]
  by_cases hm25 : c1 v2 v0
  · obtain ⟨p1022, p1023, p1024, ea26, eb27⟩ := c1_elim hm25
    have e28 := (ea26).symm
    subst e28
    have e29 := eb27
    subst e29
    rw [op_c1 v0 p1023 p1024]
    by_cases hm30 : c1 (node (node v0 v0) v1) p1023
    · obtain ⟨p1025, p1026, p1027, ea31, eb32⟩ := c1_elim hm30
      have e33 := Tr.node.inj ea31
      have e34 := e33.1
      subst e34
      have e35 := (e33.2).symm
      subst e35
      have e36 := (eb32).symm
      subst e36
      rw [op_c1 (node v0 v0) p1026 p1027]
      by_cases hm37 : c1 p1026 v0
      · obtain ⟨p1028, p1029, p1030, ea38, eb39⟩ := c1_elim hm37
        have e40 := (ea38).symm
        subst e40
        have e41 := eb39
        subst e41
        rw [op_c1 v0 p1029 p1030]
        have hn42 := ref13 v0 p1029 p1030 p1027
        have hn43 := ref14 v0 p1029 p1030 p1027
        have hn44 := ref15 v0 p1029 p1030 p1027
        have hn45 := ref16 v0 p1029 p1030 p1027
        have hn46 := ref17 v0 p1029 p1030 p1027
        have hn47 := ref18 v0 p1029 p1030 p1027
        rw [op_free hn42 hn43 hn44 hn45 hn46 hn47]
        have hn48 := ref19 v0 p1029 p1030 p1027
        have hn49 := ref20 v0 p1029 p1030 p1027
        have hn50 := ref21 v0 p1029 p1030 p1027
        rw [op_c4 v0 p1029 (node p1030 p1029) (node p1027 (node v0 (node (node (node (node p1029 p1029) v0) (node p1030 p1029)) p1029))) hn48 hn49 hn50]
      by_cases hm51 : c2 p1026 v0
      · obtain ⟨p1031, p1032, p1033, ea52, eb53⟩ := c2_elim hm51
        have e54 := (ea52).symm
        subst e54
        have e55 := eb53
        subst e55
        rw [op_c2 v0 p1032 p1033 hm37]
        have hn56 := ref22 v0 p1032 p1033 p1027
        have hn57 := ref23 v0 p1032 p1033 p1027
        have hn58 := ref24 v0 p1032 p1033 p1027
        have hn59 := ref25 v0 p1032 p1033 p1027
        have hn60 := ref26 v0 p1032 p1033 p1027
        have hn61 := ref27 v0 p1032 p1033 p1027
        rw [op_free hn56 hn57 hn58 hn59 hn60 hn61]
        have hn62 := ref28 v0 p1032 p1033 p1027
        have hn63 := ref29 v0 p1032 p1033 p1027
        have hn64 := ref30 v0 p1032 p1033 p1027
        rw [op_c4 v0 p1032 p1033 (node p1027 (node v0 (node (node (node (node p1032 p1032) v0) p1033) p1032))) hn62 hn63 hn64]
      by_cases hm65 : c3 p1026 v0
      · obtain ⟨p1034, p1035, p1036, ea66, eb67⟩ := c3_elim hm65
        have e68 := (ea66).symm
        subst e68
        have e69 := (eb67).symm
        subst e69
        rw [op_c3 p1034 p1035 p1036 hm37 hm51]
        have hn70 := ref31 p1034 p1035 p1036 p1027
        have hn71 := ref32 p1034 p1035 p1036 p1027
        have hn72 := ref33 p1034 p1035 p1036 p1027
        have hn73 := ref34 p1034 p1035 p1036 p1027
        have hn74 := ref35 p1034 p1035 p1036 p1027
        have hn75 := ref36 p1034 p1035 p1036 p1027
        rw [op_free hn70 hn71 hn72 hn73 hn74 hn75]
        have hn76 := ref37 p1034 p1035 p1036 p1027
        have hn77 := ref38 p1034 p1035 p1036 p1027
        have hn78 := ref39 p1034 p1035 p1036 p1027
        have hn79 := ref40 p1034 p1035 p1036 p1027
        rw [op_c5 p1034 p1035 p1036 (node p1034 p1035) (node p1027 (node (node (node (node (node p1034 p1034) (node p1035 p1035)) p1036) p1034) (node p1034 p1035))) hn76 hn77 hn78 hn79]
      by_cases hm80 : c4 p1026 v0
      · obtain ⟨p1037, p1038, p1039, p1040, ea81, eb82⟩ := c4_elim hm80
        have e83 := (ea81).symm
        subst e83
        have e84 := (eb82).symm
        subst e84
        rw [op_c4 p1037 p1038 p1039 p1040 hm37 hm51 hm65]
        have hn85 := ref41 p1037 p1038 p1039 p1040 p1027
        have hn86 := ref42 p1037 p1038 p1039 p1040 p1027
        have hn87 := ref43 p1037 p1038 p1039 p1040 p1027
        have hn88 := ref44 p1037 p1038 p1039 p1040 p1027
        have hn89 := ref45 p1037 p1038 p1039 p1040 p1027
        have hn90 := ref46 p1037 p1038 p1039 p1040 p1027
        rw [op_free hn85 hn86 hn87 hn88 hn89 hn90]
        have hn91 := ref47 p1037 p1038 p1039 p1040 p1027
        have hn92 := ref48 p1037 p1038 p1039 p1040 p1027
        have hn93 := ref49 p1037 p1038 p1039 p1040 p1027
        have hn94 := ref50 p1037 p1038 p1039 p1040 p1027
        rw [op_c5 (node p1037 (node (node (node (node p1038 p1038) p1037) p1039) p1038)) p1037 p1040 p1038 (node p1027 (node (node (node (node (node (node p1037 (node (node (node (node p1038 p1038) p1037) p1039) p1038)) (node p1037 (node (node (node (node p1038 p1038) p1037) p1039) p1038))) (node p1037 p1037)) p1040) (node p1037 (node (node (node (node p1038 p1038) p1037) p1039) p1038))) p1038)) hn91 hn92 hn93 hn94]
      by_cases hm95 : c5 p1026 v0
      · obtain ⟨p1041, p1042, p1043, p1044, p1045, ea96, eb97⟩ := c5_elim hm95
        have e98 := (ea96).symm
        subst e98
        have e99 := (eb97).symm
        subst e99
        rw [op_c5 p1041 p1042 p1043 p1044 p1045 hm37 hm51 hm65 hm80]
        have hn100 := ref51 p1041 p1042 p1043 p1044 p1045 p1027
        have hn101 := ref52 p1041 p1042 p1043 p1044 p1045 p1027
        have hn102 := ref53 p1041 p1042 p1043 p1044 p1045 p1027
        have hn103 := ref54 p1041 p1042 p1043 p1044 p1045 p1027
        have hn104 := ref55 p1041 p1042 p1043 p1044 p1045 p1027
        have hn105 := ref56 p1041 p1042 p1043 p1044 p1045 p1027
        rw [op_free hn100 hn101 hn102 hn103 hn104 hn105]
        have hn106 := ref57 p1041 p1042 p1043 p1044 p1045 p1027
        have hn107 := ref58 p1041 p1042 p1043 p1044 p1045 p1027
        have hn108 := ref59 p1041 p1042 p1043 p1044 p1045 p1027
        have hn109 := ref60 p1041 p1042 p1043 p1044 p1045 p1027
        rw [op_c5 (node (node (node (node (node p1041 p1041) (node p1042 p1042)) p1043) p1041) p1044) (node (node (node (node p1041 p1041) (node p1042 p1042)) p1043) p1041) p1045 p1042 (node p1027 (node (node (node (node (node (node (node (node (node (node p1041 p1041) (node p1042 p1042)) p1043) p1041) p1044) (node (node (node (node (node p1041 p1041) (node p1042 p1042)) p1043) p1041) p1044)) (node (node (node (node (node p1041 p1041) (node p1042 p1042)) p1043) p1041) (node (node (node (node p1041 p1041) (node p1042 p1042)) p1043) p1041))) p1045) (node (node (node (node (node p1041 p1041) (node p1042 p1042)) p1043) p1041) p1044)) p1042)) hn106 hn107 hn108 hn109]
      by_cases hm110 : c6 p1026 v0
      · obtain ⟨p1046, p1047, p1048, ea111, eb112⟩ := c6_elim hm110
        have e113 := (ea111).symm
        subst e113
        have e114 := (eb112).symm
        subst e114
        rw [op_c6 p1046 p1047 p1048 hm37 hm51 hm65 hm80 hm95]
        have hn115 := ref61 p1046 p1047 p1048 p1027
        have hn116 := ref62 p1046 p1047 p1048 p1027
        have hn117 := ref63 p1046 p1047 p1048 p1027
        have hn118 := ref64 p1046 p1047 p1048 p1027
        have hn119 := ref65 p1046 p1047 p1048 p1027
        have hn120 := ref66 p1046 p1047 p1048 p1027
        rw [op_free hn115 hn116 hn117 hn118 hn119 hn120]
        have hn121 := ref67 p1046 p1047 p1048 p1027
        have hn122 := ref68 p1046 p1047 p1048 p1027
        have hn123 := ref69 p1046 p1047 p1048 p1027
        have hn124 := ref70 p1046 p1047 p1048 p1027
        rw [op_c5 p1046 (node (node (node (node (node p1046 p1046) (node p1046 p1046)) (node p1047 p1047)) p1046) (node p1046 p1046)) p1048 p1047 (node p1027 (node (node (node (node (node p1046 p1046) (node (node (node (node (node (node p1046 p1046) (node p1046 p1046)) (node p1047 p1047)) p1046) (node p1046 p1046)) (node (node (node (node (node p1046 p1046) (node p1046 p1046)) (node p1047 p1047)) p1046) (node p1046 p1046)))) p1048) p1046) p1047)) hn121 hn122 hn123 hn124]
      rw [op_free hm37 hm51 hm65 hm80 hm95 hm110]
      have hn125 := ref71 p1026 v0 p1027
      have hn126 := ref72 p1026 v0 p1027
      have hn127 := ref73 p1026 v0 p1027
      have hn128 := ref74 p1026 v0 p1027
      have hn129 := ref75 p1026 v0 p1027
      have hn130 := ref76 p1026 v0 p1027
      rw [op_free hn125 hn126 hn127 hn128 hn129 hn130]
      have hn131 := ref77 p1026 v0 p1027
      have hn132 := ref78 p1026 v0 p1027
      rw [op_c3 p1026 v0 (node p1027 p1026) hn131 hn132]
    by_cases hm133 : c2 (node (node v0 v0) v1) p1023
    · obtain ⟨p1049, p1050, p1051, ea134, eb135⟩ := c2_elim hm133
      have e136 := Tr.node.inj ea134
      have e137 := e136.1
      subst e137
      have e138 := (e136.2).symm
      subst e138
      have e139 := (eb135).symm
      subst e139
      rw [op_c2 (node v0 v0) p1050 p1051 hm30]
      by_cases hm140 : c1 p1050 v0
      · obtain ⟨p1052, p1053, p1054, ea141, eb142⟩ := c1_elim hm140
        have e143 := (ea141).symm
        subst e143
        have e144 := eb142
        subst e144
        rw [op_c1 v0 p1053 p1054]
        have hn145 := ref79 v0 p1053 p1054 p1051
        have hn146 := ref80 v0 p1053 p1054 p1051
        have hn147 := ref81 v0 p1053 p1054 p1051
        have hn148 := ref82 v0 p1053 p1054 p1051
        have hn149 := ref83 v0 p1053 p1054 p1051
        have hn150 := ref84 v0 p1053 p1054 p1051
        rw [op_free hn145 hn146 hn147 hn148 hn149 hn150]
        have hn151 := ref85 v0 p1053 p1054 p1051
        have hn152 := ref86 v0 p1053 p1054 p1051
        have hn153 := ref87 v0 p1053 p1054 p1051
        rw [op_c4 v0 p1053 (node p1054 p1053) p1051 hn151 hn152 hn153]
      by_cases hm154 : c2 p1050 v0
      · obtain ⟨p1055, p1056, p1057, ea155, eb156⟩ := c2_elim hm154
        have e157 := (ea155).symm
        subst e157
        have e158 := eb156
        subst e158
        rw [op_c2 v0 p1056 p1057 hm140]
        have hn159 := ref88 v0 p1056 p1057 p1051
        have hn160 := ref89 v0 p1056 p1057 p1051
        have hn161 := ref90 v0 p1056 p1057 p1051
        have hn162 := ref91 v0 p1056 p1057 p1051
        have hn163 := ref92 v0 p1056 p1057 p1051
        have hn164 := ref93 v0 p1056 p1057 p1051
        rw [op_free hn159 hn160 hn161 hn162 hn163 hn164]
        have hn165 := ref94 v0 p1056 p1057 p1051
        have hn166 := ref95 v0 p1056 p1057 p1051
        have hn167 := ref96 v0 p1056 p1057 p1051
        rw [op_c4 v0 p1056 p1057 p1051 hn165 hn166 hn167]
      by_cases hm168 : c3 p1050 v0
      · obtain ⟨p1058, p1059, p1060, ea169, eb170⟩ := c3_elim hm168
        have e171 := (ea169).symm
        subst e171
        have e172 := (eb170).symm
        subst e172
        rw [op_c3 p1058 p1059 p1060 hm140 hm154]
        have hn173 := ref97 p1058 p1059 p1060 p1051
        have hn174 := ref98 p1058 p1059 p1060 p1051
        have hn175 := ref99 p1058 p1059 p1060 p1051
        have hn176 := ref100 p1058 p1059 p1060 p1051
        have hn177 := ref101 p1058 p1059 p1060 p1051
        have hn178 := ref102 p1058 p1059 p1060 p1051
        rw [op_free hn173 hn174 hn175 hn176 hn177 hn178]
        have hn179 := ref103 p1058 p1059 p1060 p1051
        have hn180 := ref104 p1058 p1059 p1060 p1051
        have hn181 := ref105 p1058 p1059 p1060 p1051
        have hn182 := ref106 p1058 p1059 p1060 p1051
        rw [op_c5 p1058 p1059 p1060 (node p1058 p1059) p1051 hn179 hn180 hn181 hn182]
      by_cases hm183 : c4 p1050 v0
      · obtain ⟨p1061, p1062, p1063, p1064, ea184, eb185⟩ := c4_elim hm183
        have e186 := (ea184).symm
        subst e186
        have e187 := (eb185).symm
        subst e187
        rw [op_c4 p1061 p1062 p1063 p1064 hm140 hm154 hm168]
        have hn188 := ref107 p1061 p1062 p1063 p1064 p1051
        have hn189 := ref108 p1061 p1062 p1063 p1064 p1051
        have hn190 := ref109 p1061 p1062 p1063 p1064 p1051
        have hn191 := ref110 p1061 p1062 p1063 p1064 p1051
        have hn192 := ref111 p1061 p1062 p1063 p1064 p1051
        have hn193 := ref112 p1061 p1062 p1063 p1064 p1051
        rw [op_free hn188 hn189 hn190 hn191 hn192 hn193]
        have hn194 := ref113 p1061 p1062 p1063 p1064 p1051
        have hn195 := ref114 p1061 p1062 p1063 p1064 p1051
        have hn196 := ref115 p1061 p1062 p1063 p1064 p1051
        have hn197 := ref116 p1061 p1062 p1063 p1064 p1051
        rw [op_c5 (node p1061 (node (node (node (node p1062 p1062) p1061) p1063) p1062)) p1061 p1064 p1062 p1051 hn194 hn195 hn196 hn197]
      by_cases hm198 : c5 p1050 v0
      · obtain ⟨p1065, p1066, p1067, p1068, p1069, ea199, eb200⟩ := c5_elim hm198
        have e201 := (ea199).symm
        subst e201
        have e202 := (eb200).symm
        subst e202
        rw [op_c5 p1065 p1066 p1067 p1068 p1069 hm140 hm154 hm168 hm183]
        have hn203 := ref117 p1065 p1066 p1067 p1068 p1069 p1051
        have hn204 := ref118 p1065 p1066 p1067 p1068 p1069 p1051
        have hn205 := ref119 p1065 p1066 p1067 p1068 p1069 p1051
        have hn206 := ref120 p1065 p1066 p1067 p1068 p1069 p1051
        have hn207 := ref121 p1065 p1066 p1067 p1068 p1069 p1051
        have hn208 := ref122 p1065 p1066 p1067 p1068 p1069 p1051
        rw [op_free hn203 hn204 hn205 hn206 hn207 hn208]
        have hn209 := ref123 p1065 p1066 p1067 p1068 p1069 p1051
        have hn210 := ref124 p1065 p1066 p1067 p1068 p1069 p1051
        have hn211 := ref125 p1065 p1066 p1067 p1068 p1069 p1051
        have hn212 := ref126 p1065 p1066 p1067 p1068 p1069 p1051
        rw [op_c5 (node (node (node (node (node p1065 p1065) (node p1066 p1066)) p1067) p1065) p1068) (node (node (node (node p1065 p1065) (node p1066 p1066)) p1067) p1065) p1069 p1066 p1051 hn209 hn210 hn211 hn212]
      by_cases hm213 : c6 p1050 v0
      · obtain ⟨p1070, p1071, p1072, ea214, eb215⟩ := c6_elim hm213
        have e216 := (ea214).symm
        subst e216
        have e217 := (eb215).symm
        subst e217
        rw [op_c6 p1070 p1071 p1072 hm140 hm154 hm168 hm183 hm198]
        have hn218 := ref127 p1070 p1071 p1072 p1051
        have hn219 := ref128 p1070 p1071 p1072 p1051
        have hn220 := ref129 p1070 p1071 p1072 p1051
        have hn221 := ref130 p1070 p1071 p1072 p1051
        have hn222 := ref131 p1070 p1071 p1072 p1051
        have hn223 := ref132 p1070 p1071 p1072 p1051
        rw [op_free hn218 hn219 hn220 hn221 hn222 hn223]
        have hn224 := ref133 p1070 p1071 p1072 p1051
        have hn225 := ref134 p1070 p1071 p1072 p1051
        have hn226 := ref135 p1070 p1071 p1072 p1051
        have hn227 := ref136 p1070 p1071 p1072 p1051
        rw [op_c5 p1070 (node (node (node (node (node p1070 p1070) (node p1070 p1070)) (node p1071 p1071)) p1070) (node p1070 p1070)) p1072 p1071 p1051 hn224 hn225 hn226 hn227]
      rw [op_free hm140 hm154 hm168 hm183 hm198 hm213]
      have hn228 := ref137 p1050 v0 p1051
      have hn229 := ref138 p1050 v0 p1051
      have hn230 := ref139 p1050 v0 p1051
      have hn231 := ref140 p1050 v0 p1051
      have hn232 := ref141 p1050 v0 p1051
      have hn233 := ref142 p1050 v0 p1051
      rw [op_free hn228 hn229 hn230 hn231 hn232 hn233]
      have hn234 := ref143 p1050 v0 p1051
      have hn235 := ref144 p1050 v0 p1051
      rw [op_c3 p1050 v0 p1051 hn234 hn235]
    have hn236 := ref145 v0 v1 p1023
    have hn237 := ref146 v0 v1 p1023
    have hn238 := ref147 v0 v1 p1023
    have hn239 := ref148 v0 v1 p1023
    rw [op_free hm30 hm133 hn236 hn237 hn238 hn239]
    have hn240 := ref149 v0 v1 p1023
    have hn241 := ref150 v0 v1 p1023
    have hn242 := ref151 v0 v1 p1023
    have hn243 := ref152 v0 v1 p1023
    have hn244 := ref153 v0 v1 p1023
    have hn245 := ref154 v0 v1 p1023
    rw [op_free hn240 hn241 hn242 hn243 hn244 hn245]
    have hn246 := ref155 v1 v0 p1023
    have hn247 := ref156 v1 v0 p1023
    have hn248 := ref157 v1 v0 p1023
    have hn249 := ref158 v1 v0 p1023
    have hn250 := ref159 v1 v0 p1023
    have hn251 := ref160 v1 v0 p1023
    rw [op_free hn246 hn247 hn248 hn249 hn250 hn251]
    by_cases hm252 : c1 (node v1 (node (node (node (node v0 v0) v1) p1023) v0)) v1
    · obtain ⟨p1073, p1074, p1075, ea253, eb254⟩ := c1_elim hm252
      have e255 := Tr.node.inj ea253
      have e256 := e255.1
      subst e256
      have e257 := Tr.node.inj e255.2
      have e258 := Tr.node.inj e257.1
      have e259 := Tr.node.inj e258.1
      have e260 := Tr.node.inj e259.1
      have e261 := e260.1
      subst e261
      have e262 := (e258.2).symm
      subst e262
      rw [op_c1 v1 v0 p1075]
    rw [op_c2 v1 v0 p1023 hm252]
  by_cases hm263 : c2 v2 v0
  · obtain ⟨p1076, p1077, p1078, ea264, eb265⟩ := c2_elim hm263
    have e266 := (ea264).symm
    subst e266
    have e267 := eb265
    subst e267
    rw [op_c2 v0 p1077 p1078 hm25]
    by_cases hm268 : c1 (node (node v0 v0) v1) p1077
    · obtain ⟨p1079, p1080, p1081, ea269, eb270⟩ := c1_elim hm268
      have e271 := Tr.node.inj ea269
      have e272 := e271.1
      subst e272
      have e273 := (e271.2).symm
      subst e273
      have e274 := (eb270).symm
      subst e274
      rw [op_c1 (node v0 v0) p1080 p1081]
      by_cases hm275 : c1 p1080 v0
      · obtain ⟨p1082, p1083, p1084, ea276, eb277⟩ := c1_elim hm275
        have e278 := (ea276).symm
        subst e278
        have e279 := eb277
        subst e279
        rw [op_c1 v0 p1083 p1084]
        have hn280 := ref13 v0 p1083 p1084 p1081
        have hn281 := ref14 v0 p1083 p1084 p1081
        have hn282 := ref15 v0 p1083 p1084 p1081
        have hn283 := ref16 v0 p1083 p1084 p1081
        have hn284 := ref17 v0 p1083 p1084 p1081
        have hn285 := ref18 v0 p1083 p1084 p1081
        rw [op_free hn280 hn281 hn282 hn283 hn284 hn285]
        have hn286 := ref19 v0 p1083 p1084 p1081
        have hn287 := ref20 v0 p1083 p1084 p1081
        have hn288 := ref21 v0 p1083 p1084 p1081
        rw [op_c4 v0 p1083 (node p1084 p1083) (node p1081 (node v0 (node (node (node (node p1083 p1083) v0) (node p1084 p1083)) p1083))) hn286 hn287 hn288]
      by_cases hm289 : c2 p1080 v0
      · obtain ⟨p1085, p1086, p1087, ea290, eb291⟩ := c2_elim hm289
        have e292 := (ea290).symm
        subst e292
        have e293 := eb291
        subst e293
        rw [op_c2 v0 p1086 p1087 hm275]
        have hn294 := ref22 v0 p1086 p1087 p1081
        have hn295 := ref23 v0 p1086 p1087 p1081
        have hn296 := ref24 v0 p1086 p1087 p1081
        have hn297 := ref25 v0 p1086 p1087 p1081
        have hn298 := ref26 v0 p1086 p1087 p1081
        have hn299 := ref27 v0 p1086 p1087 p1081
        rw [op_free hn294 hn295 hn296 hn297 hn298 hn299]
        have hn300 := ref28 v0 p1086 p1087 p1081
        have hn301 := ref29 v0 p1086 p1087 p1081
        have hn302 := ref30 v0 p1086 p1087 p1081
        rw [op_c4 v0 p1086 p1087 (node p1081 (node v0 (node (node (node (node p1086 p1086) v0) p1087) p1086))) hn300 hn301 hn302]
      by_cases hm303 : c3 p1080 v0
      · obtain ⟨p1088, p1089, p1090, ea304, eb305⟩ := c3_elim hm303
        have e306 := (ea304).symm
        subst e306
        have e307 := (eb305).symm
        subst e307
        rw [op_c3 p1088 p1089 p1090 hm275 hm289]
        have hn308 := ref31 p1088 p1089 p1090 p1081
        have hn309 := ref32 p1088 p1089 p1090 p1081
        have hn310 := ref33 p1088 p1089 p1090 p1081
        have hn311 := ref34 p1088 p1089 p1090 p1081
        have hn312 := ref35 p1088 p1089 p1090 p1081
        have hn313 := ref36 p1088 p1089 p1090 p1081
        rw [op_free hn308 hn309 hn310 hn311 hn312 hn313]
        have hn314 := ref37 p1088 p1089 p1090 p1081
        have hn315 := ref38 p1088 p1089 p1090 p1081
        have hn316 := ref39 p1088 p1089 p1090 p1081
        have hn317 := ref40 p1088 p1089 p1090 p1081
        rw [op_c5 p1088 p1089 p1090 (node p1088 p1089) (node p1081 (node (node (node (node (node p1088 p1088) (node p1089 p1089)) p1090) p1088) (node p1088 p1089))) hn314 hn315 hn316 hn317]
      by_cases hm318 : c4 p1080 v0
      · obtain ⟨p1091, p1092, p1093, p1094, ea319, eb320⟩ := c4_elim hm318
        have e321 := (ea319).symm
        subst e321
        have e322 := (eb320).symm
        subst e322
        rw [op_c4 p1091 p1092 p1093 p1094 hm275 hm289 hm303]
        have hn323 := ref41 p1091 p1092 p1093 p1094 p1081
        have hn324 := ref42 p1091 p1092 p1093 p1094 p1081
        have hn325 := ref43 p1091 p1092 p1093 p1094 p1081
        have hn326 := ref44 p1091 p1092 p1093 p1094 p1081
        have hn327 := ref45 p1091 p1092 p1093 p1094 p1081
        have hn328 := ref46 p1091 p1092 p1093 p1094 p1081
        rw [op_free hn323 hn324 hn325 hn326 hn327 hn328]
        have hn329 := ref47 p1091 p1092 p1093 p1094 p1081
        have hn330 := ref48 p1091 p1092 p1093 p1094 p1081
        have hn331 := ref49 p1091 p1092 p1093 p1094 p1081
        have hn332 := ref50 p1091 p1092 p1093 p1094 p1081
        rw [op_c5 (node p1091 (node (node (node (node p1092 p1092) p1091) p1093) p1092)) p1091 p1094 p1092 (node p1081 (node (node (node (node (node (node p1091 (node (node (node (node p1092 p1092) p1091) p1093) p1092)) (node p1091 (node (node (node (node p1092 p1092) p1091) p1093) p1092))) (node p1091 p1091)) p1094) (node p1091 (node (node (node (node p1092 p1092) p1091) p1093) p1092))) p1092)) hn329 hn330 hn331 hn332]
      by_cases hm333 : c5 p1080 v0
      · obtain ⟨p1095, p1096, p1097, p1098, p1099, ea334, eb335⟩ := c5_elim hm333
        have e336 := (ea334).symm
        subst e336
        have e337 := (eb335).symm
        subst e337
        rw [op_c5 p1095 p1096 p1097 p1098 p1099 hm275 hm289 hm303 hm318]
        have hn338 := ref51 p1095 p1096 p1097 p1098 p1099 p1081
        have hn339 := ref52 p1095 p1096 p1097 p1098 p1099 p1081
        have hn340 := ref53 p1095 p1096 p1097 p1098 p1099 p1081
        have hn341 := ref54 p1095 p1096 p1097 p1098 p1099 p1081
        have hn342 := ref55 p1095 p1096 p1097 p1098 p1099 p1081
        have hn343 := ref56 p1095 p1096 p1097 p1098 p1099 p1081
        rw [op_free hn338 hn339 hn340 hn341 hn342 hn343]
        have hn344 := ref57 p1095 p1096 p1097 p1098 p1099 p1081
        have hn345 := ref58 p1095 p1096 p1097 p1098 p1099 p1081
        have hn346 := ref59 p1095 p1096 p1097 p1098 p1099 p1081
        have hn347 := ref60 p1095 p1096 p1097 p1098 p1099 p1081
        rw [op_c5 (node (node (node (node (node p1095 p1095) (node p1096 p1096)) p1097) p1095) p1098) (node (node (node (node p1095 p1095) (node p1096 p1096)) p1097) p1095) p1099 p1096 (node p1081 (node (node (node (node (node (node (node (node (node (node p1095 p1095) (node p1096 p1096)) p1097) p1095) p1098) (node (node (node (node (node p1095 p1095) (node p1096 p1096)) p1097) p1095) p1098)) (node (node (node (node (node p1095 p1095) (node p1096 p1096)) p1097) p1095) (node (node (node (node p1095 p1095) (node p1096 p1096)) p1097) p1095))) p1099) (node (node (node (node (node p1095 p1095) (node p1096 p1096)) p1097) p1095) p1098)) p1096)) hn344 hn345 hn346 hn347]
      by_cases hm348 : c6 p1080 v0
      · obtain ⟨p1100, p1101, p1102, ea349, eb350⟩ := c6_elim hm348
        have e351 := (ea349).symm
        subst e351
        have e352 := (eb350).symm
        subst e352
        rw [op_c6 p1100 p1101 p1102 hm275 hm289 hm303 hm318 hm333]
        have hn353 := ref61 p1100 p1101 p1102 p1081
        have hn354 := ref62 p1100 p1101 p1102 p1081
        have hn355 := ref63 p1100 p1101 p1102 p1081
        have hn356 := ref64 p1100 p1101 p1102 p1081
        have hn357 := ref65 p1100 p1101 p1102 p1081
        have hn358 := ref66 p1100 p1101 p1102 p1081
        rw [op_free hn353 hn354 hn355 hn356 hn357 hn358]
        have hn359 := ref67 p1100 p1101 p1102 p1081
        have hn360 := ref68 p1100 p1101 p1102 p1081
        have hn361 := ref69 p1100 p1101 p1102 p1081
        have hn362 := ref70 p1100 p1101 p1102 p1081
        rw [op_c5 p1100 (node (node (node (node (node p1100 p1100) (node p1100 p1100)) (node p1101 p1101)) p1100) (node p1100 p1100)) p1102 p1101 (node p1081 (node (node (node (node (node p1100 p1100) (node (node (node (node (node (node p1100 p1100) (node p1100 p1100)) (node p1101 p1101)) p1100) (node p1100 p1100)) (node (node (node (node (node p1100 p1100) (node p1100 p1100)) (node p1101 p1101)) p1100) (node p1100 p1100)))) p1102) p1100) p1101)) hn359 hn360 hn361 hn362]
      rw [op_free hm275 hm289 hm303 hm318 hm333 hm348]
      have hn363 := ref71 p1080 v0 p1081
      have hn364 := ref72 p1080 v0 p1081
      have hn365 := ref73 p1080 v0 p1081
      have hn366 := ref74 p1080 v0 p1081
      have hn367 := ref75 p1080 v0 p1081
      have hn368 := ref76 p1080 v0 p1081
      rw [op_free hn363 hn364 hn365 hn366 hn367 hn368]
      have hn369 := ref77 p1080 v0 p1081
      have hn370 := ref78 p1080 v0 p1081
      rw [op_c3 p1080 v0 (node p1081 p1080) hn369 hn370]
    by_cases hm371 : c2 (node (node v0 v0) v1) p1077
    · obtain ⟨p1103, p1104, p1105, ea372, eb373⟩ := c2_elim hm371
      have e374 := Tr.node.inj ea372
      have e375 := e374.1
      subst e375
      have e376 := (e374.2).symm
      subst e376
      have e377 := (eb373).symm
      subst e377
      rw [op_c2 (node v0 v0) p1104 p1105 hm268]
      by_cases hm378 : c1 p1104 v0
      · obtain ⟨p1106, p1107, p1108, ea379, eb380⟩ := c1_elim hm378
        have e381 := (ea379).symm
        subst e381
        have e382 := eb380
        subst e382
        rw [op_c1 v0 p1107 p1108]
        have hn383 := ref79 v0 p1107 p1108 p1105
        have hn384 := ref80 v0 p1107 p1108 p1105
        have hn385 := ref81 v0 p1107 p1108 p1105
        have hn386 := ref82 v0 p1107 p1108 p1105
        have hn387 := ref83 v0 p1107 p1108 p1105
        have hn388 := ref84 v0 p1107 p1108 p1105
        rw [op_free hn383 hn384 hn385 hn386 hn387 hn388]
        have hn389 := ref85 v0 p1107 p1108 p1105
        have hn390 := ref86 v0 p1107 p1108 p1105
        have hn391 := ref87 v0 p1107 p1108 p1105
        rw [op_c4 v0 p1107 (node p1108 p1107) p1105 hn389 hn390 hn391]
      by_cases hm392 : c2 p1104 v0
      · obtain ⟨p1109, p1110, p1111, ea393, eb394⟩ := c2_elim hm392
        have e395 := (ea393).symm
        subst e395
        have e396 := eb394
        subst e396
        rw [op_c2 v0 p1110 p1111 hm378]
        have hn397 := ref88 v0 p1110 p1111 p1105
        have hn398 := ref89 v0 p1110 p1111 p1105
        have hn399 := ref90 v0 p1110 p1111 p1105
        have hn400 := ref91 v0 p1110 p1111 p1105
        have hn401 := ref92 v0 p1110 p1111 p1105
        have hn402 := ref93 v0 p1110 p1111 p1105
        rw [op_free hn397 hn398 hn399 hn400 hn401 hn402]
        have hn403 := ref94 v0 p1110 p1111 p1105
        have hn404 := ref95 v0 p1110 p1111 p1105
        have hn405 := ref96 v0 p1110 p1111 p1105
        rw [op_c4 v0 p1110 p1111 p1105 hn403 hn404 hn405]
      by_cases hm406 : c3 p1104 v0
      · obtain ⟨p1112, p1113, p1114, ea407, eb408⟩ := c3_elim hm406
        have e409 := (ea407).symm
        subst e409
        have e410 := (eb408).symm
        subst e410
        rw [op_c3 p1112 p1113 p1114 hm378 hm392]
        have hn411 := ref97 p1112 p1113 p1114 p1105
        have hn412 := ref98 p1112 p1113 p1114 p1105
        have hn413 := ref99 p1112 p1113 p1114 p1105
        have hn414 := ref100 p1112 p1113 p1114 p1105
        have hn415 := ref101 p1112 p1113 p1114 p1105
        have hn416 := ref102 p1112 p1113 p1114 p1105
        rw [op_free hn411 hn412 hn413 hn414 hn415 hn416]
        have hn417 := ref103 p1112 p1113 p1114 p1105
        have hn418 := ref104 p1112 p1113 p1114 p1105
        have hn419 := ref105 p1112 p1113 p1114 p1105
        have hn420 := ref106 p1112 p1113 p1114 p1105
        rw [op_c5 p1112 p1113 p1114 (node p1112 p1113) p1105 hn417 hn418 hn419 hn420]
      by_cases hm421 : c4 p1104 v0
      · obtain ⟨p1115, p1116, p1117, p1118, ea422, eb423⟩ := c4_elim hm421
        have e424 := (ea422).symm
        subst e424
        have e425 := (eb423).symm
        subst e425
        rw [op_c4 p1115 p1116 p1117 p1118 hm378 hm392 hm406]
        have hn426 := ref107 p1115 p1116 p1117 p1118 p1105
        have hn427 := ref108 p1115 p1116 p1117 p1118 p1105
        have hn428 := ref109 p1115 p1116 p1117 p1118 p1105
        have hn429 := ref110 p1115 p1116 p1117 p1118 p1105
        have hn430 := ref111 p1115 p1116 p1117 p1118 p1105
        have hn431 := ref112 p1115 p1116 p1117 p1118 p1105
        rw [op_free hn426 hn427 hn428 hn429 hn430 hn431]
        have hn432 := ref113 p1115 p1116 p1117 p1118 p1105
        have hn433 := ref114 p1115 p1116 p1117 p1118 p1105
        have hn434 := ref115 p1115 p1116 p1117 p1118 p1105
        have hn435 := ref116 p1115 p1116 p1117 p1118 p1105
        rw [op_c5 (node p1115 (node (node (node (node p1116 p1116) p1115) p1117) p1116)) p1115 p1118 p1116 p1105 hn432 hn433 hn434 hn435]
      by_cases hm436 : c5 p1104 v0
      · obtain ⟨p1119, p1120, p1121, p1122, p1123, ea437, eb438⟩ := c5_elim hm436
        have e439 := (ea437).symm
        subst e439
        have e440 := (eb438).symm
        subst e440
        rw [op_c5 p1119 p1120 p1121 p1122 p1123 hm378 hm392 hm406 hm421]
        have hn441 := ref117 p1119 p1120 p1121 p1122 p1123 p1105
        have hn442 := ref118 p1119 p1120 p1121 p1122 p1123 p1105
        have hn443 := ref119 p1119 p1120 p1121 p1122 p1123 p1105
        have hn444 := ref120 p1119 p1120 p1121 p1122 p1123 p1105
        have hn445 := ref121 p1119 p1120 p1121 p1122 p1123 p1105
        have hn446 := ref122 p1119 p1120 p1121 p1122 p1123 p1105
        rw [op_free hn441 hn442 hn443 hn444 hn445 hn446]
        have hn447 := ref123 p1119 p1120 p1121 p1122 p1123 p1105
        have hn448 := ref124 p1119 p1120 p1121 p1122 p1123 p1105
        have hn449 := ref125 p1119 p1120 p1121 p1122 p1123 p1105
        have hn450 := ref126 p1119 p1120 p1121 p1122 p1123 p1105
        rw [op_c5 (node (node (node (node (node p1119 p1119) (node p1120 p1120)) p1121) p1119) p1122) (node (node (node (node p1119 p1119) (node p1120 p1120)) p1121) p1119) p1123 p1120 p1105 hn447 hn448 hn449 hn450]
      by_cases hm451 : c6 p1104 v0
      · obtain ⟨p1124, p1125, p1126, ea452, eb453⟩ := c6_elim hm451
        have e454 := (ea452).symm
        subst e454
        have e455 := (eb453).symm
        subst e455
        rw [op_c6 p1124 p1125 p1126 hm378 hm392 hm406 hm421 hm436]
        have hn456 := ref127 p1124 p1125 p1126 p1105
        have hn457 := ref128 p1124 p1125 p1126 p1105
        have hn458 := ref129 p1124 p1125 p1126 p1105
        have hn459 := ref130 p1124 p1125 p1126 p1105
        have hn460 := ref131 p1124 p1125 p1126 p1105
        have hn461 := ref132 p1124 p1125 p1126 p1105
        rw [op_free hn456 hn457 hn458 hn459 hn460 hn461]
        have hn462 := ref133 p1124 p1125 p1126 p1105
        have hn463 := ref134 p1124 p1125 p1126 p1105
        have hn464 := ref135 p1124 p1125 p1126 p1105
        have hn465 := ref136 p1124 p1125 p1126 p1105
        rw [op_c5 p1124 (node (node (node (node (node p1124 p1124) (node p1124 p1124)) (node p1125 p1125)) p1124) (node p1124 p1124)) p1126 p1125 p1105 hn462 hn463 hn464 hn465]
      rw [op_free hm378 hm392 hm406 hm421 hm436 hm451]
      have hn466 := ref137 p1104 v0 p1105
      have hn467 := ref138 p1104 v0 p1105
      have hn468 := ref139 p1104 v0 p1105
      have hn469 := ref140 p1104 v0 p1105
      have hn470 := ref141 p1104 v0 p1105
      have hn471 := ref142 p1104 v0 p1105
      rw [op_free hn466 hn467 hn468 hn469 hn470 hn471]
      have hn472 := ref143 p1104 v0 p1105
      have hn473 := ref144 p1104 v0 p1105
      rw [op_c3 p1104 v0 p1105 hn472 hn473]
    have hn474 := ref145 v0 v1 p1077
    have hn475 := ref146 v0 v1 p1077
    have hn476 := ref147 v0 v1 p1077
    have hn477 := ref148 v0 v1 p1077
    rw [op_free hm268 hm371 hn474 hn475 hn476 hn477]
    have hn478 := ref149 v0 v1 p1077
    have hn479 := ref150 v0 v1 p1077
    have hn480 := ref151 v0 v1 p1077
    have hn481 := ref152 v0 v1 p1077
    have hn482 := ref153 v0 v1 p1077
    have hn483 := ref154 v0 v1 p1077
    rw [op_free hn478 hn479 hn480 hn481 hn482 hn483]
    have hn484 := ref155 v1 v0 p1077
    have hn485 := ref156 v1 v0 p1077
    have hn486 := ref157 v1 v0 p1077
    have hn487 := ref158 v1 v0 p1077
    have hn488 := ref159 v1 v0 p1077
    have hn489 := ref160 v1 v0 p1077
    rw [op_free hn484 hn485 hn486 hn487 hn488 hn489]
    by_cases hm490 : c1 (node v1 (node (node (node (node v0 v0) v1) p1077) v0)) v1
    · obtain ⟨p1127, p1128, p1129, ea491, eb492⟩ := c1_elim hm490
      have e493 := Tr.node.inj ea491
      have e494 := e493.1
      subst e494
      have e495 := Tr.node.inj e493.2
      have e496 := Tr.node.inj e495.1
      have e497 := Tr.node.inj e496.1
      have e498 := Tr.node.inj e497.1
      have e499 := e498.1
      subst e499
      have e500 := (e496.2).symm
      subst e500
      rw [op_c1 v1 v0 p1129]
    rw [op_c2 v1 v0 p1077 hm490]
  by_cases hm501 : c3 v2 v0
  · obtain ⟨p1130, p1131, p1132, ea502, eb503⟩ := c3_elim hm501
    have e504 := (ea502).symm
    subst e504
    have e505 := (eb503).symm
    subst e505
    rw [op_c3 p1130 p1131 p1132 hm25 hm263]
    have hn506 := ref161 p1130 p1131 p1132 v1
    have hn507 := ref162 p1130 p1131 p1132 v1
    have hn508 := ref163 p1130 p1131 p1132 v1
    have hn509 := ref164 p1130 p1131 p1132 v1
    have hn510 := ref165 p1130 p1131 p1132 v1
    have hn511 := ref166 p1130 p1131 p1132 v1
    rw [op_free hn506 hn507 hn508 hn509 hn510 hn511]
    have hn512 := ref167 p1130 p1131 p1132 v1
    have hn513 := ref168 p1130 p1131 p1132 v1
    have hn514 := ref169 p1130 p1131 p1132 v1
    have hn515 := ref170 p1130 p1131 p1132 v1
    have hn516 := ref171 p1130 p1131 p1132 v1
    have hn517 := ref172 p1130 p1131 p1132 v1
    rw [op_free hn512 hn513 hn514 hn515 hn516 hn517]
    have hn518 := ref173 v1 p1130 p1131 p1132
    have hn519 := ref174 v1 p1130 p1131 p1132
    have hn520 := ref175 v1 p1130 p1131 p1132
    have hn521 := ref176 v1 p1130 p1131 p1132
    have hn522 := ref177 v1 p1130 p1131 p1132
    have hn523 := ref178 v1 p1130 p1131 p1132
    rw [op_free hn518 hn519 hn520 hn521 hn522 hn523]
    have hn524 := ref179 v1 p1130 p1131 p1132
    rw [op_c2 v1 (node (node (node (node p1130 p1130) (node p1131 p1131)) p1132) p1130) p1131 hn524]
  by_cases hm525 : c4 v2 v0
  · obtain ⟨p1133, p1134, p1135, p1136, ea526, eb527⟩ := c4_elim hm525
    have e528 := (ea526).symm
    subst e528
    have e529 := (eb527).symm
    subst e529
    rw [op_c4 p1133 p1134 p1135 p1136 hm25 hm263 hm501]
    have hn530 := ref180 p1133 p1134 p1135 p1136 v1
    have hn531 := ref181 p1133 p1134 p1135 p1136 v1
    have hn532 := ref182 p1133 p1134 p1135 p1136 v1
    have hn533 := ref183 p1133 p1134 p1135 p1136 v1
    have hn534 := ref184 p1133 p1134 p1135 p1136 v1
    have hn535 := ref185 p1133 p1134 p1135 p1136 v1
    rw [op_free hn530 hn531 hn532 hn533 hn534 hn535]
    have hn536 := ref186 p1133 p1134 p1135 p1136 v1
    have hn537 := ref187 p1133 p1134 p1135 p1136 v1
    have hn538 := ref188 p1133 p1134 p1135 p1136 v1
    have hn539 := ref189 p1133 p1134 p1135 p1136 v1
    have hn540 := ref190 p1133 p1134 p1135 p1136 v1
    have hn541 := ref191 p1133 p1134 p1135 p1136 v1
    rw [op_free hn536 hn537 hn538 hn539 hn540 hn541]
    have hn542 := ref192 v1 p1133 p1134 p1135 p1136
    have hn543 := ref193 v1 p1133 p1134 p1135 p1136
    have hn544 := ref194 v1 p1133 p1134 p1135 p1136
    have hn545 := ref195 v1 p1133 p1134 p1135 p1136
    have hn546 := ref196 v1 p1133 p1134 p1135 p1136
    have hn547 := ref197 v1 p1133 p1134 p1135 p1136
    rw [op_free hn542 hn543 hn544 hn545 hn546 hn547]
    have hn548 := ref198 v1 p1133 p1134 p1135 p1136
    rw [op_c2 v1 (node (node (node (node (node p1133 (node (node (node (node p1134 p1134) p1133) p1135) p1134)) (node p1133 (node (node (node (node p1134 p1134) p1133) p1135) p1134))) (node p1133 p1133)) p1136) (node p1133 (node (node (node (node p1134 p1134) p1133) p1135) p1134))) p1133 hn548]
  by_cases hm549 : c5 v2 v0
  · obtain ⟨p1137, p1138, p1139, p1140, p1141, ea550, eb551⟩ := c5_elim hm549
    have e552 := (ea550).symm
    subst e552
    have e553 := (eb551).symm
    subst e553
    rw [op_c5 p1137 p1138 p1139 p1140 p1141 hm25 hm263 hm501 hm525]
    have hn554 := ref199 p1137 p1138 p1139 p1140 p1141 v1
    have hn555 := ref200 p1137 p1138 p1139 p1140 p1141 v1
    have hn556 := ref201 p1137 p1138 p1139 p1140 p1141 v1
    have hn557 := ref202 p1137 p1138 p1139 p1140 p1141 v1
    have hn558 := ref203 p1137 p1138 p1139 p1140 p1141 v1
    have hn559 := ref204 p1137 p1138 p1139 p1140 p1141 v1
    rw [op_free hn554 hn555 hn556 hn557 hn558 hn559]
    have hn560 := ref205 p1137 p1138 p1139 p1140 p1141 v1
    have hn561 := ref206 p1137 p1138 p1139 p1140 p1141 v1
    have hn562 := ref207 p1137 p1138 p1139 p1140 p1141 v1
    have hn563 := ref208 p1137 p1138 p1139 p1140 p1141 v1
    have hn564 := ref209 p1137 p1138 p1139 p1140 p1141 v1
    have hn565 := ref210 p1137 p1138 p1139 p1140 p1141 v1
    rw [op_free hn560 hn561 hn562 hn563 hn564 hn565]
    have hn566 := ref211 v1 p1137 p1138 p1139 p1140 p1141
    have hn567 := ref212 v1 p1137 p1138 p1139 p1140 p1141
    have hn568 := ref213 v1 p1137 p1138 p1139 p1140 p1141
    have hn569 := ref214 v1 p1137 p1138 p1139 p1140 p1141
    have hn570 := ref215 v1 p1137 p1138 p1139 p1140 p1141
    have hn571 := ref216 v1 p1137 p1138 p1139 p1140 p1141
    rw [op_free hn566 hn567 hn568 hn569 hn570 hn571]
    have hn572 := ref217 v1 p1137 p1138 p1139 p1140 p1141
    rw [op_c2 v1 (node (node (node (node (node (node (node (node (node p1137 p1137) (node p1138 p1138)) p1139) p1137) p1140) (node (node (node (node (node p1137 p1137) (node p1138 p1138)) p1139) p1137) p1140)) (node (node (node (node (node p1137 p1137) (node p1138 p1138)) p1139) p1137) (node (node (node (node p1137 p1137) (node p1138 p1138)) p1139) p1137))) p1141) (node (node (node (node (node p1137 p1137) (node p1138 p1138)) p1139) p1137) p1140)) (node (node (node (node p1137 p1137) (node p1138 p1138)) p1139) p1137) hn572]
  by_cases hm573 : c6 v2 v0
  · obtain ⟨p1142, p1143, p1144, ea574, eb575⟩ := c6_elim hm573
    have e576 := (ea574).symm
    subst e576
    have e577 := (eb575).symm
    subst e577
    rw [op_c6 p1142 p1143 p1144 hm25 hm263 hm501 hm525 hm549]
    have hn578 := ref218 p1142 p1143 p1144 v1
    have hn579 := ref219 p1142 p1143 p1144 v1
    have hn580 := ref220 p1142 p1143 p1144 v1
    have hn581 := ref221 p1142 p1143 p1144 v1
    have hn582 := ref222 p1142 p1143 p1144 v1
    have hn583 := ref223 p1142 p1143 p1144 v1
    rw [op_free hn578 hn579 hn580 hn581 hn582 hn583]
    have hn584 := ref224 p1142 p1143 p1144 v1
    have hn585 := ref225 p1142 p1143 p1144 v1
    have hn586 := ref226 p1142 p1143 p1144 v1
    have hn587 := ref227 p1142 p1143 p1144 v1
    have hn588 := ref228 p1142 p1143 p1144 v1
    have hn589 := ref229 p1142 p1143 p1144 v1
    rw [op_free hn584 hn585 hn586 hn587 hn588 hn589]
    have hn590 := ref230 v1 p1142 p1143 p1144
    have hn591 := ref231 v1 p1142 p1143 p1144
    have hn592 := ref232 v1 p1142 p1143 p1144
    have hn593 := ref233 v1 p1142 p1143 p1144
    have hn594 := ref234 v1 p1142 p1143 p1144
    have hn595 := ref235 v1 p1142 p1143 p1144
    rw [op_free hn590 hn591 hn592 hn593 hn594 hn595]
    have hn596 := ref236 v1 p1142 p1143 p1144
    rw [op_c2 v1 (node (node (node (node p1142 p1142) (node (node (node (node (node (node p1142 p1142) (node p1142 p1142)) (node p1143 p1143)) p1142) (node p1142 p1142)) (node (node (node (node (node p1142 p1142) (node p1142 p1142)) (node p1143 p1143)) p1142) (node p1142 p1142)))) p1144) p1142) (node (node (node (node (node p1142 p1142) (node p1142 p1142)) (node p1143 p1143)) p1142) (node p1142 p1142)) hn596]
  rw [op_free hm25 hm263 hm501 hm525 hm549 hm573]
  by_cases hm597 : c1 (node (node v0 v0) v1) (node v2 v0)
  · obtain ⟨p1145, p1146, p1147, ea598, eb599⟩ := c1_elim hm597
    have e600 := Tr.node.inj ea598
    have e601 := e600.1
    subst e601
    have e602 := (e600.2).symm
    subst e602
    have e603 := Tr.node.inj eb599
    have e604 := (e603.1).symm
    subst e604
    rw [op_c1 (node v0 v0) p1146 p1147]
    by_cases hm605 : c1 p1146 v0
    · obtain ⟨p1148, p1149, p1150, ea606, eb607⟩ := c1_elim hm605
      have e608 := (ea606).symm
      subst e608
      have e609 := eb607
      subst e609
      rw [op_c1 v0 p1149 p1150]
      have hn610 := ref13 v0 p1149 p1150 p1147
      have hn611 := ref14 v0 p1149 p1150 p1147
      have hn612 := ref15 v0 p1149 p1150 p1147
      have hn613 := ref16 v0 p1149 p1150 p1147
      have hn614 := ref17 v0 p1149 p1150 p1147
      have hn615 := ref18 v0 p1149 p1150 p1147
      rw [op_free hn610 hn611 hn612 hn613 hn614 hn615]
      have hn616 := ref19 v0 p1149 p1150 p1147
      have hn617 := ref20 v0 p1149 p1150 p1147
      have hn618 := ref21 v0 p1149 p1150 p1147
      rw [op_c4 v0 p1149 (node p1150 p1149) (node p1147 (node v0 (node (node (node (node p1149 p1149) v0) (node p1150 p1149)) p1149))) hn616 hn617 hn618]
    by_cases hm619 : c2 p1146 v0
    · obtain ⟨p1151, p1152, p1153, ea620, eb621⟩ := c2_elim hm619
      have e622 := (ea620).symm
      subst e622
      have e623 := eb621
      subst e623
      rw [op_c2 v0 p1152 p1153 hm605]
      have hn624 := ref22 v0 p1152 p1153 p1147
      have hn625 := ref23 v0 p1152 p1153 p1147
      have hn626 := ref24 v0 p1152 p1153 p1147
      have hn627 := ref25 v0 p1152 p1153 p1147
      have hn628 := ref26 v0 p1152 p1153 p1147
      have hn629 := ref27 v0 p1152 p1153 p1147
      rw [op_free hn624 hn625 hn626 hn627 hn628 hn629]
      have hn630 := ref28 v0 p1152 p1153 p1147
      have hn631 := ref29 v0 p1152 p1153 p1147
      have hn632 := ref30 v0 p1152 p1153 p1147
      rw [op_c4 v0 p1152 p1153 (node p1147 (node v0 (node (node (node (node p1152 p1152) v0) p1153) p1152))) hn630 hn631 hn632]
    by_cases hm633 : c3 p1146 v0
    · obtain ⟨p1154, p1155, p1156, ea634, eb635⟩ := c3_elim hm633
      have e636 := (ea634).symm
      subst e636
      have e637 := (eb635).symm
      subst e637
      rw [op_c3 p1154 p1155 p1156 hm605 hm619]
      have hn638 := ref31 p1154 p1155 p1156 p1147
      have hn639 := ref32 p1154 p1155 p1156 p1147
      have hn640 := ref33 p1154 p1155 p1156 p1147
      have hn641 := ref34 p1154 p1155 p1156 p1147
      have hn642 := ref35 p1154 p1155 p1156 p1147
      have hn643 := ref36 p1154 p1155 p1156 p1147
      rw [op_free hn638 hn639 hn640 hn641 hn642 hn643]
      have hn644 := ref37 p1154 p1155 p1156 p1147
      have hn645 := ref38 p1154 p1155 p1156 p1147
      have hn646 := ref39 p1154 p1155 p1156 p1147
      have hn647 := ref40 p1154 p1155 p1156 p1147
      rw [op_c5 p1154 p1155 p1156 (node p1154 p1155) (node p1147 (node (node (node (node (node p1154 p1154) (node p1155 p1155)) p1156) p1154) (node p1154 p1155))) hn644 hn645 hn646 hn647]
    by_cases hm648 : c4 p1146 v0
    · obtain ⟨p1157, p1158, p1159, p1160, ea649, eb650⟩ := c4_elim hm648
      have e651 := (ea649).symm
      subst e651
      have e652 := (eb650).symm
      subst e652
      rw [op_c4 p1157 p1158 p1159 p1160 hm605 hm619 hm633]
      have hn653 := ref41 p1157 p1158 p1159 p1160 p1147
      have hn654 := ref42 p1157 p1158 p1159 p1160 p1147
      have hn655 := ref43 p1157 p1158 p1159 p1160 p1147
      have hn656 := ref44 p1157 p1158 p1159 p1160 p1147
      have hn657 := ref45 p1157 p1158 p1159 p1160 p1147
      have hn658 := ref46 p1157 p1158 p1159 p1160 p1147
      rw [op_free hn653 hn654 hn655 hn656 hn657 hn658]
      have hn659 := ref47 p1157 p1158 p1159 p1160 p1147
      have hn660 := ref48 p1157 p1158 p1159 p1160 p1147
      have hn661 := ref49 p1157 p1158 p1159 p1160 p1147
      have hn662 := ref50 p1157 p1158 p1159 p1160 p1147
      rw [op_c5 (node p1157 (node (node (node (node p1158 p1158) p1157) p1159) p1158)) p1157 p1160 p1158 (node p1147 (node (node (node (node (node (node p1157 (node (node (node (node p1158 p1158) p1157) p1159) p1158)) (node p1157 (node (node (node (node p1158 p1158) p1157) p1159) p1158))) (node p1157 p1157)) p1160) (node p1157 (node (node (node (node p1158 p1158) p1157) p1159) p1158))) p1158)) hn659 hn660 hn661 hn662]
    by_cases hm663 : c5 p1146 v0
    · obtain ⟨p1161, p1162, p1163, p1164, p1165, ea664, eb665⟩ := c5_elim hm663
      have e666 := (ea664).symm
      subst e666
      have e667 := (eb665).symm
      subst e667
      rw [op_c5 p1161 p1162 p1163 p1164 p1165 hm605 hm619 hm633 hm648]
      have hn668 := ref51 p1161 p1162 p1163 p1164 p1165 p1147
      have hn669 := ref52 p1161 p1162 p1163 p1164 p1165 p1147
      have hn670 := ref53 p1161 p1162 p1163 p1164 p1165 p1147
      have hn671 := ref54 p1161 p1162 p1163 p1164 p1165 p1147
      have hn672 := ref55 p1161 p1162 p1163 p1164 p1165 p1147
      have hn673 := ref56 p1161 p1162 p1163 p1164 p1165 p1147
      rw [op_free hn668 hn669 hn670 hn671 hn672 hn673]
      have hn674 := ref57 p1161 p1162 p1163 p1164 p1165 p1147
      have hn675 := ref58 p1161 p1162 p1163 p1164 p1165 p1147
      have hn676 := ref59 p1161 p1162 p1163 p1164 p1165 p1147
      have hn677 := ref60 p1161 p1162 p1163 p1164 p1165 p1147
      rw [op_c5 (node (node (node (node (node p1161 p1161) (node p1162 p1162)) p1163) p1161) p1164) (node (node (node (node p1161 p1161) (node p1162 p1162)) p1163) p1161) p1165 p1162 (node p1147 (node (node (node (node (node (node (node (node (node (node p1161 p1161) (node p1162 p1162)) p1163) p1161) p1164) (node (node (node (node (node p1161 p1161) (node p1162 p1162)) p1163) p1161) p1164)) (node (node (node (node (node p1161 p1161) (node p1162 p1162)) p1163) p1161) (node (node (node (node p1161 p1161) (node p1162 p1162)) p1163) p1161))) p1165) (node (node (node (node (node p1161 p1161) (node p1162 p1162)) p1163) p1161) p1164)) p1162)) hn674 hn675 hn676 hn677]
    by_cases hm678 : c6 p1146 v0
    · obtain ⟨p1166, p1167, p1168, ea679, eb680⟩ := c6_elim hm678
      have e681 := (ea679).symm
      subst e681
      have e682 := (eb680).symm
      subst e682
      rw [op_c6 p1166 p1167 p1168 hm605 hm619 hm633 hm648 hm663]
      have hn683 := ref61 p1166 p1167 p1168 p1147
      have hn684 := ref62 p1166 p1167 p1168 p1147
      have hn685 := ref63 p1166 p1167 p1168 p1147
      have hn686 := ref64 p1166 p1167 p1168 p1147
      have hn687 := ref65 p1166 p1167 p1168 p1147
      have hn688 := ref66 p1166 p1167 p1168 p1147
      rw [op_free hn683 hn684 hn685 hn686 hn687 hn688]
      have hn689 := ref67 p1166 p1167 p1168 p1147
      have hn690 := ref68 p1166 p1167 p1168 p1147
      have hn691 := ref69 p1166 p1167 p1168 p1147
      have hn692 := ref70 p1166 p1167 p1168 p1147
      rw [op_c5 p1166 (node (node (node (node (node p1166 p1166) (node p1166 p1166)) (node p1167 p1167)) p1166) (node p1166 p1166)) p1168 p1167 (node p1147 (node (node (node (node (node p1166 p1166) (node (node (node (node (node (node p1166 p1166) (node p1166 p1166)) (node p1167 p1167)) p1166) (node p1166 p1166)) (node (node (node (node (node p1166 p1166) (node p1166 p1166)) (node p1167 p1167)) p1166) (node p1166 p1166)))) p1168) p1166) p1167)) hn689 hn690 hn691 hn692]
    rw [op_free hm605 hm619 hm633 hm648 hm663 hm678]
    have hn693 := ref71 p1146 v0 p1147
    have hn694 := ref72 p1146 v0 p1147
    have hn695 := ref73 p1146 v0 p1147
    have hn696 := ref74 p1146 v0 p1147
    have hn697 := ref75 p1146 v0 p1147
    have hn698 := ref76 p1146 v0 p1147
    rw [op_free hn693 hn694 hn695 hn696 hn697 hn698]
    have hn699 := ref77 p1146 v0 p1147
    have hn700 := ref78 p1146 v0 p1147
    rw [op_c3 p1146 v0 (node p1147 p1146) hn699 hn700]
  by_cases hm701 : c2 (node (node v0 v0) v1) (node v2 v0)
  · obtain ⟨p1169, p1170, p1171, ea702, eb703⟩ := c2_elim hm701
    have e704 := Tr.node.inj ea702
    have e705 := e704.1
    subst e705
    have e706 := (e704.2).symm
    subst e706
    have e707 := Tr.node.inj eb703
    have e708 := (e707.1).symm
    subst e708
    rw [op_c2 (node v0 v0) p1170 p1171 hm597]
    by_cases hm709 : c1 p1170 v0
    · obtain ⟨p1172, p1173, p1174, ea710, eb711⟩ := c1_elim hm709
      have e712 := (ea710).symm
      subst e712
      have e713 := eb711
      subst e713
      rw [op_c1 v0 p1173 p1174]
      have hn714 := ref79 v0 p1173 p1174 p1171
      have hn715 := ref80 v0 p1173 p1174 p1171
      have hn716 := ref81 v0 p1173 p1174 p1171
      have hn717 := ref82 v0 p1173 p1174 p1171
      have hn718 := ref83 v0 p1173 p1174 p1171
      have hn719 := ref84 v0 p1173 p1174 p1171
      rw [op_free hn714 hn715 hn716 hn717 hn718 hn719]
      have hn720 := ref85 v0 p1173 p1174 p1171
      have hn721 := ref86 v0 p1173 p1174 p1171
      have hn722 := ref87 v0 p1173 p1174 p1171
      rw [op_c4 v0 p1173 (node p1174 p1173) p1171 hn720 hn721 hn722]
    by_cases hm723 : c2 p1170 v0
    · obtain ⟨p1175, p1176, p1177, ea724, eb725⟩ := c2_elim hm723
      have e726 := (ea724).symm
      subst e726
      have e727 := eb725
      subst e727
      rw [op_c2 v0 p1176 p1177 hm709]
      have hn728 := ref88 v0 p1176 p1177 p1171
      have hn729 := ref89 v0 p1176 p1177 p1171
      have hn730 := ref90 v0 p1176 p1177 p1171
      have hn731 := ref91 v0 p1176 p1177 p1171
      have hn732 := ref92 v0 p1176 p1177 p1171
      have hn733 := ref93 v0 p1176 p1177 p1171
      rw [op_free hn728 hn729 hn730 hn731 hn732 hn733]
      have hn734 := ref94 v0 p1176 p1177 p1171
      have hn735 := ref95 v0 p1176 p1177 p1171
      have hn736 := ref96 v0 p1176 p1177 p1171
      rw [op_c4 v0 p1176 p1177 p1171 hn734 hn735 hn736]
    by_cases hm737 : c3 p1170 v0
    · obtain ⟨p1178, p1179, p1180, ea738, eb739⟩ := c3_elim hm737
      have e740 := (ea738).symm
      subst e740
      have e741 := (eb739).symm
      subst e741
      rw [op_c3 p1178 p1179 p1180 hm709 hm723]
      have hn742 := ref97 p1178 p1179 p1180 p1171
      have hn743 := ref98 p1178 p1179 p1180 p1171
      have hn744 := ref99 p1178 p1179 p1180 p1171
      have hn745 := ref100 p1178 p1179 p1180 p1171
      have hn746 := ref101 p1178 p1179 p1180 p1171
      have hn747 := ref102 p1178 p1179 p1180 p1171
      rw [op_free hn742 hn743 hn744 hn745 hn746 hn747]
      have hn748 := ref103 p1178 p1179 p1180 p1171
      have hn749 := ref104 p1178 p1179 p1180 p1171
      have hn750 := ref105 p1178 p1179 p1180 p1171
      have hn751 := ref106 p1178 p1179 p1180 p1171
      rw [op_c5 p1178 p1179 p1180 (node p1178 p1179) p1171 hn748 hn749 hn750 hn751]
    by_cases hm752 : c4 p1170 v0
    · obtain ⟨p1181, p1182, p1183, p1184, ea753, eb754⟩ := c4_elim hm752
      have e755 := (ea753).symm
      subst e755
      have e756 := (eb754).symm
      subst e756
      rw [op_c4 p1181 p1182 p1183 p1184 hm709 hm723 hm737]
      have hn757 := ref107 p1181 p1182 p1183 p1184 p1171
      have hn758 := ref108 p1181 p1182 p1183 p1184 p1171
      have hn759 := ref109 p1181 p1182 p1183 p1184 p1171
      have hn760 := ref110 p1181 p1182 p1183 p1184 p1171
      have hn761 := ref111 p1181 p1182 p1183 p1184 p1171
      have hn762 := ref112 p1181 p1182 p1183 p1184 p1171
      rw [op_free hn757 hn758 hn759 hn760 hn761 hn762]
      have hn763 := ref113 p1181 p1182 p1183 p1184 p1171
      have hn764 := ref114 p1181 p1182 p1183 p1184 p1171
      have hn765 := ref115 p1181 p1182 p1183 p1184 p1171
      have hn766 := ref116 p1181 p1182 p1183 p1184 p1171
      rw [op_c5 (node p1181 (node (node (node (node p1182 p1182) p1181) p1183) p1182)) p1181 p1184 p1182 p1171 hn763 hn764 hn765 hn766]
    by_cases hm767 : c5 p1170 v0
    · obtain ⟨p1185, p1186, p1187, p1188, p1189, ea768, eb769⟩ := c5_elim hm767
      have e770 := (ea768).symm
      subst e770
      have e771 := (eb769).symm
      subst e771
      rw [op_c5 p1185 p1186 p1187 p1188 p1189 hm709 hm723 hm737 hm752]
      have hn772 := ref117 p1185 p1186 p1187 p1188 p1189 p1171
      have hn773 := ref118 p1185 p1186 p1187 p1188 p1189 p1171
      have hn774 := ref119 p1185 p1186 p1187 p1188 p1189 p1171
      have hn775 := ref120 p1185 p1186 p1187 p1188 p1189 p1171
      have hn776 := ref121 p1185 p1186 p1187 p1188 p1189 p1171
      have hn777 := ref122 p1185 p1186 p1187 p1188 p1189 p1171
      rw [op_free hn772 hn773 hn774 hn775 hn776 hn777]
      have hn778 := ref123 p1185 p1186 p1187 p1188 p1189 p1171
      have hn779 := ref124 p1185 p1186 p1187 p1188 p1189 p1171
      have hn780 := ref125 p1185 p1186 p1187 p1188 p1189 p1171
      have hn781 := ref126 p1185 p1186 p1187 p1188 p1189 p1171
      rw [op_c5 (node (node (node (node (node p1185 p1185) (node p1186 p1186)) p1187) p1185) p1188) (node (node (node (node p1185 p1185) (node p1186 p1186)) p1187) p1185) p1189 p1186 p1171 hn778 hn779 hn780 hn781]
    by_cases hm782 : c6 p1170 v0
    · obtain ⟨p1190, p1191, p1192, ea783, eb784⟩ := c6_elim hm782
      have e785 := (ea783).symm
      subst e785
      have e786 := (eb784).symm
      subst e786
      rw [op_c6 p1190 p1191 p1192 hm709 hm723 hm737 hm752 hm767]
      have hn787 := ref127 p1190 p1191 p1192 p1171
      have hn788 := ref128 p1190 p1191 p1192 p1171
      have hn789 := ref129 p1190 p1191 p1192 p1171
      have hn790 := ref130 p1190 p1191 p1192 p1171
      have hn791 := ref131 p1190 p1191 p1192 p1171
      have hn792 := ref132 p1190 p1191 p1192 p1171
      rw [op_free hn787 hn788 hn789 hn790 hn791 hn792]
      have hn793 := ref133 p1190 p1191 p1192 p1171
      have hn794 := ref134 p1190 p1191 p1192 p1171
      have hn795 := ref135 p1190 p1191 p1192 p1171
      have hn796 := ref136 p1190 p1191 p1192 p1171
      rw [op_c5 p1190 (node (node (node (node (node p1190 p1190) (node p1190 p1190)) (node p1191 p1191)) p1190) (node p1190 p1190)) p1192 p1191 p1171 hn793 hn794 hn795 hn796]
    rw [op_free hm709 hm723 hm737 hm752 hm767 hm782]
    have hn797 := ref137 p1170 v0 p1171
    have hn798 := ref138 p1170 v0 p1171
    have hn799 := ref139 p1170 v0 p1171
    have hn800 := ref140 p1170 v0 p1171
    have hn801 := ref141 p1170 v0 p1171
    have hn802 := ref142 p1170 v0 p1171
    rw [op_free hn797 hn798 hn799 hn800 hn801 hn802]
    have hn803 := ref143 p1170 v0 p1171
    have hn804 := ref144 p1170 v0 p1171
    rw [op_c3 p1170 v0 p1171 hn803 hn804]
  have hn805 := ref237 v0 v1 v2
  have hn806 := ref238 v0 v1 v2
  have hn807 := ref239 v0 v1 v2
  have hn808 := ref240 v0 v1 v2
  rw [op_free hm597 hm701 hn805 hn806 hn807 hn808]
  have hn809 := ref241 v0 v1 v2
  have hn810 := ref242 v0 v1 v2
  have hn811 := ref243 v0 v1 v2
  have hn812 := ref244 v0 v1 v2
  have hn813 := ref245 v0 v1 v2
  have hn814 := ref246 v0 v1 v2
  rw [op_free hn809 hn810 hn811 hn812 hn813 hn814]
  have hn815 := ref247 v1 v0 v2
  have hn816 := ref248 v1 v0 v2
  have hn817 := ref249 v1 v0 v2
  have hn818 := ref250 v1 v0 v2
  have hn819 := ref251 v1 v0 v2
  have hn820 := ref252 v1 v0 v2
  rw [op_free hn815 hn816 hn817 hn818 hn819 hn820]
  rw [op_c1 v1 v0 v2]

abbrev M : Type := {t : Tr // NF t}
def mop (a b : M) : M := ⟨op a.1 b.1, op_nf a.2 b.2⟩
theorem law_M (v0 v1 v2 : M) : v0 = (mop (mop v1 (mop (mop (mop (mop v0 v0) v1) (mop v2 v0)) v0)) v1) :=
  Subtype.ext (law v0.1 v1.1 v2.1 v0.2 v1.2 v2.2)

/-- the model: an infinite magma (a copy of Nat inside) in which  x = (y*((((x*x)*y)*(z*x))*x))*y  holds -/
theorem model : ∃ (M : Type) (f : M → M → M) (e : Nat → M), (∀ i j : Nat, e i = e j → i = j) ∧
    ∀ (v0 v1 v2 : M), v0 = (f (f v1 (f (f (f (f v0 v0) v1) (f v2 v0)) v0)) v1) :=
  ⟨M, mop, fun i => ⟨leaf i, trivial⟩, fun i j h => Tr.leaf.inj (congrArg Subtype.val h), law_M⟩

end MDLab.TM10.A7d2c1e5e14

#print axioms MDLab.TM10.A7d2c1e5e14.model
