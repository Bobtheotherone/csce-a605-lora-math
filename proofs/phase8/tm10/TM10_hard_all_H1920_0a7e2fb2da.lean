/-!
# A term model for  x = ((y*((x*x)*z))*(y*(x*x)))*y  (6 rules; mode nf; the law itself)

Written by p8/leanmodel10.py from an exact completion (p8/kb9.py).  Carrier: the binary trees in normal form (no subterm is an instance of a left side);
product: the first rule whose left side the pair matches, else the node.  Core Lean 4, no imports.
-/

set_option linter.unusedVariables false

namespace MDLab.TM10.A0a7e2fb2da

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

/-- rule 1:  (node (node X0 (node (node X1 X1) X2)) (node X0 (node X1 X1))) * X0  ->  X1 -/
def c1 (a b : Tr) : Prop := a = (node (node (l (l a)) (node (node (l (l (r (l a)))) (l (l (r (l a))))) (r (r (l a))))) (node (l (l a)) (node (l (l (r (l a)))) (l (l (r (l a))))))) ∧ b = (l (l a))

instance (a b : Tr) : Decidable (c1 a b) := by unfold c1; exact inferInstance

theorem c1_elim {a b : Tr} (h : c1 a b) : ∃ X0 X1 X2, a = (node (node X0 (node (node X1 X1) X2)) (node X0 (node X1 X1))) ∧ b = X0 :=
  ⟨(l (l a)), (l (l (r (l a)))), (r (r (l a))), h.1, h.2⟩

theorem c1_intro (X0 X1 X2 : Tr) : c1 (node (node X0 (node (node X1 X1) X2)) (node X0 (node X1 X1))) X0 := by
  simp [c1, l, r]

/-- rule 2:  (node (node (node (node (node X0 X0) (node (node X1 X1) X2)) (node (node X0 X0) (node X1 X1))) (node (node X0 X0) X3)) X1) * (node (node (node X0 X0) (node (node X1 X1) X2)) (node (node X0 X0) (node X1 X1)))  ->  X0 -/
def c2 (a b : Tr) : Prop := a = (node (node (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (node (l (l (r (l (l (l a)))))) (l (l (r (l (l (l a))))))) (r (r (l (l (l a))))))) (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (l (l (r (l (l (l a)))))) (l (l (r (l (l (l a))))))))) (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (r (r (l a))))) (l (l (r (l (l (l a))))))) ∧ b = (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (node (l (l (r (l (l (l a)))))) (l (l (r (l (l (l a))))))) (r (r (l (l (l a))))))) (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (node (l (l (r (l (l (l a)))))) (l (l (r (l (l (l a)))))))))

instance (a b : Tr) : Decidable (c2 a b) := by unfold c2; exact inferInstance

theorem c2_elim {a b : Tr} (h : c2 a b) : ∃ X0 X1 X2 X3, a = (node (node (node (node (node X0 X0) (node (node X1 X1) X2)) (node (node X0 X0) (node X1 X1))) (node (node X0 X0) X3)) X1) ∧ b = (node (node (node X0 X0) (node (node X1 X1) X2)) (node (node X0 X0) (node X1 X1))) :=
  ⟨(l (l (l (l (l a))))), (l (l (r (l (l (l a)))))), (r (r (l (l (l a))))), (r (r (l a))), h.1, h.2⟩

theorem c2_intro (X0 X1 X2 X3 : Tr) : c2 (node (node (node (node (node X0 X0) (node (node X1 X1) X2)) (node (node X0 X0) (node X1 X1))) (node (node X0 X0) X3)) X1) (node (node (node X0 X0) (node (node X1 X1) X2)) (node (node X0 X0) (node X1 X1))) := by
  simp [c2, l, r]

/-- rule 3:  (node X0 (node (node X1 (node (node (node X2 X2) (node (node (node X0 X0) X3) (node X1 X1))) (node X0 X0))) (node X2 X2))) * (node X1 (node (node (node X2 X2) (node (node (node X0 X0) X3) (node X1 X1))) (node X0 X0)))  ->  X2 -/
def c3 (a b : Tr) : Prop := a = (node (l a) (node (node (l (l (r a))) (node (node (node (l (l (l (r (l (r a)))))) (l (l (l (r (l (r a))))))) (node (node (node (l a) (l a)) (r (l (r (l (r (l (r a)))))))) (node (l (l (r a))) (l (l (r a)))))) (node (l a) (l a)))) (node (l (l (l (r (l (r a)))))) (l (l (l (r (l (r a))))))))) ∧ b = (node (l (l (r a))) (node (node (node (l (l (l (r (l (r a)))))) (l (l (l (r (l (r a))))))) (node (node (node (l a) (l a)) (r (l (r (l (r (l (r a)))))))) (node (l (l (r a))) (l (l (r a)))))) (node (l a) (l a))))

instance (a b : Tr) : Decidable (c3 a b) := by unfold c3; exact inferInstance

theorem c3_elim {a b : Tr} (h : c3 a b) : ∃ X0 X1 X2 X3, a = (node X0 (node (node X1 (node (node (node X2 X2) (node (node (node X0 X0) X3) (node X1 X1))) (node X0 X0))) (node X2 X2))) ∧ b = (node X1 (node (node (node X2 X2) (node (node (node X0 X0) X3) (node X1 X1))) (node X0 X0))) :=
  ⟨(l a), (l (l (r a))), (l (l (l (r (l (r a)))))), (r (l (r (l (r (l (r a))))))), h.1, h.2⟩

theorem c3_intro (X0 X1 X2 X3 : Tr) : c3 (node X0 (node (node X1 (node (node (node X2 X2) (node (node (node X0 X0) X3) (node X1 X1))) (node X0 X0))) (node X2 X2))) (node X1 (node (node (node X2 X2) (node (node (node X0 X0) X3) (node X1 X1))) (node X0 X0))) := by
  simp [c3, l, r]

/-- rule 4:  (node X0 (node (node (node (node (node X1 X1) X2) (node (node X0 X0) X3)) (node (node (node X1 X1) X2) (node X0 X0))) (node X1 X1))) * (node (node (node (node X1 X1) X2) (node (node X0 X0) X3)) (node (node (node X1 X1) X2) (node X0 X0)))  ->  X1 -/
def c4 (a b : Tr) : Prop := a = (node (l a) (node (node (node (node (node (l (l (l (l (l (r a)))))) (l (l (l (l (l (r a))))))) (r (l (l (l (r a)))))) (node (node (l a) (l a)) (r (r (l (l (r a))))))) (node (node (node (l (l (l (l (l (r a)))))) (l (l (l (l (l (r a))))))) (r (l (l (l (r a)))))) (node (l a) (l a)))) (node (l (l (l (l (l (r a)))))) (l (l (l (l (l (r a))))))))) ∧ b = (node (node (node (node (l (l (l (l (l (r a)))))) (l (l (l (l (l (r a))))))) (r (l (l (l (r a)))))) (node (node (l a) (l a)) (r (r (l (l (r a))))))) (node (node (node (l (l (l (l (l (r a)))))) (l (l (l (l (l (r a))))))) (r (l (l (l (r a)))))) (node (l a) (l a))))

instance (a b : Tr) : Decidable (c4 a b) := by unfold c4; exact inferInstance

theorem c4_elim {a b : Tr} (h : c4 a b) : ∃ X0 X1 X2 X3, a = (node X0 (node (node (node (node (node X1 X1) X2) (node (node X0 X0) X3)) (node (node (node X1 X1) X2) (node X0 X0))) (node X1 X1))) ∧ b = (node (node (node (node X1 X1) X2) (node (node X0 X0) X3)) (node (node (node X1 X1) X2) (node X0 X0))) :=
  ⟨(l a), (l (l (l (l (l (r a)))))), (r (l (l (l (r a))))), (r (r (l (l (r a))))), h.1, h.2⟩

theorem c4_intro (X0 X1 X2 X3 : Tr) : c4 (node X0 (node (node (node (node (node X1 X1) X2) (node (node X0 X0) X3)) (node (node (node X1 X1) X2) (node X0 X0))) (node X1 X1))) (node (node (node (node X1 X1) X2) (node (node X0 X0) X3)) (node (node (node X1 X1) X2) (node X0 X0))) := by
  simp [c4, l, r]

/-- rule 5:  (node (node (node X0 X0) (node X0 X0)) (node (node (node X0 X0) (node (node (node X1 X1) X0) (node (node (node X0 X0) (node X0 X0)) (node (node X0 X0) (node X0 X0))))) (node X1 X1))) * (node (node X0 X0) (node (node (node X1 X1) X0) (node (node (node X0 X0) (node X0 X0)) (node (node X0 X0) (node X0 X0)))))  ->  X1 -/
def c5 (a b : Tr) : Prop := a = (node (node (node (l (l (l a))) (l (l (l a)))) (node (l (l (l a))) (l (l (l a))))) (node (node (node (l (l (l a))) (l (l (l a)))) (node (node (node (l (l (l (r (l (r a)))))) (l (l (l (r (l (r a))))))) (l (l (l a)))) (node (node (node (l (l (l a))) (l (l (l a)))) (node (l (l (l a))) (l (l (l a))))) (node (node (l (l (l a))) (l (l (l a)))) (node (l (l (l a))) (l (l (l a)))))))) (node (l (l (l (r (l (r a)))))) (l (l (l (r (l (r a))))))))) ∧ b = (node (node (l (l (l a))) (l (l (l a)))) (node (node (node (l (l (l (r (l (r a)))))) (l (l (l (r (l (r a))))))) (l (l (l a)))) (node (node (node (l (l (l a))) (l (l (l a)))) (node (l (l (l a))) (l (l (l a))))) (node (node (l (l (l a))) (l (l (l a)))) (node (l (l (l a))) (l (l (l a))))))))

instance (a b : Tr) : Decidable (c5 a b) := by unfold c5; exact inferInstance

theorem c5_elim {a b : Tr} (h : c5 a b) : ∃ X0 X1, a = (node (node (node X0 X0) (node X0 X0)) (node (node (node X0 X0) (node (node (node X1 X1) X0) (node (node (node X0 X0) (node X0 X0)) (node (node X0 X0) (node X0 X0))))) (node X1 X1))) ∧ b = (node (node X0 X0) (node (node (node X1 X1) X0) (node (node (node X0 X0) (node X0 X0)) (node (node X0 X0) (node X0 X0))))) :=
  ⟨(l (l (l a))), (l (l (l (r (l (r a)))))), h.1, h.2⟩

theorem c5_intro (X0 X1 : Tr) : c5 (node (node (node X0 X0) (node X0 X0)) (node (node (node X0 X0) (node (node (node X1 X1) X0) (node (node (node X0 X0) (node X0 X0)) (node (node X0 X0) (node X0 X0))))) (node X1 X1))) (node (node X0 X0) (node (node (node X1 X1) X0) (node (node (node X0 X0) (node X0 X0)) (node (node X0 X0) (node X0 X0))))) := by
  simp [c5, l, r]

/-- rule 6:  (node (node X0 X0) (node (node (node (node (node (node (node X0 X0) (node X0 X0)) (node (node X0 X0) (node X0 X0))) (node (node (node X0 X0) (node X0 X0)) (node X0 X0))) (node (node (node X0 X0) (node X0 X0)) X1)) X0) (node (node (node X0 X0) (node X0 X0)) (node (node X0 X0) (node X0 X0))))) * (node (node (node (node (node (node X0 X0) (node X0 X0)) (node (node X0 X0) (node X0 X0))) (node (node (node X0 X0) (node X0 X0)) (node X0 X0))) (node (node (node X0 X0) (node X0 X0)) X1)) X0)  ->  (node (node X0 X0) (node X0 X0)) -/
def c6 (a b : Tr) : Prop := a = (node (node (l (l a)) (l (l a))) (node (node (node (node (node (node (node (l (l a)) (l (l a))) (node (l (l a)) (l (l a)))) (node (node (l (l a)) (l (l a))) (node (l (l a)) (l (l a))))) (node (node (node (l (l a)) (l (l a))) (node (l (l a)) (l (l a)))) (node (l (l a)) (l (l a))))) (node (node (node (l (l a)) (l (l a))) (node (l (l a)) (l (l a)))) (r (r (l (l (r a))))))) (l (l a))) (node (node (node (l (l a)) (l (l a))) (node (l (l a)) (l (l a)))) (node (node (l (l a)) (l (l a))) (node (l (l a)) (l (l a))))))) ∧ b = (node (node (node (node (node (node (l (l a)) (l (l a))) (node (l (l a)) (l (l a)))) (node (node (l (l a)) (l (l a))) (node (l (l a)) (l (l a))))) (node (node (node (l (l a)) (l (l a))) (node (l (l a)) (l (l a)))) (node (l (l a)) (l (l a))))) (node (node (node (l (l a)) (l (l a))) (node (l (l a)) (l (l a)))) (r (r (l (l (r a))))))) (l (l a)))

instance (a b : Tr) : Decidable (c6 a b) := by unfold c6; exact inferInstance

theorem c6_elim {a b : Tr} (h : c6 a b) : ∃ X0 X1, a = (node (node X0 X0) (node (node (node (node (node (node (node X0 X0) (node X0 X0)) (node (node X0 X0) (node X0 X0))) (node (node (node X0 X0) (node X0 X0)) (node X0 X0))) (node (node (node X0 X0) (node X0 X0)) X1)) X0) (node (node (node X0 X0) (node X0 X0)) (node (node X0 X0) (node X0 X0))))) ∧ b = (node (node (node (node (node (node X0 X0) (node X0 X0)) (node (node X0 X0) (node X0 X0))) (node (node (node X0 X0) (node X0 X0)) (node X0 X0))) (node (node (node X0 X0) (node X0 X0)) X1)) X0) :=
  ⟨(l (l a)), (r (r (l (l (r a))))), h.1, h.2⟩

theorem c6_intro (X0 X1 : Tr) : c6 (node (node X0 X0) (node (node (node (node (node (node (node X0 X0) (node X0 X0)) (node (node X0 X0) (node X0 X0))) (node (node (node X0 X0) (node X0 X0)) (node X0 X0))) (node (node (node X0 X0) (node X0 X0)) X1)) X0) (node (node (node X0 X0) (node X0 X0)) (node (node X0 X0) (node X0 X0))))) (node (node (node (node (node (node X0 X0) (node X0 X0)) (node (node X0 X0) (node X0 X0))) (node (node (node X0 X0) (node X0 X0)) (node X0 X0))) (node (node (node X0 X0) (node X0 X0)) X1)) X0) := by
  simp [c6, l, r]

def op (a b : Tr) : Tr := if c1 a b then (l (l (r (l a)))) else if c2 a b then (l (l (l (l (l a))))) else if c3 a b then (l (l (l (r (l (r a)))))) else if c4 a b then (l (l (l (l (l (r a)))))) else if c5 a b then (l (l (l (r (l (r a)))))) else if c6 a b then (node (node (l (l a)) (l (l a))) (node (l (l a)) (l (l a)))) else node a b

theorem op_free {a b : Tr} (h1 : ¬ c1 a b) (h2 : ¬ c2 a b) (h3 : ¬ c3 a b) (h4 : ¬ c4 a b) (h5 : ¬ c5 a b) (h6 : ¬ c6 a b) : op a b = node a b := by
  rw [op, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_right h5, ite_eq_right h6]

theorem op_c1 (X0 X1 X2 : Tr)  : op (node (node X0 (node (node X1 X1) X2)) (node X0 (node X1 X1))) X0 = X1 := by
  rw [op, if_pos (c1_intro X0 X1 X2)] <;> rfl

theorem op_c2 (X0 X1 X2 X3 : Tr) (h1 : ¬ c1 (node (node (node (node (node X0 X0) (node (node X1 X1) X2)) (node (node X0 X0) (node X1 X1))) (node (node X0 X0) X3)) X1) (node (node (node X0 X0) (node (node X1 X1) X2)) (node (node X0 X0) (node X1 X1)))) : op (node (node (node (node (node X0 X0) (node (node X1 X1) X2)) (node (node X0 X0) (node X1 X1))) (node (node X0 X0) X3)) X1) (node (node (node X0 X0) (node (node X1 X1) X2)) (node (node X0 X0) (node X1 X1))) = X0 := by
  rw [op, ite_eq_right h1, if_pos (c2_intro X0 X1 X2 X3)] <;> rfl

theorem op_c3 (X0 X1 X2 X3 : Tr) (h1 : ¬ c1 (node X0 (node (node X1 (node (node (node X2 X2) (node (node (node X0 X0) X3) (node X1 X1))) (node X0 X0))) (node X2 X2))) (node X1 (node (node (node X2 X2) (node (node (node X0 X0) X3) (node X1 X1))) (node X0 X0)))) (h2 : ¬ c2 (node X0 (node (node X1 (node (node (node X2 X2) (node (node (node X0 X0) X3) (node X1 X1))) (node X0 X0))) (node X2 X2))) (node X1 (node (node (node X2 X2) (node (node (node X0 X0) X3) (node X1 X1))) (node X0 X0)))) : op (node X0 (node (node X1 (node (node (node X2 X2) (node (node (node X0 X0) X3) (node X1 X1))) (node X0 X0))) (node X2 X2))) (node X1 (node (node (node X2 X2) (node (node (node X0 X0) X3) (node X1 X1))) (node X0 X0))) = X2 := by
  rw [op, ite_eq_right h1, ite_eq_right h2, if_pos (c3_intro X0 X1 X2 X3)] <;> rfl

theorem op_c4 (X0 X1 X2 X3 : Tr) (h1 : ¬ c1 (node X0 (node (node (node (node (node X1 X1) X2) (node (node X0 X0) X3)) (node (node (node X1 X1) X2) (node X0 X0))) (node X1 X1))) (node (node (node (node X1 X1) X2) (node (node X0 X0) X3)) (node (node (node X1 X1) X2) (node X0 X0)))) (h2 : ¬ c2 (node X0 (node (node (node (node (node X1 X1) X2) (node (node X0 X0) X3)) (node (node (node X1 X1) X2) (node X0 X0))) (node X1 X1))) (node (node (node (node X1 X1) X2) (node (node X0 X0) X3)) (node (node (node X1 X1) X2) (node X0 X0)))) (h3 : ¬ c3 (node X0 (node (node (node (node (node X1 X1) X2) (node (node X0 X0) X3)) (node (node (node X1 X1) X2) (node X0 X0))) (node X1 X1))) (node (node (node (node X1 X1) X2) (node (node X0 X0) X3)) (node (node (node X1 X1) X2) (node X0 X0)))) : op (node X0 (node (node (node (node (node X1 X1) X2) (node (node X0 X0) X3)) (node (node (node X1 X1) X2) (node X0 X0))) (node X1 X1))) (node (node (node (node X1 X1) X2) (node (node X0 X0) X3)) (node (node (node X1 X1) X2) (node X0 X0))) = X1 := by
  rw [op, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, if_pos (c4_intro X0 X1 X2 X3)] <;> rfl

theorem op_c5 (X0 X1 : Tr) (h1 : ¬ c1 (node (node (node X0 X0) (node X0 X0)) (node (node (node X0 X0) (node (node (node X1 X1) X0) (node (node (node X0 X0) (node X0 X0)) (node (node X0 X0) (node X0 X0))))) (node X1 X1))) (node (node X0 X0) (node (node (node X1 X1) X0) (node (node (node X0 X0) (node X0 X0)) (node (node X0 X0) (node X0 X0)))))) (h2 : ¬ c2 (node (node (node X0 X0) (node X0 X0)) (node (node (node X0 X0) (node (node (node X1 X1) X0) (node (node (node X0 X0) (node X0 X0)) (node (node X0 X0) (node X0 X0))))) (node X1 X1))) (node (node X0 X0) (node (node (node X1 X1) X0) (node (node (node X0 X0) (node X0 X0)) (node (node X0 X0) (node X0 X0)))))) (h3 : ¬ c3 (node (node (node X0 X0) (node X0 X0)) (node (node (node X0 X0) (node (node (node X1 X1) X0) (node (node (node X0 X0) (node X0 X0)) (node (node X0 X0) (node X0 X0))))) (node X1 X1))) (node (node X0 X0) (node (node (node X1 X1) X0) (node (node (node X0 X0) (node X0 X0)) (node (node X0 X0) (node X0 X0)))))) (h4 : ¬ c4 (node (node (node X0 X0) (node X0 X0)) (node (node (node X0 X0) (node (node (node X1 X1) X0) (node (node (node X0 X0) (node X0 X0)) (node (node X0 X0) (node X0 X0))))) (node X1 X1))) (node (node X0 X0) (node (node (node X1 X1) X0) (node (node (node X0 X0) (node X0 X0)) (node (node X0 X0) (node X0 X0)))))) : op (node (node (node X0 X0) (node X0 X0)) (node (node (node X0 X0) (node (node (node X1 X1) X0) (node (node (node X0 X0) (node X0 X0)) (node (node X0 X0) (node X0 X0))))) (node X1 X1))) (node (node X0 X0) (node (node (node X1 X1) X0) (node (node (node X0 X0) (node X0 X0)) (node (node X0 X0) (node X0 X0))))) = X1 := by
  rw [op, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, if_pos (c5_intro X0 X1)] <;> rfl

theorem op_c6 (X0 X1 : Tr) (h1 : ¬ c1 (node (node X0 X0) (node (node (node (node (node (node (node X0 X0) (node X0 X0)) (node (node X0 X0) (node X0 X0))) (node (node (node X0 X0) (node X0 X0)) (node X0 X0))) (node (node (node X0 X0) (node X0 X0)) X1)) X0) (node (node (node X0 X0) (node X0 X0)) (node (node X0 X0) (node X0 X0))))) (node (node (node (node (node (node X0 X0) (node X0 X0)) (node (node X0 X0) (node X0 X0))) (node (node (node X0 X0) (node X0 X0)) (node X0 X0))) (node (node (node X0 X0) (node X0 X0)) X1)) X0)) (h2 : ¬ c2 (node (node X0 X0) (node (node (node (node (node (node (node X0 X0) (node X0 X0)) (node (node X0 X0) (node X0 X0))) (node (node (node X0 X0) (node X0 X0)) (node X0 X0))) (node (node (node X0 X0) (node X0 X0)) X1)) X0) (node (node (node X0 X0) (node X0 X0)) (node (node X0 X0) (node X0 X0))))) (node (node (node (node (node (node X0 X0) (node X0 X0)) (node (node X0 X0) (node X0 X0))) (node (node (node X0 X0) (node X0 X0)) (node X0 X0))) (node (node (node X0 X0) (node X0 X0)) X1)) X0)) (h3 : ¬ c3 (node (node X0 X0) (node (node (node (node (node (node (node X0 X0) (node X0 X0)) (node (node X0 X0) (node X0 X0))) (node (node (node X0 X0) (node X0 X0)) (node X0 X0))) (node (node (node X0 X0) (node X0 X0)) X1)) X0) (node (node (node X0 X0) (node X0 X0)) (node (node X0 X0) (node X0 X0))))) (node (node (node (node (node (node X0 X0) (node X0 X0)) (node (node X0 X0) (node X0 X0))) (node (node (node X0 X0) (node X0 X0)) (node X0 X0))) (node (node (node X0 X0) (node X0 X0)) X1)) X0)) (h4 : ¬ c4 (node (node X0 X0) (node (node (node (node (node (node (node X0 X0) (node X0 X0)) (node (node X0 X0) (node X0 X0))) (node (node (node X0 X0) (node X0 X0)) (node X0 X0))) (node (node (node X0 X0) (node X0 X0)) X1)) X0) (node (node (node X0 X0) (node X0 X0)) (node (node X0 X0) (node X0 X0))))) (node (node (node (node (node (node X0 X0) (node X0 X0)) (node (node X0 X0) (node X0 X0))) (node (node (node X0 X0) (node X0 X0)) (node X0 X0))) (node (node (node X0 X0) (node X0 X0)) X1)) X0)) (h5 : ¬ c5 (node (node X0 X0) (node (node (node (node (node (node (node X0 X0) (node X0 X0)) (node (node X0 X0) (node X0 X0))) (node (node (node X0 X0) (node X0 X0)) (node X0 X0))) (node (node (node X0 X0) (node X0 X0)) X1)) X0) (node (node (node X0 X0) (node X0 X0)) (node (node X0 X0) (node X0 X0))))) (node (node (node (node (node (node X0 X0) (node X0 X0)) (node (node X0 X0) (node X0 X0))) (node (node (node X0 X0) (node X0 X0)) (node X0 X0))) (node (node (node X0 X0) (node X0 X0)) X1)) X0)) : op (node (node X0 X0) (node (node (node (node (node (node (node X0 X0) (node X0 X0)) (node (node X0 X0) (node X0 X0))) (node (node (node X0 X0) (node X0 X0)) (node X0 X0))) (node (node (node X0 X0) (node X0 X0)) X1)) X0) (node (node (node X0 X0) (node X0 X0)) (node (node X0 X0) (node X0 X0))))) (node (node (node (node (node (node X0 X0) (node X0 X0)) (node (node X0 X0) (node X0 X0))) (node (node (node X0 X0) (node X0 X0)) (node X0 X0))) (node (node (node X0 X0) (node X0 X0)) X1)) X0) = (node (node X0 X0) (node X0 X0)) := by
  rw [op, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_right h5, if_pos (c6_intro X0 X1)] <;> rfl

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
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref2 (v0 : Tr) : ¬ c2 v0 v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref3 (v0 : Tr) : ¬ c3 v0 v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := (e5.1).symm
  subst e6
  have e7 := Tr.node.inj e5.2
  have e8 := Tr.node.inj e7.1
  have e9 := Tr.node.inj e8.1
  exact absurd (congrArg sz e9.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref4 (v0 : Tr) : ¬ c4 v0 v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.l _ _)))))

theorem ref5 (v0 : Tr) : ¬ c5 v0 v0 := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c5_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  exact absurd (congrArg sz e3.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref6 (v0 : Tr) : ¬ c6 v0 v0 := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c6_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref7 (v0 v1 : Tr) : ¬ c1 (node v0 v0) v1 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref8 (v0 v1 : Tr) : ¬ c2 (node v0 v0) v1 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _)))))))

theorem ref9 (v0 v1 : Tr) : ¬ c3 (node v0 v0) v1 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _)))))))))

theorem ref10 (v0 v1 : Tr) : ¬ c4 (node v0 v0) v1 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _)))))))

theorem ref11 (v0 v1 : Tr) : ¬ c5 (node v0 v0) v1 := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref12 (v0 v1 : Tr) : ¬ c6 (node v0 v0) v1 := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c6_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))

theorem ref13 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node (node v0 v0) v1) (node v2 v2))) (node v0 v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  have e7 := e4.2
  subst e7
  have e8 := Tr.node.inj eb
  exact absurd (congrArg sz e8.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref14 (v0 v1 v2 v3 : Tr) : ¬ c2 (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node (node v0 v0) v1) (node v2 v2))) (node v0 v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := (e4.1).symm
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := (e6.1).symm
  subst e7
  have e8 := e6.2
  subst e8
  have e9 := (e3.2).symm
  subst e9
  have e10 := Tr.node.inj e2.2
  have e11 := Tr.node.inj e10.1
  have e12 := (e11.1).symm
  subst e12
  have e13 := e10.2
  subst e13
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref15 (v0 v1 v2 v3 : Tr) : ¬ c3 (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node (node v0 v0) v1) (node v2 v2))) (node v0 v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  have e5 := e4.1
  subst e5
  exact absurd (congrArg sz e4.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.r _ _)))))))))

theorem ref16 (v0 v1 v2 v3 : Tr) : ¬ c4 (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node (node v0 v0) v1) (node v2 v2))) (node v0 v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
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
  exact absurd (congrArg sz e8.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref17 (v0 v1 v2 v3 : Tr) : ¬ c5 (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node (node v0 v0) v1) (node v2 v2))) (node v0 v0) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := e3.1
  subst e4
  have e5 := (e3.2).symm
  subst e5
  have e6 := Tr.node.inj e2.2
  have e7 := Tr.node.inj e6.1
  have e8 := (e7.1).symm
  subst e8
  have e9 := (e6.2).symm
  subst e9
  have e10 := Tr.node.inj e1.2
  have e11 := Tr.node.inj e10.1
  have e12 := Tr.node.inj e11.1
  exact absurd (congrArg sz e12.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref18 (v0 v1 v2 v3 : Tr) : ¬ c6 (node (node (node (node v0 v0) v1) (node (node v2 v2) v3)) (node (node (node v0 v0) v1) (node v2 v2))) (node v0 v0) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c6_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := (e5.1).symm
  subst e6
  have e7 := (e4.2).symm
  subst e7
  have e8 := Tr.node.inj e1.2
  have e9 := Tr.node.inj e8.1
  have e10 := Tr.node.inj e9.1
  exact absurd (congrArg sz e10.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))

theorem ref19 (v0 v1 v2 v3 : Tr) : ¬ c1 v0 (node (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node (node v1 v1) v2) (node v0 v0))) (node v1 v1)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := (ea).symm
  subst e1
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))))

theorem ref20 (v0 v1 v2 v3 : Tr) : ¬ c2 v0 (node (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node (node v1 v1) v2) (node v0 v0))) (node v1 v1)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := Tr.node.inj e6.1
  exact absurd (congrArg sz e7.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))))

theorem ref21 (v0 v1 v2 v3 : Tr) : ¬ c3 v0 (node (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node (node v1 v1) v2) (node v0 v0))) (node v1 v1)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _)))))))))

theorem ref22 (v0 v1 v2 v3 : Tr) : ¬ c4 v0 (node (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node (node v1 v1) v2) (node v0 v0))) (node v1 v1)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  have e7 := (e5.2).symm
  subst e7
  exact absurd (congrArg sz e4.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.r _ _)))))))))

theorem ref23 (v0 v1 v2 v3 : Tr) : ¬ c5 v0 (node (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node (node v1 v1) v2) (node v0 v0))) (node v1 v1)) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c5_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  exact absurd (congrArg sz e3.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))

theorem ref24 (v0 v1 v2 v3 : Tr) : ¬ c6 v0 (node (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node (node v1 v1) v2) (node v0 v0))) (node v1 v1)) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c6_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := (e6.1).symm
  subst e7
  have e8 := (e5.2).symm
  subst e8
  have e9 := Tr.node.inj e4.2
  have e10 := Tr.node.inj e9.1
  have e11 := Tr.node.inj e10.1
  exact absurd (congrArg sz e11.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref25 (v0 v1 v2 v3 : Tr) : ¬ c1 (node v0 (node (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node (node v1 v1) v2) (node v0 v0))) (node v1 v1))) (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node (node v1 v1) v2) (node v0 v0))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref26 (v0 v1 v2 v3 : Tr) : ¬ c2 (node v0 (node (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node (node v1 v1) v2) (node v0 v0))) (node v1 v1))) (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node (node v1 v1) v2) (node v0 v0))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _))))))))))))

theorem ref27 (v0 v1 v2 v3 : Tr) : ¬ c3 (node v0 (node (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node (node v1 v1) v2) (node v0 v0))) (node v1 v1))) (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node (node v1 v1) v2) (node v0 v0))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := Tr.node.inj e6.1
  have e8 := Tr.node.inj e7.1
  have e9 := e8.1
  subst e9
  exact absurd (congrArg sz e7.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.r _ _))))))

theorem ref28 (v0 v1 : Tr) : ¬ c1 (node (node (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) v1)) v0) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  have e7 := e4.2
  subst e7
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref29 (v0 v1 : Tr) : ¬ c2 (node (node (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) v1)) v0) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  have e7 := Tr.node.inj e4.2
  have e8 := Tr.node.inj e7.1
  have e9 := e8.1
  subst e9
  have e10 := e7.2
  subst e10
  have e11 := Tr.node.inj e2.2
  have e12 := e11.2
  subst e12
  have e13 := Tr.node.inj eb
  have e14 := Tr.node.inj e13.1
  have e15 := Tr.node.inj e14.1
  exact absurd (congrArg sz e15.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref30 (v0 v1 : Tr) : ¬ c3 (node (node (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) v1)) v0) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))))))))

theorem ref31 (v0 v1 : Tr) : ¬ c4 (node (node (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) v1)) v0) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))))))

theorem ref32 (v0 v1 : Tr) : ¬ c5 (node (node (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) v1)) v0) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := e3.1
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := Tr.node.inj e5.2
  exact absurd (congrArg sz e6.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref33 (v0 v1 : Tr) : ¬ c6 (node (node (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) v1)) v0) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c6_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  exact absurd (congrArg sz e6.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref34 (v0 v1 : Tr) : ¬ c1 (node v0 v0) (node (node (node (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) v1)) v0) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref35 (v0 v1 : Tr) : ¬ c2 (node v0 v0) (node (node (node (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) v1)) v0) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _)))))))

theorem ref36 (v0 v1 : Tr) : ¬ c3 (node v0 v0) (node (node (node (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) v1)) v0) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _)))))))))

theorem ref37 (v0 v1 : Tr) : ¬ c4 (node v0 v0) (node (node (node (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) v1)) v0) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _)))))))

theorem ref38 (v0 v1 : Tr) : ¬ c5 (node v0 v0) (node (node (node (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) v1)) v0) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref39 (v0 v1 : Tr) : ¬ c6 (node v0 v0) (node (node (node (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) v1)) v0) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0)))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c6_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))

theorem ref40 (v0 v1 : Tr) : ¬ c1 (node (node v0 v0) (node (node (node (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) v1)) v0) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))))) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) v1)) v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := (e2.2).symm
  subst e4
  have e5 := Tr.node.inj e1.2
  have e6 := Tr.node.inj e5.1
  have e7 := Tr.node.inj e6.1
  exact absurd (congrArg sz e7.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))

theorem ref41 (v0 v1 : Tr) : ¬ c2 (node (node v0 v0) (node (node (node (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) v1)) v0) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))))) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) v1)) v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  exact absurd (congrArg sz e5.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref42 (v0 v1 : Tr) : ¬ c3 (node (node v0 v0) (node (node (node (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) v1)) v0) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))))) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) v1)) v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  have e5 := e4.1
  subst e5
  exact absurd (congrArg sz e4.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))

theorem ref43 (v0 v1 : Tr) : ¬ c4 (node (node v0 v0) (node (node (node (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) v1)) v0) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))))) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) v1)) v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := Tr.node.inj e6.1
  have e8 := e7.1
  subst e8
  have e9 := e6.2
  subst e9
  have e10 := Tr.node.inj e5.2
  have e11 := e10.2
  subst e11
  exact absurd (congrArg sz e4.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref44 (v0 v1 : Tr) : ¬ c5 (node (node v0 v0) (node (node (node (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) v1)) v0) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))))) (node (node (node (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) (node v0 v0))) (node (node (node v0 v0) (node v0 v0)) v1)) v0) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e1.2
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  exact absurd (congrArg sz e6.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref45 (v0 v1 v2 v3 : Tr) : ¬ c1 (node v0 (node (node (node v1 v1) (node (node (node v2 v2) (node (node (node v0 v0) v3) (node (node v1 v1) (node v1 v1)))) (node v0 v0))) (node v2 v2))) (node v1 v1) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))))

theorem ref46 (v0 v1 v2 v3 : Tr) : ¬ c2 (node v0 (node (node (node v1 v1) (node (node (node v2 v2) (node (node (node v0 v0) v3) (node (node v1 v1) (node v1 v1)))) (node v0 v0))) (node v2 v2))) (node v1 v1) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _))))))))))))))

theorem ref47 (v0 v1 v2 v3 : Tr) : ¬ c3 (node v0 (node (node (node v1 v1) (node (node (node v2 v2) (node (node (node v0 v0) v3) (node (node v1 v1) (node v1 v1)))) (node v0 v0))) (node v2 v2))) (node v1 v1) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := Tr.node.inj e6.1
  have e8 := Tr.node.inj e7.1
  have e9 := e8.1
  subst e9
  have e10 := Tr.node.inj e7.2
  have e11 := Tr.node.inj e10.1
  have e12 := e11.2
  subst e12
  have e13 := Tr.node.inj eb
  exact absurd (congrArg sz e13.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref48 (v0 v1 v2 v3 : Tr) : ¬ c4 (node v0 (node (node (node v1 v1) (node (node (node v2 v2) (node (node (node v0 v0) v3) (node (node v1 v1) (node v1 v1)))) (node v0 v0))) (node v2 v2))) (node v1 v1) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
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
  have e9 := (e8.1).symm
  subst e9
  have e10 := e7.2
  subst e10
  have e11 := Tr.node.inj e4.2
  have e12 := Tr.node.inj e11.1
  have e13 := Tr.node.inj e12.1
  have e14 := (e13.1).symm
  subst e14
  exact absurd (congrArg sz e12.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.r _ _))))))

theorem ref49 (v0 v1 v2 v3 : Tr) : ¬ c5 (node v0 (node (node (node v1 v1) (node (node (node v2 v2) (node (node (node v0 v0) v3) (node (node v1 v1) (node v1 v1)))) (node v0 v0))) (node v2 v2))) (node v1 v1) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  have e7 := Tr.node.inj e4.2
  have e8 := Tr.node.inj e7.1
  have e9 := Tr.node.inj e8.1
  have e10 := e9.1
  subst e10
  exact absurd (congrArg sz e8.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref50 (v0 v1 v2 v3 : Tr) : ¬ c6 (node v0 (node (node (node v1 v1) (node (node (node v2 v2) (node (node (node v0 v0) v3) (node (node v1 v1) (node v1 v1)))) (node v0 v0))) (node v2 v2))) (node v1 v1) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c6_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := (e5.1).symm
  subst e6
  have e7 := Tr.node.inj e5.2
  have e8 := Tr.node.inj e7.1
  have e9 := Tr.node.inj e8.1
  exact absurd (congrArg sz e9.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref51 (v0 v1 v2 v3 : Tr) : ¬ c1 v0 (node (node v1 (node (node (node v2 v2) (node (node (node v0 v0) (node (node (node v1 v1) v3) (node (node v2 v2) (node v2 v2)))) (node v1 v1))) (node v0 v0))) (node v2 v2)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := (ea).symm
  subst e1
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))))))

theorem ref52 (v0 v1 v2 v3 : Tr) : ¬ c2 v0 (node (node v1 (node (node (node v2 v2) (node (node (node v0 v0) (node (node (node v1 v1) v3) (node (node v2 v2) (node v2 v2)))) (node v1 v1))) (node v0 v0))) (node v2 v2)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := (e3.1).symm
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := Tr.node.inj e5.1
  have e7 := e6.1
  subst e7
  have e8 := Tr.node.inj e6.2
  exact absurd (congrArg sz e8.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _)))))))))))

theorem ref53 (v0 v1 v2 v3 : Tr) : ¬ c3 v0 (node (node v1 (node (node (node v2 v2) (node (node (node v0 v0) (node (node (node v1 v1) v3) (node (node v2 v2) (node v2 v2)))) (node v1 v1))) (node v0 v0))) (node v2 v2)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _)))))))))))

theorem ref54 (v0 v1 v2 v3 : Tr) : ¬ c4 v0 (node (node v1 (node (node (node v2 v2) (node (node (node v0 v0) (node (node (node v1 v1) v3) (node (node v2 v2) (node v2 v2)))) (node v1 v1))) (node v0 v0))) (node v2 v2)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := (e3.1).symm
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := Tr.node.inj e5.1
  have e7 := e6.1
  subst e7
  have e8 := Tr.node.inj e6.2
  exact absurd (congrArg sz e8.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref55 (v0 v1 v2 v3 : Tr) : ¬ c5 v0 (node (node v1 (node (node (node v2 v2) (node (node (node v0 v0) (node (node (node v1 v1) v3) (node (node v2 v2) (node v2 v2)))) (node v1 v1))) (node v0 v0))) (node v2 v2)) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c5_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := e3.1
  subst e4
  exact absurd (congrArg sz e3.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))))

theorem ref56 (v0 v1 v2 v3 : Tr) : ¬ c6 v0 (node (node v1 (node (node (node v2 v2) (node (node (node v0 v0) (node (node (node v1 v1) v3) (node (node v2 v2) (node v2 v2)))) (node v1 v1))) (node v0 v0))) (node v2 v2)) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c6_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := (e3.1).symm
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := Tr.node.inj e5.1
  have e7 := Tr.node.inj e6.1
  have e8 := e7.1
  subst e8
  have e9 := Tr.node.inj e6.2
  exact absurd (congrArg sz e9.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref57 (v0 v1 v2 v3 : Tr) : ¬ c1 (node v0 (node (node v1 (node (node (node v2 v2) (node (node (node v0 v0) (node (node (node v1 v1) v3) (node (node v2 v2) (node v2 v2)))) (node v1 v1))) (node v0 v0))) (node v2 v2))) (node v1 (node (node (node v2 v2) (node (node (node v0 v0) (node (node (node v1 v1) v3) (node (node v2 v2) (node v2 v2)))) (node v1 v1))) (node v0 v0))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))))

theorem ref58 (v0 v1 v2 v3 : Tr) : ¬ c2 (node v0 (node (node v1 (node (node (node v2 v2) (node (node (node v0 v0) (node (node (node v1 v1) v3) (node (node v2 v2) (node v2 v2)))) (node v1 v1))) (node v0 v0))) (node v2 v2))) (node v1 (node (node (node v2 v2) (node (node (node v0 v0) (node (node (node v1 v1) v3) (node (node v2 v2) (node v2 v2)))) (node v1 v1))) (node v0 v0))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _))))))))))))))

theorem ref59 (v0 v1 : Tr) : ¬ c1 (node v0 (node (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node (node v0 v0) v1) (node v0 v0))) (node v0 v0))) (node (node (node v0 v0) v1) (node (node v0 v0) v1)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref60 (v0 v1 : Tr) : ¬ c2 (node v0 (node (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node (node v0 v0) v1) (node v0 v0))) (node v0 v0))) (node (node (node v0 v0) v1) (node (node v0 v0) v1)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _))))))))))))

theorem ref61 (v0 v1 : Tr) : ¬ c3 (node v0 (node (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node (node v0 v0) v1) (node v0 v0))) (node v0 v0))) (node (node (node v0 v0) v1) (node (node v0 v0) v1)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := Tr.node.inj e6.1
  have e8 := Tr.node.inj e7.1
  have e9 := e8.1
  subst e9
  exact absurd (congrArg sz e7.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.r _ _))))))

theorem ref62 (v0 v1 : Tr) : ¬ c4 (node v0 (node (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node (node v0 v0) v1) (node v0 v0))) (node v0 v0))) (node (node (node v0 v0) v1) (node (node v0 v0) v1)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := Tr.node.inj e6.1
  have e8 := e7.1
  subst e8
  have e9 := e6.2
  subst e9
  have e10 := Tr.node.inj e5.2
  have e11 := e10.2
  subst e11
  have e12 := Tr.node.inj eb
  have e13 := Tr.node.inj e12.1
  have e14 := Tr.node.inj e13.1
  exact absurd (congrArg sz e14.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref63 (v0 v1 : Tr) : ¬ c5 (node v0 (node (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node (node v0 v0) v1) (node v0 v0))) (node v0 v0))) (node (node (node v0 v0) v1) (node (node v0 v0) v1)) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  exact absurd (congrArg sz e5.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref64 (v0 v1 : Tr) : ¬ c6 (node v0 (node (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node (node v0 v0) v1) (node v0 v0))) (node v0 v0))) (node (node (node v0 v0) v1) (node (node v0 v0) v1)) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c6_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := Tr.node.inj e6.1
  have e8 := Tr.node.inj e7.1
  exact absurd (congrArg sz e8.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref65 (v0 v1 : Tr) : ¬ c1 v0 (node (node v0 (node (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node (node v0 v0) v1) (node v0 v0))) (node v0 v0))) (node (node (node v0 v0) v1) (node (node v0 v0) v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := (ea).symm
  subst e1
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref66 (v0 v1 : Tr) : ¬ c2 v0 (node (node v0 (node (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node (node v0 v0) v1) (node v0 v0))) (node v0 v0))) (node (node (node v0 v0) v1) (node (node v0 v0) v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref67 (v0 v1 : Tr) : ¬ c3 v0 (node (node v0 (node (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node (node v0 v0) v1) (node v0 v0))) (node v0 v0))) (node (node (node v0 v0) v1) (node (node v0 v0) v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref68 (v0 v1 : Tr) : ¬ c4 v0 (node (node v0 (node (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node (node v0 v0) v1) (node v0 v0))) (node v0 v0))) (node (node (node v0 v0) v1) (node (node v0 v0) v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := (e4.1).symm
  subst e5
  exact absurd (congrArg sz e4.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.r _ _))))))

theorem ref69 (v0 v1 : Tr) : ¬ c5 v0 (node (node v0 (node (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node (node v0 v0) v1) (node v0 v0))) (node v0 v0))) (node (node (node v0 v0) v1) (node (node v0 v0) v1))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c5_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  exact absurd (congrArg sz e3.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref70 (v0 v1 : Tr) : ¬ c6 v0 (node (node v0 (node (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node (node v0 v0) v1) (node v0 v0))) (node v0 v0))) (node (node (node v0 v0) v1) (node (node v0 v0) v1))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c6_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  exact absurd (congrArg sz e5.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref71 (v0 v1 : Tr) : ¬ c1 (node v0 (node (node v0 (node (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node (node v0 v0) v1) (node v0 v0))) (node v0 v0))) (node (node (node v0 v0) v1) (node (node v0 v0) v1)))) (node v0 (node (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node (node v0 v0) v1) (node v0 v0))) (node v0 v0))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref72 (v0 v1 : Tr) : ¬ c2 (node v0 (node (node v0 (node (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node (node v0 v0) v1) (node v0 v0))) (node v0 v0))) (node (node (node v0 v0) v1) (node (node v0 v0) v1)))) (node v0 (node (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node (node v0 v0) v1) (node v0 v0))) (node v0 v0))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _)))))))))

theorem ref73 (v0 v1 : Tr) : ¬ c1 (node (node (node v0 v0) (node v0 v0)) (node (node (node v0 v0) (node (node (node v1 v1) v0) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))))) (node v1 v1))) (node v0 v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := (e4.1).symm
  subst e5
  have e6 := e4.2
  subst e6
  have e7 := Tr.node.inj e1.2
  have e8 := Tr.node.inj e7.1
  have e9 := Tr.node.inj e8.1
  exact absurd (congrArg sz e9.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref74 (v0 v1 : Tr) : ¬ c2 (node (node (node v0 v0) (node v0 v0)) (node (node (node v0 v0) (node (node (node v1 v1) v0) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))))) (node v1 v1))) (node v0 v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := (e3.1).symm
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := Tr.node.inj e5.2
  exact absurd (congrArg sz e6.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref75 (v0 v1 : Tr) : ¬ c3 (node (node (node v0 v0) (node v0 v0)) (node (node (node v0 v0) (node (node (node v1 v1) v0) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))))) (node v1 v1))) (node v0 v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := Tr.node.inj e6.1
  have e8 := Tr.node.inj e7.1
  have e9 := e8.1
  subst e9
  exact absurd (congrArg sz e7.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref76 (v0 v1 : Tr) : ¬ c4 (node (node (node v0 v0) (node v0 v0)) (node (node (node v0 v0) (node (node (node v1 v1) v0) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))))) (node v1 v1))) (node v0 v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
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
  exact absurd (congrArg sz e8.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref77 (v0 v1 : Tr) : ¬ c5 (node (node (node v0 v0) (node v0 v0)) (node (node (node v0 v0) (node (node (node v1 v1) v0) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))))) (node v1 v1))) (node v0 v0) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := e3.1
  subst e4
  have e5 := Tr.node.inj e1.2
  have e6 := Tr.node.inj e5.1
  have e7 := Tr.node.inj e6.2
  have e8 := Tr.node.inj e7.1
  have e9 := Tr.node.inj e8.1
  have e10 := e9.1
  subst e10
  have e11 := Tr.node.inj eb
  exact absurd (congrArg sz e11.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref78 (v0 v1 : Tr) : ¬ c6 (node (node (node v0 v0) (node v0 v0)) (node (node (node v0 v0) (node (node (node v1 v1) v0) (node (node (node v0 v0) (node v0 v0)) (node (node v0 v0) (node v0 v0))))) (node v1 v1))) (node v0 v0) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c6_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e1.2
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  exact absurd (congrArg sz e6.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref79 (v0 v1 : Tr) : ¬ c1 v0 (node (node (node (node v1 v1) (node v1 v1)) (node (node (node v1 v1) (node (node (node v0 v0) v1) (node (node (node v1 v1) (node v1 v1)) (node (node v1 v1) (node v1 v1))))) (node v0 v0))) (node v1 v1)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := (ea).symm
  subst e1
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))))))

theorem ref80 (v0 v1 : Tr) : ¬ c2 v0 (node (node (node (node v1 v1) (node v1 v1)) (node (node (node v1 v1) (node (node (node v0 v0) v1) (node (node (node v1 v1) (node v1 v1)) (node (node v1 v1) (node v1 v1))))) (node v0 v0))) (node v1 v1)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e3.2
  have e7 := Tr.node.inj e6.1
  have e8 := e7.1
  subst e8
  have e9 := Tr.node.inj e7.2
  exact absurd (congrArg sz e9.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))))

theorem ref81 (v0 v1 : Tr) : ¬ c3 v0 (node (node (node (node v1 v1) (node v1 v1)) (node (node (node v1 v1) (node (node (node v0 v0) v1) (node (node (node v1 v1) (node v1 v1)) (node (node v1 v1) (node v1 v1))))) (node v0 v0))) (node v1 v1)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _)))))))))))

theorem ref82 (v0 v1 : Tr) : ¬ c4 v0 (node (node (node (node v1 v1) (node v1 v1)) (node (node (node v1 v1) (node (node (node v0 v0) v1) (node (node (node v1 v1) (node v1 v1)) (node (node v1 v1) (node v1 v1))))) (node v0 v0))) (node v1 v1)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  have e7 := e4.2
  subst e7
  have e8 := Tr.node.inj e3.2
  have e9 := Tr.node.inj e8.1
  have e10 := e9.1
  subst e10
  have e11 := Tr.node.inj e9.2
  exact absurd (congrArg sz e11.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref83 (v0 v1 : Tr) : ¬ c5 v0 (node (node (node (node v1 v1) (node v1 v1)) (node (node (node v1 v1) (node (node (node v0 v0) v1) (node (node (node v1 v1) (node v1 v1)) (node (node v1 v1) (node v1 v1))))) (node v0 v0))) (node v1 v1)) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c5_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := e3.1
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := Tr.node.inj e5.1
  exact absurd (congrArg sz e6.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref84 (v0 v1 : Tr) : ¬ c6 v0 (node (node (node (node v1 v1) (node v1 v1)) (node (node (node v1 v1) (node (node (node v0 v0) v1) (node (node (node v1 v1) (node v1 v1)) (node (node v1 v1) (node v1 v1))))) (node v0 v0))) (node v1 v1)) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c6_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := (e5.1).symm
  subst e6
  have e7 := Tr.node.inj e4.2
  have e8 := Tr.node.inj e7.2
  exact absurd (congrArg sz e8.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref85 (v0 v1 : Tr) : ¬ c1 (node v0 (node (node (node (node v1 v1) (node v1 v1)) (node (node (node v1 v1) (node (node (node v0 v0) v1) (node (node (node v1 v1) (node v1 v1)) (node (node v1 v1) (node v1 v1))))) (node v0 v0))) (node v1 v1))) (node (node (node v1 v1) (node v1 v1)) (node (node (node v1 v1) (node (node (node v0 v0) v1) (node (node (node v1 v1) (node v1 v1)) (node (node v1 v1) (node v1 v1))))) (node v0 v0))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))))

theorem ref86 (v0 v1 : Tr) : ¬ c2 (node v0 (node (node (node (node v1 v1) (node v1 v1)) (node (node (node v1 v1) (node (node (node v0 v0) v1) (node (node (node v1 v1) (node v1 v1)) (node (node v1 v1) (node v1 v1))))) (node v0 v0))) (node v1 v1))) (node (node (node v1 v1) (node v1 v1)) (node (node (node v1 v1) (node (node (node v0 v0) v1) (node (node (node v1 v1) (node v1 v1)) (node (node v1 v1) (node v1 v1))))) (node v0 v0))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _))))))))))))))

theorem ref87 (v0 v1 v2 : Tr) : ¬ c6 v0 (node (node v1 v1) v2) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c6_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := (e3.1).symm
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := Tr.node.inj e5.1
  have e7 := Tr.node.inj e6.1
  exact absurd (congrArg sz e7.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref88 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node (node (node v0 v0) (node (node v1 v1) v2)) (node (node v0 v0) (node v1 v1))) (node (node v0 v0) v3)) v1 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  have e7 := e4.2
  subst e7
  have e8 := Tr.node.inj e1.2
  have e9 := Tr.node.inj e8.1
  exact absurd (congrArg sz e9.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref89 (v0 v1 v2 v3 : Tr) : ¬ c2 (node (node (node (node v0 v0) (node (node v1 v1) v2)) (node (node v0 v0) (node v1 v1))) (node (node v0 v0) v3)) v1 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := (e4.1).symm
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := (e6.1).symm
  subst e7
  have e8 := e6.2
  subst e8
  have e9 := Tr.node.inj e3.2
  have e10 := Tr.node.inj e9.1
  have e11 := (e10.1).symm
  subst e11
  have e12 := (e9.2).symm
  subst e12
  have e13 := Tr.node.inj e2.2
  have e14 := Tr.node.inj e13.1
  have e15 := Tr.node.inj e14.1
  exact absurd (congrArg sz e15.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref90 (v0 v1 v2 v3 : Tr) : ¬ c3 (node (node (node (node v0 v0) (node (node v1 v1) v2)) (node (node v0 v0) (node v1 v1))) (node (node v0 v0) v3)) v1 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  have e5 := e4.1
  subst e5
  exact absurd (congrArg sz e4.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))))

theorem ref91 (v0 v1 v2 v3 : Tr) : ¬ c4 (node (node (node (node v0 v0) (node (node v1 v1) v2)) (node (node v0 v0) (node v1 v1))) (node (node v0 v0) v3)) v1 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))

theorem ref92 (v0 v1 v2 v3 : Tr) : ¬ c5 (node (node (node (node v0 v0) (node (node v1 v1) v2)) (node (node v0 v0) (node v1 v1))) (node (node v0 v0) v3)) v1 := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := e3.1
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := e5.1
  subst e6
  have e7 := (e5.2).symm
  subst e7
  have e8 := Tr.node.inj e2.2
  have e9 := Tr.node.inj e8.2
  exact absurd (congrArg sz e9.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref93 (v0 v1 v2 v3 : Tr) : ¬ c6 (node (node (node (node v0 v0) (node (node v1 v1) v2)) (node (node v0 v0) (node v1 v1))) (node (node v0 v0) v3)) v1 := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c6_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.2
  exact absurd (congrArg sz e5.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref94 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node (node (node (node v0 v0) (node (node v1 v1) v2)) (node (node v0 v0) (node v1 v1))) (node (node v0 v0) v3)) v1) (node (node (node v0 v0) (node (node v1 v1) v2)) (node (node v0 v0) (node v1 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  have e7 := e4.2
  subst e7
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _)))))))

theorem ref95 (v0 v1 : Tr) : ¬ c2 v0 (node v1 v1) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.2
  exact absurd (congrArg sz e5.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref96 (v0 v1 : Tr) : ¬ c3 v0 (node v1 v1) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  exact absurd (congrArg sz e2.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tr (Psub.l _ _))))))

theorem ref97 (v0 v1 : Tr) : ¬ c4 v0 (node v1 v1) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.2
  exact absurd (congrArg sz e5.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref98 (v0 v1 : Tr) : ¬ c5 v0 (node v1 v1) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c5_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.r _ _)))

theorem ref99 (v0 v1 : Tr) : ¬ c6 v0 (node v1 v1) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c6_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  exact absurd (congrArg sz e2.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref100 (v0 v1 v2 : Tr) : ¬ c1 (node v0 (node (node v1 v1) v2)) (node v0 (node v1 v1)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  have e5 := (e3.2).symm
  subst e5
  have e6 := Tr.node.inj eb
  exact absurd (congrArg sz e6.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref101 (v0 v1 v2 : Tr) : ¬ c2 (node v0 (node (node v1 v1) v2)) (node v0 (node v1 v1)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := e1.2
  subst e3
  have e4 := Tr.node.inj eb
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  exact absurd (congrArg sz e6.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref102 (v0 v1 v2 : Tr) : ¬ c3 (node v0 (node (node v1 v1) v2)) (node v0 (node v1 v1)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  have e5 := e4.1
  subst e5
  exact absurd (congrArg sz e4.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tr (Psub.l _ _))))))

theorem ref103 (v0 v1 v2 : Tr) : ¬ c4 (node v0 (node (node v1 v1) v2)) (node v0 (node v1 v1)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  have e5 := (e4.1).symm
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := Tr.node.inj e6.2
  exact absurd (congrArg sz e7.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref104 (v0 v1 v2 : Tr) : ¬ c5 (node v0 (node (node v1 v1) v2)) (node v0 (node v1 v1)) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  have e5 := (e4.1).symm
  subst e5
  have e6 := Tr.node.inj e4.2
  exact absurd (congrArg sz e6.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.r _ _)))

theorem ref105 (v0 v1 v2 : Tr) : ¬ c6 (node v0 (node (node v1 v1) v2)) (node v0 (node v1 v1)) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c6_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  have e5 := (e4.1).symm
  subst e5
  exact absurd (congrArg sz e4.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem op_nf {v0 v1 : Tr} (hv0 : NF v0) (hv1 : NF v1) : NF (op v0 v1) := by
  by_cases hc1 : c1 v0 v1
  · obtain ⟨p1001, p1002, p1003, ea, eb⟩ := c1_elim hc1
    have e1 := (ea).symm
    subst e1
    have e2 := eb
    subst e2
    rw [op_c1 v1 p1002 p1003]
    exact (nf_l (nf_l (nf_r (nf_l hv0))))
  by_cases hc2 : c2 v0 v1
  · obtain ⟨p1004, p1005, p1006, p1007, ea, eb⟩ := c2_elim hc2
    have e3 := (ea).symm
    subst e3
    have e4 := (eb).symm
    subst e4
    rw [op_c2 p1004 p1005 p1006 p1007 hc1]
    exact (nf_l (nf_l (nf_l (nf_l (nf_l hv0)))))
  by_cases hc3 : c3 v0 v1
  · obtain ⟨p1008, p1009, p1010, p1011, ea, eb⟩ := c3_elim hc3
    have e5 := (ea).symm
    subst e5
    have e6 := (eb).symm
    subst e6
    rw [op_c3 p1008 p1009 p1010 p1011 hc1 hc2]
    exact (nf_l (nf_l (nf_l (nf_r (nf_l (nf_r hv0))))))
  by_cases hc4 : c4 v0 v1
  · obtain ⟨p1012, p1013, p1014, p1015, ea, eb⟩ := c4_elim hc4
    have e7 := (ea).symm
    subst e7
    have e8 := (eb).symm
    subst e8
    rw [op_c4 p1012 p1013 p1014 p1015 hc1 hc2 hc3]
    exact (nf_l (nf_l (nf_l (nf_l (nf_l (nf_r hv0))))))
  by_cases hc5 : c5 v0 v1
  · obtain ⟨p1016, p1017, ea, eb⟩ := c5_elim hc5
    have e9 := (ea).symm
    subst e9
    have e10 := (eb).symm
    subst e10
    rw [op_c5 p1016 p1017 hc1 hc2 hc3 hc4]
    exact (nf_l (nf_l (nf_l (nf_r (nf_l (nf_r hv0))))))
  by_cases hc6 : c6 v0 v1
  · obtain ⟨p1018, p1019, ea, eb⟩ := c6_elim hc6
    have e11 := (ea).symm
    subst e11
    have e12 := (eb).symm
    subst e12
    rw [op_c6 p1018 p1019 hc1 hc2 hc3 hc4 hc5]
    exact (nf_mk (nf_mk (nf_l (nf_l hv0)) (nf_l (nf_l hv0)) (nf_c1 (nf_l hv0)) (nf_c2 (nf_l hv0)) (nf_c3 (nf_l hv0)) (nf_c4 (nf_l hv0)) (nf_c5 (nf_l hv0)) (nf_c6 (nf_l hv0))) (nf_mk (nf_l (nf_l hv0)) (nf_l (nf_l hv0)) (nf_c1 (nf_l hv0)) (nf_c2 (nf_l hv0)) (nf_c3 (nf_l hv0)) (nf_c4 (nf_l hv0)) (nf_c5 (nf_l hv0)) (nf_c6 (nf_l hv0))) (nf_c1 (nf_l (nf_l (nf_l (nf_l (nf_l (nf_r hv0))))))) (nf_c2 (nf_l (nf_l (nf_l (nf_l (nf_l (nf_r hv0))))))) (nf_c3 (nf_l (nf_l (nf_l (nf_l (nf_l (nf_r hv0))))))) (nf_c4 (nf_l (nf_l (nf_l (nf_l (nf_l (nf_r hv0))))))) (nf_c5 (nf_l (nf_l (nf_l (nf_l (nf_l (nf_r hv0))))))) (nf_c6 (nf_l (nf_l (nf_l (nf_l (nf_l (nf_r hv0))))))))
  rw [op_free hc1 hc2 hc3 hc4 hc5 hc6]
  exact nf_mk hv0 hv1 hc1 hc2 hc3 hc4 hc5 hc6

theorem law (v0 v1 v2 : Tr) (hv0 : NF v0) (hv1 : NF v1) (hv2 : NF v2) : v0 = (op (op (op v1 (op (op v0 v0) v2)) (op v1 (op v0 v0))) v1) := by
  have hn13 := ref1 v0
  have hn14 := ref2 v0
  have hn15 := ref3 v0
  have hn16 := ref4 v0
  have hn17 := ref5 v0
  have hn18 := ref6 v0
  rw [op_free hn13 hn14 hn15 hn16 hn17 hn18]
  have hn19 := ref7 v0 v2
  have hn20 := ref8 v0 v2
  have hn21 := ref9 v0 v2
  have hn22 := ref10 v0 v2
  have hn23 := ref11 v0 v2
  have hn24 := ref12 v0 v2
  rw [op_free hn19 hn20 hn21 hn22 hn23 hn24]
  by_cases hm25 : c1 v1 (node (node v0 v0) v2)
  · obtain ⟨p1020, p1021, p1022, ea26, eb27⟩ := c1_elim hm25
    have e28 := (ea26).symm
    subst e28
    have e29 := eb27
    subst e29
    rw [op_c1 (node (node v0 v0) v2) p1021 p1022]
    have hn30 := ref13 v0 v2 p1021 p1022
    have hn31 := ref14 v0 v2 p1021 p1022
    have hn32 := ref15 v0 v2 p1021 p1022
    have hn33 := ref16 v0 v2 p1021 p1022
    have hn34 := ref17 v0 v2 p1021 p1022
    have hn35 := ref18 v0 v2 p1021 p1022
    rw [op_free hn30 hn31 hn32 hn33 hn34 hn35]
    have hn36 := ref19 p1021 v0 v2 p1022
    have hn37 := ref20 p1021 v0 v2 p1022
    have hn38 := ref21 p1021 v0 v2 p1022
    have hn39 := ref22 p1021 v0 v2 p1022
    have hn40 := ref23 p1021 v0 v2 p1022
    have hn41 := ref24 p1021 v0 v2 p1022
    rw [op_free hn36 hn37 hn38 hn39 hn40 hn41]
    have hn42 := ref25 p1021 v0 v2 p1022
    have hn43 := ref26 p1021 v0 v2 p1022
    have hn44 := ref27 p1021 v0 v2 p1022
    rw [op_c4 p1021 v0 v2 p1022 hn42 hn43 hn44]
  by_cases hm45 : c2 v1 (node (node v0 v0) v2)
  · obtain ⟨p1023, p1024, p1025, p1026, ea46, eb47⟩ := c2_elim hm45
    have e48 := (ea46).symm
    subst e48
    have e49 := Tr.node.inj eb47
    have e50 := Tr.node.inj e49.1
    have e51 := (e50.1).symm
    subst e51
    have e52 := Tr.node.inj e50.2
    have e53 := (e52.1).symm
    subst e53
    have e54 := e52.2
    subst e54
    have e55 := (e49.2).symm
    subst e55
    rw [op_c2 (node p1024 p1024) p1024 (node p1024 p1024) p1026 hm25]
    have hn56 := ref28 p1024 p1026
    have hn57 := ref29 p1024 p1026
    have hn58 := ref30 p1024 p1026
    have hn59 := ref31 p1024 p1026
    have hn60 := ref32 p1024 p1026
    have hn61 := ref33 p1024 p1026
    rw [op_free hn56 hn57 hn58 hn59 hn60 hn61]
    have hn62 := ref34 p1024 p1026
    have hn63 := ref35 p1024 p1026
    have hn64 := ref36 p1024 p1026
    have hn65 := ref37 p1024 p1026
    have hn66 := ref38 p1024 p1026
    have hn67 := ref39 p1024 p1026
    rw [op_free hn62 hn63 hn64 hn65 hn66 hn67]
    have hn68 := ref40 p1024 p1026
    have hn69 := ref41 p1024 p1026
    have hn70 := ref42 p1024 p1026
    have hn71 := ref43 p1024 p1026
    have hn72 := ref44 p1024 p1026
    rw [op_c6 p1024 p1026 hn68 hn69 hn70 hn71 hn72]
  by_cases hm73 : c3 v1 (node (node v0 v0) v2)
  · obtain ⟨p1027, p1028, p1029, p1030, ea74, eb75⟩ := c3_elim hm73
    have e76 := (ea74).symm
    subst e76
    have e77 := Tr.node.inj eb75
    have e78 := e77.1
    subst e78
    have e79 := (e77.2).symm
    subst e79
    rw [op_c3 p1027 (node v0 v0) p1029 p1030 hm25 hm45]
    have hn80 := ref45 p1027 v0 p1029 p1030
    have hn81 := ref46 p1027 v0 p1029 p1030
    have hn82 := ref47 p1027 v0 p1029 p1030
    have hn83 := ref48 p1027 v0 p1029 p1030
    have hn84 := ref49 p1027 v0 p1029 p1030
    have hn85 := ref50 p1027 v0 p1029 p1030
    rw [op_free hn80 hn81 hn82 hn83 hn84 hn85]
    have hn86 := ref51 p1029 p1027 v0 p1030
    have hn87 := ref52 p1029 p1027 v0 p1030
    have hn88 := ref53 p1029 p1027 v0 p1030
    have hn89 := ref54 p1029 p1027 v0 p1030
    have hn90 := ref55 p1029 p1027 v0 p1030
    have hn91 := ref56 p1029 p1027 v0 p1030
    rw [op_free hn86 hn87 hn88 hn89 hn90 hn91]
    have hn92 := ref57 p1029 p1027 v0 p1030
    have hn93 := ref58 p1029 p1027 v0 p1030
    rw [op_c3 p1029 p1027 v0 (node (node (node p1027 p1027) p1030) (node (node v0 v0) (node v0 v0))) hn92 hn93]
  by_cases hm94 : c4 v1 (node (node v0 v0) v2)
  · obtain ⟨p1031, p1032, p1033, p1034, ea95, eb96⟩ := c4_elim hm94
    have e97 := (ea95).symm
    subst e97
    have e98 := Tr.node.inj eb96
    have e99 := Tr.node.inj e98.1
    have e100 := (e99.1).symm
    subst e100
    have e101 := Tr.node.inj e99.2
    have e102 := Tr.node.inj e101.1
    have e103 := (e102.1).symm
    subst e103
    have e104 := e101.2
    subst e104
    have e105 := (e98.2).symm
    subst e105
    rw [op_c4 p1031 p1031 p1033 p1033 hm25 hm45 hm73]
    have hn106 := ref59 p1031 p1033
    have hn107 := ref60 p1031 p1033
    have hn108 := ref61 p1031 p1033
    have hn109 := ref62 p1031 p1033
    have hn110 := ref63 p1031 p1033
    have hn111 := ref64 p1031 p1033
    rw [op_free hn106 hn107 hn108 hn109 hn110 hn111]
    have hn112 := ref65 p1031 p1033
    have hn113 := ref66 p1031 p1033
    have hn114 := ref67 p1031 p1033
    have hn115 := ref68 p1031 p1033
    have hn116 := ref69 p1031 p1033
    have hn117 := ref70 p1031 p1033
    rw [op_free hn112 hn113 hn114 hn115 hn116 hn117]
    have hn118 := ref71 p1031 p1033
    have hn119 := ref72 p1031 p1033
    rw [op_c3 p1031 p1031 (node (node p1031 p1031) p1033) p1033 hn118 hn119]
  by_cases hm120 : c5 v1 (node (node v0 v0) v2)
  · obtain ⟨p1035, p1036, ea121, eb122⟩ := c5_elim hm120
    have e123 := (ea121).symm
    subst e123
    have e124 := Tr.node.inj eb122
    have e125 := Tr.node.inj e124.1
    have e126 := e125.1
    subst e126
    have e127 := (e124.2).symm
    subst e127
    rw [op_c5 v0 p1036 hm25 hm45 hm73 hm94]
    have hn128 := ref73 v0 p1036
    have hn129 := ref74 v0 p1036
    have hn130 := ref75 v0 p1036
    have hn131 := ref76 v0 p1036
    have hn132 := ref77 v0 p1036
    have hn133 := ref78 v0 p1036
    rw [op_free hn128 hn129 hn130 hn131 hn132 hn133]
    have hn134 := ref79 p1036 v0
    have hn135 := ref80 p1036 v0
    have hn136 := ref81 p1036 v0
    have hn137 := ref82 p1036 v0
    have hn138 := ref83 p1036 v0
    have hn139 := ref84 p1036 v0
    rw [op_free hn134 hn135 hn136 hn137 hn138 hn139]
    have hn140 := ref85 p1036 v0
    have hn141 := ref86 p1036 v0
    rw [op_c3 p1036 (node (node v0 v0) (node v0 v0)) v0 v0 hn140 hn141]
  have hn142 := ref87 v1 v0 v2
  rw [op_free hm25 hm45 hm73 hm94 hm120 hn142]
  by_cases hm143 : c1 v1 (node v0 v0)
  · obtain ⟨p1037, p1038, p1039, ea144, eb145⟩ := c1_elim hm143
    have e146 := (ea144).symm
    subst e146
    have e147 := eb145
    subst e147
    rw [op_c1 (node v0 v0) p1038 p1039]
    have hn148 := ref88 v0 p1038 p1039 v2
    have hn149 := ref89 v0 p1038 p1039 v2
    have hn150 := ref90 v0 p1038 p1039 v2
    have hn151 := ref91 v0 p1038 p1039 v2
    have hn152 := ref92 v0 p1038 p1039 v2
    have hn153 := ref93 v0 p1038 p1039 v2
    rw [op_free hn148 hn149 hn150 hn151 hn152 hn153]
    have hn154 := ref94 v0 p1038 p1039 v2
    rw [op_c2 v0 p1038 p1039 v2 hn154]
  have hn155 := ref95 v1 v0
  have hn156 := ref96 v1 v0
  have hn157 := ref97 v1 v0
  have hn158 := ref98 v1 v0
  have hn159 := ref99 v1 v0
  rw [op_free hm143 hn155 hn156 hn157 hn158 hn159]
  have hn160 := ref100 v1 v0 v2
  have hn161 := ref101 v1 v0 v2
  have hn162 := ref102 v1 v0 v2
  have hn163 := ref103 v1 v0 v2
  have hn164 := ref104 v1 v0 v2
  have hn165 := ref105 v1 v0 v2
  rw [op_free hn160 hn161 hn162 hn163 hn164 hn165]
  rw [op_c1 v1 v0 v2]

abbrev M : Type := {t : Tr // NF t}
def mop (a b : M) : M := ⟨op a.1 b.1, op_nf a.2 b.2⟩
theorem law_M (v0 v1 v2 : M) : v0 = (mop (mop (mop v1 (mop (mop v0 v0) v2)) (mop v1 (mop v0 v0))) v1) :=
  Subtype.ext (law v0.1 v1.1 v2.1 v0.2 v1.2 v2.2)

/-- the model: an infinite magma (a copy of Nat inside) in which  x = ((y*((x*x)*z))*(y*(x*x)))*y  holds -/
theorem model : ∃ (M : Type) (f : M → M → M) (e : Nat → M), (∀ i j : Nat, e i = e j → i = j) ∧
    ∀ (v0 v1 v2 : M), v0 = (f (f (f v1 (f (f v0 v0) v2)) (f v1 (f v0 v0))) v1) :=
  ⟨M, mop, fun i => ⟨leaf i, trivial⟩, fun i j h => Tr.leaf.inj (congrArg Subtype.val h), law_M⟩

end MDLab.TM10.A0a7e2fb2da

#print axioms MDLab.TM10.A0a7e2fb2da.model
