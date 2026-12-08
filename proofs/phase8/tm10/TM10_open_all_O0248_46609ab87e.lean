/-!
# A term model for  x = (((y*((z*z)*y))*((x*y)*x))*y)*y  (5 rules; mode nf; the law itself)

Written by p8/leanmodel10.py from an exact completion (p8/kb9.py).  Carrier: the binary trees in normal form (no subterm is an instance of a left side);
product: the first rule whose left side the pair matches, else the node.  Core Lean 4, no imports.
-/

set_option linter.unusedVariables false

namespace MDLab.TM10.A46609ab87e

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

/-- rule 1:  (node (node (node X0 (node (node X1 X1) X0)) (node (node X2 X0) X2)) X0) * X0  ->  X2 -/
def c1 (a b : Tr) : Prop := a = (node (node (node (l (l (l a))) (node (node (l (l (r (l (l a))))) (l (l (r (l (l a)))))) (l (l (l a))))) (node (node (l (l (r (l a)))) (l (l (l a)))) (l (l (r (l a)))))) (l (l (l a)))) ∧ b = (l (l (l a)))

instance (a b : Tr) : Decidable (c1 a b) := by unfold c1; exact inferInstance

theorem c1_elim {a b : Tr} (h : c1 a b) : ∃ X0 X1 X2, a = (node (node (node X0 (node (node X1 X1) X0)) (node (node X2 X0) X2)) X0) ∧ b = X0 :=
  ⟨(l (l (l a))), (l (l (r (l (l a))))), (l (l (r (l a)))), h.1, h.2⟩

theorem c1_intro (X0 X1 X2 : Tr) : c1 (node (node (node X0 (node (node X1 X1) X0)) (node (node X2 X0) X2)) X0) X0 := by
  simp [c1, l, r]

/-- rule 2:  (node (node (node X0 (node (node X1 X1) X0)) (node X2 (node (node (node X0 (node (node X3 X3) X0)) (node (node X2 X0) X2)) X0))) X0) * X0  ->  (node (node (node X0 (node (node X3 X3) X0)) (node (node X2 X0) X2)) X0) -/
def c2 (a b : Tr) : Prop := a = (node (node (node (l (l (l a))) (node (node (l (l (r (l (l a))))) (l (l (r (l (l a)))))) (l (l (l a))))) (node (l (r (l a))) (node (node (node (l (l (l a))) (node (node (l (l (r (l (l (r (r (l a)))))))) (l (l (r (l (l (r (r (l a))))))))) (l (l (l a))))) (node (node (l (r (l a))) (l (l (l a)))) (l (r (l a))))) (l (l (l a)))))) (l (l (l a)))) ∧ b = (l (l (l a)))

instance (a b : Tr) : Decidable (c2 a b) := by unfold c2; exact inferInstance

theorem c2_elim {a b : Tr} (h : c2 a b) : ∃ X0 X1 X2 X3, a = (node (node (node X0 (node (node X1 X1) X0)) (node X2 (node (node (node X0 (node (node X3 X3) X0)) (node (node X2 X0) X2)) X0))) X0) ∧ b = X0 :=
  ⟨(l (l (l a))), (l (l (r (l (l a))))), (l (r (l a))), (l (l (r (l (l (r (r (l a)))))))), h.1, h.2⟩

theorem c2_intro (X0 X1 X2 X3 : Tr) : c2 (node (node (node X0 (node (node X1 X1) X0)) (node X2 (node (node (node X0 (node (node X3 X3) X0)) (node (node X2 X0) X2)) X0))) X0) X0 := by
  simp [c2, l, r]

/-- rule 3:  (node (node (node X0 (node (node X1 X1) X0)) (node (node (node (node X0 (node (node X2 X2) X0)) (node X3 X4)) X0) (node (node (node X0 (node (node X5 X5) X0)) (node X4 (node (node (node X0 (node (node X2 X2) X0)) (node X3 X4)) X0))) X0))) X0) * X0  ->  (node (node (node X0 (node (node X5 X5) X0)) (node X4 (node (node (node X0 (node (node X2 X2) X0)) (node X3 X4)) X0))) X0) -/
def c3 (a b : Tr) : Prop := a = (node (node (node (l (l (l a))) (node (node (l (l (r (l (l a))))) (l (l (r (l (l a)))))) (l (l (l a))))) (node (node (node (node (l (l (l a))) (node (node (l (l (r (l (l (l (r (l a)))))))) (l (l (r (l (l (l (r (l a))))))))) (l (l (l a))))) (node (l (r (l (l (r (l a)))))) (r (r (l (l (r (l a)))))))) (l (l (l a)))) (node (node (node (l (l (l a))) (node (node (l (l (r (l (l (r (r (l a)))))))) (l (l (r (l (l (r (r (l a))))))))) (l (l (l a))))) (node (r (r (l (l (r (l a)))))) (node (node (node (l (l (l a))) (node (node (l (l (r (l (l (l (r (l a)))))))) (l (l (r (l (l (l (r (l a))))))))) (l (l (l a))))) (node (l (r (l (l (r (l a)))))) (r (r (l (l (r (l a)))))))) (l (l (l a)))))) (l (l (l a)))))) (l (l (l a)))) ∧ b = (l (l (l a)))

instance (a b : Tr) : Decidable (c3 a b) := by unfold c3; exact inferInstance

theorem c3_elim {a b : Tr} (h : c3 a b) : ∃ X0 X1 X2 X3 X4 X5, a = (node (node (node X0 (node (node X1 X1) X0)) (node (node (node (node X0 (node (node X2 X2) X0)) (node X3 X4)) X0) (node (node (node X0 (node (node X5 X5) X0)) (node X4 (node (node (node X0 (node (node X2 X2) X0)) (node X3 X4)) X0))) X0))) X0) ∧ b = X0 :=
  ⟨(l (l (l a))), (l (l (r (l (l a))))), (l (l (r (l (l (l (r (l a)))))))), (l (r (l (l (r (l a)))))), (r (r (l (l (r (l a)))))), (l (l (r (l (l (r (r (l a)))))))), h.1, h.2⟩

theorem c3_intro (X0 X1 X2 X3 X4 X5 : Tr) : c3 (node (node (node X0 (node (node X1 X1) X0)) (node (node (node (node X0 (node (node X2 X2) X0)) (node X3 X4)) X0) (node (node (node X0 (node (node X5 X5) X0)) (node X4 (node (node (node X0 (node (node X2 X2) X0)) (node X3 X4)) X0))) X0))) X0) X0 := by
  simp [c3, l, r]

/-- rule 4:  (node (node (node X0 (node (node X1 X1) X0)) (node (node (node (node X0 (node (node X2 X2) X0)) X3) X0) (node (node (node X0 (node (node X4 X4) X0)) (node X5 (node (node (node X0 (node (node X2 X2) X0)) X3) X0))) X0))) X0) * X0  ->  (node (node (node X0 (node (node X4 X4) X0)) (node X5 (node (node (node X0 (node (node X2 X2) X0)) X3) X0))) X0) -/
def c4 (a b : Tr) : Prop := a = (node (node (node (l (l (l a))) (node (node (l (l (r (l (l a))))) (l (l (r (l (l a)))))) (l (l (l a))))) (node (node (node (node (l (l (l a))) (node (node (l (l (r (l (l (l (r (l a)))))))) (l (l (r (l (l (l (r (l a))))))))) (l (l (l a))))) (r (l (l (r (l a)))))) (l (l (l a)))) (node (node (node (l (l (l a))) (node (node (l (l (r (l (l (r (r (l a)))))))) (l (l (r (l (l (r (r (l a))))))))) (l (l (l a))))) (node (l (r (l (r (r (l a)))))) (node (node (node (l (l (l a))) (node (node (l (l (r (l (l (l (r (l a)))))))) (l (l (r (l (l (l (r (l a))))))))) (l (l (l a))))) (r (l (l (r (l a)))))) (l (l (l a)))))) (l (l (l a)))))) (l (l (l a)))) ∧ b = (l (l (l a)))

instance (a b : Tr) : Decidable (c4 a b) := by unfold c4; exact inferInstance

theorem c4_elim {a b : Tr} (h : c4 a b) : ∃ X0 X1 X2 X3 X4 X5, a = (node (node (node X0 (node (node X1 X1) X0)) (node (node (node (node X0 (node (node X2 X2) X0)) X3) X0) (node (node (node X0 (node (node X4 X4) X0)) (node X5 (node (node (node X0 (node (node X2 X2) X0)) X3) X0))) X0))) X0) ∧ b = X0 :=
  ⟨(l (l (l a))), (l (l (r (l (l a))))), (l (l (r (l (l (l (r (l a)))))))), (r (l (l (r (l a))))), (l (l (r (l (l (r (r (l a)))))))), (l (r (l (r (r (l a)))))), h.1, h.2⟩

theorem c4_intro (X0 X1 X2 X3 X4 X5 : Tr) : c4 (node (node (node X0 (node (node X1 X1) X0)) (node (node (node (node X0 (node (node X2 X2) X0)) X3) X0) (node (node (node X0 (node (node X4 X4) X0)) (node X5 (node (node (node X0 (node (node X2 X2) X0)) X3) X0))) X0))) X0) X0 := by
  simp [c4, l, r]

/-- rule 5:  (node (node (node X0 (node (node X1 X1) X0)) (node (node (node (node X0 (node (node X2 X2) X0)) X3) X0) (node (node (node X0 (node (node X4 X4) X0)) X5) X0))) X0) * X0  ->  (node (node (node X0 (node (node X4 X4) X0)) X5) X0) -/
def c5 (a b : Tr) : Prop := a = (node (node (node (l (l (l a))) (node (node (l (l (r (l (l a))))) (l (l (r (l (l a)))))) (l (l (l a))))) (node (node (node (node (l (l (l a))) (node (node (l (l (r (l (l (l (r (l a)))))))) (l (l (r (l (l (l (r (l a))))))))) (l (l (l a))))) (r (l (l (r (l a)))))) (l (l (l a)))) (node (node (node (l (l (l a))) (node (node (l (l (r (l (l (r (r (l a)))))))) (l (l (r (l (l (r (r (l a))))))))) (l (l (l a))))) (r (l (r (r (l a)))))) (l (l (l a)))))) (l (l (l a)))) ∧ b = (l (l (l a)))

instance (a b : Tr) : Decidable (c5 a b) := by unfold c5; exact inferInstance

theorem c5_elim {a b : Tr} (h : c5 a b) : ∃ X0 X1 X2 X3 X4 X5, a = (node (node (node X0 (node (node X1 X1) X0)) (node (node (node (node X0 (node (node X2 X2) X0)) X3) X0) (node (node (node X0 (node (node X4 X4) X0)) X5) X0))) X0) ∧ b = X0 :=
  ⟨(l (l (l a))), (l (l (r (l (l a))))), (l (l (r (l (l (l (r (l a)))))))), (r (l (l (r (l a))))), (l (l (r (l (l (r (r (l a)))))))), (r (l (r (r (l a))))), h.1, h.2⟩

theorem c5_intro (X0 X1 X2 X3 X4 X5 : Tr) : c5 (node (node (node X0 (node (node X1 X1) X0)) (node (node (node (node X0 (node (node X2 X2) X0)) X3) X0) (node (node (node X0 (node (node X4 X4) X0)) X5) X0))) X0) X0 := by
  simp [c5, l, r]

def op (a b : Tr) : Tr := if c1 a b then (l (l (r (l a)))) else if c2 a b then (node (node (node (l (l (l a))) (node (node (l (l (r (l (l (r (r (l a)))))))) (l (l (r (l (l (r (r (l a))))))))) (l (l (l a))))) (node (node (l (r (l a))) (l (l (l a)))) (l (r (l a))))) (l (l (l a)))) else if c3 a b then (node (node (node (l (l (l a))) (node (node (l (l (r (l (l (r (r (l a)))))))) (l (l (r (l (l (r (r (l a))))))))) (l (l (l a))))) (node (r (r (l (l (r (l a)))))) (node (node (node (l (l (l a))) (node (node (l (l (r (l (l (l (r (l a)))))))) (l (l (r (l (l (l (r (l a))))))))) (l (l (l a))))) (node (l (r (l (l (r (l a)))))) (r (r (l (l (r (l a)))))))) (l (l (l a)))))) (l (l (l a)))) else if c4 a b then (node (node (node (l (l (l a))) (node (node (l (l (r (l (l (r (r (l a)))))))) (l (l (r (l (l (r (r (l a))))))))) (l (l (l a))))) (node (l (r (l (r (r (l a)))))) (node (node (node (l (l (l a))) (node (node (l (l (r (l (l (l (r (l a)))))))) (l (l (r (l (l (l (r (l a))))))))) (l (l (l a))))) (r (l (l (r (l a)))))) (l (l (l a)))))) (l (l (l a)))) else if c5 a b then (node (node (node (l (l (l a))) (node (node (l (l (r (l (l (r (r (l a)))))))) (l (l (r (l (l (r (r (l a))))))))) (l (l (l a))))) (r (l (r (r (l a)))))) (l (l (l a)))) else node a b

theorem op_free {a b : Tr} (h1 : ¬ c1 a b) (h2 : ¬ c2 a b) (h3 : ¬ c3 a b) (h4 : ¬ c4 a b) (h5 : ¬ c5 a b) : op a b = node a b := by
  rw [op, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_right h5]

theorem op_c1 (X0 X1 X2 : Tr)  : op (node (node (node X0 (node (node X1 X1) X0)) (node (node X2 X0) X2)) X0) X0 = X2 := by
  rw [op, if_pos (c1_intro X0 X1 X2)] <;> rfl

theorem op_c2 (X0 X1 X2 X3 : Tr) (h1 : ¬ c1 (node (node (node X0 (node (node X1 X1) X0)) (node X2 (node (node (node X0 (node (node X3 X3) X0)) (node (node X2 X0) X2)) X0))) X0) X0) : op (node (node (node X0 (node (node X1 X1) X0)) (node X2 (node (node (node X0 (node (node X3 X3) X0)) (node (node X2 X0) X2)) X0))) X0) X0 = (node (node (node X0 (node (node X3 X3) X0)) (node (node X2 X0) X2)) X0) := by
  rw [op, ite_eq_right h1, if_pos (c2_intro X0 X1 X2 X3)] <;> rfl

theorem op_c3 (X0 X1 X2 X3 X4 X5 : Tr) (h1 : ¬ c1 (node (node (node X0 (node (node X1 X1) X0)) (node (node (node (node X0 (node (node X2 X2) X0)) (node X3 X4)) X0) (node (node (node X0 (node (node X5 X5) X0)) (node X4 (node (node (node X0 (node (node X2 X2) X0)) (node X3 X4)) X0))) X0))) X0) X0) (h2 : ¬ c2 (node (node (node X0 (node (node X1 X1) X0)) (node (node (node (node X0 (node (node X2 X2) X0)) (node X3 X4)) X0) (node (node (node X0 (node (node X5 X5) X0)) (node X4 (node (node (node X0 (node (node X2 X2) X0)) (node X3 X4)) X0))) X0))) X0) X0) : op (node (node (node X0 (node (node X1 X1) X0)) (node (node (node (node X0 (node (node X2 X2) X0)) (node X3 X4)) X0) (node (node (node X0 (node (node X5 X5) X0)) (node X4 (node (node (node X0 (node (node X2 X2) X0)) (node X3 X4)) X0))) X0))) X0) X0 = (node (node (node X0 (node (node X5 X5) X0)) (node X4 (node (node (node X0 (node (node X2 X2) X0)) (node X3 X4)) X0))) X0) := by
  rw [op, ite_eq_right h1, ite_eq_right h2, if_pos (c3_intro X0 X1 X2 X3 X4 X5)] <;> rfl

theorem op_c4 (X0 X1 X2 X3 X4 X5 : Tr) (h1 : ¬ c1 (node (node (node X0 (node (node X1 X1) X0)) (node (node (node (node X0 (node (node X2 X2) X0)) X3) X0) (node (node (node X0 (node (node X4 X4) X0)) (node X5 (node (node (node X0 (node (node X2 X2) X0)) X3) X0))) X0))) X0) X0) (h2 : ¬ c2 (node (node (node X0 (node (node X1 X1) X0)) (node (node (node (node X0 (node (node X2 X2) X0)) X3) X0) (node (node (node X0 (node (node X4 X4) X0)) (node X5 (node (node (node X0 (node (node X2 X2) X0)) X3) X0))) X0))) X0) X0) (h3 : ¬ c3 (node (node (node X0 (node (node X1 X1) X0)) (node (node (node (node X0 (node (node X2 X2) X0)) X3) X0) (node (node (node X0 (node (node X4 X4) X0)) (node X5 (node (node (node X0 (node (node X2 X2) X0)) X3) X0))) X0))) X0) X0) : op (node (node (node X0 (node (node X1 X1) X0)) (node (node (node (node X0 (node (node X2 X2) X0)) X3) X0) (node (node (node X0 (node (node X4 X4) X0)) (node X5 (node (node (node X0 (node (node X2 X2) X0)) X3) X0))) X0))) X0) X0 = (node (node (node X0 (node (node X4 X4) X0)) (node X5 (node (node (node X0 (node (node X2 X2) X0)) X3) X0))) X0) := by
  rw [op, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, if_pos (c4_intro X0 X1 X2 X3 X4 X5)] <;> rfl

theorem op_c5 (X0 X1 X2 X3 X4 X5 : Tr) (h1 : ¬ c1 (node (node (node X0 (node (node X1 X1) X0)) (node (node (node (node X0 (node (node X2 X2) X0)) X3) X0) (node (node (node X0 (node (node X4 X4) X0)) X5) X0))) X0) X0) (h2 : ¬ c2 (node (node (node X0 (node (node X1 X1) X0)) (node (node (node (node X0 (node (node X2 X2) X0)) X3) X0) (node (node (node X0 (node (node X4 X4) X0)) X5) X0))) X0) X0) (h3 : ¬ c3 (node (node (node X0 (node (node X1 X1) X0)) (node (node (node (node X0 (node (node X2 X2) X0)) X3) X0) (node (node (node X0 (node (node X4 X4) X0)) X5) X0))) X0) X0) (h4 : ¬ c4 (node (node (node X0 (node (node X1 X1) X0)) (node (node (node (node X0 (node (node X2 X2) X0)) X3) X0) (node (node (node X0 (node (node X4 X4) X0)) X5) X0))) X0) X0) : op (node (node (node X0 (node (node X1 X1) X0)) (node (node (node (node X0 (node (node X2 X2) X0)) X3) X0) (node (node (node X0 (node (node X4 X4) X0)) X5) X0))) X0) X0 = (node (node (node X0 (node (node X4 X4) X0)) X5) X0) := by
  rw [op, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, if_pos (c5_intro X0 X1 X2 X3 X4 X5)] <;> rfl

/-- normal form: no subterm is an instance of a left side -/
def NF : Tr → Prop
  | leaf _ => True
  | node a b => NF a ∧ NF b ∧ ¬ c1 a b ∧ ¬ c2 a b ∧ ¬ c3 a b ∧ ¬ c4 a b ∧ ¬ c5 a b

theorem nf_l {a b : Tr} (h : NF (node a b)) : NF a := h.1

theorem nf_r {a b : Tr} (h : NF (node a b)) : NF b := h.2.1

theorem nf_c1 {a b : Tr} (h : NF (node a b)) : ¬ c1 a b := h.2.2.1

theorem nf_c2 {a b : Tr} (h : NF (node a b)) : ¬ c2 a b := h.2.2.2.1

theorem nf_c3 {a b : Tr} (h : NF (node a b)) : ¬ c3 a b := h.2.2.2.2.1

theorem nf_c4 {a b : Tr} (h : NF (node a b)) : ¬ c4 a b := h.2.2.2.2.2.1

theorem nf_c5 {a b : Tr} (h : NF (node a b)) : ¬ c5 a b := h.2.2.2.2.2.2

theorem nf_mk {a b : Tr} (ha : NF a) (hb : NF b) (h1 : ¬ c1 a b) (h2 : ¬ c2 a b) (h3 : ¬ c3 a b) (h4 : ¬ c4 a b) (h5 : ¬ c5 a b) : NF (node a b) := by
  unfold NF; exact ⟨ha, hb, h1, h2, h3, h4, h5⟩

attribute [irreducible] op c1 c2 c3 c4 c5

theorem ref1 (v0 : Tr) : ¬ c1 v0 v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := (ea).symm
  subst e1
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref2 (v0 : Tr) : ¬ c2 v0 v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := (ea).symm
  subst e1
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref3 (v0 : Tr) : ¬ c3 v0 v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c3_elim h
  have e1 := (ea).symm
  subst e1
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref4 (v0 : Tr) : ¬ c4 v0 v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c4_elim h
  have e1 := (ea).symm
  subst e1
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref5 (v0 : Tr) : ¬ c5 v0 v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c5_elim h
  have e1 := (ea).symm
  subst e1
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref6 (v0 v1 : Tr) : ¬ c1 (node v0 v0) v1 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref7 (v0 v1 : Tr) : ¬ c2 (node v0 v0) v1 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref8 (v0 v1 : Tr) : ¬ c3 (node v0 v0) v1 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref9 (v0 v1 : Tr) : ¬ c4 (node v0 v0) v1 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref10 (v0 v1 : Tr) : ¬ c5 (node v0 v0) v1 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref11 (v0 v1 : Tr) : ¬ c1 v0 (node (node v1 v1) v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := (ea).symm
  subst e1
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref12 (v0 v1 : Tr) : ¬ c2 v0 (node (node v1 v1) v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := (ea).symm
  subst e1
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref13 (v0 v1 : Tr) : ¬ c3 v0 (node (node v1 v1) v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c3_elim h
  have e1 := (ea).symm
  subst e1
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref14 (v0 v1 : Tr) : ¬ c4 v0 (node (node v1 v1) v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c4_elim h
  have e1 := (ea).symm
  subst e1
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref15 (v0 v1 : Tr) : ¬ c5 v0 (node (node v1 v1) v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c5_elim h
  have e1 := (ea).symm
  subst e1
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref16 (v0 v1 v2 : Tr) : ¬ c1 v0 (node (node (node v1 (node (node v2 v2) v1)) (node (node v0 v1) v0)) v1) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := (ea).symm
  subst e1
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))))

theorem ref17 (v0 v1 v2 : Tr) : ¬ c2 v0 (node (node (node v1 (node (node v2 v2) v1)) (node (node v0 v1) v0)) v1) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := (ea).symm
  subst e1
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))))

theorem ref18 (v0 v1 v2 : Tr) : ¬ c3 v0 (node (node (node v1 (node (node v2 v2) v1)) (node (node v0 v1) v0)) v1) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c3_elim h
  have e1 := (ea).symm
  subst e1
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))))

theorem ref19 (v0 v1 v2 : Tr) : ¬ c4 v0 (node (node (node v1 (node (node v2 v2) v1)) (node (node v0 v1) v0)) v1) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c4_elim h
  have e1 := (ea).symm
  subst e1
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))))

theorem ref20 (v0 v1 v2 : Tr) : ¬ c5 v0 (node (node (node v1 (node (node v2 v2) v1)) (node (node v0 v1) v0)) v1) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c5_elim h
  have e1 := (ea).symm
  subst e1
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))))

theorem ref21 (v0 v1 v2 v3 : Tr) : ¬ c1 (node v0 (node (node v1 v1) v0)) (node v2 (node (node (node v0 (node (node v3 v3) v0)) (node (node v2 v0) v2)) v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.l _ _)))))

theorem ref22 (v0 v1 v2 v3 : Tr) : ¬ c2 (node v0 (node (node v1 v1) v0)) (node v2 (node (node (node v0 (node (node v3 v3) v0)) (node (node v2 v0) v2)) v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.l _ _)))))

theorem ref23 (v0 v1 v2 v3 : Tr) : ¬ c3 (node v0 (node (node v1 v1) v0)) (node v2 (node (node (node v0 (node (node v3 v3) v0)) (node (node v2 v0) v2)) v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.l _ _)))))

theorem ref24 (v0 v1 v2 v3 : Tr) : ¬ c4 (node v0 (node (node v1 v1) v0)) (node v2 (node (node (node v0 (node (node v3 v3) v0)) (node (node v2 v0) v2)) v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.l _ _)))))

theorem ref25 (v0 v1 v2 v3 : Tr) : ¬ c5 (node v0 (node (node v1 v1) v0)) (node v2 (node (node (node v0 (node (node v3 v3) v0)) (node (node v2 v0) v2)) v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.l _ _)))))

theorem ref26 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node v0 (node (node v1 v1) v0)) (node v2 (node (node (node v0 (node (node v3 v3) v0)) (node (node v2 v0) v2)) v0))) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  have e7 := e5.2
  subst e7
  exact absurd (congrArg sz e4.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref27 (v0 v1 v2 v3 : Tr) : ¬ c2 (node (node v0 (node (node v1 v1) v0)) (node v2 (node (node (node v0 (node (node v3 v3) v0)) (node (node v2 v0) v2)) v0))) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  exact absurd (congrArg sz e6.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref28 (v0 v1 v2 v3 : Tr) : ¬ c3 (node (node v0 (node (node v1 v1) v0)) (node v2 (node (node (node v0 (node (node v3 v3) v0)) (node (node v2 v0) v2)) v0))) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := (e5.1).symm
  subst e6
  exact absurd (congrArg sz e5.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref29 (v0 v1 v2 v3 : Tr) : ¬ c4 (node (node v0 (node (node v1 v1) v0)) (node v2 (node (node (node v0 (node (node v3 v3) v0)) (node (node v2 v0) v2)) v0))) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := (e5.1).symm
  subst e6
  exact absurd (congrArg sz e5.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref30 (v0 v1 v2 v3 : Tr) : ¬ c5 (node (node v0 (node (node v1 v1) v0)) (node v2 (node (node (node v0 (node (node v3 v3) v0)) (node (node v2 v0) v2)) v0))) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := (e5.1).symm
  subst e6
  exact absurd (congrArg sz e5.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref31 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node (node v0 (node (node v1 v1) v0)) (node v2 (node (node (node v0 (node (node v3 v3) v0)) (node (node v2 v0) v2)) v0))) v0) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := e3.1
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := Tr.node.inj e5.1
  have e7 := e6.1
  subst e7
  have e8 := Tr.node.inj e2.2
  have e9 := (e8.1).symm
  subst e9
  exact absurd (congrArg sz e8.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref32 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node (node v0 (node (node v1 v1) v0)) (node (node v2 v0) v2)) v0) (node (node (node v0 (node (node v3 v3) v0)) (node v2 (node (node (node v0 (node (node v1 v1) v0)) (node (node v2 v0) v2)) v0))) v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := e3.1
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := Tr.node.inj e5.1
  have e7 := e6.1
  subst e7
  have e8 := Tr.node.inj e2.2
  have e9 := Tr.node.inj e8.1
  have e10 := e9.1
  subst e10
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref33 (v0 v1 v2 v3 : Tr) : ¬ c2 (node (node (node v0 (node (node v1 v1) v0)) (node (node v2 v0) v2)) v0) (node (node (node v0 (node (node v3 v3) v0)) (node v2 (node (node (node v0 (node (node v1 v1) v0)) (node (node v2 v0) v2)) v0))) v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := e3.1
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := Tr.node.inj e5.1
  have e7 := e6.1
  subst e7
  have e8 := Tr.node.inj e2.2
  have e9 := e8.1
  subst e9
  exact absurd (congrArg sz e8.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref34 (v0 v1 v2 v3 : Tr) : ¬ c3 (node (node (node v0 (node (node v1 v1) v0)) (node (node v2 v0) v2)) v0) (node (node (node v0 (node (node v3 v3) v0)) (node v2 (node (node (node v0 (node (node v1 v1) v0)) (node (node v2 v0) v2)) v0))) v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := e3.1
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := Tr.node.inj e5.1
  have e7 := e6.1
  subst e7
  have e8 := Tr.node.inj e2.2
  have e9 := Tr.node.inj e8.1
  have e10 := (e9.1).symm
  subst e10
  have e11 := Tr.node.inj e8.2
  have e12 := Tr.node.inj e11.1
  exact absurd (congrArg sz e12.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref35 (v0 v1 v2 v3 : Tr) : ¬ c4 (node (node (node v0 (node (node v1 v1) v0)) (node (node v2 v0) v2)) v0) (node (node (node v0 (node (node v3 v3) v0)) (node v2 (node (node (node v0 (node (node v1 v1) v0)) (node (node v2 v0) v2)) v0))) v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := e3.1
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := Tr.node.inj e5.1
  have e7 := e6.1
  subst e7
  have e8 := Tr.node.inj e2.2
  have e9 := Tr.node.inj e8.1
  have e10 := (e9.1).symm
  subst e10
  have e11 := Tr.node.inj e8.2
  have e12 := Tr.node.inj e11.1
  exact absurd (congrArg sz e12.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref36 (v0 v1 v2 v3 : Tr) : ¬ c5 (node (node (node v0 (node (node v1 v1) v0)) (node (node v2 v0) v2)) v0) (node (node (node v0 (node (node v3 v3) v0)) (node v2 (node (node (node v0 (node (node v1 v1) v0)) (node (node v2 v0) v2)) v0))) v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := e3.1
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := Tr.node.inj e5.1
  have e7 := e6.1
  subst e7
  have e8 := Tr.node.inj e2.2
  have e9 := Tr.node.inj e8.1
  have e10 := (e9.1).symm
  subst e10
  have e11 := Tr.node.inj e8.2
  have e12 := Tr.node.inj e11.1
  exact absurd (congrArg sz e12.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref37 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node v0 (node (node v1 v1) v0)) (node (node (node (node v0 (node (node v2 v2) v0)) (node (node v3 v0) v3)) v0) (node (node (node v0 (node (node v4 v4) v0)) (node v3 (node (node (node v0 (node (node v2 v2) v0)) (node (node v3 v0) v3)) v0))) v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.l _ _)))))

theorem ref38 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node v0 (node (node v1 v1) v0)) (node (node (node (node v0 (node (node v2 v2) v0)) (node (node v3 v0) v3)) v0) (node (node (node v0 (node (node v4 v4) v0)) (node v3 (node (node (node v0 (node (node v2 v2) v0)) (node (node v3 v0) v3)) v0))) v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.l _ _)))))

theorem ref39 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node v0 (node (node v1 v1) v0)) (node (node (node (node v0 (node (node v2 v2) v0)) (node (node v3 v0) v3)) v0) (node (node (node v0 (node (node v4 v4) v0)) (node v3 (node (node (node v0 (node (node v2 v2) v0)) (node (node v3 v0) v3)) v0))) v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.l _ _)))))

theorem ref40 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node v0 (node (node v1 v1) v0)) (node (node (node (node v0 (node (node v2 v2) v0)) (node (node v3 v0) v3)) v0) (node (node (node v0 (node (node v4 v4) v0)) (node v3 (node (node (node v0 (node (node v2 v2) v0)) (node (node v3 v0) v3)) v0))) v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.l _ _)))))

theorem ref41 (v0 v1 v2 v3 v4 : Tr) : ¬ c5 (node v0 (node (node v1 v1) v0)) (node (node (node (node v0 (node (node v2 v2) v0)) (node (node v3 v0) v3)) v0) (node (node (node v0 (node (node v4 v4) v0)) (node v3 (node (node (node v0 (node (node v2 v2) v0)) (node (node v3 v0) v3)) v0))) v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.l _ _)))))

theorem ref42 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node (node v0 (node (node v1 v1) v0)) (node (node (node (node v0 (node (node v2 v2) v0)) (node (node v3 v0) v3)) v0) (node (node (node v0 (node (node v4 v4) v0)) (node v3 (node (node (node v0 (node (node v2 v2) v0)) (node (node v3 v0) v3)) v0))) v0))) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  have e7 := e5.2
  subst e7
  exact absurd (congrArg sz e4.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref43 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node (node v0 (node (node v1 v1) v0)) (node (node (node (node v0 (node (node v2 v2) v0)) (node (node v3 v0) v3)) v0) (node (node (node v0 (node (node v4 v4) v0)) (node v3 (node (node (node v0 (node (node v2 v2) v0)) (node (node v3 v0) v3)) v0))) v0))) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  exact absurd (congrArg sz e6.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref44 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node (node v0 (node (node v1 v1) v0)) (node (node (node (node v0 (node (node v2 v2) v0)) (node (node v3 v0) v3)) v0) (node (node (node v0 (node (node v4 v4) v0)) (node v3 (node (node (node v0 (node (node v2 v2) v0)) (node (node v3 v0) v3)) v0))) v0))) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := (e5.1).symm
  subst e6
  exact absurd (congrArg sz e5.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref45 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node (node v0 (node (node v1 v1) v0)) (node (node (node (node v0 (node (node v2 v2) v0)) (node (node v3 v0) v3)) v0) (node (node (node v0 (node (node v4 v4) v0)) (node v3 (node (node (node v0 (node (node v2 v2) v0)) (node (node v3 v0) v3)) v0))) v0))) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := (e5.1).symm
  subst e6
  exact absurd (congrArg sz e5.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref46 (v0 v1 v2 v3 v4 : Tr) : ¬ c5 (node (node v0 (node (node v1 v1) v0)) (node (node (node (node v0 (node (node v2 v2) v0)) (node (node v3 v0) v3)) v0) (node (node (node v0 (node (node v4 v4) v0)) (node v3 (node (node (node v0 (node (node v2 v2) v0)) (node (node v3 v0) v3)) v0))) v0))) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := (e5.1).symm
  subst e6
  exact absurd (congrArg sz e5.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref47 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node (node (node v0 (node (node v1 v1) v0)) (node (node (node (node v0 (node (node v2 v2) v0)) (node (node v3 v0) v3)) v0) (node (node (node v0 (node (node v4 v4) v0)) (node v3 (node (node (node v0 (node (node v2 v2) v0)) (node (node v3 v0) v3)) v0))) v0))) v0) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := e3.1
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := Tr.node.inj e5.1
  have e7 := e6.1
  subst e7
  have e8 := Tr.node.inj e2.2
  have e9 := Tr.node.inj e8.1
  have e10 := e9.1
  subst e10
  have e11 := Tr.node.inj e8.2
  have e12 := Tr.node.inj e11.1
  exact absurd (congrArg sz e12.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref48 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node (node (node v0 (node (node v1 v1) v0)) (node (node (node (node v0 (node (node v2 v2) v0)) (node (node v3 v0) v3)) v0) (node (node (node v0 (node (node v4 v4) v0)) (node v3 (node (node (node v0 (node (node v2 v2) v0)) (node (node v3 v0) v3)) v0))) v0))) v0) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := e3.1
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := Tr.node.inj e5.1
  have e7 := e6.1
  subst e7
  have e8 := Tr.node.inj e2.2
  have e9 := e8.1
  subst e9
  have e10 := Tr.node.inj e8.2
  have e11 := Tr.node.inj e10.1
  have e12 := Tr.node.inj e11.1
  have e13 := Tr.node.inj e12.2
  have e14 := Tr.node.inj e13.1
  have e15 := e14.1
  subst e15
  have e16 := Tr.node.inj e11.2
  exact absurd (congrArg sz e16.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _)))))))

theorem ref49 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 (node (node (node v0 (node (node v1 v1) v0)) (node v2 (node (node (node v0 (node (node v3 v3) v0)) (node v4 v2)) v0))) v0) (node (node (node v0 (node (node v5 v5) v0)) (node (node (node (node v0 (node (node v3 v3) v0)) (node v4 v2)) v0) (node (node (node v0 (node (node v1 v1) v0)) (node v2 (node (node (node v0 (node (node v3 v3) v0)) (node v4 v2)) v0))) v0))) v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := e3.1
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := Tr.node.inj e5.1
  have e7 := e6.1
  subst e7
  have e8 := Tr.node.inj e2.2
  have e9 := (e8.1).symm
  subst e9
  exact absurd (congrArg sz e8.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tr (Psub.l _ _))))))

theorem ref50 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 (node (node (node v0 (node (node v1 v1) v0)) (node v2 (node (node (node v0 (node (node v3 v3) v0)) (node v4 v2)) v0))) v0) (node (node (node v0 (node (node v5 v5) v0)) (node (node (node (node v0 (node (node v3 v3) v0)) (node v4 v2)) v0) (node (node (node v0 (node (node v1 v1) v0)) (node v2 (node (node (node v0 (node (node v3 v3) v0)) (node v4 v2)) v0))) v0))) v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := e3.1
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := Tr.node.inj e5.1
  have e7 := e6.1
  subst e7
  have e8 := Tr.node.inj e2.2
  have e9 := e8.1
  subst e9
  have e10 := Tr.node.inj e8.2
  have e11 := Tr.node.inj e10.1
  have e12 := Tr.node.inj e11.1
  have e13 := Tr.node.inj e12.2
  have e14 := Tr.node.inj e13.1
  have e15 := e14.1
  subst e15
  have e16 := Tr.node.inj e11.2
  have e17 := (e16.1).symm
  subst e17
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref51 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c3 (node (node (node v0 (node (node v1 v1) v0)) (node v2 (node (node (node v0 (node (node v3 v3) v0)) (node v4 v2)) v0))) v0) (node (node (node v0 (node (node v5 v5) v0)) (node (node (node (node v0 (node (node v3 v3) v0)) (node v4 v2)) v0) (node (node (node v0 (node (node v1 v1) v0)) (node v2 (node (node (node v0 (node (node v3 v3) v0)) (node v4 v2)) v0))) v0))) v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := e3.1
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := Tr.node.inj e5.1
  have e7 := e6.1
  subst e7
  have e8 := Tr.node.inj e2.2
  have e9 := (e8.1).symm
  subst e9
  have e10 := Tr.node.inj e8.2
  have e11 := Tr.node.inj e10.1
  have e12 := Tr.node.inj e11.1
  have e13 := Tr.node.inj e12.2
  have e14 := Tr.node.inj e13.1
  have e15 := e14.1
  subst e15
  have e16 := Tr.node.inj e11.2
  have e17 := e16.1
  subst e17
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref52 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c4 (node (node (node v0 (node (node v1 v1) v0)) (node v2 (node (node (node v0 (node (node v3 v3) v0)) (node v4 v2)) v0))) v0) (node (node (node v0 (node (node v5 v5) v0)) (node (node (node (node v0 (node (node v3 v3) v0)) (node v4 v2)) v0) (node (node (node v0 (node (node v1 v1) v0)) (node v2 (node (node (node v0 (node (node v3 v3) v0)) (node v4 v2)) v0))) v0))) v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := e3.1
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := Tr.node.inj e5.1
  have e7 := e6.1
  subst e7
  have e8 := Tr.node.inj e2.2
  have e9 := (e8.1).symm
  subst e9
  have e10 := Tr.node.inj e8.2
  have e11 := Tr.node.inj e10.1
  have e12 := Tr.node.inj e11.1
  have e13 := Tr.node.inj e12.2
  have e14 := Tr.node.inj e13.1
  have e15 := e14.1
  subst e15
  have e16 := Tr.node.inj e11.2
  have e17 := e16.1
  subst e17
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref53 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c5 (node (node (node v0 (node (node v1 v1) v0)) (node v2 (node (node (node v0 (node (node v3 v3) v0)) (node v4 v2)) v0))) v0) (node (node (node v0 (node (node v5 v5) v0)) (node (node (node (node v0 (node (node v3 v3) v0)) (node v4 v2)) v0) (node (node (node v0 (node (node v1 v1) v0)) (node v2 (node (node (node v0 (node (node v3 v3) v0)) (node v4 v2)) v0))) v0))) v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := e3.1
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := Tr.node.inj e5.1
  have e7 := e6.1
  subst e7
  have e8 := Tr.node.inj e2.2
  have e9 := (e8.1).symm
  subst e9
  have e10 := Tr.node.inj e8.2
  have e11 := Tr.node.inj e10.1
  have e12 := Tr.node.inj e11.1
  have e13 := Tr.node.inj e12.2
  have e14 := Tr.node.inj e13.1
  have e15 := e14.1
  subst e15
  have e16 := e11.2
  subst e16
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref54 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c1 (node v0 (node (node v1 v1) v0)) (node (node (node (node v0 (node (node v2 v2) v0)) (node v3 (node (node (node v0 (node (node v4 v4) v0)) (node v5 v3)) v0))) v0) (node (node (node v0 (node (node v6 v6) v0)) (node (node (node (node v0 (node (node v4 v4) v0)) (node v5 v3)) v0) (node (node (node v0 (node (node v2 v2) v0)) (node v3 (node (node (node v0 (node (node v4 v4) v0)) (node v5 v3)) v0))) v0))) v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.l _ _)))))

theorem ref55 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c2 (node v0 (node (node v1 v1) v0)) (node (node (node (node v0 (node (node v2 v2) v0)) (node v3 (node (node (node v0 (node (node v4 v4) v0)) (node v5 v3)) v0))) v0) (node (node (node v0 (node (node v6 v6) v0)) (node (node (node (node v0 (node (node v4 v4) v0)) (node v5 v3)) v0) (node (node (node v0 (node (node v2 v2) v0)) (node v3 (node (node (node v0 (node (node v4 v4) v0)) (node v5 v3)) v0))) v0))) v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.l _ _)))))

theorem ref56 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c3 (node v0 (node (node v1 v1) v0)) (node (node (node (node v0 (node (node v2 v2) v0)) (node v3 (node (node (node v0 (node (node v4 v4) v0)) (node v5 v3)) v0))) v0) (node (node (node v0 (node (node v6 v6) v0)) (node (node (node (node v0 (node (node v4 v4) v0)) (node v5 v3)) v0) (node (node (node v0 (node (node v2 v2) v0)) (node v3 (node (node (node v0 (node (node v4 v4) v0)) (node v5 v3)) v0))) v0))) v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.l _ _)))))

theorem ref57 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c4 (node v0 (node (node v1 v1) v0)) (node (node (node (node v0 (node (node v2 v2) v0)) (node v3 (node (node (node v0 (node (node v4 v4) v0)) (node v5 v3)) v0))) v0) (node (node (node v0 (node (node v6 v6) v0)) (node (node (node (node v0 (node (node v4 v4) v0)) (node v5 v3)) v0) (node (node (node v0 (node (node v2 v2) v0)) (node v3 (node (node (node v0 (node (node v4 v4) v0)) (node v5 v3)) v0))) v0))) v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.l _ _)))))

theorem ref58 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c5 (node v0 (node (node v1 v1) v0)) (node (node (node (node v0 (node (node v2 v2) v0)) (node v3 (node (node (node v0 (node (node v4 v4) v0)) (node v5 v3)) v0))) v0) (node (node (node v0 (node (node v6 v6) v0)) (node (node (node (node v0 (node (node v4 v4) v0)) (node v5 v3)) v0) (node (node (node v0 (node (node v2 v2) v0)) (node v3 (node (node (node v0 (node (node v4 v4) v0)) (node v5 v3)) v0))) v0))) v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.l _ _)))))

theorem ref59 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c1 (node (node v0 (node (node v1 v1) v0)) (node (node (node (node v0 (node (node v2 v2) v0)) (node v3 (node (node (node v0 (node (node v4 v4) v0)) (node v5 v3)) v0))) v0) (node (node (node v0 (node (node v6 v6) v0)) (node (node (node (node v0 (node (node v4 v4) v0)) (node v5 v3)) v0) (node (node (node v0 (node (node v2 v2) v0)) (node v3 (node (node (node v0 (node (node v4 v4) v0)) (node v5 v3)) v0))) v0))) v0))) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  have e7 := e5.2
  subst e7
  exact absurd (congrArg sz e4.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref60 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c2 (node (node v0 (node (node v1 v1) v0)) (node (node (node (node v0 (node (node v2 v2) v0)) (node v3 (node (node (node v0 (node (node v4 v4) v0)) (node v5 v3)) v0))) v0) (node (node (node v0 (node (node v6 v6) v0)) (node (node (node (node v0 (node (node v4 v4) v0)) (node v5 v3)) v0) (node (node (node v0 (node (node v2 v2) v0)) (node v3 (node (node (node v0 (node (node v4 v4) v0)) (node v5 v3)) v0))) v0))) v0))) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  exact absurd (congrArg sz e6.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref61 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c3 (node (node v0 (node (node v1 v1) v0)) (node (node (node (node v0 (node (node v2 v2) v0)) (node v3 (node (node (node v0 (node (node v4 v4) v0)) (node v5 v3)) v0))) v0) (node (node (node v0 (node (node v6 v6) v0)) (node (node (node (node v0 (node (node v4 v4) v0)) (node v5 v3)) v0) (node (node (node v0 (node (node v2 v2) v0)) (node v3 (node (node (node v0 (node (node v4 v4) v0)) (node v5 v3)) v0))) v0))) v0))) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := (e5.1).symm
  subst e6
  exact absurd (congrArg sz e5.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref62 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c4 (node (node v0 (node (node v1 v1) v0)) (node (node (node (node v0 (node (node v2 v2) v0)) (node v3 (node (node (node v0 (node (node v4 v4) v0)) (node v5 v3)) v0))) v0) (node (node (node v0 (node (node v6 v6) v0)) (node (node (node (node v0 (node (node v4 v4) v0)) (node v5 v3)) v0) (node (node (node v0 (node (node v2 v2) v0)) (node v3 (node (node (node v0 (node (node v4 v4) v0)) (node v5 v3)) v0))) v0))) v0))) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := (e5.1).symm
  subst e6
  exact absurd (congrArg sz e5.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref63 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c5 (node (node v0 (node (node v1 v1) v0)) (node (node (node (node v0 (node (node v2 v2) v0)) (node v3 (node (node (node v0 (node (node v4 v4) v0)) (node v5 v3)) v0))) v0) (node (node (node v0 (node (node v6 v6) v0)) (node (node (node (node v0 (node (node v4 v4) v0)) (node v5 v3)) v0) (node (node (node v0 (node (node v2 v2) v0)) (node v3 (node (node (node v0 (node (node v4 v4) v0)) (node v5 v3)) v0))) v0))) v0))) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := (e5.1).symm
  subst e6
  exact absurd (congrArg sz e5.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref64 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c1 (node (node (node v0 (node (node v1 v1) v0)) (node (node (node (node v0 (node (node v2 v2) v0)) (node v3 (node (node (node v0 (node (node v4 v4) v0)) (node v5 v3)) v0))) v0) (node (node (node v0 (node (node v6 v6) v0)) (node (node (node (node v0 (node (node v4 v4) v0)) (node v5 v3)) v0) (node (node (node v0 (node (node v2 v2) v0)) (node v3 (node (node (node v0 (node (node v4 v4) v0)) (node v5 v3)) v0))) v0))) v0))) v0) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := e3.1
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := Tr.node.inj e5.1
  have e7 := e6.1
  subst e7
  have e8 := Tr.node.inj e2.2
  have e9 := Tr.node.inj e8.1
  have e10 := e9.1
  subst e10
  have e11 := Tr.node.inj e8.2
  have e12 := Tr.node.inj e11.1
  exact absurd (congrArg sz e12.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref65 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c2 (node (node (node v0 (node (node v1 v1) v0)) (node (node (node (node v0 (node (node v2 v2) v0)) (node v3 (node (node (node v0 (node (node v4 v4) v0)) (node v5 v3)) v0))) v0) (node (node (node v0 (node (node v6 v6) v0)) (node (node (node (node v0 (node (node v4 v4) v0)) (node v5 v3)) v0) (node (node (node v0 (node (node v2 v2) v0)) (node v3 (node (node (node v0 (node (node v4 v4) v0)) (node v5 v3)) v0))) v0))) v0))) v0) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := e3.1
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := Tr.node.inj e5.1
  have e7 := e6.1
  subst e7
  have e8 := Tr.node.inj e2.2
  have e9 := e8.1
  subst e9
  have e10 := Tr.node.inj e8.2
  have e11 := Tr.node.inj e10.1
  have e12 := Tr.node.inj e11.1
  have e13 := Tr.node.inj e12.2
  have e14 := Tr.node.inj e13.1
  have e15 := e14.1
  subst e15
  have e16 := Tr.node.inj e11.2
  have e17 := Tr.node.inj e16.1
  have e18 := Tr.node.inj e17.1
  have e19 := Tr.node.inj e18.1
  exact absurd (congrArg sz e19.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref66 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 (node (node (node v0 (node (node v1 v1) v0)) (node v2 (node (node (node v0 (node (node v3 v3) v0)) v4) v0))) v0) (node (node (node v0 (node (node v5 v5) v0)) (node (node (node (node v0 (node (node v3 v3) v0)) v4) v0) (node (node (node v0 (node (node v1 v1) v0)) (node v2 (node (node (node v0 (node (node v3 v3) v0)) v4) v0))) v0))) v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := e3.1
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := Tr.node.inj e5.1
  have e7 := e6.1
  subst e7
  have e8 := Tr.node.inj e2.2
  have e9 := (e8.1).symm
  subst e9
  have e10 := e8.2
  subst e10
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref67 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 (node (node (node v0 (node (node v1 v1) v0)) (node v2 (node (node (node v0 (node (node v3 v3) v0)) v4) v0))) v0) (node (node (node v0 (node (node v5 v5) v0)) (node (node (node (node v0 (node (node v3 v3) v0)) v4) v0) (node (node (node v0 (node (node v1 v1) v0)) (node v2 (node (node (node v0 (node (node v3 v3) v0)) v4) v0))) v0))) v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := e3.1
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := Tr.node.inj e5.1
  have e7 := e6.1
  subst e7
  have e8 := Tr.node.inj e2.2
  have e9 := e8.1
  subst e9
  have e10 := Tr.node.inj e8.2
  have e11 := Tr.node.inj e10.1
  have e12 := Tr.node.inj e11.1
  have e13 := Tr.node.inj e12.2
  have e14 := Tr.node.inj e13.1
  have e15 := e14.1
  subst e15
  have e16 := (e11.2).symm
  subst e16
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref68 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c3 (node (node (node v0 (node (node v1 v1) v0)) (node v2 (node (node (node v0 (node (node v3 v3) v0)) v4) v0))) v0) (node (node (node v0 (node (node v5 v5) v0)) (node (node (node (node v0 (node (node v3 v3) v0)) v4) v0) (node (node (node v0 (node (node v1 v1) v0)) (node v2 (node (node (node v0 (node (node v3 v3) v0)) v4) v0))) v0))) v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := e3.1
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := Tr.node.inj e5.1
  have e7 := e6.1
  subst e7
  have e8 := Tr.node.inj e2.2
  have e9 := (e8.1).symm
  subst e9
  have e10 := Tr.node.inj e8.2
  have e11 := Tr.node.inj e10.1
  have e12 := Tr.node.inj e11.1
  have e13 := Tr.node.inj e12.2
  have e14 := Tr.node.inj e13.1
  have e15 := e14.1
  subst e15
  have e16 := (e11.2).symm
  subst e16
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref69 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c4 (node (node (node v0 (node (node v1 v1) v0)) (node v2 (node (node (node v0 (node (node v3 v3) v0)) v4) v0))) v0) (node (node (node v0 (node (node v5 v5) v0)) (node (node (node (node v0 (node (node v3 v3) v0)) v4) v0) (node (node (node v0 (node (node v1 v1) v0)) (node v2 (node (node (node v0 (node (node v3 v3) v0)) v4) v0))) v0))) v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := e3.1
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := Tr.node.inj e5.1
  have e7 := e6.1
  subst e7
  have e8 := Tr.node.inj e2.2
  have e9 := (e8.1).symm
  subst e9
  have e10 := Tr.node.inj e8.2
  have e11 := Tr.node.inj e10.1
  have e12 := Tr.node.inj e11.1
  have e13 := Tr.node.inj e12.2
  have e14 := Tr.node.inj e13.1
  have e15 := e14.1
  subst e15
  have e16 := (e11.2).symm
  subst e16
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref70 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c5 (node (node (node v0 (node (node v1 v1) v0)) (node v2 (node (node (node v0 (node (node v3 v3) v0)) v4) v0))) v0) (node (node (node v0 (node (node v5 v5) v0)) (node (node (node (node v0 (node (node v3 v3) v0)) v4) v0) (node (node (node v0 (node (node v1 v1) v0)) (node v2 (node (node (node v0 (node (node v3 v3) v0)) v4) v0))) v0))) v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := e3.1
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := Tr.node.inj e5.1
  have e7 := e6.1
  subst e7
  have e8 := Tr.node.inj e2.2
  have e9 := (e8.1).symm
  subst e9
  have e10 := Tr.node.inj e8.2
  have e11 := Tr.node.inj e10.1
  have e12 := Tr.node.inj e11.1
  have e13 := Tr.node.inj e12.2
  have e14 := Tr.node.inj e13.1
  have e15 := e14.1
  subst e15
  have e16 := e11.2
  subst e16
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref71 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c1 (node v0 (node (node v1 v1) v0)) (node (node (node (node v0 (node (node v2 v2) v0)) (node v3 (node (node (node v0 (node (node v4 v4) v0)) v5) v0))) v0) (node (node (node v0 (node (node v6 v6) v0)) (node (node (node (node v0 (node (node v4 v4) v0)) v5) v0) (node (node (node v0 (node (node v2 v2) v0)) (node v3 (node (node (node v0 (node (node v4 v4) v0)) v5) v0))) v0))) v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.l _ _)))))

theorem ref72 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c2 (node v0 (node (node v1 v1) v0)) (node (node (node (node v0 (node (node v2 v2) v0)) (node v3 (node (node (node v0 (node (node v4 v4) v0)) v5) v0))) v0) (node (node (node v0 (node (node v6 v6) v0)) (node (node (node (node v0 (node (node v4 v4) v0)) v5) v0) (node (node (node v0 (node (node v2 v2) v0)) (node v3 (node (node (node v0 (node (node v4 v4) v0)) v5) v0))) v0))) v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.l _ _)))))

theorem ref73 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c3 (node v0 (node (node v1 v1) v0)) (node (node (node (node v0 (node (node v2 v2) v0)) (node v3 (node (node (node v0 (node (node v4 v4) v0)) v5) v0))) v0) (node (node (node v0 (node (node v6 v6) v0)) (node (node (node (node v0 (node (node v4 v4) v0)) v5) v0) (node (node (node v0 (node (node v2 v2) v0)) (node v3 (node (node (node v0 (node (node v4 v4) v0)) v5) v0))) v0))) v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.l _ _)))))

theorem ref74 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c4 (node v0 (node (node v1 v1) v0)) (node (node (node (node v0 (node (node v2 v2) v0)) (node v3 (node (node (node v0 (node (node v4 v4) v0)) v5) v0))) v0) (node (node (node v0 (node (node v6 v6) v0)) (node (node (node (node v0 (node (node v4 v4) v0)) v5) v0) (node (node (node v0 (node (node v2 v2) v0)) (node v3 (node (node (node v0 (node (node v4 v4) v0)) v5) v0))) v0))) v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.l _ _)))))

theorem ref75 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c5 (node v0 (node (node v1 v1) v0)) (node (node (node (node v0 (node (node v2 v2) v0)) (node v3 (node (node (node v0 (node (node v4 v4) v0)) v5) v0))) v0) (node (node (node v0 (node (node v6 v6) v0)) (node (node (node (node v0 (node (node v4 v4) v0)) v5) v0) (node (node (node v0 (node (node v2 v2) v0)) (node v3 (node (node (node v0 (node (node v4 v4) v0)) v5) v0))) v0))) v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.l _ _)))))

theorem ref76 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c1 (node (node v0 (node (node v1 v1) v0)) (node (node (node (node v0 (node (node v2 v2) v0)) (node v3 (node (node (node v0 (node (node v4 v4) v0)) v5) v0))) v0) (node (node (node v0 (node (node v6 v6) v0)) (node (node (node (node v0 (node (node v4 v4) v0)) v5) v0) (node (node (node v0 (node (node v2 v2) v0)) (node v3 (node (node (node v0 (node (node v4 v4) v0)) v5) v0))) v0))) v0))) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  have e7 := e5.2
  subst e7
  exact absurd (congrArg sz e4.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref77 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c2 (node (node v0 (node (node v1 v1) v0)) (node (node (node (node v0 (node (node v2 v2) v0)) (node v3 (node (node (node v0 (node (node v4 v4) v0)) v5) v0))) v0) (node (node (node v0 (node (node v6 v6) v0)) (node (node (node (node v0 (node (node v4 v4) v0)) v5) v0) (node (node (node v0 (node (node v2 v2) v0)) (node v3 (node (node (node v0 (node (node v4 v4) v0)) v5) v0))) v0))) v0))) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  exact absurd (congrArg sz e6.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref78 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c3 (node (node v0 (node (node v1 v1) v0)) (node (node (node (node v0 (node (node v2 v2) v0)) (node v3 (node (node (node v0 (node (node v4 v4) v0)) v5) v0))) v0) (node (node (node v0 (node (node v6 v6) v0)) (node (node (node (node v0 (node (node v4 v4) v0)) v5) v0) (node (node (node v0 (node (node v2 v2) v0)) (node v3 (node (node (node v0 (node (node v4 v4) v0)) v5) v0))) v0))) v0))) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := (e5.1).symm
  subst e6
  exact absurd (congrArg sz e5.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref79 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c4 (node (node v0 (node (node v1 v1) v0)) (node (node (node (node v0 (node (node v2 v2) v0)) (node v3 (node (node (node v0 (node (node v4 v4) v0)) v5) v0))) v0) (node (node (node v0 (node (node v6 v6) v0)) (node (node (node (node v0 (node (node v4 v4) v0)) v5) v0) (node (node (node v0 (node (node v2 v2) v0)) (node v3 (node (node (node v0 (node (node v4 v4) v0)) v5) v0))) v0))) v0))) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := (e5.1).symm
  subst e6
  exact absurd (congrArg sz e5.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref80 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c5 (node (node v0 (node (node v1 v1) v0)) (node (node (node (node v0 (node (node v2 v2) v0)) (node v3 (node (node (node v0 (node (node v4 v4) v0)) v5) v0))) v0) (node (node (node v0 (node (node v6 v6) v0)) (node (node (node (node v0 (node (node v4 v4) v0)) v5) v0) (node (node (node v0 (node (node v2 v2) v0)) (node v3 (node (node (node v0 (node (node v4 v4) v0)) v5) v0))) v0))) v0))) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := (e5.1).symm
  subst e6
  exact absurd (congrArg sz e5.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref81 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c1 (node (node (node v0 (node (node v1 v1) v0)) (node (node (node (node v0 (node (node v2 v2) v0)) (node v3 (node (node (node v0 (node (node v4 v4) v0)) v5) v0))) v0) (node (node (node v0 (node (node v6 v6) v0)) (node (node (node (node v0 (node (node v4 v4) v0)) v5) v0) (node (node (node v0 (node (node v2 v2) v0)) (node v3 (node (node (node v0 (node (node v4 v4) v0)) v5) v0))) v0))) v0))) v0) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := e3.1
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := Tr.node.inj e5.1
  have e7 := e6.1
  subst e7
  have e8 := Tr.node.inj e2.2
  have e9 := Tr.node.inj e8.1
  have e10 := e9.1
  subst e10
  have e11 := Tr.node.inj e8.2
  have e12 := Tr.node.inj e11.1
  exact absurd (congrArg sz e12.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref82 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c2 (node (node (node v0 (node (node v1 v1) v0)) (node (node (node (node v0 (node (node v2 v2) v0)) (node v3 (node (node (node v0 (node (node v4 v4) v0)) v5) v0))) v0) (node (node (node v0 (node (node v6 v6) v0)) (node (node (node (node v0 (node (node v4 v4) v0)) v5) v0) (node (node (node v0 (node (node v2 v2) v0)) (node v3 (node (node (node v0 (node (node v4 v4) v0)) v5) v0))) v0))) v0))) v0) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := e3.1
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := Tr.node.inj e5.1
  have e7 := e6.1
  subst e7
  have e8 := Tr.node.inj e2.2
  have e9 := e8.1
  subst e9
  have e10 := Tr.node.inj e8.2
  have e11 := Tr.node.inj e10.1
  have e12 := Tr.node.inj e11.1
  have e13 := Tr.node.inj e12.2
  have e14 := Tr.node.inj e13.1
  have e15 := e14.1
  subst e15
  have e16 := Tr.node.inj e11.2
  have e17 := Tr.node.inj e16.1
  have e18 := Tr.node.inj e17.1
  have e19 := Tr.node.inj e18.1
  exact absurd (congrArg sz e19.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref83 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 (node (node (node v0 (node (node v1 v1) v0)) v2) v0) (node (node (node v0 (node (node v3 v3) v0)) (node (node (node (node v0 (node (node v4 v4) v0)) v5) v0) (node (node (node v0 (node (node v1 v1) v0)) v2) v0))) v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := e3.1
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := Tr.node.inj e5.1
  have e7 := e6.1
  subst e7
  have e8 := (e2.2).symm
  subst e8
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref84 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 (node (node (node v0 (node (node v1 v1) v0)) v2) v0) (node (node (node v0 (node (node v3 v3) v0)) (node (node (node (node v0 (node (node v4 v4) v0)) v5) v0) (node (node (node v0 (node (node v1 v1) v0)) v2) v0))) v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := e3.1
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := Tr.node.inj e5.1
  have e7 := e6.1
  subst e7
  have e8 := (e2.2).symm
  subst e8
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref85 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c3 (node (node (node v0 (node (node v1 v1) v0)) v2) v0) (node (node (node v0 (node (node v3 v3) v0)) (node (node (node (node v0 (node (node v4 v4) v0)) v5) v0) (node (node (node v0 (node (node v1 v1) v0)) v2) v0))) v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := e3.1
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := Tr.node.inj e5.1
  have e7 := e6.1
  subst e7
  have e8 := (e2.2).symm
  subst e8
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref86 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c4 (node (node (node v0 (node (node v1 v1) v0)) v2) v0) (node (node (node v0 (node (node v3 v3) v0)) (node (node (node (node v0 (node (node v4 v4) v0)) v5) v0) (node (node (node v0 (node (node v1 v1) v0)) v2) v0))) v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := e3.1
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := Tr.node.inj e5.1
  have e7 := e6.1
  subst e7
  have e8 := (e2.2).symm
  subst e8
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref87 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c5 (node (node (node v0 (node (node v1 v1) v0)) v2) v0) (node (node (node v0 (node (node v3 v3) v0)) (node (node (node (node v0 (node (node v4 v4) v0)) v5) v0) (node (node (node v0 (node (node v1 v1) v0)) v2) v0))) v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := e3.1
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := Tr.node.inj e5.1
  have e7 := e6.1
  subst e7
  have e8 := (e2.2).symm
  subst e8
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref88 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c1 (node v0 (node (node v1 v1) v0)) (node (node (node (node v0 (node (node v2 v2) v0)) v3) v0) (node (node (node v0 (node (node v4 v4) v0)) (node (node (node (node v0 (node (node v5 v5) v0)) v6) v0) (node (node (node v0 (node (node v2 v2) v0)) v3) v0))) v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.l _ _)))))

theorem ref89 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c2 (node v0 (node (node v1 v1) v0)) (node (node (node (node v0 (node (node v2 v2) v0)) v3) v0) (node (node (node v0 (node (node v4 v4) v0)) (node (node (node (node v0 (node (node v5 v5) v0)) v6) v0) (node (node (node v0 (node (node v2 v2) v0)) v3) v0))) v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.l _ _)))))

theorem ref90 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c3 (node v0 (node (node v1 v1) v0)) (node (node (node (node v0 (node (node v2 v2) v0)) v3) v0) (node (node (node v0 (node (node v4 v4) v0)) (node (node (node (node v0 (node (node v5 v5) v0)) v6) v0) (node (node (node v0 (node (node v2 v2) v0)) v3) v0))) v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.l _ _)))))

theorem ref91 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c4 (node v0 (node (node v1 v1) v0)) (node (node (node (node v0 (node (node v2 v2) v0)) v3) v0) (node (node (node v0 (node (node v4 v4) v0)) (node (node (node (node v0 (node (node v5 v5) v0)) v6) v0) (node (node (node v0 (node (node v2 v2) v0)) v3) v0))) v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.l _ _)))))

theorem ref92 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c5 (node v0 (node (node v1 v1) v0)) (node (node (node (node v0 (node (node v2 v2) v0)) v3) v0) (node (node (node v0 (node (node v4 v4) v0)) (node (node (node (node v0 (node (node v5 v5) v0)) v6) v0) (node (node (node v0 (node (node v2 v2) v0)) v3) v0))) v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.l _ _)))))

theorem ref93 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c1 (node (node v0 (node (node v1 v1) v0)) (node (node (node (node v0 (node (node v2 v2) v0)) v3) v0) (node (node (node v0 (node (node v4 v4) v0)) (node (node (node (node v0 (node (node v5 v5) v0)) v6) v0) (node (node (node v0 (node (node v2 v2) v0)) v3) v0))) v0))) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  have e7 := e5.2
  subst e7
  exact absurd (congrArg sz e4.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref94 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c2 (node (node v0 (node (node v1 v1) v0)) (node (node (node (node v0 (node (node v2 v2) v0)) v3) v0) (node (node (node v0 (node (node v4 v4) v0)) (node (node (node (node v0 (node (node v5 v5) v0)) v6) v0) (node (node (node v0 (node (node v2 v2) v0)) v3) v0))) v0))) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  exact absurd (congrArg sz e6.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref95 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c3 (node (node v0 (node (node v1 v1) v0)) (node (node (node (node v0 (node (node v2 v2) v0)) v3) v0) (node (node (node v0 (node (node v4 v4) v0)) (node (node (node (node v0 (node (node v5 v5) v0)) v6) v0) (node (node (node v0 (node (node v2 v2) v0)) v3) v0))) v0))) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := (e5.1).symm
  subst e6
  exact absurd (congrArg sz e5.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref96 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c4 (node (node v0 (node (node v1 v1) v0)) (node (node (node (node v0 (node (node v2 v2) v0)) v3) v0) (node (node (node v0 (node (node v4 v4) v0)) (node (node (node (node v0 (node (node v5 v5) v0)) v6) v0) (node (node (node v0 (node (node v2 v2) v0)) v3) v0))) v0))) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := (e5.1).symm
  subst e6
  exact absurd (congrArg sz e5.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref97 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c5 (node (node v0 (node (node v1 v1) v0)) (node (node (node (node v0 (node (node v2 v2) v0)) v3) v0) (node (node (node v0 (node (node v4 v4) v0)) (node (node (node (node v0 (node (node v5 v5) v0)) v6) v0) (node (node (node v0 (node (node v2 v2) v0)) v3) v0))) v0))) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := (e5.1).symm
  subst e6
  exact absurd (congrArg sz e5.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref98 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c1 (node (node (node v0 (node (node v1 v1) v0)) (node (node (node (node v0 (node (node v2 v2) v0)) v3) v0) (node (node (node v0 (node (node v4 v4) v0)) (node (node (node (node v0 (node (node v5 v5) v0)) v6) v0) (node (node (node v0 (node (node v2 v2) v0)) v3) v0))) v0))) v0) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := e3.1
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := Tr.node.inj e5.1
  have e7 := e6.1
  subst e7
  have e8 := Tr.node.inj e2.2
  have e9 := Tr.node.inj e8.1
  have e10 := e9.1
  subst e10
  have e11 := Tr.node.inj e8.2
  have e12 := Tr.node.inj e11.1
  exact absurd (congrArg sz e12.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref99 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c2 (node (node (node v0 (node (node v1 v1) v0)) (node (node (node (node v0 (node (node v2 v2) v0)) v3) v0) (node (node (node v0 (node (node v4 v4) v0)) (node (node (node (node v0 (node (node v5 v5) v0)) v6) v0) (node (node (node v0 (node (node v2 v2) v0)) v3) v0))) v0))) v0) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := e3.1
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := Tr.node.inj e5.1
  have e7 := e6.1
  subst e7
  have e8 := Tr.node.inj e2.2
  have e9 := e8.1
  subst e9
  have e10 := Tr.node.inj e8.2
  have e11 := Tr.node.inj e10.1
  have e12 := Tr.node.inj e11.1
  have e13 := Tr.node.inj e12.2
  have e14 := Tr.node.inj e13.1
  have e15 := e14.1
  subst e15
  have e16 := Tr.node.inj e11.2
  have e17 := Tr.node.inj e16.1
  have e18 := Tr.node.inj e17.1
  have e19 := Tr.node.inj e18.1
  exact absurd (congrArg sz e19.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref100 (v0 v1 v2 v3 v4 v5 v6 : Tr) (hn : ¬ c4 (node (node (node v0 (node (node v4 v4) v0)) (node (node (node (node v0 (node (node v5 v5) v0)) v6) v0) (node (node (node v0 (node (node v2 v2) v0)) v3) v0))) v0) v0) : ¬ c3 (node (node (node v0 (node (node v1 v1) v0)) (node (node (node (node v0 (node (node v2 v2) v0)) v3) v0) (node (node (node v0 (node (node v4 v4) v0)) (node (node (node (node v0 (node (node v5 v5) v0)) v6) v0) (node (node (node v0 (node (node v2 v2) v0)) v3) v0))) v0))) v0) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := e3.1
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := Tr.node.inj e5.1
  have e7 := e6.1
  subst e7
  have e8 := Tr.node.inj e2.2
  have e9 := Tr.node.inj e8.1
  have e10 := Tr.node.inj e9.1
  have e11 := Tr.node.inj e10.1
  have e12 := Tr.node.inj e11.2
  have e13 := Tr.node.inj e12.1
  have e14 := e13.1
  subst e14
  have e15 := (e10.2).symm
  subst e15
  have e16 := Tr.node.inj e8.2
  have e17 := Tr.node.inj e16.1
  have e18 := Tr.node.inj e17.1
  have e19 := Tr.node.inj e18.2
  have e20 := Tr.node.inj e19.1
  have e21 := e20.1
  subst e21
  have e22 := Tr.node.inj e17.2
  have e23 := e22.1
  subst e23
  exact hn (c4_intro v0 v4 v5 v6 v2 p1504)

theorem ref101 (v0 v1 : Tr) : ¬ c1 (node v0 v1) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := e1.2
  subst e3
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref102 (v0 v1 : Tr) : ¬ c2 (node v0 v1) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := e1.2
  subst e3
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref103 (v0 v1 : Tr) : ¬ c3 (node v0 v1) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := e1.2
  subst e3
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref104 (v0 v1 : Tr) : ¬ c4 (node v0 v1) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := e1.2
  subst e3
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref105 (v0 v1 : Tr) : ¬ c5 (node v0 v1) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := e1.2
  subst e3
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref106 (v0 v1 v2 : Tr) : ¬ c1 (node v0 (node (node v1 v1) v0)) (node (node v2 v0) v2) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.l _ _)))))

theorem ref107 (v0 v1 v2 : Tr) : ¬ c2 (node v0 (node (node v1 v1) v0)) (node (node v2 v0) v2) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.l _ _)))))

theorem ref108 (v0 v1 v2 : Tr) : ¬ c3 (node v0 (node (node v1 v1) v0)) (node (node v2 v0) v2) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.l _ _)))))

theorem ref109 (v0 v1 v2 : Tr) : ¬ c4 (node v0 (node (node v1 v1) v0)) (node (node v2 v0) v2) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.l _ _)))))

theorem ref110 (v0 v1 v2 : Tr) : ¬ c5 (node v0 (node (node v1 v1) v0)) (node (node v2 v0) v2) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.l _ _)))))

theorem ref111 (v0 v1 v2 : Tr) : ¬ c1 (node (node v0 (node (node v1 v1) v0)) (node (node v2 v0) v2)) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  have e7 := e5.2
  subst e7
  exact absurd (congrArg sz e4.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref112 (v0 v1 v2 : Tr) : ¬ c2 (node (node v0 (node (node v1 v1) v0)) (node (node v2 v0) v2)) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  exact absurd (congrArg sz e6.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref113 (v0 v1 v2 : Tr) : ¬ c3 (node (node v0 (node (node v1 v1) v0)) (node (node v2 v0) v2)) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := (e5.1).symm
  subst e6
  exact absurd (congrArg sz e5.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref114 (v0 v1 v2 : Tr) : ¬ c4 (node (node v0 (node (node v1 v1) v0)) (node (node v2 v0) v2)) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := (e5.1).symm
  subst e6
  exact absurd (congrArg sz e5.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref115 (v0 v1 v2 : Tr) : ¬ c5 (node (node v0 (node (node v1 v1) v0)) (node (node v2 v0) v2)) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := (e5.1).symm
  subst e6
  exact absurd (congrArg sz e5.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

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
    have e4 := eb
    subst e4
    rw [op_c2 v1 p1005 p1006 p1007 hc1]
    exact (nf_mk (nf_mk (nf_mk (nf_l (nf_l (nf_l hv0))) (nf_mk (nf_mk (nf_l (nf_l (nf_r (nf_l (nf_l (nf_r (nf_r (nf_l hv0)))))))) (nf_l (nf_l (nf_r (nf_l (nf_l (nf_r (nf_r (nf_l hv0)))))))) (nf_c1 (nf_l (nf_r (nf_l (nf_l (nf_r (nf_r (nf_l hv0)))))))) (nf_c2 (nf_l (nf_r (nf_l (nf_l (nf_r (nf_r (nf_l hv0)))))))) (nf_c3 (nf_l (nf_r (nf_l (nf_l (nf_r (nf_r (nf_l hv0)))))))) (nf_c4 (nf_l (nf_r (nf_l (nf_l (nf_r (nf_r (nf_l hv0)))))))) (nf_c5 (nf_l (nf_r (nf_l (nf_l (nf_r (nf_r (nf_l hv0))))))))) (nf_l (nf_l (nf_l hv0))) (nf_c1 (nf_r (nf_l (nf_l (nf_r (nf_r (nf_l hv0))))))) (nf_c2 (nf_r (nf_l (nf_l (nf_r (nf_r (nf_l hv0))))))) (nf_c3 (nf_r (nf_l (nf_l (nf_r (nf_r (nf_l hv0))))))) (nf_c4 (nf_r (nf_l (nf_l (nf_r (nf_r (nf_l hv0))))))) (nf_c5 (nf_r (nf_l (nf_l (nf_r (nf_r (nf_l hv0)))))))) (nf_c1 (nf_l (nf_l (nf_r (nf_r (nf_l hv0)))))) (nf_c2 (nf_l (nf_l (nf_r (nf_r (nf_l hv0)))))) (nf_c3 (nf_l (nf_l (nf_r (nf_r (nf_l hv0)))))) (nf_c4 (nf_l (nf_l (nf_r (nf_r (nf_l hv0)))))) (nf_c5 (nf_l (nf_l (nf_r (nf_r (nf_l hv0))))))) (nf_mk (nf_mk (nf_l (nf_r (nf_l hv0))) (nf_l (nf_l (nf_l hv0))) (nf_c1 (nf_l (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))) (nf_c2 (nf_l (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))) (nf_c3 (nf_l (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))) (nf_c4 (nf_l (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))) (nf_c5 (nf_l (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))))) (nf_l (nf_r (nf_l hv0))) (nf_c1 (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))) (nf_c2 (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))) (nf_c3 (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))) (nf_c4 (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))) (nf_c5 (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))) (nf_c1 (nf_l (nf_r (nf_r (nf_l hv0))))) (nf_c2 (nf_l (nf_r (nf_r (nf_l hv0))))) (nf_c3 (nf_l (nf_r (nf_r (nf_l hv0))))) (nf_c4 (nf_l (nf_r (nf_r (nf_l hv0))))) (nf_c5 (nf_l (nf_r (nf_r (nf_l hv0)))))) (nf_l (nf_l (nf_l hv0))) (nf_c1 (nf_r (nf_r (nf_l hv0)))) (nf_c2 (nf_r (nf_r (nf_l hv0)))) (nf_c3 (nf_r (nf_r (nf_l hv0)))) (nf_c4 (nf_r (nf_r (nf_l hv0)))) (nf_c5 (nf_r (nf_r (nf_l hv0)))))
  by_cases hc3 : c3 v0 v1
  · obtain ⟨p1008, p1009, p1010, p1011, p1012, p1013, ea, eb⟩ := c3_elim hc3
    have e5 := (ea).symm
    subst e5
    have e6 := eb
    subst e6
    rw [op_c3 v1 p1009 p1010 p1011 p1012 p1013 hc1 hc2]
    exact (nf_mk (nf_mk (nf_mk (nf_l (nf_l (nf_l hv0))) (nf_mk (nf_mk (nf_l (nf_l (nf_r (nf_l (nf_l (nf_r (nf_r (nf_l hv0)))))))) (nf_l (nf_l (nf_r (nf_l (nf_l (nf_r (nf_r (nf_l hv0)))))))) (nf_c1 (nf_l (nf_r (nf_l (nf_l (nf_r (nf_r (nf_l hv0)))))))) (nf_c2 (nf_l (nf_r (nf_l (nf_l (nf_r (nf_r (nf_l hv0)))))))) (nf_c3 (nf_l (nf_r (nf_l (nf_l (nf_r (nf_r (nf_l hv0)))))))) (nf_c4 (nf_l (nf_r (nf_l (nf_l (nf_r (nf_r (nf_l hv0)))))))) (nf_c5 (nf_l (nf_r (nf_l (nf_l (nf_r (nf_r (nf_l hv0))))))))) (nf_l (nf_l (nf_l hv0))) (nf_c1 (nf_r (nf_l (nf_l (nf_r (nf_r (nf_l hv0))))))) (nf_c2 (nf_r (nf_l (nf_l (nf_r (nf_r (nf_l hv0))))))) (nf_c3 (nf_r (nf_l (nf_l (nf_r (nf_r (nf_l hv0))))))) (nf_c4 (nf_r (nf_l (nf_l (nf_r (nf_r (nf_l hv0))))))) (nf_c5 (nf_r (nf_l (nf_l (nf_r (nf_r (nf_l hv0)))))))) (nf_c1 (nf_l (nf_l (nf_r (nf_r (nf_l hv0)))))) (nf_c2 (nf_l (nf_l (nf_r (nf_r (nf_l hv0)))))) (nf_c3 (nf_l (nf_l (nf_r (nf_r (nf_l hv0)))))) (nf_c4 (nf_l (nf_l (nf_r (nf_r (nf_l hv0)))))) (nf_c5 (nf_l (nf_l (nf_r (nf_r (nf_l hv0))))))) (nf_mk (nf_r (nf_r (nf_l (nf_l (nf_r (nf_l hv0)))))) (nf_mk (nf_mk (nf_mk (nf_l (nf_l (nf_l hv0))) (nf_mk (nf_mk (nf_l (nf_l (nf_r (nf_l (nf_l (nf_l (nf_r (nf_l hv0)))))))) (nf_l (nf_l (nf_r (nf_l (nf_l (nf_l (nf_r (nf_l hv0)))))))) (nf_c1 (nf_l (nf_r (nf_l (nf_l (nf_l (nf_r (nf_l hv0)))))))) (nf_c2 (nf_l (nf_r (nf_l (nf_l (nf_l (nf_r (nf_l hv0)))))))) (nf_c3 (nf_l (nf_r (nf_l (nf_l (nf_l (nf_r (nf_l hv0)))))))) (nf_c4 (nf_l (nf_r (nf_l (nf_l (nf_l (nf_r (nf_l hv0)))))))) (nf_c5 (nf_l (nf_r (nf_l (nf_l (nf_l (nf_r (nf_l hv0))))))))) (nf_l (nf_l (nf_l hv0))) (nf_c1 (nf_r (nf_l (nf_l (nf_l (nf_r (nf_l hv0))))))) (nf_c2 (nf_r (nf_l (nf_l (nf_l (nf_r (nf_l hv0))))))) (nf_c3 (nf_r (nf_l (nf_l (nf_l (nf_r (nf_l hv0))))))) (nf_c4 (nf_r (nf_l (nf_l (nf_l (nf_r (nf_l hv0))))))) (nf_c5 (nf_r (nf_l (nf_l (nf_l (nf_r (nf_l hv0)))))))) (nf_c1 (nf_l (nf_l (nf_l (nf_r (nf_l hv0)))))) (nf_c2 (nf_l (nf_l (nf_l (nf_r (nf_l hv0)))))) (nf_c3 (nf_l (nf_l (nf_l (nf_r (nf_l hv0)))))) (nf_c4 (nf_l (nf_l (nf_l (nf_r (nf_l hv0)))))) (nf_c5 (nf_l (nf_l (nf_l (nf_r (nf_l hv0))))))) (nf_mk (nf_l (nf_r (nf_l (nf_l (nf_r (nf_l hv0)))))) (nf_r (nf_r (nf_l (nf_l (nf_r (nf_l hv0)))))) (nf_c1 (nf_r (nf_l (nf_l (nf_r (nf_l hv0)))))) (nf_c2 (nf_r (nf_l (nf_l (nf_r (nf_l hv0)))))) (nf_c3 (nf_r (nf_l (nf_l (nf_r (nf_l hv0)))))) (nf_c4 (nf_r (nf_l (nf_l (nf_r (nf_l hv0)))))) (nf_c5 (nf_r (nf_l (nf_l (nf_r (nf_l hv0))))))) (nf_c1 (nf_l (nf_l (nf_r (nf_l hv0))))) (nf_c2 (nf_l (nf_l (nf_r (nf_l hv0))))) (nf_c3 (nf_l (nf_l (nf_r (nf_l hv0))))) (nf_c4 (nf_l (nf_l (nf_r (nf_l hv0))))) (nf_c5 (nf_l (nf_l (nf_r (nf_l hv0)))))) (nf_l (nf_l (nf_l hv0))) (nf_c1 (nf_l (nf_r (nf_l hv0)))) (nf_c2 (nf_l (nf_r (nf_l hv0)))) (nf_c3 (nf_l (nf_r (nf_l hv0)))) (nf_c4 (nf_l (nf_r (nf_l hv0)))) (nf_c5 (nf_l (nf_r (nf_l hv0))))) (nf_c1 (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))) (nf_c2 (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))) (nf_c3 (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))) (nf_c4 (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))) (nf_c5 (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))) (nf_c1 (nf_l (nf_r (nf_r (nf_l hv0))))) (nf_c2 (nf_l (nf_r (nf_r (nf_l hv0))))) (nf_c3 (nf_l (nf_r (nf_r (nf_l hv0))))) (nf_c4 (nf_l (nf_r (nf_r (nf_l hv0))))) (nf_c5 (nf_l (nf_r (nf_r (nf_l hv0)))))) (nf_l (nf_l (nf_l hv0))) (nf_c1 (nf_r (nf_r (nf_l hv0)))) (nf_c2 (nf_r (nf_r (nf_l hv0)))) (nf_c3 (nf_r (nf_r (nf_l hv0)))) (nf_c4 (nf_r (nf_r (nf_l hv0)))) (nf_c5 (nf_r (nf_r (nf_l hv0)))))
  by_cases hc4 : c4 v0 v1
  · obtain ⟨p1014, p1015, p1016, p1017, p1018, p1019, ea, eb⟩ := c4_elim hc4
    have e7 := (ea).symm
    subst e7
    have e8 := eb
    subst e8
    rw [op_c4 v1 p1015 p1016 p1017 p1018 p1019 hc1 hc2 hc3]
    exact (nf_mk (nf_mk (nf_mk (nf_l (nf_l (nf_l hv0))) (nf_mk (nf_mk (nf_l (nf_l (nf_r (nf_l (nf_l (nf_r (nf_r (nf_l hv0)))))))) (nf_l (nf_l (nf_r (nf_l (nf_l (nf_r (nf_r (nf_l hv0)))))))) (nf_c1 (nf_l (nf_r (nf_l (nf_l (nf_r (nf_r (nf_l hv0)))))))) (nf_c2 (nf_l (nf_r (nf_l (nf_l (nf_r (nf_r (nf_l hv0)))))))) (nf_c3 (nf_l (nf_r (nf_l (nf_l (nf_r (nf_r (nf_l hv0)))))))) (nf_c4 (nf_l (nf_r (nf_l (nf_l (nf_r (nf_r (nf_l hv0)))))))) (nf_c5 (nf_l (nf_r (nf_l (nf_l (nf_r (nf_r (nf_l hv0))))))))) (nf_l (nf_l (nf_l hv0))) (nf_c1 (nf_r (nf_l (nf_l (nf_r (nf_r (nf_l hv0))))))) (nf_c2 (nf_r (nf_l (nf_l (nf_r (nf_r (nf_l hv0))))))) (nf_c3 (nf_r (nf_l (nf_l (nf_r (nf_r (nf_l hv0))))))) (nf_c4 (nf_r (nf_l (nf_l (nf_r (nf_r (nf_l hv0))))))) (nf_c5 (nf_r (nf_l (nf_l (nf_r (nf_r (nf_l hv0)))))))) (nf_c1 (nf_l (nf_l (nf_r (nf_r (nf_l hv0)))))) (nf_c2 (nf_l (nf_l (nf_r (nf_r (nf_l hv0)))))) (nf_c3 (nf_l (nf_l (nf_r (nf_r (nf_l hv0)))))) (nf_c4 (nf_l (nf_l (nf_r (nf_r (nf_l hv0)))))) (nf_c5 (nf_l (nf_l (nf_r (nf_r (nf_l hv0))))))) (nf_mk (nf_l (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))) (nf_mk (nf_mk (nf_mk (nf_l (nf_l (nf_l hv0))) (nf_mk (nf_mk (nf_l (nf_l (nf_r (nf_l (nf_l (nf_l (nf_r (nf_l hv0)))))))) (nf_l (nf_l (nf_r (nf_l (nf_l (nf_l (nf_r (nf_l hv0)))))))) (nf_c1 (nf_l (nf_r (nf_l (nf_l (nf_l (nf_r (nf_l hv0)))))))) (nf_c2 (nf_l (nf_r (nf_l (nf_l (nf_l (nf_r (nf_l hv0)))))))) (nf_c3 (nf_l (nf_r (nf_l (nf_l (nf_l (nf_r (nf_l hv0)))))))) (nf_c4 (nf_l (nf_r (nf_l (nf_l (nf_l (nf_r (nf_l hv0)))))))) (nf_c5 (nf_l (nf_r (nf_l (nf_l (nf_l (nf_r (nf_l hv0))))))))) (nf_l (nf_l (nf_l hv0))) (nf_c1 (nf_r (nf_l (nf_l (nf_l (nf_r (nf_l hv0))))))) (nf_c2 (nf_r (nf_l (nf_l (nf_l (nf_r (nf_l hv0))))))) (nf_c3 (nf_r (nf_l (nf_l (nf_l (nf_r (nf_l hv0))))))) (nf_c4 (nf_r (nf_l (nf_l (nf_l (nf_r (nf_l hv0))))))) (nf_c5 (nf_r (nf_l (nf_l (nf_l (nf_r (nf_l hv0)))))))) (nf_c1 (nf_l (nf_l (nf_l (nf_r (nf_l hv0)))))) (nf_c2 (nf_l (nf_l (nf_l (nf_r (nf_l hv0)))))) (nf_c3 (nf_l (nf_l (nf_l (nf_r (nf_l hv0)))))) (nf_c4 (nf_l (nf_l (nf_l (nf_r (nf_l hv0)))))) (nf_c5 (nf_l (nf_l (nf_l (nf_r (nf_l hv0))))))) (nf_r (nf_l (nf_l (nf_r (nf_l hv0))))) (nf_c1 (nf_l (nf_l (nf_r (nf_l hv0))))) (nf_c2 (nf_l (nf_l (nf_r (nf_l hv0))))) (nf_c3 (nf_l (nf_l (nf_r (nf_l hv0))))) (nf_c4 (nf_l (nf_l (nf_r (nf_l hv0))))) (nf_c5 (nf_l (nf_l (nf_r (nf_l hv0)))))) (nf_l (nf_l (nf_l hv0))) (nf_c1 (nf_l (nf_r (nf_l hv0)))) (nf_c2 (nf_l (nf_r (nf_l hv0)))) (nf_c3 (nf_l (nf_r (nf_l hv0)))) (nf_c4 (nf_l (nf_r (nf_l hv0)))) (nf_c5 (nf_l (nf_r (nf_l hv0))))) (nf_c1 (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))) (nf_c2 (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))) (nf_c3 (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))) (nf_c4 (nf_r (nf_l (nf_r (nf_r (nf_l hv0)))))) (nf_c5 (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))))) (nf_c1 (nf_l (nf_r (nf_r (nf_l hv0))))) (nf_c2 (nf_l (nf_r (nf_r (nf_l hv0))))) (nf_c3 (nf_l (nf_r (nf_r (nf_l hv0))))) (nf_c4 (nf_l (nf_r (nf_r (nf_l hv0))))) (nf_c5 (nf_l (nf_r (nf_r (nf_l hv0)))))) (nf_l (nf_l (nf_l hv0))) (nf_c1 (nf_r (nf_r (nf_l hv0)))) (nf_c2 (nf_r (nf_r (nf_l hv0)))) (nf_c3 (nf_r (nf_r (nf_l hv0)))) (nf_c4 (nf_r (nf_r (nf_l hv0)))) (nf_c5 (nf_r (nf_r (nf_l hv0)))))
  by_cases hc5 : c5 v0 v1
  · obtain ⟨p1020, p1021, p1022, p1023, p1024, p1025, ea, eb⟩ := c5_elim hc5
    have e9 := (ea).symm
    subst e9
    have e10 := eb
    subst e10
    rw [op_c5 v1 p1021 p1022 p1023 p1024 p1025 hc1 hc2 hc3 hc4]
    exact (nf_mk (nf_mk (nf_mk (nf_l (nf_l (nf_l hv0))) (nf_mk (nf_mk (nf_l (nf_l (nf_r (nf_l (nf_l (nf_r (nf_r (nf_l hv0)))))))) (nf_l (nf_l (nf_r (nf_l (nf_l (nf_r (nf_r (nf_l hv0)))))))) (nf_c1 (nf_l (nf_r (nf_l (nf_l (nf_r (nf_r (nf_l hv0)))))))) (nf_c2 (nf_l (nf_r (nf_l (nf_l (nf_r (nf_r (nf_l hv0)))))))) (nf_c3 (nf_l (nf_r (nf_l (nf_l (nf_r (nf_r (nf_l hv0)))))))) (nf_c4 (nf_l (nf_r (nf_l (nf_l (nf_r (nf_r (nf_l hv0)))))))) (nf_c5 (nf_l (nf_r (nf_l (nf_l (nf_r (nf_r (nf_l hv0))))))))) (nf_l (nf_l (nf_l hv0))) (nf_c1 (nf_r (nf_l (nf_l (nf_r (nf_r (nf_l hv0))))))) (nf_c2 (nf_r (nf_l (nf_l (nf_r (nf_r (nf_l hv0))))))) (nf_c3 (nf_r (nf_l (nf_l (nf_r (nf_r (nf_l hv0))))))) (nf_c4 (nf_r (nf_l (nf_l (nf_r (nf_r (nf_l hv0))))))) (nf_c5 (nf_r (nf_l (nf_l (nf_r (nf_r (nf_l hv0)))))))) (nf_c1 (nf_l (nf_l (nf_r (nf_r (nf_l hv0)))))) (nf_c2 (nf_l (nf_l (nf_r (nf_r (nf_l hv0)))))) (nf_c3 (nf_l (nf_l (nf_r (nf_r (nf_l hv0)))))) (nf_c4 (nf_l (nf_l (nf_r (nf_r (nf_l hv0)))))) (nf_c5 (nf_l (nf_l (nf_r (nf_r (nf_l hv0))))))) (nf_r (nf_l (nf_r (nf_r (nf_l hv0))))) (nf_c1 (nf_l (nf_r (nf_r (nf_l hv0))))) (nf_c2 (nf_l (nf_r (nf_r (nf_l hv0))))) (nf_c3 (nf_l (nf_r (nf_r (nf_l hv0))))) (nf_c4 (nf_l (nf_r (nf_r (nf_l hv0))))) (nf_c5 (nf_l (nf_r (nf_r (nf_l hv0)))))) (nf_l (nf_l (nf_l hv0))) (nf_c1 (nf_r (nf_r (nf_l hv0)))) (nf_c2 (nf_r (nf_r (nf_l hv0)))) (nf_c3 (nf_r (nf_r (nf_l hv0)))) (nf_c4 (nf_r (nf_r (nf_l hv0)))) (nf_c5 (nf_r (nf_r (nf_l hv0)))))
  rw [op_free hc1 hc2 hc3 hc4 hc5]
  exact nf_mk hv0 hv1 hc1 hc2 hc3 hc4 hc5

theorem law (v0 v1 v2 : Tr) (hv0 : NF v0) (hv1 : NF v1) (hv2 : NF v2) : v0 = (op (op (op (op v1 (op (op v2 v2) v1)) (op (op v0 v1) v0)) v1) v1) := by
  have hn11 := ref1 v2
  have hn12 := ref2 v2
  have hn13 := ref3 v2
  have hn14 := ref4 v2
  have hn15 := ref5 v2
  rw [op_free hn11 hn12 hn13 hn14 hn15]
  have hn16 := ref6 v2 v1
  have hn17 := ref7 v2 v1
  have hn18 := ref8 v2 v1
  have hn19 := ref9 v2 v1
  have hn20 := ref10 v2 v1
  rw [op_free hn16 hn17 hn18 hn19 hn20]
  have hn21 := ref11 v1 v2
  have hn22 := ref12 v1 v2
  have hn23 := ref13 v1 v2
  have hn24 := ref14 v1 v2
  have hn25 := ref15 v1 v2
  rw [op_free hn21 hn22 hn23 hn24 hn25]
  by_cases hm26 : c1 v0 v1
  · obtain ⟨p1026, p1027, p1028, ea27, eb28⟩ := c1_elim hm26
    have e29 := (ea27).symm
    subst e29
    have e30 := eb28
    subst e30
    rw [op_c1 v1 p1027 p1028]
    have hn31 := ref16 p1028 v1 p1027
    have hn32 := ref17 p1028 v1 p1027
    have hn33 := ref18 p1028 v1 p1027
    have hn34 := ref19 p1028 v1 p1027
    have hn35 := ref20 p1028 v1 p1027
    rw [op_free hn31 hn32 hn33 hn34 hn35]
    have hn36 := ref21 v1 v2 p1028 p1027
    have hn37 := ref22 v1 v2 p1028 p1027
    have hn38 := ref23 v1 v2 p1028 p1027
    have hn39 := ref24 v1 v2 p1028 p1027
    have hn40 := ref25 v1 v2 p1028 p1027
    rw [op_free hn36 hn37 hn38 hn39 hn40]
    have hn41 := ref26 v1 v2 p1028 p1027
    have hn42 := ref27 v1 v2 p1028 p1027
    have hn43 := ref28 v1 v2 p1028 p1027
    have hn44 := ref29 v1 v2 p1028 p1027
    have hn45 := ref30 v1 v2 p1028 p1027
    rw [op_free hn41 hn42 hn43 hn44 hn45]
    have hn46 := ref31 v1 v2 p1028 p1027
    rw [op_c2 v1 v2 p1028 p1027 hn46]
  by_cases hm47 : c2 v0 v1
  · obtain ⟨p1029, p1030, p1031, p1032, ea48, eb49⟩ := c2_elim hm47
    have e50 := (ea48).symm
    subst e50
    have e51 := eb49
    subst e51
    rw [op_c2 v1 p1030 p1031 p1032 hm26]
    have hn52 := ref32 v1 p1032 p1031 p1030
    have hn53 := ref33 v1 p1032 p1031 p1030
    have hn54 := ref34 v1 p1032 p1031 p1030
    have hn55 := ref35 v1 p1032 p1031 p1030
    have hn56 := ref36 v1 p1032 p1031 p1030
    rw [op_free hn52 hn53 hn54 hn55 hn56]
    have hn57 := ref37 v1 v2 p1032 p1031 p1030
    have hn58 := ref38 v1 v2 p1032 p1031 p1030
    have hn59 := ref39 v1 v2 p1032 p1031 p1030
    have hn60 := ref40 v1 v2 p1032 p1031 p1030
    have hn61 := ref41 v1 v2 p1032 p1031 p1030
    rw [op_free hn57 hn58 hn59 hn60 hn61]
    have hn62 := ref42 v1 v2 p1032 p1031 p1030
    have hn63 := ref43 v1 v2 p1032 p1031 p1030
    have hn64 := ref44 v1 v2 p1032 p1031 p1030
    have hn65 := ref45 v1 v2 p1032 p1031 p1030
    have hn66 := ref46 v1 v2 p1032 p1031 p1030
    rw [op_free hn62 hn63 hn64 hn65 hn66]
    have hn67 := ref47 v1 v2 p1032 p1031 p1030
    have hn68 := ref48 v1 v2 p1032 p1031 p1030
    rw [op_c3 v1 v2 p1032 (node p1031 v1) p1031 p1030 hn67 hn68]
  by_cases hm69 : c3 v0 v1
  · obtain ⟨p1033, p1034, p1035, p1036, p1037, p1038, ea70, eb71⟩ := c3_elim hm69
    have e72 := (ea70).symm
    subst e72
    have e73 := eb71
    subst e73
    rw [op_c3 v1 p1034 p1035 p1036 p1037 p1038 hm26 hm47]
    have hn74 := ref49 v1 p1038 p1037 p1035 p1036 p1034
    have hn75 := ref50 v1 p1038 p1037 p1035 p1036 p1034
    have hn76 := ref51 v1 p1038 p1037 p1035 p1036 p1034
    have hn77 := ref52 v1 p1038 p1037 p1035 p1036 p1034
    have hn78 := ref53 v1 p1038 p1037 p1035 p1036 p1034
    rw [op_free hn74 hn75 hn76 hn77 hn78]
    have hn79 := ref54 v1 v2 p1038 p1037 p1035 p1036 p1034
    have hn80 := ref55 v1 v2 p1038 p1037 p1035 p1036 p1034
    have hn81 := ref56 v1 v2 p1038 p1037 p1035 p1036 p1034
    have hn82 := ref57 v1 v2 p1038 p1037 p1035 p1036 p1034
    have hn83 := ref58 v1 v2 p1038 p1037 p1035 p1036 p1034
    rw [op_free hn79 hn80 hn81 hn82 hn83]
    have hn84 := ref59 v1 v2 p1038 p1037 p1035 p1036 p1034
    have hn85 := ref60 v1 v2 p1038 p1037 p1035 p1036 p1034
    have hn86 := ref61 v1 v2 p1038 p1037 p1035 p1036 p1034
    have hn87 := ref62 v1 v2 p1038 p1037 p1035 p1036 p1034
    have hn88 := ref63 v1 v2 p1038 p1037 p1035 p1036 p1034
    rw [op_free hn84 hn85 hn86 hn87 hn88]
    have hn89 := ref64 v1 v2 p1038 p1037 p1035 p1036 p1034
    have hn90 := ref65 v1 v2 p1038 p1037 p1035 p1036 p1034
    rw [op_c3 v1 v2 p1038 p1037 (node (node (node v1 (node (node p1035 p1035) v1)) (node p1036 p1037)) v1) p1034 hn89 hn90]
  by_cases hm91 : c4 v0 v1
  · obtain ⟨p1039, p1040, p1041, p1042, p1043, p1044, ea92, eb93⟩ := c4_elim hm91
    have e94 := (ea92).symm
    subst e94
    have e95 := eb93
    subst e95
    rw [op_c4 v1 p1040 p1041 p1042 p1043 p1044 hm26 hm47 hm69]
    have hn96 := ref66 v1 p1043 p1044 p1041 p1042 p1040
    have hn97 := ref67 v1 p1043 p1044 p1041 p1042 p1040
    have hn98 := ref68 v1 p1043 p1044 p1041 p1042 p1040
    have hn99 := ref69 v1 p1043 p1044 p1041 p1042 p1040
    have hn100 := ref70 v1 p1043 p1044 p1041 p1042 p1040
    rw [op_free hn96 hn97 hn98 hn99 hn100]
    have hn101 := ref71 v1 v2 p1043 p1044 p1041 p1042 p1040
    have hn102 := ref72 v1 v2 p1043 p1044 p1041 p1042 p1040
    have hn103 := ref73 v1 v2 p1043 p1044 p1041 p1042 p1040
    have hn104 := ref74 v1 v2 p1043 p1044 p1041 p1042 p1040
    have hn105 := ref75 v1 v2 p1043 p1044 p1041 p1042 p1040
    rw [op_free hn101 hn102 hn103 hn104 hn105]
    have hn106 := ref76 v1 v2 p1043 p1044 p1041 p1042 p1040
    have hn107 := ref77 v1 v2 p1043 p1044 p1041 p1042 p1040
    have hn108 := ref78 v1 v2 p1043 p1044 p1041 p1042 p1040
    have hn109 := ref79 v1 v2 p1043 p1044 p1041 p1042 p1040
    have hn110 := ref80 v1 v2 p1043 p1044 p1041 p1042 p1040
    rw [op_free hn106 hn107 hn108 hn109 hn110]
    have hn111 := ref81 v1 v2 p1043 p1044 p1041 p1042 p1040
    have hn112 := ref82 v1 v2 p1043 p1044 p1041 p1042 p1040
    rw [op_c3 v1 v2 p1043 p1044 (node (node (node v1 (node (node p1041 p1041) v1)) p1042) v1) p1040 hn111 hn112]
  by_cases hm113 : c5 v0 v1
  · obtain ⟨p1045, p1046, p1047, p1048, p1049, p1050, ea114, eb115⟩ := c5_elim hm113
    have e116 := (ea114).symm
    subst e116
    have e117 := eb115
    subst e117
    rw [op_c5 v1 p1046 p1047 p1048 p1049 p1050 hm26 hm47 hm69 hm91]
    have hn118 := ref83 v1 p1049 p1050 p1046 p1047 p1048
    have hn119 := ref84 v1 p1049 p1050 p1046 p1047 p1048
    have hn120 := ref85 v1 p1049 p1050 p1046 p1047 p1048
    have hn121 := ref86 v1 p1049 p1050 p1046 p1047 p1048
    have hn122 := ref87 v1 p1049 p1050 p1046 p1047 p1048
    rw [op_free hn118 hn119 hn120 hn121 hn122]
    have hn123 := ref88 v1 v2 p1049 p1050 p1046 p1047 p1048
    have hn124 := ref89 v1 v2 p1049 p1050 p1046 p1047 p1048
    have hn125 := ref90 v1 v2 p1049 p1050 p1046 p1047 p1048
    have hn126 := ref91 v1 v2 p1049 p1050 p1046 p1047 p1048
    have hn127 := ref92 v1 v2 p1049 p1050 p1046 p1047 p1048
    rw [op_free hn123 hn124 hn125 hn126 hn127]
    have hn128 := ref93 v1 v2 p1049 p1050 p1046 p1047 p1048
    have hn129 := ref94 v1 v2 p1049 p1050 p1046 p1047 p1048
    have hn130 := ref95 v1 v2 p1049 p1050 p1046 p1047 p1048
    have hn131 := ref96 v1 v2 p1049 p1050 p1046 p1047 p1048
    have hn132 := ref97 v1 v2 p1049 p1050 p1046 p1047 p1048
    rw [op_free hn128 hn129 hn130 hn131 hn132]
    have hn133 := ref98 v1 v2 p1049 p1050 p1046 p1047 p1048
    have hn134 := ref99 v1 v2 p1049 p1050 p1046 p1047 p1048
    have hn135 := ref100 v1 v2 p1049 p1050 p1046 p1047 p1048 hm91
    rw [op_c4 v1 v2 p1049 p1050 p1046 (node (node (node v1 (node (node p1047 p1047) v1)) p1048) v1) hn133 hn134 hn135]
  rw [op_free hm26 hm47 hm69 hm91 hm113]
  have hn136 := ref101 v0 v1
  have hn137 := ref102 v0 v1
  have hn138 := ref103 v0 v1
  have hn139 := ref104 v0 v1
  have hn140 := ref105 v0 v1
  rw [op_free hn136 hn137 hn138 hn139 hn140]
  have hn141 := ref106 v1 v2 v0
  have hn142 := ref107 v1 v2 v0
  have hn143 := ref108 v1 v2 v0
  have hn144 := ref109 v1 v2 v0
  have hn145 := ref110 v1 v2 v0
  rw [op_free hn141 hn142 hn143 hn144 hn145]
  have hn146 := ref111 v1 v2 v0
  have hn147 := ref112 v1 v2 v0
  have hn148 := ref113 v1 v2 v0
  have hn149 := ref114 v1 v2 v0
  have hn150 := ref115 v1 v2 v0
  rw [op_free hn146 hn147 hn148 hn149 hn150]
  rw [op_c1 v1 v2 v0]

abbrev M : Type := {t : Tr // NF t}
def mop (a b : M) : M := ⟨op a.1 b.1, op_nf a.2 b.2⟩
theorem law_M (v0 v1 v2 : M) : v0 = (mop (mop (mop (mop v1 (mop (mop v2 v2) v1)) (mop (mop v0 v1) v0)) v1) v1) :=
  Subtype.ext (law v0.1 v1.1 v2.1 v0.2 v1.2 v2.2)

/-- the model: an infinite magma (a copy of Nat inside) in which  x = (((y*((z*z)*y))*((x*y)*x))*y)*y  holds -/
theorem model : ∃ (M : Type) (f : M → M → M) (e : Nat → M), (∀ i j : Nat, e i = e j → i = j) ∧
    ∀ (v0 v1 v2 : M), v0 = (f (f (f (f v1 (f (f v2 v2) v1)) (f (f v0 v1) v0)) v1) v1) :=
  ⟨M, mop, fun i => ⟨leaf i, trivial⟩, fun i j h => Tr.leaf.inj (congrArg Subtype.val h), law_M⟩

end MDLab.TM10.A46609ab87e

#print axioms MDLab.TM10.A46609ab87e.model
