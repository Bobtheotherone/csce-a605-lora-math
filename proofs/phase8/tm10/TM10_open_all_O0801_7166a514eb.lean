/-!
# A term model for  x = ((y*x)*((y*y)*(x*(z*x))))*(y*y)  (5 rules; mode nf; the law itself)

Written by p8/leanmodel10.py from an exact completion (p8/kb9.py).  Carrier: the binary trees in normal form (no subterm is an instance of a left side);
product: the first rule whose left side the pair matches, else the node.  Core Lean 4, no imports.
-/

set_option linter.unusedVariables false

namespace MDLab.TM10.A7166a514eb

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

/-- rule 1:  (node (node X0 X1) (node (node X0 X0) (node X1 (node X2 X1)))) * (node X0 X0)  ->  X1 -/
def c1 (a b : Tr) : Prop := a = (node (node (l (l a)) (r (l a))) (node (node (l (l a)) (l (l a))) (node (r (l a)) (node (l (r (r (r a)))) (r (l a)))))) ∧ b = (node (l (l a)) (l (l a)))

instance (a b : Tr) : Decidable (c1 a b) := by unfold c1; exact inferInstance

theorem c1_elim {a b : Tr} (h : c1 a b) : ∃ X0 X1 X2, a = (node (node X0 X1) (node (node X0 X0) (node X1 (node X2 X1)))) ∧ b = (node X0 X0) :=
  ⟨(l (l a)), (r (l a)), (l (r (r (r a)))), h.1, h.2⟩

theorem c1_intro (X0 X1 X2 : Tr) : c1 (node (node X0 X1) (node (node X0 X0) (node X1 (node X2 X1)))) (node X0 X0) := by
  simp [c1, l, r]

/-- rule 2:  (node (node X0 (node X1 X1)) (node (node X0 X0) (node (node X1 X1) X2))) * (node X0 X0)  ->  (node X1 X1) -/
def c2 (a b : Tr) : Prop := a = (node (node (l (l a)) (node (l (r (l a))) (l (r (l a))))) (node (node (l (l a)) (l (l a))) (node (node (l (r (l a))) (l (r (l a)))) (r (r (r a)))))) ∧ b = (node (l (l a)) (l (l a)))

instance (a b : Tr) : Decidable (c2 a b) := by unfold c2; exact inferInstance

theorem c2_elim {a b : Tr} (h : c2 a b) : ∃ X0 X1 X2, a = (node (node X0 (node X1 X1)) (node (node X0 X0) (node (node X1 X1) X2))) ∧ b = (node X0 X0) :=
  ⟨(l (l a)), (l (r (l a))), (r (r (r a))), h.1, h.2⟩

theorem c2_intro (X0 X1 X2 : Tr) : c2 (node (node X0 (node X1 X1)) (node (node X0 X0) (node (node X1 X1) X2))) (node X0 X0) := by
  simp [c2, l, r]

/-- rule 3:  (node (node X0 X0) (node (node (node X1 (node (node X2 X2) (node (node X0 X0) X3))) (node X1 (node (node X2 X2) (node (node X0 X0) X3)))) (node (node X2 X2) X4))) * (node (node X1 (node (node X2 X2) (node (node X0 X0) X3))) (node X1 (node (node X2 X2) (node (node X0 X0) X3))))  ->  (node X2 X2) -/
def c3 (a b : Tr) : Prop := a = (node (node (l (l a)) (l (l a))) (node (node (node (l (l (l (r a)))) (node (node (l (l (r (l (l (r a)))))) (l (l (r (l (l (r a))))))) (node (node (l (l a)) (l (l a))) (r (r (r (l (l (r a))))))))) (node (l (l (l (r a)))) (node (node (l (l (r (l (l (r a)))))) (l (l (r (l (l (r a))))))) (node (node (l (l a)) (l (l a))) (r (r (r (l (l (r a)))))))))) (node (node (l (l (r (l (l (r a)))))) (l (l (r (l (l (r a))))))) (r (r (r a)))))) ∧ b = (node (node (l (l (l (r a)))) (node (node (l (l (r (l (l (r a)))))) (l (l (r (l (l (r a))))))) (node (node (l (l a)) (l (l a))) (r (r (r (l (l (r a))))))))) (node (l (l (l (r a)))) (node (node (l (l (r (l (l (r a)))))) (l (l (r (l (l (r a))))))) (node (node (l (l a)) (l (l a))) (r (r (r (l (l (r a))))))))))

instance (a b : Tr) : Decidable (c3 a b) := by unfold c3; exact inferInstance

theorem c3_elim {a b : Tr} (h : c3 a b) : ∃ X0 X1 X2 X3 X4, a = (node (node X0 X0) (node (node (node X1 (node (node X2 X2) (node (node X0 X0) X3))) (node X1 (node (node X2 X2) (node (node X0 X0) X3)))) (node (node X2 X2) X4))) ∧ b = (node (node X1 (node (node X2 X2) (node (node X0 X0) X3))) (node X1 (node (node X2 X2) (node (node X0 X0) X3)))) :=
  ⟨(l (l a)), (l (l (l (r a)))), (l (l (r (l (l (r a)))))), (r (r (r (l (l (r a)))))), (r (r (r a))), h.1, h.2⟩

theorem c3_intro (X0 X1 X2 X3 X4 : Tr) : c3 (node (node X0 X0) (node (node (node X1 (node (node X2 X2) (node (node X0 X0) X3))) (node X1 (node (node X2 X2) (node (node X0 X0) X3)))) (node (node X2 X2) X4))) (node (node X1 (node (node X2 X2) (node (node X0 X0) X3))) (node X1 (node (node X2 X2) (node (node X0 X0) X3)))) := by
  simp [c3, l, r]

/-- rule 4:  (node X0 (node (node (node (node X1 X0) (node (node X1 X1) (node X0 (node X2 X0)))) (node (node X1 X0) (node (node X1 X1) (node X0 (node X2 X0))))) (node (node X1 X1) X3))) * (node (node (node X1 X0) (node (node X1 X1) (node X0 (node X2 X0)))) (node (node X1 X0) (node (node X1 X1) (node X0 (node X2 X0)))))  ->  (node X1 X1) -/
def c4 (a b : Tr) : Prop := a = (node (l a) (node (node (node (node (l (l (l (l (r a))))) (l a)) (node (node (l (l (l (l (r a))))) (l (l (l (l (r a)))))) (node (l a) (node (l (r (r (r (l (l (r a))))))) (l a))))) (node (node (l (l (l (l (r a))))) (l a)) (node (node (l (l (l (l (r a))))) (l (l (l (l (r a)))))) (node (l a) (node (l (r (r (r (l (l (r a))))))) (l a)))))) (node (node (l (l (l (l (r a))))) (l (l (l (l (r a)))))) (r (r (r a)))))) ∧ b = (node (node (node (l (l (l (l (r a))))) (l a)) (node (node (l (l (l (l (r a))))) (l (l (l (l (r a)))))) (node (l a) (node (l (r (r (r (l (l (r a))))))) (l a))))) (node (node (l (l (l (l (r a))))) (l a)) (node (node (l (l (l (l (r a))))) (l (l (l (l (r a)))))) (node (l a) (node (l (r (r (r (l (l (r a))))))) (l a))))))

instance (a b : Tr) : Decidable (c4 a b) := by unfold c4; exact inferInstance

theorem c4_elim {a b : Tr} (h : c4 a b) : ∃ X0 X1 X2 X3, a = (node X0 (node (node (node (node X1 X0) (node (node X1 X1) (node X0 (node X2 X0)))) (node (node X1 X0) (node (node X1 X1) (node X0 (node X2 X0))))) (node (node X1 X1) X3))) ∧ b = (node (node (node X1 X0) (node (node X1 X1) (node X0 (node X2 X0)))) (node (node X1 X0) (node (node X1 X1) (node X0 (node X2 X0))))) :=
  ⟨(l a), (l (l (l (l (r a))))), (l (r (r (r (l (l (r a))))))), (r (r (r a))), h.1, h.2⟩

theorem c4_intro (X0 X1 X2 X3 : Tr) : c4 (node X0 (node (node (node (node X1 X0) (node (node X1 X1) (node X0 (node X2 X0)))) (node (node X1 X0) (node (node X1 X1) (node X0 (node X2 X0))))) (node (node X1 X1) X3))) (node (node (node X1 X0) (node (node X1 X1) (node X0 (node X2 X0)))) (node (node X1 X0) (node (node X1 X1) (node X0 (node X2 X0))))) := by
  simp [c4, l, r]

/-- rule 5:  (node (node X0 X0) (node (node X1 X1) (node (node (node X0 X0) (node X0 X0)) X2))) * (node X1 X1)  ->  (node (node X0 X0) (node X0 X0)) -/
def c5 (a b : Tr) : Prop := a = (node (node (l (l a)) (l (l a))) (node (node (l (l (r a))) (l (l (r a)))) (node (node (node (l (l a)) (l (l a))) (node (l (l a)) (l (l a)))) (r (r (r a)))))) ∧ b = (node (l (l (r a))) (l (l (r a))))

instance (a b : Tr) : Decidable (c5 a b) := by unfold c5; exact inferInstance

theorem c5_elim {a b : Tr} (h : c5 a b) : ∃ X0 X1 X2, a = (node (node X0 X0) (node (node X1 X1) (node (node (node X0 X0) (node X0 X0)) X2))) ∧ b = (node X1 X1) :=
  ⟨(l (l a)), (l (l (r a))), (r (r (r a))), h.1, h.2⟩

theorem c5_intro (X0 X1 X2 : Tr) : c5 (node (node X0 X0) (node (node X1 X1) (node (node (node X0 X0) (node X0 X0)) X2))) (node X1 X1) := by
  simp [c5, l, r]

def op (a b : Tr) : Tr := if c1 a b then (r (l a)) else if c2 a b then (node (l (r (l a))) (l (r (l a)))) else if c3 a b then (node (l (l (r (l (l (r a)))))) (l (l (r (l (l (r a))))))) else if c4 a b then (node (l (l (l (l (r a))))) (l (l (l (l (r a)))))) else if c5 a b then (node (node (l (l a)) (l (l a))) (node (l (l a)) (l (l a)))) else node a b

theorem op_free {a b : Tr} (h1 : ¬ c1 a b) (h2 : ¬ c2 a b) (h3 : ¬ c3 a b) (h4 : ¬ c4 a b) (h5 : ¬ c5 a b) : op a b = node a b := by
  rw [op, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_right h5]

theorem op_c1 (X0 X1 X2 : Tr)  : op (node (node X0 X1) (node (node X0 X0) (node X1 (node X2 X1)))) (node X0 X0) = X1 := by
  rw [op, if_pos (c1_intro X0 X1 X2)] <;> rfl

theorem op_c2 (X0 X1 X2 : Tr) (h1 : ¬ c1 (node (node X0 (node X1 X1)) (node (node X0 X0) (node (node X1 X1) X2))) (node X0 X0)) : op (node (node X0 (node X1 X1)) (node (node X0 X0) (node (node X1 X1) X2))) (node X0 X0) = (node X1 X1) := by
  rw [op, ite_eq_right h1, if_pos (c2_intro X0 X1 X2)] <;> rfl

theorem op_c3 (X0 X1 X2 X3 X4 : Tr) (h1 : ¬ c1 (node (node X0 X0) (node (node (node X1 (node (node X2 X2) (node (node X0 X0) X3))) (node X1 (node (node X2 X2) (node (node X0 X0) X3)))) (node (node X2 X2) X4))) (node (node X1 (node (node X2 X2) (node (node X0 X0) X3))) (node X1 (node (node X2 X2) (node (node X0 X0) X3))))) (h2 : ¬ c2 (node (node X0 X0) (node (node (node X1 (node (node X2 X2) (node (node X0 X0) X3))) (node X1 (node (node X2 X2) (node (node X0 X0) X3)))) (node (node X2 X2) X4))) (node (node X1 (node (node X2 X2) (node (node X0 X0) X3))) (node X1 (node (node X2 X2) (node (node X0 X0) X3))))) : op (node (node X0 X0) (node (node (node X1 (node (node X2 X2) (node (node X0 X0) X3))) (node X1 (node (node X2 X2) (node (node X0 X0) X3)))) (node (node X2 X2) X4))) (node (node X1 (node (node X2 X2) (node (node X0 X0) X3))) (node X1 (node (node X2 X2) (node (node X0 X0) X3)))) = (node X2 X2) := by
  rw [op, ite_eq_right h1, ite_eq_right h2, if_pos (c3_intro X0 X1 X2 X3 X4)] <;> rfl

theorem op_c4 (X0 X1 X2 X3 : Tr) (h1 : ¬ c1 (node X0 (node (node (node (node X1 X0) (node (node X1 X1) (node X0 (node X2 X0)))) (node (node X1 X0) (node (node X1 X1) (node X0 (node X2 X0))))) (node (node X1 X1) X3))) (node (node (node X1 X0) (node (node X1 X1) (node X0 (node X2 X0)))) (node (node X1 X0) (node (node X1 X1) (node X0 (node X2 X0)))))) (h2 : ¬ c2 (node X0 (node (node (node (node X1 X0) (node (node X1 X1) (node X0 (node X2 X0)))) (node (node X1 X0) (node (node X1 X1) (node X0 (node X2 X0))))) (node (node X1 X1) X3))) (node (node (node X1 X0) (node (node X1 X1) (node X0 (node X2 X0)))) (node (node X1 X0) (node (node X1 X1) (node X0 (node X2 X0)))))) (h3 : ¬ c3 (node X0 (node (node (node (node X1 X0) (node (node X1 X1) (node X0 (node X2 X0)))) (node (node X1 X0) (node (node X1 X1) (node X0 (node X2 X0))))) (node (node X1 X1) X3))) (node (node (node X1 X0) (node (node X1 X1) (node X0 (node X2 X0)))) (node (node X1 X0) (node (node X1 X1) (node X0 (node X2 X0)))))) : op (node X0 (node (node (node (node X1 X0) (node (node X1 X1) (node X0 (node X2 X0)))) (node (node X1 X0) (node (node X1 X1) (node X0 (node X2 X0))))) (node (node X1 X1) X3))) (node (node (node X1 X0) (node (node X1 X1) (node X0 (node X2 X0)))) (node (node X1 X0) (node (node X1 X1) (node X0 (node X2 X0))))) = (node X1 X1) := by
  rw [op, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, if_pos (c4_intro X0 X1 X2 X3)] <;> rfl

theorem op_c5 (X0 X1 X2 : Tr) (h1 : ¬ c1 (node (node X0 X0) (node (node X1 X1) (node (node (node X0 X0) (node X0 X0)) X2))) (node X1 X1)) (h2 : ¬ c2 (node (node X0 X0) (node (node X1 X1) (node (node (node X0 X0) (node X0 X0)) X2))) (node X1 X1)) (h3 : ¬ c3 (node (node X0 X0) (node (node X1 X1) (node (node (node X0 X0) (node X0 X0)) X2))) (node X1 X1)) (h4 : ¬ c4 (node (node X0 X0) (node (node X1 X1) (node (node (node X0 X0) (node X0 X0)) X2))) (node X1 X1)) : op (node (node X0 X0) (node (node X1 X1) (node (node (node X0 X0) (node X0 X0)) X2))) (node X1 X1) = (node (node X0 X0) (node X0 X0)) := by
  rw [op, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, if_pos (c5_intro X0 X1 X2)] <;> rfl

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

theorem ref1 (v0 v1 v2 : Tr) : ¬ c1 (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := e2.2
  subst e4
  have e5 := Tr.node.inj e1.2
  have e6 := Tr.node.inj e5.2
  have e7 := Tr.node.inj e6.2
  have e8 := e7.1
  subst e8
  have e9 := Tr.node.inj eb
  exact absurd (congrArg sz e9.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref2 (v0 v1 v2 : Tr) : ¬ c2 (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := (e2.2).symm
  subst e4
  have e5 := Tr.node.inj e1.2
  have e6 := Tr.node.inj e5.2
  have e7 := e6.2
  subst e7
  have e8 := Tr.node.inj eb
  exact absurd (congrArg sz e8.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref3 (v0 v1 v2 : Tr) : ¬ c3 (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := (e2.2).symm
  subst e4
  have e5 := Tr.node.inj e1.2
  have e6 := Tr.node.inj e5.1
  exact absurd (congrArg sz e6.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref4 (v0 v1 v2 : Tr) : ¬ c4 (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.l _ _)))))

theorem ref5 (v0 v1 v2 : Tr) : ¬ c5 (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := (e2.2).symm
  subst e4
  have e5 := Tr.node.inj e1.2
  have e6 := Tr.node.inj e5.1
  have e7 := e6.1
  subst e7
  have e8 := Tr.node.inj e5.2
  exact absurd (congrArg sz e8.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref6 (v0 v1 : Tr) : ¬ c1 (node v0 v0) v1 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref7 (v0 v1 : Tr) : ¬ c2 (node v0 v0) v1 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref8 (v0 v1 : Tr) : ¬ c3 (node v0 v0) v1 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tr (Psub.tl (Psub.l _ _)))))))

theorem ref9 (v0 v1 : Tr) : ¬ c4 (node v0 v0) v1 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.r _ _))))))

theorem ref10 (v0 v1 : Tr) : ¬ c5 (node v0 v0) v1 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := (e3.1).symm
  subst e4
  have e5 := Tr.node.inj e3.2
  exact absurd (congrArg sz e5.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref11 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1))))) (node (node v0 v0) v3) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := e2.2
  subst e4
  have e5 := Tr.node.inj e1.2
  have e6 := Tr.node.inj e5.1
  exact absurd (congrArg sz e6.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref12 (v0 v1 v2 v3 : Tr) : ¬ c2 (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1))))) (node (node v0 v0) v3) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := (e6.1).symm
  subst e7
  exact absurd (congrArg sz e6.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.r _ _)))

theorem ref13 (v0 v1 v2 v3 : Tr) : ¬ c3 (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1))))) (node (node v0 v0) v3) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref14 (v0 v1 v2 v3 : Tr) : ¬ c4 (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1))))) (node (node v0 v0) v3) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref15 (v0 v1 v2 v3 : Tr) : ¬ c5 (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1))))) (node (node v0 v0) v3) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref16 (v0 v1 v2 v3 : Tr) : ¬ c1 v0 (node (node (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0)))) (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0))))) (node (node v1 v1) v3)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _)))))))

theorem ref17 (v0 v1 v2 v3 : Tr) : ¬ c2 v0 (node (node (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0)))) (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0))))) (node (node v1 v1) v3)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _)))))))

theorem ref18 (v0 v1 v2 v3 : Tr) : ¬ c3 v0 (node (node (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0)))) (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0))))) (node (node v1 v1) v3)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, ea, eb⟩ := c3_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  exact absurd (congrArg sz e3.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _))))))))

theorem ref19 (v0 v1 v2 v3 : Tr) : ¬ c4 v0 (node (node (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0)))) (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0))))) (node (node v1 v1) v3)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))

theorem ref20 (v0 v1 v2 v3 : Tr) : ¬ c5 v0 (node (node (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0)))) (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0))))) (node (node v1 v1) v3)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c5_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.tr (Psub.tl (Psub.l _ _))))))))

theorem ref21 (v0 v1 v2 v3 : Tr) : ¬ c1 (node v0 (node (node (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0)))) (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0))))) (node (node v1 v1) v3))) (node (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0)))) (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.l _ _)))))

theorem ref22 (v0 v1 v2 v3 : Tr) : ¬ c2 (node v0 (node (node (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0)))) (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0))))) (node (node v1 v1) v3))) (node (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0)))) (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.l _ _)))))

theorem ref23 (v0 v1 : Tr) : ¬ c1 (node v0 v0) (node v1 v1) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref24 (v0 v1 : Tr) : ¬ c2 (node v0 v0) (node v1 v1) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref25 (v0 v1 : Tr) : ¬ c3 (node v0 v0) (node v1 v1) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tr (Psub.tl (Psub.l _ _)))))))

theorem ref26 (v0 v1 : Tr) : ¬ c4 (node v0 v0) (node v1 v1) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.r _ _))))))

theorem ref27 (v0 v1 : Tr) : ¬ c5 (node v0 v0) (node v1 v1) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := (e3.1).symm
  subst e4
  have e5 := Tr.node.inj e3.2
  exact absurd (congrArg sz e5.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref28 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1))))) (node (node v0 v0) (node v3 v3)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := e2.2
  subst e4
  have e5 := Tr.node.inj e1.2
  have e6 := Tr.node.inj e5.1
  exact absurd (congrArg sz e6.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref29 (v0 v1 v2 v3 : Tr) : ¬ c2 (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1))))) (node (node v0 v0) (node v3 v3)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := (e6.1).symm
  subst e7
  exact absurd (congrArg sz e6.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.r _ _)))

theorem ref30 (v0 v1 v2 v3 : Tr) : ¬ c3 (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1))))) (node (node v0 v0) (node v3 v3)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref31 (v0 v1 v2 v3 : Tr) : ¬ c4 (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1))))) (node (node v0 v0) (node v3 v3)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref32 (v0 v1 v2 v3 : Tr) : ¬ c5 (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1))))) (node (node v0 v0) (node v3 v3)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref33 (v0 v1 v2 v3 : Tr) : ¬ c1 v0 (node (node (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0)))) (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0))))) (node (node v1 v1) (node v3 v3))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _)))))))

theorem ref34 (v0 v1 v2 v3 : Tr) : ¬ c2 v0 (node (node (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0)))) (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0))))) (node (node v1 v1) (node v3 v3))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _)))))))

theorem ref35 (v0 v1 v2 v3 : Tr) : ¬ c3 v0 (node (node (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0)))) (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0))))) (node (node v1 v1) (node v3 v3))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, ea, eb⟩ := c3_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  exact absurd (congrArg sz e3.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _))))))))

theorem ref36 (v0 v1 v2 v3 : Tr) : ¬ c4 v0 (node (node (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0)))) (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0))))) (node (node v1 v1) (node v3 v3))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))

theorem ref37 (v0 v1 v2 v3 : Tr) : ¬ c5 v0 (node (node (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0)))) (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0))))) (node (node v1 v1) (node v3 v3))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c5_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.tr (Psub.tl (Psub.l _ _))))))))

theorem ref38 (v0 v1 v2 v3 : Tr) : ¬ c1 (node v0 (node (node (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0)))) (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0))))) (node (node v1 v1) (node v3 v3)))) (node (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0)))) (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.l _ _)))))

theorem ref39 (v0 v1 v2 v3 : Tr) : ¬ c2 (node v0 (node (node (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0)))) (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0))))) (node (node v1 v1) (node v3 v3)))) (node (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0)))) (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.l _ _)))))

theorem ref40 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node v0 (node (node v1 v1) (node (node v2 v2) v3))) (node v0 (node (node v1 v1) (node (node v2 v2) v3)))) (node v1 v1) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := e2.2
  subst e4
  have e5 := Tr.node.inj e1.2
  exact absurd (congrArg sz e5.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref41 (v0 v1 v2 v3 : Tr) : ¬ c2 (node (node v0 (node (node v1 v1) (node (node v2 v2) v3))) (node v0 (node (node v1 v1) (node (node v2 v2) v3)))) (node v1 v1) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := e6.1
  subst e7
  have e8 := (e6.2).symm
  subst e8
  have e9 := Tr.node.inj e1.2
  exact absurd (congrArg sz e9.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref42 (v0 v1 v2 v3 : Tr) : ¬ c3 (node (node v0 (node (node v1 v1) (node (node v2 v2) v3))) (node v0 (node (node v1 v1) (node (node v2 v2) v3)))) (node v1 v1) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := e2.2
  subst e4
  have e5 := Tr.node.inj e1.2
  have e6 := Tr.node.inj e5.1
  have e7 := Tr.node.inj e6.1
  have e8 := e7.1
  subst e8
  exact absurd (congrArg sz e7.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref43 (v0 v1 v2 v3 : Tr) : ¬ c4 (node (node v0 (node (node v1 v1) (node (node v2 v2) v3))) (node v0 (node (node v1 v1) (node (node v2 v2) v3)))) (node v1 v1) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _))))))

theorem ref44 (v0 v1 v2 v3 : Tr) : ¬ c5 (node (node v0 (node (node v1 v1) (node (node v2 v2) v3))) (node v0 (node (node v1 v1) (node (node v2 v2) v3)))) (node v1 v1) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := e2.2
  subst e4
  have e5 := Tr.node.inj e1.2
  have e6 := Tr.node.inj e5.1
  have e7 := e6.1
  subst e7
  have e8 := Tr.node.inj e6.2
  have e9 := e8.1
  subst e9
  have e10 := (e8.2).symm
  subst e10
  have e11 := Tr.node.inj e5.2
  have e12 := Tr.node.inj e11.1
  have e13 := Tr.node.inj e12.1
  exact absurd (congrArg sz e13.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref45 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 (node (node (node (node v0 (node (node v1 v1) (node (node v2 v2) v3))) v4) (node (node (node v0 (node (node v1 v1) (node (node v2 v2) v3))) (node v0 (node (node v1 v1) (node (node v2 v2) v3)))) (node v4 (node v5 v4)))) (node (node (node v0 (node (node v1 v1) (node (node v2 v2) v3))) v4) (node (node (node v0 (node (node v1 v1) (node (node v2 v2) v3))) (node v0 (node (node v1 v1) (node (node v2 v2) v3)))) (node v4 (node v5 v4))))) (node (node (node v0 (node (node v1 v1) (node (node v2 v2) v3))) (node v0 (node (node v1 v1) (node (node v2 v2) v3)))) (node v1 v1)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := e2.2
  subst e4
  have e5 := Tr.node.inj e1.2
  have e6 := Tr.node.inj e5.1
  have e7 := Tr.node.inj e6.1
  exact absurd (congrArg sz e7.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref46 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 (node (node (node (node v0 (node (node v1 v1) (node (node v2 v2) v3))) v4) (node (node (node v0 (node (node v1 v1) (node (node v2 v2) v3))) (node v0 (node (node v1 v1) (node (node v2 v2) v3)))) (node v4 (node v5 v4)))) (node (node (node v0 (node (node v1 v1) (node (node v2 v2) v3))) v4) (node (node (node v0 (node (node v1 v1) (node (node v2 v2) v3))) (node v0 (node (node v1 v1) (node (node v2 v2) v3)))) (node v4 (node v5 v4))))) (node (node (node v0 (node (node v1 v1) (node (node v2 v2) v3))) (node v0 (node (node v1 v1) (node (node v2 v2) v3)))) (node v1 v1)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := (e6.1).symm
  subst e7
  have e8 := Tr.node.inj e6.2
  have e9 := (e8.1).symm
  subst e9
  have e10 := Tr.node.inj e8.2
  have e11 := (e10.1).symm
  subst e11
  have e12 := Tr.node.inj e10.2
  have e13 := Tr.node.inj e12.1
  have e14 := e13.1
  subst e14
  exact absurd (congrArg sz e12.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.r _ _)))

theorem ref47 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c3 (node (node (node (node v0 (node (node v1 v1) (node (node v2 v2) v3))) v4) (node (node (node v0 (node (node v1 v1) (node (node v2 v2) v3))) (node v0 (node (node v1 v1) (node (node v2 v2) v3)))) (node v4 (node v5 v4)))) (node (node (node v0 (node (node v1 v1) (node (node v2 v2) v3))) v4) (node (node (node v0 (node (node v1 v1) (node (node v2 v2) v3))) (node v0 (node (node v1 v1) (node (node v2 v2) v3)))) (node v4 (node v5 v4))))) (node (node (node v0 (node (node v1 v1) (node (node v2 v2) v3))) (node v0 (node (node v1 v1) (node (node v2 v2) v3)))) (node v1 v1)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  exact absurd (congrArg sz e5.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref48 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c4 (node (node (node (node v0 (node (node v1 v1) (node (node v2 v2) v3))) v4) (node (node (node v0 (node (node v1 v1) (node (node v2 v2) v3))) (node v0 (node (node v1 v1) (node (node v2 v2) v3)))) (node v4 (node v5 v4)))) (node (node (node v0 (node (node v1 v1) (node (node v2 v2) v3))) v4) (node (node (node v0 (node (node v1 v1) (node (node v2 v2) v3))) (node v0 (node (node v1 v1) (node (node v2 v2) v3)))) (node v4 (node v5 v4))))) (node (node (node v0 (node (node v1 v1) (node (node v2 v2) v3))) (node v0 (node (node v1 v1) (node (node v2 v2) v3)))) (node v1 v1)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  exact absurd (congrArg sz e5.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref49 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c5 (node (node (node (node v0 (node (node v1 v1) (node (node v2 v2) v3))) v4) (node (node (node v0 (node (node v1 v1) (node (node v2 v2) v3))) (node v0 (node (node v1 v1) (node (node v2 v2) v3)))) (node v4 (node v5 v4)))) (node (node (node v0 (node (node v1 v1) (node (node v2 v2) v3))) v4) (node (node (node v0 (node (node v1 v1) (node (node v2 v2) v3))) (node v0 (node (node v1 v1) (node (node v2 v2) v3)))) (node v4 (node v5 v4))))) (node (node (node v0 (node (node v1 v1) (node (node v2 v2) v3))) (node v0 (node (node v1 v1) (node (node v2 v2) v3)))) (node v1 v1)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  exact absurd (congrArg sz e5.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref50 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 v0 (node (node (node (node (node v1 (node (node v2 v2) (node (node v3 v3) v4))) v0) (node (node (node v1 (node (node v2 v2) (node (node v3 v3) v4))) (node v1 (node (node v2 v2) (node (node v3 v3) v4)))) (node v0 (node v5 v0)))) (node (node (node v1 (node (node v2 v2) (node (node v3 v3) v4))) v0) (node (node (node v1 (node (node v2 v2) (node (node v3 v3) v4))) (node v1 (node (node v2 v2) (node (node v3 v3) v4)))) (node v0 (node v5 v0))))) (node (node (node v1 (node (node v2 v2) (node (node v3 v3) v4))) (node v1 (node (node v2 v2) (node (node v3 v3) v4)))) (node v2 v2))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _)))))))

theorem ref51 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 v0 (node (node (node (node (node v1 (node (node v2 v2) (node (node v3 v3) v4))) v0) (node (node (node v1 (node (node v2 v2) (node (node v3 v3) v4))) (node v1 (node (node v2 v2) (node (node v3 v3) v4)))) (node v0 (node v5 v0)))) (node (node (node v1 (node (node v2 v2) (node (node v3 v3) v4))) v0) (node (node (node v1 (node (node v2 v2) (node (node v3 v3) v4))) (node v1 (node (node v2 v2) (node (node v3 v3) v4)))) (node v0 (node v5 v0))))) (node (node (node v1 (node (node v2 v2) (node (node v3 v3) v4))) (node v1 (node (node v2 v2) (node (node v3 v3) v4)))) (node v2 v2))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _)))))))

theorem ref52 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c3 v0 (node (node (node (node (node v1 (node (node v2 v2) (node (node v3 v3) v4))) v0) (node (node (node v1 (node (node v2 v2) (node (node v3 v3) v4))) (node v1 (node (node v2 v2) (node (node v3 v3) v4)))) (node v0 (node v5 v0)))) (node (node (node v1 (node (node v2 v2) (node (node v3 v3) v4))) v0) (node (node (node v1 (node (node v2 v2) (node (node v3 v3) v4))) (node v1 (node (node v2 v2) (node (node v3 v3) v4)))) (node v0 (node v5 v0))))) (node (node (node v1 (node (node v2 v2) (node (node v3 v3) v4))) (node v1 (node (node v2 v2) (node (node v3 v3) v4)))) (node v2 v2))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, ea, eb⟩ := c3_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  exact absurd (congrArg sz e3.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _))))))))

theorem ref53 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c4 v0 (node (node (node (node (node v1 (node (node v2 v2) (node (node v3 v3) v4))) v0) (node (node (node v1 (node (node v2 v2) (node (node v3 v3) v4))) (node v1 (node (node v2 v2) (node (node v3 v3) v4)))) (node v0 (node v5 v0)))) (node (node (node v1 (node (node v2 v2) (node (node v3 v3) v4))) v0) (node (node (node v1 (node (node v2 v2) (node (node v3 v3) v4))) (node v1 (node (node v2 v2) (node (node v3 v3) v4)))) (node v0 (node v5 v0))))) (node (node (node v1 (node (node v2 v2) (node (node v3 v3) v4))) (node v1 (node (node v2 v2) (node (node v3 v3) v4)))) (node v2 v2))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))

theorem ref54 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c5 v0 (node (node (node (node (node v1 (node (node v2 v2) (node (node v3 v3) v4))) v0) (node (node (node v1 (node (node v2 v2) (node (node v3 v3) v4))) (node v1 (node (node v2 v2) (node (node v3 v3) v4)))) (node v0 (node v5 v0)))) (node (node (node v1 (node (node v2 v2) (node (node v3 v3) v4))) v0) (node (node (node v1 (node (node v2 v2) (node (node v3 v3) v4))) (node v1 (node (node v2 v2) (node (node v3 v3) v4)))) (node v0 (node v5 v0))))) (node (node (node v1 (node (node v2 v2) (node (node v3 v3) v4))) (node v1 (node (node v2 v2) (node (node v3 v3) v4)))) (node v2 v2))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c5_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.tr (Psub.tl (Psub.l _ _))))))))

theorem ref55 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 (node v0 (node (node (node (node (node v1 (node (node v2 v2) (node (node v3 v3) v4))) v0) (node (node (node v1 (node (node v2 v2) (node (node v3 v3) v4))) (node v1 (node (node v2 v2) (node (node v3 v3) v4)))) (node v0 (node v5 v0)))) (node (node (node v1 (node (node v2 v2) (node (node v3 v3) v4))) v0) (node (node (node v1 (node (node v2 v2) (node (node v3 v3) v4))) (node v1 (node (node v2 v2) (node (node v3 v3) v4)))) (node v0 (node v5 v0))))) (node (node (node v1 (node (node v2 v2) (node (node v3 v3) v4))) (node v1 (node (node v2 v2) (node (node v3 v3) v4)))) (node v2 v2)))) (node (node (node (node v1 (node (node v2 v2) (node (node v3 v3) v4))) v0) (node (node (node v1 (node (node v2 v2) (node (node v3 v3) v4))) (node v1 (node (node v2 v2) (node (node v3 v3) v4)))) (node v0 (node v5 v0)))) (node (node (node v1 (node (node v2 v2) (node (node v3 v3) v4))) v0) (node (node (node v1 (node (node v2 v2) (node (node v3 v3) v4))) (node v1 (node (node v2 v2) (node (node v3 v3) v4)))) (node v0 (node v5 v0))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.l _ _)))))

theorem ref56 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 (node v0 (node (node (node (node (node v1 (node (node v2 v2) (node (node v3 v3) v4))) v0) (node (node (node v1 (node (node v2 v2) (node (node v3 v3) v4))) (node v1 (node (node v2 v2) (node (node v3 v3) v4)))) (node v0 (node v5 v0)))) (node (node (node v1 (node (node v2 v2) (node (node v3 v3) v4))) v0) (node (node (node v1 (node (node v2 v2) (node (node v3 v3) v4))) (node v1 (node (node v2 v2) (node (node v3 v3) v4)))) (node v0 (node v5 v0))))) (node (node (node v1 (node (node v2 v2) (node (node v3 v3) v4))) (node v1 (node (node v2 v2) (node (node v3 v3) v4)))) (node v2 v2)))) (node (node (node (node v1 (node (node v2 v2) (node (node v3 v3) v4))) v0) (node (node (node v1 (node (node v2 v2) (node (node v3 v3) v4))) (node v1 (node (node v2 v2) (node (node v3 v3) v4)))) (node v0 (node v5 v0)))) (node (node (node v1 (node (node v2 v2) (node (node v3 v3) v4))) v0) (node (node (node v1 (node (node v2 v2) (node (node v3 v3) v4))) (node v1 (node (node v2 v2) (node (node v3 v3) v4)))) (node v0 (node v5 v0))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.l _ _)))))

theorem ref57 (v0 v1 v2 : Tr) : ¬ c1 (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1))))) (node v0 v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := e2.2
  subst e4
  have e5 := Tr.node.inj e1.2
  have e6 := Tr.node.inj e5.1
  exact absurd (congrArg sz e6.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref58 (v0 v1 v2 : Tr) : ¬ c2 (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1))))) (node v0 v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := (e6.1).symm
  subst e7
  exact absurd (congrArg sz e6.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.r _ _)))

theorem ref59 (v0 v1 v2 : Tr) : ¬ c3 (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1))))) (node v0 v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref60 (v0 v1 v2 : Tr) : ¬ c4 (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1))))) (node v0 v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref61 (v0 v1 v2 : Tr) : ¬ c5 (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1))))) (node v0 v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref62 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node (node (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) v3) (node (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1))))) (node v3 (node v4 v3)))) (node (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) v3) (node (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1))))) (node v3 (node v4 v3))))) (node (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1))))) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := e2.2
  subst e4
  have e5 := Tr.node.inj e1.2
  have e6 := Tr.node.inj e5.1
  have e7 := Tr.node.inj e6.1
  have e8 := Tr.node.inj e7.1
  exact absurd (congrArg sz e8.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref63 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node (node (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) v3) (node (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1))))) (node v3 (node v4 v3)))) (node (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) v3) (node (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1))))) (node v3 (node v4 v3))))) (node (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1))))) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := (e6.1).symm
  subst e7
  have e8 := Tr.node.inj e6.2
  have e9 := (e8.1).symm
  subst e9
  have e10 := Tr.node.inj e8.2
  have e11 := Tr.node.inj e10.1
  have e12 := (e11.2).symm
  subst e12
  have e13 := Tr.node.inj e10.2
  exact absurd (congrArg sz e13.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref64 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node (node (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) v3) (node (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1))))) (node v3 (node v4 v3)))) (node (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) v3) (node (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1))))) (node v3 (node v4 v3))))) (node (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1))))) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  exact absurd (congrArg sz e6.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref65 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node (node (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) v3) (node (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1))))) (node v3 (node v4 v3)))) (node (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) v3) (node (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1))))) (node v3 (node v4 v3))))) (node (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1))))) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := e6.1
  subst e7
  exact absurd (congrArg sz e6.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.r _ _))))))

theorem ref66 (v0 v1 v2 v3 v4 : Tr) : ¬ c5 (node (node (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) v3) (node (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1))))) (node v3 (node v4 v3)))) (node (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) v3) (node (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1))))) (node v3 (node v4 v3))))) (node (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1))))) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  exact absurd (congrArg sz e6.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref67 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 v0 (node (node (node (node (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2)))) v0) (node (node (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2)))) (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2))))) (node v0 (node v4 v0)))) (node (node (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2)))) v0) (node (node (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2)))) (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2))))) (node v0 (node v4 v0))))) (node (node (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2)))) (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2))))) (node v1 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _)))))))

theorem ref68 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 v0 (node (node (node (node (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2)))) v0) (node (node (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2)))) (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2))))) (node v0 (node v4 v0)))) (node (node (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2)))) v0) (node (node (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2)))) (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2))))) (node v0 (node v4 v0))))) (node (node (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2)))) (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2))))) (node v1 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _)))))))

theorem ref69 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 v0 (node (node (node (node (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2)))) v0) (node (node (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2)))) (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2))))) (node v0 (node v4 v0)))) (node (node (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2)))) v0) (node (node (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2)))) (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2))))) (node v0 (node v4 v0))))) (node (node (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2)))) (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2))))) (node v1 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, ea, eb⟩ := c3_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  exact absurd (congrArg sz e3.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _))))))))

theorem ref70 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 v0 (node (node (node (node (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2)))) v0) (node (node (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2)))) (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2))))) (node v0 (node v4 v0)))) (node (node (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2)))) v0) (node (node (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2)))) (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2))))) (node v0 (node v4 v0))))) (node (node (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2)))) (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2))))) (node v1 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))

theorem ref71 (v0 v1 v2 v3 v4 : Tr) : ¬ c5 v0 (node (node (node (node (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2)))) v0) (node (node (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2)))) (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2))))) (node v0 (node v4 v0)))) (node (node (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2)))) v0) (node (node (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2)))) (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2))))) (node v0 (node v4 v0))))) (node (node (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2)))) (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2))))) (node v1 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c5_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.tr (Psub.tl (Psub.l _ _))))))))

theorem ref72 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node v0 (node (node (node (node (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2)))) v0) (node (node (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2)))) (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2))))) (node v0 (node v4 v0)))) (node (node (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2)))) v0) (node (node (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2)))) (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2))))) (node v0 (node v4 v0))))) (node (node (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2)))) (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2))))) (node v1 v1)))) (node (node (node (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2)))) v0) (node (node (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2)))) (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2))))) (node v0 (node v4 v0)))) (node (node (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2)))) v0) (node (node (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2)))) (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2))))) (node v0 (node v4 v0))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.l _ _)))))

theorem ref73 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node v0 (node (node (node (node (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2)))) v0) (node (node (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2)))) (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2))))) (node v0 (node v4 v0)))) (node (node (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2)))) v0) (node (node (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2)))) (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2))))) (node v0 (node v4 v0))))) (node (node (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2)))) (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2))))) (node v1 v1)))) (node (node (node (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2)))) v0) (node (node (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2)))) (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2))))) (node v0 (node v4 v0)))) (node (node (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2)))) v0) (node (node (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2)))) (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2))))) (node v0 (node v4 v0))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.l _ _)))))

theorem ref74 (v0 v1 : Tr) : ¬ c1 (node v0 v0) (node (node v1 v1) (node v1 v1)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref75 (v0 v1 : Tr) : ¬ c2 (node v0 v0) (node (node v1 v1) (node v1 v1)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref76 (v0 v1 : Tr) : ¬ c3 (node v0 v0) (node (node v1 v1) (node v1 v1)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tr (Psub.tl (Psub.l _ _)))))))

theorem ref77 (v0 v1 : Tr) : ¬ c4 (node v0 v0) (node (node v1 v1) (node v1 v1)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.r _ _))))))

theorem ref78 (v0 v1 : Tr) : ¬ c5 (node v0 v0) (node (node v1 v1) (node v1 v1)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := (e3.1).symm
  subst e4
  have e5 := Tr.node.inj e3.2
  exact absurd (congrArg sz e5.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref79 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1))))) (node (node v0 v0) (node (node v3 v3) (node v3 v3))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := e2.2
  subst e4
  have e5 := Tr.node.inj e1.2
  have e6 := Tr.node.inj e5.1
  exact absurd (congrArg sz e6.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref80 (v0 v1 v2 v3 : Tr) : ¬ c2 (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1))))) (node (node v0 v0) (node (node v3 v3) (node v3 v3))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := (e6.1).symm
  subst e7
  exact absurd (congrArg sz e6.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.r _ _)))

theorem ref81 (v0 v1 v2 v3 : Tr) : ¬ c3 (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1))))) (node (node v0 v0) (node (node v3 v3) (node v3 v3))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref82 (v0 v1 v2 v3 : Tr) : ¬ c4 (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1))))) (node (node v0 v0) (node (node v3 v3) (node v3 v3))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref83 (v0 v1 v2 v3 : Tr) : ¬ c5 (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1))))) (node (node v0 v0) (node (node v3 v3) (node v3 v3))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref84 (v0 v1 v2 v3 : Tr) : ¬ c1 v0 (node (node (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0)))) (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0))))) (node (node v1 v1) (node (node v3 v3) (node v3 v3)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _)))))))

theorem ref85 (v0 v1 v2 v3 : Tr) : ¬ c2 v0 (node (node (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0)))) (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0))))) (node (node v1 v1) (node (node v3 v3) (node v3 v3)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _)))))))

theorem ref86 (v0 v1 v2 v3 : Tr) : ¬ c3 v0 (node (node (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0)))) (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0))))) (node (node v1 v1) (node (node v3 v3) (node v3 v3)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, ea, eb⟩ := c3_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  exact absurd (congrArg sz e3.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _))))))))

theorem ref87 (v0 v1 v2 v3 : Tr) : ¬ c4 v0 (node (node (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0)))) (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0))))) (node (node v1 v1) (node (node v3 v3) (node v3 v3)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))

theorem ref88 (v0 v1 v2 v3 : Tr) : ¬ c5 v0 (node (node (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0)))) (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0))))) (node (node v1 v1) (node (node v3 v3) (node v3 v3)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c5_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.tr (Psub.tl (Psub.l _ _))))))))

theorem ref89 (v0 v1 v2 v3 : Tr) : ¬ c1 (node v0 (node (node (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0)))) (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0))))) (node (node v1 v1) (node (node v3 v3) (node v3 v3))))) (node (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0)))) (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.l _ _)))))

theorem ref90 (v0 v1 v2 v3 : Tr) : ¬ c2 (node v0 (node (node (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0)))) (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0))))) (node (node v1 v1) (node (node v3 v3) (node v3 v3))))) (node (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0)))) (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.l _ _)))))

theorem ref91 (v0 v1 : Tr) : ¬ c1 (node v0 v0) (node v1 (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref92 (v0 v1 : Tr) : ¬ c2 (node v0 v0) (node v1 (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref93 (v0 v1 : Tr) : ¬ c3 (node v0 v0) (node v1 (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tr (Psub.tl (Psub.l _ _)))))))

theorem ref94 (v0 v1 : Tr) : ¬ c4 (node v0 v0) (node v1 (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.r _ _))))))

theorem ref95 (v0 v1 : Tr) : ¬ c5 (node v0 v0) (node v1 (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := (e3.1).symm
  subst e4
  have e5 := Tr.node.inj e3.2
  exact absurd (congrArg sz e5.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref96 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1))))) (node (node v0 v0) (node v3 (node v0 v0))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := e2.2
  subst e4
  have e5 := Tr.node.inj e1.2
  have e6 := Tr.node.inj e5.1
  exact absurd (congrArg sz e6.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref97 (v0 v1 v2 v3 : Tr) : ¬ c2 (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1))))) (node (node v0 v0) (node v3 (node v0 v0))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := (e6.1).symm
  subst e7
  exact absurd (congrArg sz e6.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.r _ _)))

theorem ref98 (v0 v1 v2 v3 : Tr) : ¬ c3 (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1))))) (node (node v0 v0) (node v3 (node v0 v0))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref99 (v0 v1 v2 v3 : Tr) : ¬ c4 (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1))))) (node (node v0 v0) (node v3 (node v0 v0))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref100 (v0 v1 v2 v3 : Tr) : ¬ c5 (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1))))) (node (node v0 v0) (node v3 (node v0 v0))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref101 (v0 v1 v2 v3 : Tr) : ¬ c1 v0 (node (node (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0)))) (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0))))) (node (node v1 v1) (node v3 (node v1 v1)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _)))))))

theorem ref102 (v0 v1 v2 v3 : Tr) : ¬ c2 v0 (node (node (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0)))) (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0))))) (node (node v1 v1) (node v3 (node v1 v1)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _)))))))

theorem ref103 (v0 v1 v2 v3 : Tr) : ¬ c3 v0 (node (node (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0)))) (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0))))) (node (node v1 v1) (node v3 (node v1 v1)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, ea, eb⟩ := c3_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  exact absurd (congrArg sz e3.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _))))))))

theorem ref104 (v0 v1 v2 v3 : Tr) : ¬ c4 v0 (node (node (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0)))) (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0))))) (node (node v1 v1) (node v3 (node v1 v1)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))

theorem ref105 (v0 v1 v2 v3 : Tr) : ¬ c5 v0 (node (node (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0)))) (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0))))) (node (node v1 v1) (node v3 (node v1 v1)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c5_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.tr (Psub.tl (Psub.l _ _))))))))

theorem ref106 (v0 v1 v2 v3 : Tr) : ¬ c1 (node v0 (node (node (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0)))) (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0))))) (node (node v1 v1) (node v3 (node v1 v1))))) (node (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0)))) (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.l _ _)))))

theorem ref107 (v0 v1 v2 v3 : Tr) : ¬ c2 (node v0 (node (node (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0)))) (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0))))) (node (node v1 v1) (node v3 (node v1 v1))))) (node (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0)))) (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.l _ _)))))

theorem ref108 (v0 v1 v2 : Tr) : ¬ c1 (node (node v0 (node v1 v1)) (node (node v0 v0) (node (node v1 v1) v2))) (node (node v0 (node v1 v1)) (node (node v0 v0) (node (node v1 v1) v2))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := e2.2
  subst e4
  have e5 := Tr.node.inj e1.2
  have e6 := Tr.node.inj e5.2
  have e7 := (e6.2).symm
  subst e7
  have e8 := Tr.node.inj eb
  exact absurd (congrArg sz e8.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref109 (v0 v1 v2 : Tr) : ¬ c2 (node (node v0 (node v1 v1)) (node (node v0 v0) (node (node v1 v1) v2))) (node (node v0 (node v1 v1)) (node (node v0 v0) (node (node v1 v1) v2))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e1.2
  have e7 := Tr.node.inj e6.2
  have e8 := e7.2
  subst e8
  have e9 := Tr.node.inj eb
  exact absurd (congrArg sz e9.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref110 (v0 v1 v2 : Tr) : ¬ c3 (node (node v0 (node v1 v1)) (node (node v0 v0) (node (node v1 v1) v2))) (node (node v0 (node v1 v1)) (node (node v0 v0) (node (node v1 v1) v2))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := e2.2
  subst e4
  have e5 := Tr.node.inj e1.2
  have e6 := Tr.node.inj e5.1
  have e7 := Tr.node.inj e6.1
  have e8 := e7.1
  subst e8
  exact absurd (congrArg sz e7.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref111 (v0 v1 v2 : Tr) : ¬ c4 (node (node v0 (node v1 v1)) (node (node v0 v0) (node (node v1 v1) v2))) (node (node v0 (node v1 v1)) (node (node v0 v0) (node (node v1 v1) v2))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.l _ _)))))

theorem ref112 (v0 v1 v2 : Tr) : ¬ c5 (node (node v0 (node v1 v1)) (node (node v0 v0) (node (node v1 v1) v2))) (node (node v0 (node v1 v1)) (node (node v0 v0) (node (node v1 v1) v2))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := e2.2
  subst e4
  have e5 := Tr.node.inj e1.2
  have e6 := Tr.node.inj e5.1
  have e7 := e6.1
  subst e7
  have e8 := Tr.node.inj e5.2
  have e9 := Tr.node.inj e8.1
  exact absurd (congrArg sz e9.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref113 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node (node v0 (node v1 v1)) (node (node v0 v0) (node (node v1 v1) v2))) (node (node v0 (node v1 v1)) (node (node v0 v0) (node (node v1 v1) v2)))) (node (node v0 v0) v3) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := e2.2
  subst e4
  have e5 := Tr.node.inj e1.2
  have e6 := Tr.node.inj e5.1
  exact absurd (congrArg sz e6.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref114 (v0 v1 v2 v3 : Tr) : ¬ c2 (node (node (node v0 (node v1 v1)) (node (node v0 v0) (node (node v1 v1) v2))) (node (node v0 (node v1 v1)) (node (node v0 v0) (node (node v1 v1) v2)))) (node (node v0 v0) v3) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := e6.1
  subst e7
  have e8 := (e6.2).symm
  subst e8
  have e9 := Tr.node.inj e1.2
  have e10 := Tr.node.inj e9.1
  have e11 := Tr.node.inj e10.1
  exact absurd (congrArg sz e11.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref115 (v0 v1 v2 v3 : Tr) : ¬ c3 (node (node (node v0 (node v1 v1)) (node (node v0 v0) (node (node v1 v1) v2))) (node (node v0 (node v1 v1)) (node (node v0 v0) (node (node v1 v1) v2)))) (node (node v0 v0) v3) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref116 (v0 v1 v2 v3 : Tr) : ¬ c4 (node (node (node v0 (node v1 v1)) (node (node v0 v0) (node (node v1 v1) v2))) (node (node v0 (node v1 v1)) (node (node v0 v0) (node (node v1 v1) v2)))) (node (node v0 v0) v3) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref117 (v0 v1 v2 v3 : Tr) : ¬ c5 (node (node (node v0 (node v1 v1)) (node (node v0 v0) (node (node v1 v1) v2))) (node (node v0 (node v1 v1)) (node (node v0 v0) (node (node v1 v1) v2)))) (node (node v0 v0) v3) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref118 (v0 v1 v2 v3 : Tr) : ¬ c1 (node v0 v0) (node (node (node (node v1 (node v0 v0)) (node (node v1 v1) (node (node v0 v0) v2))) (node (node v1 (node v0 v0)) (node (node v1 v1) (node (node v0 v0) v2)))) (node (node v1 v1) v3)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref119 (v0 v1 v2 v3 : Tr) : ¬ c2 (node v0 v0) (node (node (node (node v1 (node v0 v0)) (node (node v1 v1) (node (node v0 v0) v2))) (node (node v1 (node v0 v0)) (node (node v1 v1) (node (node v0 v0) v2)))) (node (node v1 v1) v3)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref120 (v0 v1 v2 v3 : Tr) : ¬ c3 (node v0 v0) (node (node (node (node v1 (node v0 v0)) (node (node v1 v1) (node (node v0 v0) v2))) (node (node v1 (node v0 v0)) (node (node v1 v1) (node (node v0 v0) v2)))) (node (node v1 v1) v3)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tr (Psub.tl (Psub.l _ _)))))))

theorem ref121 (v0 v1 v2 v3 : Tr) : ¬ c4 (node v0 v0) (node (node (node (node v1 (node v0 v0)) (node (node v1 v1) (node (node v0 v0) v2))) (node (node v1 (node v0 v0)) (node (node v1 v1) (node (node v0 v0) v2)))) (node (node v1 v1) v3)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.r _ _))))))

theorem ref122 (v0 v1 v2 v3 : Tr) : ¬ c5 (node v0 v0) (node (node (node (node v1 (node v0 v0)) (node (node v1 v1) (node (node v0 v0) v2))) (node (node v1 (node v0 v0)) (node (node v1 v1) (node (node v0 v0) v2)))) (node (node v1 v1) v3)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := (e3.1).symm
  subst e4
  have e5 := Tr.node.inj e3.2
  exact absurd (congrArg sz e5.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref123 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node v0 v0) (node (node (node (node v1 (node v0 v0)) (node (node v1 v1) (node (node v0 v0) v2))) (node (node v1 (node v0 v0)) (node (node v1 v1) (node (node v0 v0) v2)))) (node (node v1 v1) v3))) (node (node (node v1 (node v0 v0)) (node (node v1 v1) (node (node v0 v0) v2))) (node (node v1 (node v0 v0)) (node (node v1 v1) (node (node v0 v0) v2)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := e2.2
  subst e4
  have e5 := Tr.node.inj e1.2
  have e6 := Tr.node.inj e5.1
  exact absurd (congrArg sz e6.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.l _ _)))))

theorem ref124 (v0 v1 v2 v3 : Tr) : ¬ c2 (node (node v0 v0) (node (node (node (node v1 (node v0 v0)) (node (node v1 v1) (node (node v0 v0) v2))) (node (node v1 (node v0 v0)) (node (node v1 v1) (node (node v0 v0) v2)))) (node (node v1 v1) v3))) (node (node (node v1 (node v0 v0)) (node (node v1 v1) (node (node v0 v0) v2))) (node (node v1 (node v0 v0)) (node (node v1 v1) (node (node v0 v0) v2)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := (e2.2).symm
  subst e4
  have e5 := Tr.node.inj e1.2
  have e6 := Tr.node.inj e5.1
  have e7 := Tr.node.inj e6.1
  exact absurd (congrArg sz e7.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.l _ _)))))

theorem ref125 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node (node v0 (node v1 v1)) (node (node v0 v0) (node (node v1 v1) v2))) (node (node v0 (node v1 v1)) (node (node v0 v0) (node (node v1 v1) v2)))) (node (node v0 v0) (node v3 v3)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := e2.2
  subst e4
  have e5 := Tr.node.inj e1.2
  have e6 := Tr.node.inj e5.1
  exact absurd (congrArg sz e6.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref126 (v0 v1 v2 v3 : Tr) : ¬ c2 (node (node (node v0 (node v1 v1)) (node (node v0 v0) (node (node v1 v1) v2))) (node (node v0 (node v1 v1)) (node (node v0 v0) (node (node v1 v1) v2)))) (node (node v0 v0) (node v3 v3)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := e6.1
  subst e7
  have e8 := (e6.2).symm
  subst e8
  have e9 := Tr.node.inj e1.2
  have e10 := Tr.node.inj e9.1
  have e11 := Tr.node.inj e10.1
  exact absurd (congrArg sz e11.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref127 (v0 v1 v2 v3 : Tr) : ¬ c3 (node (node (node v0 (node v1 v1)) (node (node v0 v0) (node (node v1 v1) v2))) (node (node v0 (node v1 v1)) (node (node v0 v0) (node (node v1 v1) v2)))) (node (node v0 v0) (node v3 v3)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref128 (v0 v1 v2 v3 : Tr) : ¬ c4 (node (node (node v0 (node v1 v1)) (node (node v0 v0) (node (node v1 v1) v2))) (node (node v0 (node v1 v1)) (node (node v0 v0) (node (node v1 v1) v2)))) (node (node v0 v0) (node v3 v3)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref129 (v0 v1 v2 v3 : Tr) : ¬ c5 (node (node (node v0 (node v1 v1)) (node (node v0 v0) (node (node v1 v1) v2))) (node (node v0 (node v1 v1)) (node (node v0 v0) (node (node v1 v1) v2)))) (node (node v0 v0) (node v3 v3)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref130 (v0 v1 v2 v3 : Tr) : ¬ c1 (node v0 v0) (node (node (node (node v1 (node v0 v0)) (node (node v1 v1) (node (node v0 v0) v2))) (node (node v1 (node v0 v0)) (node (node v1 v1) (node (node v0 v0) v2)))) (node (node v1 v1) (node v3 v3))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref131 (v0 v1 v2 v3 : Tr) : ¬ c2 (node v0 v0) (node (node (node (node v1 (node v0 v0)) (node (node v1 v1) (node (node v0 v0) v2))) (node (node v1 (node v0 v0)) (node (node v1 v1) (node (node v0 v0) v2)))) (node (node v1 v1) (node v3 v3))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref132 (v0 v1 v2 v3 : Tr) : ¬ c3 (node v0 v0) (node (node (node (node v1 (node v0 v0)) (node (node v1 v1) (node (node v0 v0) v2))) (node (node v1 (node v0 v0)) (node (node v1 v1) (node (node v0 v0) v2)))) (node (node v1 v1) (node v3 v3))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tr (Psub.tl (Psub.l _ _)))))))

theorem ref133 (v0 v1 v2 v3 : Tr) : ¬ c4 (node v0 v0) (node (node (node (node v1 (node v0 v0)) (node (node v1 v1) (node (node v0 v0) v2))) (node (node v1 (node v0 v0)) (node (node v1 v1) (node (node v0 v0) v2)))) (node (node v1 v1) (node v3 v3))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.r _ _))))))

theorem ref134 (v0 v1 v2 v3 : Tr) : ¬ c5 (node v0 v0) (node (node (node (node v1 (node v0 v0)) (node (node v1 v1) (node (node v0 v0) v2))) (node (node v1 (node v0 v0)) (node (node v1 v1) (node (node v0 v0) v2)))) (node (node v1 v1) (node v3 v3))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := (e3.1).symm
  subst e4
  have e5 := Tr.node.inj e3.2
  exact absurd (congrArg sz e5.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref135 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node v0 v0) (node (node (node (node v1 (node v0 v0)) (node (node v1 v1) (node (node v0 v0) v2))) (node (node v1 (node v0 v0)) (node (node v1 v1) (node (node v0 v0) v2)))) (node (node v1 v1) (node v3 v3)))) (node (node (node v1 (node v0 v0)) (node (node v1 v1) (node (node v0 v0) v2))) (node (node v1 (node v0 v0)) (node (node v1 v1) (node (node v0 v0) v2)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := e2.2
  subst e4
  have e5 := Tr.node.inj e1.2
  have e6 := Tr.node.inj e5.1
  exact absurd (congrArg sz e6.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.l _ _)))))

theorem ref136 (v0 v1 v2 v3 : Tr) : ¬ c2 (node (node v0 v0) (node (node (node (node v1 (node v0 v0)) (node (node v1 v1) (node (node v0 v0) v2))) (node (node v1 (node v0 v0)) (node (node v1 v1) (node (node v0 v0) v2)))) (node (node v1 v1) (node v3 v3)))) (node (node (node v1 (node v0 v0)) (node (node v1 v1) (node (node v0 v0) v2))) (node (node v1 (node v0 v0)) (node (node v1 v1) (node (node v0 v0) v2)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := (e2.2).symm
  subst e4
  have e5 := Tr.node.inj e1.2
  have e6 := Tr.node.inj e5.1
  have e7 := Tr.node.inj e6.1
  exact absurd (congrArg sz e7.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.l _ _)))))

theorem ref137 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 (node (node (node (node v0 (node (node v1 v1) (node (node v2 v2) v3))) (node v4 v4)) (node (node (node v0 (node (node v1 v1) (node (node v2 v2) v3))) (node v0 (node (node v1 v1) (node (node v2 v2) v3)))) (node (node v4 v4) v5))) (node (node (node v0 (node (node v1 v1) (node (node v2 v2) v3))) (node v4 v4)) (node (node (node v0 (node (node v1 v1) (node (node v2 v2) v3))) (node v0 (node (node v1 v1) (node (node v2 v2) v3)))) (node (node v4 v4) v5)))) (node (node (node v0 (node (node v1 v1) (node (node v2 v2) v3))) (node v0 (node (node v1 v1) (node (node v2 v2) v3)))) (node v1 v1)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := e2.2
  subst e4
  have e5 := Tr.node.inj e1.2
  have e6 := Tr.node.inj e5.1
  have e7 := Tr.node.inj e6.1
  exact absurd (congrArg sz e7.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref138 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 (node (node (node (node v0 (node (node v1 v1) (node (node v2 v2) v3))) (node v4 v4)) (node (node (node v0 (node (node v1 v1) (node (node v2 v2) v3))) (node v0 (node (node v1 v1) (node (node v2 v2) v3)))) (node (node v4 v4) v5))) (node (node (node v0 (node (node v1 v1) (node (node v2 v2) v3))) (node v4 v4)) (node (node (node v0 (node (node v1 v1) (node (node v2 v2) v3))) (node v0 (node (node v1 v1) (node (node v2 v2) v3)))) (node (node v4 v4) v5)))) (node (node (node v0 (node (node v1 v1) (node (node v2 v2) v3))) (node v0 (node (node v1 v1) (node (node v2 v2) v3)))) (node v1 v1)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := Tr.node.inj e6.1
  have e8 := (e7.1).symm
  subst e8
  have e9 := (e7.2).symm
  subst e9
  have e10 := (e6.2).symm
  subst e10
  have e11 := Tr.node.inj e1.2
  have e12 := Tr.node.inj e11.1
  have e13 := Tr.node.inj e12.1
  have e14 := Tr.node.inj e13.1
  have e15 := Tr.node.inj e14.1
  exact absurd (congrArg sz e15.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref139 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c3 (node (node (node (node v0 (node (node v1 v1) (node (node v2 v2) v3))) (node v4 v4)) (node (node (node v0 (node (node v1 v1) (node (node v2 v2) v3))) (node v0 (node (node v1 v1) (node (node v2 v2) v3)))) (node (node v4 v4) v5))) (node (node (node v0 (node (node v1 v1) (node (node v2 v2) v3))) (node v4 v4)) (node (node (node v0 (node (node v1 v1) (node (node v2 v2) v3))) (node v0 (node (node v1 v1) (node (node v2 v2) v3)))) (node (node v4 v4) v5)))) (node (node (node v0 (node (node v1 v1) (node (node v2 v2) v3))) (node v0 (node (node v1 v1) (node (node v2 v2) v3)))) (node v1 v1)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  exact absurd (congrArg sz e5.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref140 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c4 (node (node (node (node v0 (node (node v1 v1) (node (node v2 v2) v3))) (node v4 v4)) (node (node (node v0 (node (node v1 v1) (node (node v2 v2) v3))) (node v0 (node (node v1 v1) (node (node v2 v2) v3)))) (node (node v4 v4) v5))) (node (node (node v0 (node (node v1 v1) (node (node v2 v2) v3))) (node v4 v4)) (node (node (node v0 (node (node v1 v1) (node (node v2 v2) v3))) (node v0 (node (node v1 v1) (node (node v2 v2) v3)))) (node (node v4 v4) v5)))) (node (node (node v0 (node (node v1 v1) (node (node v2 v2) v3))) (node v0 (node (node v1 v1) (node (node v2 v2) v3)))) (node v1 v1)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  exact absurd (congrArg sz e5.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref141 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c5 (node (node (node (node v0 (node (node v1 v1) (node (node v2 v2) v3))) (node v4 v4)) (node (node (node v0 (node (node v1 v1) (node (node v2 v2) v3))) (node v0 (node (node v1 v1) (node (node v2 v2) v3)))) (node (node v4 v4) v5))) (node (node (node v0 (node (node v1 v1) (node (node v2 v2) v3))) (node v4 v4)) (node (node (node v0 (node (node v1 v1) (node (node v2 v2) v3))) (node v0 (node (node v1 v1) (node (node v2 v2) v3)))) (node (node v4 v4) v5)))) (node (node (node v0 (node (node v1 v1) (node (node v2 v2) v3))) (node v0 (node (node v1 v1) (node (node v2 v2) v3)))) (node v1 v1)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  exact absurd (congrArg sz e5.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref142 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 (node v0 v0) (node (node (node (node (node v1 (node (node v2 v2) (node (node v3 v3) v4))) (node v0 v0)) (node (node (node v1 (node (node v2 v2) (node (node v3 v3) v4))) (node v1 (node (node v2 v2) (node (node v3 v3) v4)))) (node (node v0 v0) v5))) (node (node (node v1 (node (node v2 v2) (node (node v3 v3) v4))) (node v0 v0)) (node (node (node v1 (node (node v2 v2) (node (node v3 v3) v4))) (node v1 (node (node v2 v2) (node (node v3 v3) v4)))) (node (node v0 v0) v5)))) (node (node (node v1 (node (node v2 v2) (node (node v3 v3) v4))) (node v1 (node (node v2 v2) (node (node v3 v3) v4)))) (node v2 v2))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref143 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 (node v0 v0) (node (node (node (node (node v1 (node (node v2 v2) (node (node v3 v3) v4))) (node v0 v0)) (node (node (node v1 (node (node v2 v2) (node (node v3 v3) v4))) (node v1 (node (node v2 v2) (node (node v3 v3) v4)))) (node (node v0 v0) v5))) (node (node (node v1 (node (node v2 v2) (node (node v3 v3) v4))) (node v0 v0)) (node (node (node v1 (node (node v2 v2) (node (node v3 v3) v4))) (node v1 (node (node v2 v2) (node (node v3 v3) v4)))) (node (node v0 v0) v5)))) (node (node (node v1 (node (node v2 v2) (node (node v3 v3) v4))) (node v1 (node (node v2 v2) (node (node v3 v3) v4)))) (node v2 v2))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref144 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c3 (node v0 v0) (node (node (node (node (node v1 (node (node v2 v2) (node (node v3 v3) v4))) (node v0 v0)) (node (node (node v1 (node (node v2 v2) (node (node v3 v3) v4))) (node v1 (node (node v2 v2) (node (node v3 v3) v4)))) (node (node v0 v0) v5))) (node (node (node v1 (node (node v2 v2) (node (node v3 v3) v4))) (node v0 v0)) (node (node (node v1 (node (node v2 v2) (node (node v3 v3) v4))) (node v1 (node (node v2 v2) (node (node v3 v3) v4)))) (node (node v0 v0) v5)))) (node (node (node v1 (node (node v2 v2) (node (node v3 v3) v4))) (node v1 (node (node v2 v2) (node (node v3 v3) v4)))) (node v2 v2))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tr (Psub.tl (Psub.l _ _)))))))

theorem ref145 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c4 (node v0 v0) (node (node (node (node (node v1 (node (node v2 v2) (node (node v3 v3) v4))) (node v0 v0)) (node (node (node v1 (node (node v2 v2) (node (node v3 v3) v4))) (node v1 (node (node v2 v2) (node (node v3 v3) v4)))) (node (node v0 v0) v5))) (node (node (node v1 (node (node v2 v2) (node (node v3 v3) v4))) (node v0 v0)) (node (node (node v1 (node (node v2 v2) (node (node v3 v3) v4))) (node v1 (node (node v2 v2) (node (node v3 v3) v4)))) (node (node v0 v0) v5)))) (node (node (node v1 (node (node v2 v2) (node (node v3 v3) v4))) (node v1 (node (node v2 v2) (node (node v3 v3) v4)))) (node v2 v2))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.r _ _))))))

theorem ref146 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c5 (node v0 v0) (node (node (node (node (node v1 (node (node v2 v2) (node (node v3 v3) v4))) (node v0 v0)) (node (node (node v1 (node (node v2 v2) (node (node v3 v3) v4))) (node v1 (node (node v2 v2) (node (node v3 v3) v4)))) (node (node v0 v0) v5))) (node (node (node v1 (node (node v2 v2) (node (node v3 v3) v4))) (node v0 v0)) (node (node (node v1 (node (node v2 v2) (node (node v3 v3) v4))) (node v1 (node (node v2 v2) (node (node v3 v3) v4)))) (node (node v0 v0) v5)))) (node (node (node v1 (node (node v2 v2) (node (node v3 v3) v4))) (node v1 (node (node v2 v2) (node (node v3 v3) v4)))) (node v2 v2))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := (e3.1).symm
  subst e4
  have e5 := Tr.node.inj e3.2
  exact absurd (congrArg sz e5.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref147 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 (node (node v0 v0) (node (node (node (node (node v1 (node (node v2 v2) (node (node v3 v3) v4))) (node v0 v0)) (node (node (node v1 (node (node v2 v2) (node (node v3 v3) v4))) (node v1 (node (node v2 v2) (node (node v3 v3) v4)))) (node (node v0 v0) v5))) (node (node (node v1 (node (node v2 v2) (node (node v3 v3) v4))) (node v0 v0)) (node (node (node v1 (node (node v2 v2) (node (node v3 v3) v4))) (node v1 (node (node v2 v2) (node (node v3 v3) v4)))) (node (node v0 v0) v5)))) (node (node (node v1 (node (node v2 v2) (node (node v3 v3) v4))) (node v1 (node (node v2 v2) (node (node v3 v3) v4)))) (node v2 v2)))) (node (node (node (node v1 (node (node v2 v2) (node (node v3 v3) v4))) (node v0 v0)) (node (node (node v1 (node (node v2 v2) (node (node v3 v3) v4))) (node v1 (node (node v2 v2) (node (node v3 v3) v4)))) (node (node v0 v0) v5))) (node (node (node v1 (node (node v2 v2) (node (node v3 v3) v4))) (node v0 v0)) (node (node (node v1 (node (node v2 v2) (node (node v3 v3) v4))) (node v1 (node (node v2 v2) (node (node v3 v3) v4)))) (node (node v0 v0) v5)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := e2.2
  subst e4
  have e5 := Tr.node.inj e1.2
  have e6 := Tr.node.inj e5.1
  exact absurd (congrArg sz e6.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.l _ _)))))

theorem ref148 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 (node (node v0 v0) (node (node (node (node (node v1 (node (node v2 v2) (node (node v3 v3) v4))) (node v0 v0)) (node (node (node v1 (node (node v2 v2) (node (node v3 v3) v4))) (node v1 (node (node v2 v2) (node (node v3 v3) v4)))) (node (node v0 v0) v5))) (node (node (node v1 (node (node v2 v2) (node (node v3 v3) v4))) (node v0 v0)) (node (node (node v1 (node (node v2 v2) (node (node v3 v3) v4))) (node v1 (node (node v2 v2) (node (node v3 v3) v4)))) (node (node v0 v0) v5)))) (node (node (node v1 (node (node v2 v2) (node (node v3 v3) v4))) (node v1 (node (node v2 v2) (node (node v3 v3) v4)))) (node v2 v2)))) (node (node (node (node v1 (node (node v2 v2) (node (node v3 v3) v4))) (node v0 v0)) (node (node (node v1 (node (node v2 v2) (node (node v3 v3) v4))) (node v1 (node (node v2 v2) (node (node v3 v3) v4)))) (node (node v0 v0) v5))) (node (node (node v1 (node (node v2 v2) (node (node v3 v3) v4))) (node v0 v0)) (node (node (node v1 (node (node v2 v2) (node (node v3 v3) v4))) (node v1 (node (node v2 v2) (node (node v3 v3) v4)))) (node (node v0 v0) v5)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := (e2.2).symm
  subst e4
  have e5 := Tr.node.inj e1.2
  have e6 := Tr.node.inj e5.1
  have e7 := Tr.node.inj e6.1
  exact absurd (congrArg sz e7.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.l _ _)))))

theorem ref149 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node (node (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node v3 v3)) (node (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1))))) (node (node v3 v3) v4))) (node (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node v3 v3)) (node (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1))))) (node (node v3 v3) v4)))) (node (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1))))) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := e2.2
  subst e4
  have e5 := Tr.node.inj e1.2
  have e6 := Tr.node.inj e5.1
  have e7 := Tr.node.inj e6.1
  have e8 := Tr.node.inj e7.1
  exact absurd (congrArg sz e8.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref150 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node (node (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node v3 v3)) (node (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1))))) (node (node v3 v3) v4))) (node (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node v3 v3)) (node (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1))))) (node (node v3 v3) v4)))) (node (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1))))) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := Tr.node.inj e6.1
  have e8 := (e7.1).symm
  subst e8
  have e9 := Tr.node.inj e7.2
  exact absurd (congrArg sz e9.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref151 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node (node (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node v3 v3)) (node (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1))))) (node (node v3 v3) v4))) (node (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node v3 v3)) (node (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1))))) (node (node v3 v3) v4)))) (node (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1))))) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  exact absurd (congrArg sz e6.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref152 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node (node (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node v3 v3)) (node (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1))))) (node (node v3 v3) v4))) (node (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node v3 v3)) (node (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1))))) (node (node v3 v3) v4)))) (node (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1))))) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := e6.1
  subst e7
  exact absurd (congrArg sz e6.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.r _ _))))))

theorem ref153 (v0 v1 v2 v3 v4 : Tr) : ¬ c5 (node (node (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node v3 v3)) (node (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1))))) (node (node v3 v3) v4))) (node (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node v3 v3)) (node (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1))))) (node (node v3 v3) v4)))) (node (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1))))) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  exact absurd (congrArg sz e6.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref154 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node v0 v0) (node (node (node (node (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2)))) (node v0 v0)) (node (node (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2)))) (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2))))) (node (node v0 v0) v4))) (node (node (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2)))) (node v0 v0)) (node (node (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2)))) (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2))))) (node (node v0 v0) v4)))) (node (node (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2)))) (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2))))) (node v1 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref155 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node v0 v0) (node (node (node (node (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2)))) (node v0 v0)) (node (node (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2)))) (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2))))) (node (node v0 v0) v4))) (node (node (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2)))) (node v0 v0)) (node (node (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2)))) (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2))))) (node (node v0 v0) v4)))) (node (node (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2)))) (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2))))) (node v1 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref156 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node v0 v0) (node (node (node (node (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2)))) (node v0 v0)) (node (node (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2)))) (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2))))) (node (node v0 v0) v4))) (node (node (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2)))) (node v0 v0)) (node (node (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2)))) (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2))))) (node (node v0 v0) v4)))) (node (node (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2)))) (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2))))) (node v1 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tr (Psub.tl (Psub.l _ _)))))))

theorem ref157 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node v0 v0) (node (node (node (node (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2)))) (node v0 v0)) (node (node (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2)))) (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2))))) (node (node v0 v0) v4))) (node (node (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2)))) (node v0 v0)) (node (node (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2)))) (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2))))) (node (node v0 v0) v4)))) (node (node (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2)))) (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2))))) (node v1 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.r _ _))))))

theorem ref158 (v0 v1 v2 v3 v4 : Tr) : ¬ c5 (node v0 v0) (node (node (node (node (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2)))) (node v0 v0)) (node (node (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2)))) (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2))))) (node (node v0 v0) v4))) (node (node (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2)))) (node v0 v0)) (node (node (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2)))) (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2))))) (node (node v0 v0) v4)))) (node (node (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2)))) (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2))))) (node v1 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := (e3.1).symm
  subst e4
  have e5 := Tr.node.inj e3.2
  exact absurd (congrArg sz e5.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref159 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node (node v0 v0) (node (node (node (node (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2)))) (node v0 v0)) (node (node (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2)))) (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2))))) (node (node v0 v0) v4))) (node (node (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2)))) (node v0 v0)) (node (node (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2)))) (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2))))) (node (node v0 v0) v4)))) (node (node (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2)))) (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2))))) (node v1 v1)))) (node (node (node (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2)))) (node v0 v0)) (node (node (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2)))) (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2))))) (node (node v0 v0) v4))) (node (node (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2)))) (node v0 v0)) (node (node (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2)))) (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2))))) (node (node v0 v0) v4)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := e2.2
  subst e4
  have e5 := Tr.node.inj e1.2
  have e6 := Tr.node.inj e5.1
  exact absurd (congrArg sz e6.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.l _ _)))))

theorem ref160 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node (node v0 v0) (node (node (node (node (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2)))) (node v0 v0)) (node (node (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2)))) (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2))))) (node (node v0 v0) v4))) (node (node (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2)))) (node v0 v0)) (node (node (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2)))) (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2))))) (node (node v0 v0) v4)))) (node (node (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2)))) (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2))))) (node v1 v1)))) (node (node (node (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2)))) (node v0 v0)) (node (node (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2)))) (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2))))) (node (node v0 v0) v4))) (node (node (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2)))) (node v0 v0)) (node (node (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2)))) (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2))))) (node (node v0 v0) v4)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := (e2.2).symm
  subst e4
  have e5 := Tr.node.inj e1.2
  have e6 := Tr.node.inj e5.1
  have e7 := Tr.node.inj e6.1
  exact absurd (congrArg sz e7.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.l _ _)))))

theorem ref161 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node (node v0 (node v1 v1)) (node (node v0 v0) (node (node v1 v1) v2))) (node (node v0 (node v1 v1)) (node (node v0 v0) (node (node v1 v1) v2)))) (node (node v0 v0) (node (node v3 v3) (node v3 v3))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := e2.2
  subst e4
  have e5 := Tr.node.inj e1.2
  have e6 := Tr.node.inj e5.1
  exact absurd (congrArg sz e6.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref162 (v0 v1 v2 v3 : Tr) : ¬ c2 (node (node (node v0 (node v1 v1)) (node (node v0 v0) (node (node v1 v1) v2))) (node (node v0 (node v1 v1)) (node (node v0 v0) (node (node v1 v1) v2)))) (node (node v0 v0) (node (node v3 v3) (node v3 v3))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := e6.1
  subst e7
  have e8 := (e6.2).symm
  subst e8
  have e9 := Tr.node.inj e1.2
  have e10 := Tr.node.inj e9.1
  have e11 := Tr.node.inj e10.1
  exact absurd (congrArg sz e11.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref163 (v0 v1 v2 v3 : Tr) : ¬ c3 (node (node (node v0 (node v1 v1)) (node (node v0 v0) (node (node v1 v1) v2))) (node (node v0 (node v1 v1)) (node (node v0 v0) (node (node v1 v1) v2)))) (node (node v0 v0) (node (node v3 v3) (node v3 v3))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref164 (v0 v1 v2 v3 : Tr) : ¬ c4 (node (node (node v0 (node v1 v1)) (node (node v0 v0) (node (node v1 v1) v2))) (node (node v0 (node v1 v1)) (node (node v0 v0) (node (node v1 v1) v2)))) (node (node v0 v0) (node (node v3 v3) (node v3 v3))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref165 (v0 v1 v2 v3 : Tr) : ¬ c5 (node (node (node v0 (node v1 v1)) (node (node v0 v0) (node (node v1 v1) v2))) (node (node v0 (node v1 v1)) (node (node v0 v0) (node (node v1 v1) v2)))) (node (node v0 v0) (node (node v3 v3) (node v3 v3))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref166 (v0 v1 v2 v3 : Tr) : ¬ c1 (node v0 v0) (node (node (node (node v1 (node v0 v0)) (node (node v1 v1) (node (node v0 v0) v2))) (node (node v1 (node v0 v0)) (node (node v1 v1) (node (node v0 v0) v2)))) (node (node v1 v1) (node (node v3 v3) (node v3 v3)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref167 (v0 v1 v2 v3 : Tr) : ¬ c2 (node v0 v0) (node (node (node (node v1 (node v0 v0)) (node (node v1 v1) (node (node v0 v0) v2))) (node (node v1 (node v0 v0)) (node (node v1 v1) (node (node v0 v0) v2)))) (node (node v1 v1) (node (node v3 v3) (node v3 v3)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref168 (v0 v1 v2 v3 : Tr) : ¬ c3 (node v0 v0) (node (node (node (node v1 (node v0 v0)) (node (node v1 v1) (node (node v0 v0) v2))) (node (node v1 (node v0 v0)) (node (node v1 v1) (node (node v0 v0) v2)))) (node (node v1 v1) (node (node v3 v3) (node v3 v3)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tr (Psub.tl (Psub.l _ _)))))))

theorem ref169 (v0 v1 v2 v3 : Tr) : ¬ c4 (node v0 v0) (node (node (node (node v1 (node v0 v0)) (node (node v1 v1) (node (node v0 v0) v2))) (node (node v1 (node v0 v0)) (node (node v1 v1) (node (node v0 v0) v2)))) (node (node v1 v1) (node (node v3 v3) (node v3 v3)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.r _ _))))))

theorem ref170 (v0 v1 v2 v3 : Tr) : ¬ c5 (node v0 v0) (node (node (node (node v1 (node v0 v0)) (node (node v1 v1) (node (node v0 v0) v2))) (node (node v1 (node v0 v0)) (node (node v1 v1) (node (node v0 v0) v2)))) (node (node v1 v1) (node (node v3 v3) (node v3 v3)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := (e3.1).symm
  subst e4
  have e5 := Tr.node.inj e3.2
  exact absurd (congrArg sz e5.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref171 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node v0 v0) (node (node (node (node v1 (node v0 v0)) (node (node v1 v1) (node (node v0 v0) v2))) (node (node v1 (node v0 v0)) (node (node v1 v1) (node (node v0 v0) v2)))) (node (node v1 v1) (node (node v3 v3) (node v3 v3))))) (node (node (node v1 (node v0 v0)) (node (node v1 v1) (node (node v0 v0) v2))) (node (node v1 (node v0 v0)) (node (node v1 v1) (node (node v0 v0) v2)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := e2.2
  subst e4
  have e5 := Tr.node.inj e1.2
  have e6 := Tr.node.inj e5.1
  exact absurd (congrArg sz e6.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.l _ _)))))

theorem ref172 (v0 v1 v2 v3 : Tr) : ¬ c2 (node (node v0 v0) (node (node (node (node v1 (node v0 v0)) (node (node v1 v1) (node (node v0 v0) v2))) (node (node v1 (node v0 v0)) (node (node v1 v1) (node (node v0 v0) v2)))) (node (node v1 v1) (node (node v3 v3) (node v3 v3))))) (node (node (node v1 (node v0 v0)) (node (node v1 v1) (node (node v0 v0) v2))) (node (node v1 (node v0 v0)) (node (node v1 v1) (node (node v0 v0) v2)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := (e2.2).symm
  subst e4
  have e5 := Tr.node.inj e1.2
  have e6 := Tr.node.inj e5.1
  have e7 := Tr.node.inj e6.1
  exact absurd (congrArg sz e7.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.l _ _)))))

theorem ref173 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node (node v0 (node v1 v1)) (node (node v0 v0) (node (node v1 v1) v2))) (node (node v0 (node v1 v1)) (node (node v0 v0) (node (node v1 v1) v2)))) (node (node v0 v0) (node v3 (node v0 v0))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := e2.2
  subst e4
  have e5 := Tr.node.inj e1.2
  have e6 := Tr.node.inj e5.1
  exact absurd (congrArg sz e6.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref174 (v0 v1 v2 v3 : Tr) : ¬ c2 (node (node (node v0 (node v1 v1)) (node (node v0 v0) (node (node v1 v1) v2))) (node (node v0 (node v1 v1)) (node (node v0 v0) (node (node v1 v1) v2)))) (node (node v0 v0) (node v3 (node v0 v0))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := e6.1
  subst e7
  have e8 := (e6.2).symm
  subst e8
  have e9 := Tr.node.inj e1.2
  have e10 := Tr.node.inj e9.1
  have e11 := Tr.node.inj e10.1
  exact absurd (congrArg sz e11.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref175 (v0 v1 v2 v3 : Tr) : ¬ c3 (node (node (node v0 (node v1 v1)) (node (node v0 v0) (node (node v1 v1) v2))) (node (node v0 (node v1 v1)) (node (node v0 v0) (node (node v1 v1) v2)))) (node (node v0 v0) (node v3 (node v0 v0))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref176 (v0 v1 v2 v3 : Tr) : ¬ c4 (node (node (node v0 (node v1 v1)) (node (node v0 v0) (node (node v1 v1) v2))) (node (node v0 (node v1 v1)) (node (node v0 v0) (node (node v1 v1) v2)))) (node (node v0 v0) (node v3 (node v0 v0))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref177 (v0 v1 v2 v3 : Tr) : ¬ c5 (node (node (node v0 (node v1 v1)) (node (node v0 v0) (node (node v1 v1) v2))) (node (node v0 (node v1 v1)) (node (node v0 v0) (node (node v1 v1) v2)))) (node (node v0 v0) (node v3 (node v0 v0))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref178 (v0 v1 v2 v3 : Tr) : ¬ c1 (node v0 v0) (node (node (node (node v1 (node v0 v0)) (node (node v1 v1) (node (node v0 v0) v2))) (node (node v1 (node v0 v0)) (node (node v1 v1) (node (node v0 v0) v2)))) (node (node v1 v1) (node v3 (node v1 v1)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref179 (v0 v1 v2 v3 : Tr) : ¬ c2 (node v0 v0) (node (node (node (node v1 (node v0 v0)) (node (node v1 v1) (node (node v0 v0) v2))) (node (node v1 (node v0 v0)) (node (node v1 v1) (node (node v0 v0) v2)))) (node (node v1 v1) (node v3 (node v1 v1)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref180 (v0 v1 v2 v3 : Tr) : ¬ c3 (node v0 v0) (node (node (node (node v1 (node v0 v0)) (node (node v1 v1) (node (node v0 v0) v2))) (node (node v1 (node v0 v0)) (node (node v1 v1) (node (node v0 v0) v2)))) (node (node v1 v1) (node v3 (node v1 v1)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tr (Psub.tl (Psub.l _ _)))))))

theorem ref181 (v0 v1 v2 v3 : Tr) : ¬ c4 (node v0 v0) (node (node (node (node v1 (node v0 v0)) (node (node v1 v1) (node (node v0 v0) v2))) (node (node v1 (node v0 v0)) (node (node v1 v1) (node (node v0 v0) v2)))) (node (node v1 v1) (node v3 (node v1 v1)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.r _ _))))))

theorem ref182 (v0 v1 v2 v3 : Tr) : ¬ c5 (node v0 v0) (node (node (node (node v1 (node v0 v0)) (node (node v1 v1) (node (node v0 v0) v2))) (node (node v1 (node v0 v0)) (node (node v1 v1) (node (node v0 v0) v2)))) (node (node v1 v1) (node v3 (node v1 v1)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := (e3.1).symm
  subst e4
  have e5 := Tr.node.inj e3.2
  exact absurd (congrArg sz e5.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref183 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node v0 v0) (node (node (node (node v1 (node v0 v0)) (node (node v1 v1) (node (node v0 v0) v2))) (node (node v1 (node v0 v0)) (node (node v1 v1) (node (node v0 v0) v2)))) (node (node v1 v1) (node v3 (node v1 v1))))) (node (node (node v1 (node v0 v0)) (node (node v1 v1) (node (node v0 v0) v2))) (node (node v1 (node v0 v0)) (node (node v1 v1) (node (node v0 v0) v2)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := e2.2
  subst e4
  have e5 := Tr.node.inj e1.2
  have e6 := Tr.node.inj e5.1
  exact absurd (congrArg sz e6.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.l _ _)))))

theorem ref184 (v0 v1 v2 v3 : Tr) : ¬ c2 (node (node v0 v0) (node (node (node (node v1 (node v0 v0)) (node (node v1 v1) (node (node v0 v0) v2))) (node (node v1 (node v0 v0)) (node (node v1 v1) (node (node v0 v0) v2)))) (node (node v1 v1) (node v3 (node v1 v1))))) (node (node (node v1 (node v0 v0)) (node (node v1 v1) (node (node v0 v0) v2))) (node (node v1 (node v0 v0)) (node (node v1 v1) (node (node v0 v0) v2)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := (e2.2).symm
  subst e4
  have e5 := Tr.node.inj e1.2
  have e6 := Tr.node.inj e5.1
  have e7 := Tr.node.inj e6.1
  exact absurd (congrArg sz e7.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.l _ _)))))

theorem ref185 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node (node v0 v0) (node (node (node v1 (node (node v2 v2) (node (node v0 v0) v3))) (node v1 (node (node v2 v2) (node (node v0 v0) v3)))) (node (node v2 v2) v4))) (node (node v0 v0) (node (node (node v1 (node (node v2 v2) (node (node v0 v0) v3))) (node v1 (node (node v2 v2) (node (node v0 v0) v3)))) (node (node v2 v2) v4))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := e2.2
  subst e4
  have e5 := Tr.node.inj e1.2
  have e6 := Tr.node.inj e5.1
  exact absurd (congrArg sz e6.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref186 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node (node v0 v0) (node (node (node v1 (node (node v2 v2) (node (node v0 v0) v3))) (node v1 (node (node v2 v2) (node (node v0 v0) v3)))) (node (node v2 v2) v4))) (node (node v0 v0) (node (node (node v1 (node (node v2 v2) (node (node v0 v0) v3))) (node v1 (node (node v2 v2) (node (node v0 v0) v3)))) (node (node v2 v2) v4))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := (e2.2).symm
  subst e4
  have e5 := Tr.node.inj e1.2
  have e6 := Tr.node.inj e5.1
  have e7 := Tr.node.inj e6.1
  have e8 := e7.1
  subst e8
  exact absurd (congrArg sz e7.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref187 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node (node v0 v0) (node (node (node v1 (node (node v2 v2) (node (node v0 v0) v3))) (node v1 (node (node v2 v2) (node (node v0 v0) v3)))) (node (node v2 v2) v4))) (node (node v0 v0) (node (node (node v1 (node (node v2 v2) (node (node v0 v0) v3))) (node v1 (node (node v2 v2) (node (node v0 v0) v3)))) (node (node v2 v2) v4))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e1.2
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := e6.1
  subst e7
  have e8 := Tr.node.inj e6.2
  have e9 := Tr.node.inj e8.1
  have e10 := e9.1
  subst e10
  have e11 := Tr.node.inj e8.2
  have e12 := e11.2
  subst e12
  have e13 := Tr.node.inj e4.2
  have e14 := e13.2
  subst e14
  have e15 := Tr.node.inj eb
  have e16 := Tr.node.inj e15.1
  have e17 := e16.1
  subst e17
  exact absurd (congrArg sz e16.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.l _ _)))))

theorem ref188 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node (node v0 v0) (node (node (node v1 (node (node v2 v2) (node (node v0 v0) v3))) (node v1 (node (node v2 v2) (node (node v0 v0) v3)))) (node (node v2 v2) v4))) (node (node v0 v0) (node (node (node v1 (node (node v2 v2) (node (node v0 v0) v3))) (node v1 (node (node v2 v2) (node (node v0 v0) v3)))) (node (node v2 v2) v4))) := by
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
  have e9 := e8.1
  subst e9
  have e10 := Tr.node.inj e7.2
  have e11 := (e10.2).symm
  subst e11
  have e12 := Tr.node.inj e3.2
  have e13 := e12.2
  subst e13
  have e14 := Tr.node.inj eb
  have e15 := Tr.node.inj e14.1
  exact absurd (congrArg sz e15.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref189 (v0 v1 v2 v3 v4 : Tr) : ¬ c5 (node (node v0 v0) (node (node (node v1 (node (node v2 v2) (node (node v0 v0) v3))) (node v1 (node (node v2 v2) (node (node v0 v0) v3)))) (node (node v2 v2) v4))) (node (node v0 v0) (node (node (node v1 (node (node v2 v2) (node (node v0 v0) v3))) (node v1 (node (node v2 v2) (node (node v0 v0) v3)))) (node (node v2 v2) v4))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e1.2
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  have e7 := Tr.node.inj e4.2
  have e8 := Tr.node.inj e7.1
  have e9 := (e8.1).symm
  subst e9
  have e10 := e7.2
  subst e10
  have e11 := Tr.node.inj eb
  have e12 := Tr.node.inj e11.1
  have e13 := e12.1
  subst e13
  exact absurd (congrArg sz e12.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref190 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node (node v0 (node (node v1 v1) (node (node v2 v2) v3))) (node v0 (node (node v1 v1) (node (node v2 v2) v3)))) v4 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := e2.2
  subst e4
  have e5 := Tr.node.inj e1.2
  exact absurd (congrArg sz e5.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref191 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node (node v0 (node (node v1 v1) (node (node v2 v2) v3))) (node v0 (node (node v1 v1) (node (node v2 v2) v3)))) v4 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := e6.1
  subst e7
  have e8 := (e6.2).symm
  subst e8
  have e9 := Tr.node.inj e1.2
  exact absurd (congrArg sz e9.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref192 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node (node v0 (node (node v1 v1) (node (node v2 v2) v3))) (node v0 (node (node v1 v1) (node (node v2 v2) v3)))) v4 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := e2.2
  subst e4
  have e5 := Tr.node.inj e1.2
  have e6 := Tr.node.inj e5.1
  have e7 := Tr.node.inj e6.1
  have e8 := e7.1
  subst e8
  exact absurd (congrArg sz e7.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref193 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node (node v0 (node (node v1 v1) (node (node v2 v2) v3))) (node v0 (node (node v1 v1) (node (node v2 v2) v3)))) v4 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _))))))

theorem ref194 (v0 v1 v2 v3 v4 : Tr) : ¬ c5 (node (node v0 (node (node v1 v1) (node (node v2 v2) v3))) (node v0 (node (node v1 v1) (node (node v2 v2) v3)))) v4 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := e2.2
  subst e4
  have e5 := Tr.node.inj e1.2
  have e6 := Tr.node.inj e5.1
  have e7 := e6.1
  subst e7
  have e8 := Tr.node.inj e6.2
  have e9 := e8.1
  subst e9
  have e10 := (e8.2).symm
  subst e10
  have e11 := Tr.node.inj e5.2
  have e12 := Tr.node.inj e11.1
  have e13 := Tr.node.inj e12.1
  exact absurd (congrArg sz e13.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref195 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 (node (node (node v0 v0) (node (node (node v1 (node (node v2 v2) (node (node v0 v0) v3))) (node v1 (node (node v2 v2) (node (node v0 v0) v3)))) (node (node v2 v2) v4))) (node (node v0 v0) (node (node (node v1 (node (node v2 v2) (node (node v0 v0) v3))) (node v1 (node (node v2 v2) (node (node v0 v0) v3)))) (node (node v2 v2) v4)))) (node (node (node v1 (node (node v2 v2) (node (node v0 v0) v3))) (node v1 (node (node v2 v2) (node (node v0 v0) v3)))) v5) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := e2.2
  subst e4
  have e5 := Tr.node.inj e1.2
  have e6 := Tr.node.inj e5.1
  exact absurd (congrArg sz e6.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref196 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 (node (node (node v0 v0) (node (node (node v1 (node (node v2 v2) (node (node v0 v0) v3))) (node v1 (node (node v2 v2) (node (node v0 v0) v3)))) (node (node v2 v2) v4))) (node (node v0 v0) (node (node (node v1 (node (node v2 v2) (node (node v0 v0) v3))) (node v1 (node (node v2 v2) (node (node v0 v0) v3)))) (node (node v2 v2) v4)))) (node (node (node v1 (node (node v2 v2) (node (node v0 v0) v3))) (node v1 (node (node v2 v2) (node (node v0 v0) v3)))) v5) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := Tr.node.inj e6.1
  have e8 := (e7.1).symm
  subst e8
  exact absurd (congrArg sz e7.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref197 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c3 (node (node (node v0 v0) (node (node (node v1 (node (node v2 v2) (node (node v0 v0) v3))) (node v1 (node (node v2 v2) (node (node v0 v0) v3)))) (node (node v2 v2) v4))) (node (node v0 v0) (node (node (node v1 (node (node v2 v2) (node (node v0 v0) v3))) (node v1 (node (node v2 v2) (node (node v0 v0) v3)))) (node (node v2 v2) v4)))) (node (node (node v1 (node (node v2 v2) (node (node v0 v0) v3))) (node v1 (node (node v2 v2) (node (node v0 v0) v3)))) v5) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tr (Psub.tl (Psub.l _ _)))))))

theorem ref198 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c4 (node (node (node v0 v0) (node (node (node v1 (node (node v2 v2) (node (node v0 v0) v3))) (node v1 (node (node v2 v2) (node (node v0 v0) v3)))) (node (node v2 v2) v4))) (node (node v0 v0) (node (node (node v1 (node (node v2 v2) (node (node v0 v0) v3))) (node v1 (node (node v2 v2) (node (node v0 v0) v3)))) (node (node v2 v2) v4)))) (node (node (node v1 (node (node v2 v2) (node (node v0 v0) v3))) (node v1 (node (node v2 v2) (node (node v0 v0) v3)))) v5) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref199 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c5 (node (node (node v0 v0) (node (node (node v1 (node (node v2 v2) (node (node v0 v0) v3))) (node v1 (node (node v2 v2) (node (node v0 v0) v3)))) (node (node v2 v2) v4))) (node (node v0 v0) (node (node (node v1 (node (node v2 v2) (node (node v0 v0) v3))) (node v1 (node (node v2 v2) (node (node v0 v0) v3)))) (node (node v2 v2) v4)))) (node (node (node v1 (node (node v2 v2) (node (node v0 v0) v3))) (node v1 (node (node v2 v2) (node (node v0 v0) v3)))) v5) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tr (Psub.tl (Psub.l _ _)))))))

theorem ref200 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 (node v0 v0) (node (node (node (node v1 v1) (node (node (node v2 (node (node v0 v0) (node (node v1 v1) v3))) (node v2 (node (node v0 v0) (node (node v1 v1) v3)))) (node (node v0 v0) v4))) (node (node v1 v1) (node (node (node v2 (node (node v0 v0) (node (node v1 v1) v3))) (node v2 (node (node v0 v0) (node (node v1 v1) v3)))) (node (node v0 v0) v4)))) (node (node (node v2 (node (node v0 v0) (node (node v1 v1) v3))) (node v2 (node (node v0 v0) (node (node v1 v1) v3)))) v5)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref201 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 (node v0 v0) (node (node (node (node v1 v1) (node (node (node v2 (node (node v0 v0) (node (node v1 v1) v3))) (node v2 (node (node v0 v0) (node (node v1 v1) v3)))) (node (node v0 v0) v4))) (node (node v1 v1) (node (node (node v2 (node (node v0 v0) (node (node v1 v1) v3))) (node v2 (node (node v0 v0) (node (node v1 v1) v3)))) (node (node v0 v0) v4)))) (node (node (node v2 (node (node v0 v0) (node (node v1 v1) v3))) (node v2 (node (node v0 v0) (node (node v1 v1) v3)))) v5)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref202 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c3 (node v0 v0) (node (node (node (node v1 v1) (node (node (node v2 (node (node v0 v0) (node (node v1 v1) v3))) (node v2 (node (node v0 v0) (node (node v1 v1) v3)))) (node (node v0 v0) v4))) (node (node v1 v1) (node (node (node v2 (node (node v0 v0) (node (node v1 v1) v3))) (node v2 (node (node v0 v0) (node (node v1 v1) v3)))) (node (node v0 v0) v4)))) (node (node (node v2 (node (node v0 v0) (node (node v1 v1) v3))) (node v2 (node (node v0 v0) (node (node v1 v1) v3)))) v5)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tr (Psub.tl (Psub.l _ _)))))))

theorem ref203 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c4 (node v0 v0) (node (node (node (node v1 v1) (node (node (node v2 (node (node v0 v0) (node (node v1 v1) v3))) (node v2 (node (node v0 v0) (node (node v1 v1) v3)))) (node (node v0 v0) v4))) (node (node v1 v1) (node (node (node v2 (node (node v0 v0) (node (node v1 v1) v3))) (node v2 (node (node v0 v0) (node (node v1 v1) v3)))) (node (node v0 v0) v4)))) (node (node (node v2 (node (node v0 v0) (node (node v1 v1) v3))) (node v2 (node (node v0 v0) (node (node v1 v1) v3)))) v5)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.r _ _))))))

theorem ref204 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c5 (node v0 v0) (node (node (node (node v1 v1) (node (node (node v2 (node (node v0 v0) (node (node v1 v1) v3))) (node v2 (node (node v0 v0) (node (node v1 v1) v3)))) (node (node v0 v0) v4))) (node (node v1 v1) (node (node (node v2 (node (node v0 v0) (node (node v1 v1) v3))) (node v2 (node (node v0 v0) (node (node v1 v1) v3)))) (node (node v0 v0) v4)))) (node (node (node v2 (node (node v0 v0) (node (node v1 v1) v3))) (node v2 (node (node v0 v0) (node (node v1 v1) v3)))) v5)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := (e3.1).symm
  subst e4
  have e5 := Tr.node.inj e3.2
  exact absurd (congrArg sz e5.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref205 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 (node (node v0 v0) (node (node (node (node v1 v1) (node (node (node v2 (node (node v0 v0) (node (node v1 v1) v3))) (node v2 (node (node v0 v0) (node (node v1 v1) v3)))) (node (node v0 v0) v4))) (node (node v1 v1) (node (node (node v2 (node (node v0 v0) (node (node v1 v1) v3))) (node v2 (node (node v0 v0) (node (node v1 v1) v3)))) (node (node v0 v0) v4)))) (node (node (node v2 (node (node v0 v0) (node (node v1 v1) v3))) (node v2 (node (node v0 v0) (node (node v1 v1) v3)))) v5))) (node (node (node v1 v1) (node (node (node v2 (node (node v0 v0) (node (node v1 v1) v3))) (node v2 (node (node v0 v0) (node (node v1 v1) v3)))) (node (node v0 v0) v4))) (node (node v1 v1) (node (node (node v2 (node (node v0 v0) (node (node v1 v1) v3))) (node v2 (node (node v0 v0) (node (node v1 v1) v3)))) (node (node v0 v0) v4)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := e2.2
  subst e4
  have e5 := Tr.node.inj e1.2
  have e6 := Tr.node.inj e5.1
  exact absurd (congrArg sz e6.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _))))))))

theorem ref206 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 (node (node v0 v0) (node (node (node (node v1 v1) (node (node (node v2 (node (node v0 v0) (node (node v1 v1) v3))) (node v2 (node (node v0 v0) (node (node v1 v1) v3)))) (node (node v0 v0) v4))) (node (node v1 v1) (node (node (node v2 (node (node v0 v0) (node (node v1 v1) v3))) (node v2 (node (node v0 v0) (node (node v1 v1) v3)))) (node (node v0 v0) v4)))) (node (node (node v2 (node (node v0 v0) (node (node v1 v1) v3))) (node v2 (node (node v0 v0) (node (node v1 v1) v3)))) v5))) (node (node (node v1 v1) (node (node (node v2 (node (node v0 v0) (node (node v1 v1) v3))) (node v2 (node (node v0 v0) (node (node v1 v1) v3)))) (node (node v0 v0) v4))) (node (node v1 v1) (node (node (node v2 (node (node v0 v0) (node (node v1 v1) v3))) (node v2 (node (node v0 v0) (node (node v1 v1) v3)))) (node (node v0 v0) v4)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := (e2.2).symm
  subst e4
  have e5 := Tr.node.inj e1.2
  have e6 := Tr.node.inj e5.1
  have e7 := Tr.node.inj e6.1
  have e8 := e7.1
  subst e8
  have e9 := Tr.node.inj e7.2
  exact absurd (congrArg sz e9.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))

theorem ref207 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node (node v0 (node (node v1 v1) (node (node v2 v2) v3))) (node v0 (node (node v1 v1) (node (node v2 v2) v3)))) (node v4 v4) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := e2.2
  subst e4
  have e5 := Tr.node.inj e1.2
  exact absurd (congrArg sz e5.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref208 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node (node v0 (node (node v1 v1) (node (node v2 v2) v3))) (node v0 (node (node v1 v1) (node (node v2 v2) v3)))) (node v4 v4) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := e6.1
  subst e7
  have e8 := (e6.2).symm
  subst e8
  have e9 := Tr.node.inj e1.2
  exact absurd (congrArg sz e9.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref209 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node (node v0 (node (node v1 v1) (node (node v2 v2) v3))) (node v0 (node (node v1 v1) (node (node v2 v2) v3)))) (node v4 v4) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := e2.2
  subst e4
  have e5 := Tr.node.inj e1.2
  have e6 := Tr.node.inj e5.1
  have e7 := Tr.node.inj e6.1
  have e8 := e7.1
  subst e8
  exact absurd (congrArg sz e7.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref210 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node (node v0 (node (node v1 v1) (node (node v2 v2) v3))) (node v0 (node (node v1 v1) (node (node v2 v2) v3)))) (node v4 v4) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _))))))

theorem ref211 (v0 v1 v2 v3 v4 : Tr) : ¬ c5 (node (node v0 (node (node v1 v1) (node (node v2 v2) v3))) (node v0 (node (node v1 v1) (node (node v2 v2) v3)))) (node v4 v4) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := e2.2
  subst e4
  have e5 := Tr.node.inj e1.2
  have e6 := Tr.node.inj e5.1
  have e7 := e6.1
  subst e7
  have e8 := Tr.node.inj e6.2
  have e9 := e8.1
  subst e9
  have e10 := (e8.2).symm
  subst e10
  have e11 := Tr.node.inj e5.2
  have e12 := Tr.node.inj e11.1
  have e13 := Tr.node.inj e12.1
  exact absurd (congrArg sz e13.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref212 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 (node (node (node v0 v0) (node (node (node v1 (node (node v2 v2) (node (node v0 v0) v3))) (node v1 (node (node v2 v2) (node (node v0 v0) v3)))) (node (node v2 v2) v4))) (node (node v0 v0) (node (node (node v1 (node (node v2 v2) (node (node v0 v0) v3))) (node v1 (node (node v2 v2) (node (node v0 v0) v3)))) (node (node v2 v2) v4)))) (node (node (node v1 (node (node v2 v2) (node (node v0 v0) v3))) (node v1 (node (node v2 v2) (node (node v0 v0) v3)))) (node v5 v5)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := e2.2
  subst e4
  have e5 := Tr.node.inj e1.2
  have e6 := Tr.node.inj e5.1
  exact absurd (congrArg sz e6.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref213 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 (node (node (node v0 v0) (node (node (node v1 (node (node v2 v2) (node (node v0 v0) v3))) (node v1 (node (node v2 v2) (node (node v0 v0) v3)))) (node (node v2 v2) v4))) (node (node v0 v0) (node (node (node v1 (node (node v2 v2) (node (node v0 v0) v3))) (node v1 (node (node v2 v2) (node (node v0 v0) v3)))) (node (node v2 v2) v4)))) (node (node (node v1 (node (node v2 v2) (node (node v0 v0) v3))) (node v1 (node (node v2 v2) (node (node v0 v0) v3)))) (node v5 v5)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := Tr.node.inj e6.1
  have e8 := (e7.1).symm
  subst e8
  exact absurd (congrArg sz e7.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref214 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c3 (node (node (node v0 v0) (node (node (node v1 (node (node v2 v2) (node (node v0 v0) v3))) (node v1 (node (node v2 v2) (node (node v0 v0) v3)))) (node (node v2 v2) v4))) (node (node v0 v0) (node (node (node v1 (node (node v2 v2) (node (node v0 v0) v3))) (node v1 (node (node v2 v2) (node (node v0 v0) v3)))) (node (node v2 v2) v4)))) (node (node (node v1 (node (node v2 v2) (node (node v0 v0) v3))) (node v1 (node (node v2 v2) (node (node v0 v0) v3)))) (node v5 v5)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tr (Psub.tl (Psub.l _ _)))))))

theorem ref215 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c4 (node (node (node v0 v0) (node (node (node v1 (node (node v2 v2) (node (node v0 v0) v3))) (node v1 (node (node v2 v2) (node (node v0 v0) v3)))) (node (node v2 v2) v4))) (node (node v0 v0) (node (node (node v1 (node (node v2 v2) (node (node v0 v0) v3))) (node v1 (node (node v2 v2) (node (node v0 v0) v3)))) (node (node v2 v2) v4)))) (node (node (node v1 (node (node v2 v2) (node (node v0 v0) v3))) (node v1 (node (node v2 v2) (node (node v0 v0) v3)))) (node v5 v5)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref216 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c5 (node (node (node v0 v0) (node (node (node v1 (node (node v2 v2) (node (node v0 v0) v3))) (node v1 (node (node v2 v2) (node (node v0 v0) v3)))) (node (node v2 v2) v4))) (node (node v0 v0) (node (node (node v1 (node (node v2 v2) (node (node v0 v0) v3))) (node v1 (node (node v2 v2) (node (node v0 v0) v3)))) (node (node v2 v2) v4)))) (node (node (node v1 (node (node v2 v2) (node (node v0 v0) v3))) (node v1 (node (node v2 v2) (node (node v0 v0) v3)))) (node v5 v5)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tr (Psub.tl (Psub.l _ _)))))))

theorem ref217 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 (node v0 v0) (node (node (node (node v1 v1) (node (node (node v2 (node (node v0 v0) (node (node v1 v1) v3))) (node v2 (node (node v0 v0) (node (node v1 v1) v3)))) (node (node v0 v0) v4))) (node (node v1 v1) (node (node (node v2 (node (node v0 v0) (node (node v1 v1) v3))) (node v2 (node (node v0 v0) (node (node v1 v1) v3)))) (node (node v0 v0) v4)))) (node (node (node v2 (node (node v0 v0) (node (node v1 v1) v3))) (node v2 (node (node v0 v0) (node (node v1 v1) v3)))) (node v5 v5))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref218 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 (node v0 v0) (node (node (node (node v1 v1) (node (node (node v2 (node (node v0 v0) (node (node v1 v1) v3))) (node v2 (node (node v0 v0) (node (node v1 v1) v3)))) (node (node v0 v0) v4))) (node (node v1 v1) (node (node (node v2 (node (node v0 v0) (node (node v1 v1) v3))) (node v2 (node (node v0 v0) (node (node v1 v1) v3)))) (node (node v0 v0) v4)))) (node (node (node v2 (node (node v0 v0) (node (node v1 v1) v3))) (node v2 (node (node v0 v0) (node (node v1 v1) v3)))) (node v5 v5))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref219 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c3 (node v0 v0) (node (node (node (node v1 v1) (node (node (node v2 (node (node v0 v0) (node (node v1 v1) v3))) (node v2 (node (node v0 v0) (node (node v1 v1) v3)))) (node (node v0 v0) v4))) (node (node v1 v1) (node (node (node v2 (node (node v0 v0) (node (node v1 v1) v3))) (node v2 (node (node v0 v0) (node (node v1 v1) v3)))) (node (node v0 v0) v4)))) (node (node (node v2 (node (node v0 v0) (node (node v1 v1) v3))) (node v2 (node (node v0 v0) (node (node v1 v1) v3)))) (node v5 v5))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tr (Psub.tl (Psub.l _ _)))))))

theorem ref220 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c4 (node v0 v0) (node (node (node (node v1 v1) (node (node (node v2 (node (node v0 v0) (node (node v1 v1) v3))) (node v2 (node (node v0 v0) (node (node v1 v1) v3)))) (node (node v0 v0) v4))) (node (node v1 v1) (node (node (node v2 (node (node v0 v0) (node (node v1 v1) v3))) (node v2 (node (node v0 v0) (node (node v1 v1) v3)))) (node (node v0 v0) v4)))) (node (node (node v2 (node (node v0 v0) (node (node v1 v1) v3))) (node v2 (node (node v0 v0) (node (node v1 v1) v3)))) (node v5 v5))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.r _ _))))))

theorem ref221 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c5 (node v0 v0) (node (node (node (node v1 v1) (node (node (node v2 (node (node v0 v0) (node (node v1 v1) v3))) (node v2 (node (node v0 v0) (node (node v1 v1) v3)))) (node (node v0 v0) v4))) (node (node v1 v1) (node (node (node v2 (node (node v0 v0) (node (node v1 v1) v3))) (node v2 (node (node v0 v0) (node (node v1 v1) v3)))) (node (node v0 v0) v4)))) (node (node (node v2 (node (node v0 v0) (node (node v1 v1) v3))) (node v2 (node (node v0 v0) (node (node v1 v1) v3)))) (node v5 v5))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := (e3.1).symm
  subst e4
  have e5 := Tr.node.inj e3.2
  exact absurd (congrArg sz e5.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref222 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 (node (node v0 v0) (node (node (node (node v1 v1) (node (node (node v2 (node (node v0 v0) (node (node v1 v1) v3))) (node v2 (node (node v0 v0) (node (node v1 v1) v3)))) (node (node v0 v0) v4))) (node (node v1 v1) (node (node (node v2 (node (node v0 v0) (node (node v1 v1) v3))) (node v2 (node (node v0 v0) (node (node v1 v1) v3)))) (node (node v0 v0) v4)))) (node (node (node v2 (node (node v0 v0) (node (node v1 v1) v3))) (node v2 (node (node v0 v0) (node (node v1 v1) v3)))) (node v5 v5)))) (node (node (node v1 v1) (node (node (node v2 (node (node v0 v0) (node (node v1 v1) v3))) (node v2 (node (node v0 v0) (node (node v1 v1) v3)))) (node (node v0 v0) v4))) (node (node v1 v1) (node (node (node v2 (node (node v0 v0) (node (node v1 v1) v3))) (node v2 (node (node v0 v0) (node (node v1 v1) v3)))) (node (node v0 v0) v4)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := e2.2
  subst e4
  have e5 := Tr.node.inj e1.2
  have e6 := Tr.node.inj e5.1
  exact absurd (congrArg sz e6.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _))))))))

theorem ref223 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 (node (node v0 v0) (node (node (node (node v1 v1) (node (node (node v2 (node (node v0 v0) (node (node v1 v1) v3))) (node v2 (node (node v0 v0) (node (node v1 v1) v3)))) (node (node v0 v0) v4))) (node (node v1 v1) (node (node (node v2 (node (node v0 v0) (node (node v1 v1) v3))) (node v2 (node (node v0 v0) (node (node v1 v1) v3)))) (node (node v0 v0) v4)))) (node (node (node v2 (node (node v0 v0) (node (node v1 v1) v3))) (node v2 (node (node v0 v0) (node (node v1 v1) v3)))) (node v5 v5)))) (node (node (node v1 v1) (node (node (node v2 (node (node v0 v0) (node (node v1 v1) v3))) (node v2 (node (node v0 v0) (node (node v1 v1) v3)))) (node (node v0 v0) v4))) (node (node v1 v1) (node (node (node v2 (node (node v0 v0) (node (node v1 v1) v3))) (node v2 (node (node v0 v0) (node (node v1 v1) v3)))) (node (node v0 v0) v4)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := (e2.2).symm
  subst e4
  have e5 := Tr.node.inj e1.2
  have e6 := Tr.node.inj e5.1
  have e7 := Tr.node.inj e6.1
  have e8 := e7.1
  subst e8
  have e9 := Tr.node.inj e7.2
  exact absurd (congrArg sz e9.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))

theorem ref224 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node (node (node v0 v0) (node (node (node v1 (node (node v2 v2) (node (node v0 v0) v3))) (node v1 (node (node v2 v2) (node (node v0 v0) v3)))) (node (node v2 v2) v4))) (node (node v0 v0) (node (node (node v1 (node (node v2 v2) (node (node v0 v0) v3))) (node v1 (node (node v2 v2) (node (node v0 v0) v3)))) (node (node v2 v2) v4)))) (node (node (node v1 (node (node v2 v2) (node (node v0 v0) v3))) (node v1 (node (node v2 v2) (node (node v0 v0) v3)))) (node v2 v2)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := e2.2
  subst e4
  have e5 := Tr.node.inj e1.2
  have e6 := Tr.node.inj e5.1
  exact absurd (congrArg sz e6.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref225 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node (node (node v0 v0) (node (node (node v1 (node (node v2 v2) (node (node v0 v0) v3))) (node v1 (node (node v2 v2) (node (node v0 v0) v3)))) (node (node v2 v2) v4))) (node (node v0 v0) (node (node (node v1 (node (node v2 v2) (node (node v0 v0) v3))) (node v1 (node (node v2 v2) (node (node v0 v0) v3)))) (node (node v2 v2) v4)))) (node (node (node v1 (node (node v2 v2) (node (node v0 v0) v3))) (node v1 (node (node v2 v2) (node (node v0 v0) v3)))) (node v2 v2)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := Tr.node.inj e6.1
  have e8 := (e7.1).symm
  subst e8
  exact absurd (congrArg sz e7.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref226 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node (node (node v0 v0) (node (node (node v1 (node (node v2 v2) (node (node v0 v0) v3))) (node v1 (node (node v2 v2) (node (node v0 v0) v3)))) (node (node v2 v2) v4))) (node (node v0 v0) (node (node (node v1 (node (node v2 v2) (node (node v0 v0) v3))) (node v1 (node (node v2 v2) (node (node v0 v0) v3)))) (node (node v2 v2) v4)))) (node (node (node v1 (node (node v2 v2) (node (node v0 v0) v3))) (node v1 (node (node v2 v2) (node (node v0 v0) v3)))) (node v2 v2)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tr (Psub.tl (Psub.l _ _)))))))

theorem ref227 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node (node (node v0 v0) (node (node (node v1 (node (node v2 v2) (node (node v0 v0) v3))) (node v1 (node (node v2 v2) (node (node v0 v0) v3)))) (node (node v2 v2) v4))) (node (node v0 v0) (node (node (node v1 (node (node v2 v2) (node (node v0 v0) v3))) (node v1 (node (node v2 v2) (node (node v0 v0) v3)))) (node (node v2 v2) v4)))) (node (node (node v1 (node (node v2 v2) (node (node v0 v0) v3))) (node v1 (node (node v2 v2) (node (node v0 v0) v3)))) (node v2 v2)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref228 (v0 v1 v2 v3 v4 : Tr) : ¬ c5 (node (node (node v0 v0) (node (node (node v1 (node (node v2 v2) (node (node v0 v0) v3))) (node v1 (node (node v2 v2) (node (node v0 v0) v3)))) (node (node v2 v2) v4))) (node (node v0 v0) (node (node (node v1 (node (node v2 v2) (node (node v0 v0) v3))) (node v1 (node (node v2 v2) (node (node v0 v0) v3)))) (node (node v2 v2) v4)))) (node (node (node v1 (node (node v2 v2) (node (node v0 v0) v3))) (node v1 (node (node v2 v2) (node (node v0 v0) v3)))) (node v2 v2)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tr (Psub.tl (Psub.l _ _)))))))

theorem ref229 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node v0 v0) (node (node (node (node v1 v1) (node (node (node v2 (node (node v0 v0) (node (node v1 v1) v3))) (node v2 (node (node v0 v0) (node (node v1 v1) v3)))) (node (node v0 v0) v4))) (node (node v1 v1) (node (node (node v2 (node (node v0 v0) (node (node v1 v1) v3))) (node v2 (node (node v0 v0) (node (node v1 v1) v3)))) (node (node v0 v0) v4)))) (node (node (node v2 (node (node v0 v0) (node (node v1 v1) v3))) (node v2 (node (node v0 v0) (node (node v1 v1) v3)))) (node v0 v0))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref230 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node v0 v0) (node (node (node (node v1 v1) (node (node (node v2 (node (node v0 v0) (node (node v1 v1) v3))) (node v2 (node (node v0 v0) (node (node v1 v1) v3)))) (node (node v0 v0) v4))) (node (node v1 v1) (node (node (node v2 (node (node v0 v0) (node (node v1 v1) v3))) (node v2 (node (node v0 v0) (node (node v1 v1) v3)))) (node (node v0 v0) v4)))) (node (node (node v2 (node (node v0 v0) (node (node v1 v1) v3))) (node v2 (node (node v0 v0) (node (node v1 v1) v3)))) (node v0 v0))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref231 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node v0 v0) (node (node (node (node v1 v1) (node (node (node v2 (node (node v0 v0) (node (node v1 v1) v3))) (node v2 (node (node v0 v0) (node (node v1 v1) v3)))) (node (node v0 v0) v4))) (node (node v1 v1) (node (node (node v2 (node (node v0 v0) (node (node v1 v1) v3))) (node v2 (node (node v0 v0) (node (node v1 v1) v3)))) (node (node v0 v0) v4)))) (node (node (node v2 (node (node v0 v0) (node (node v1 v1) v3))) (node v2 (node (node v0 v0) (node (node v1 v1) v3)))) (node v0 v0))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tr (Psub.tl (Psub.l _ _)))))))

theorem ref232 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node v0 v0) (node (node (node (node v1 v1) (node (node (node v2 (node (node v0 v0) (node (node v1 v1) v3))) (node v2 (node (node v0 v0) (node (node v1 v1) v3)))) (node (node v0 v0) v4))) (node (node v1 v1) (node (node (node v2 (node (node v0 v0) (node (node v1 v1) v3))) (node v2 (node (node v0 v0) (node (node v1 v1) v3)))) (node (node v0 v0) v4)))) (node (node (node v2 (node (node v0 v0) (node (node v1 v1) v3))) (node v2 (node (node v0 v0) (node (node v1 v1) v3)))) (node v0 v0))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.r _ _))))))

theorem ref233 (v0 v1 v2 v3 v4 : Tr) : ¬ c5 (node v0 v0) (node (node (node (node v1 v1) (node (node (node v2 (node (node v0 v0) (node (node v1 v1) v3))) (node v2 (node (node v0 v0) (node (node v1 v1) v3)))) (node (node v0 v0) v4))) (node (node v1 v1) (node (node (node v2 (node (node v0 v0) (node (node v1 v1) v3))) (node v2 (node (node v0 v0) (node (node v1 v1) v3)))) (node (node v0 v0) v4)))) (node (node (node v2 (node (node v0 v0) (node (node v1 v1) v3))) (node v2 (node (node v0 v0) (node (node v1 v1) v3)))) (node v0 v0))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := (e3.1).symm
  subst e4
  have e5 := Tr.node.inj e3.2
  exact absurd (congrArg sz e5.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref234 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node (node v0 v0) (node (node (node (node v1 v1) (node (node (node v2 (node (node v0 v0) (node (node v1 v1) v3))) (node v2 (node (node v0 v0) (node (node v1 v1) v3)))) (node (node v0 v0) v4))) (node (node v1 v1) (node (node (node v2 (node (node v0 v0) (node (node v1 v1) v3))) (node v2 (node (node v0 v0) (node (node v1 v1) v3)))) (node (node v0 v0) v4)))) (node (node (node v2 (node (node v0 v0) (node (node v1 v1) v3))) (node v2 (node (node v0 v0) (node (node v1 v1) v3)))) (node v0 v0)))) (node (node (node v1 v1) (node (node (node v2 (node (node v0 v0) (node (node v1 v1) v3))) (node v2 (node (node v0 v0) (node (node v1 v1) v3)))) (node (node v0 v0) v4))) (node (node v1 v1) (node (node (node v2 (node (node v0 v0) (node (node v1 v1) v3))) (node v2 (node (node v0 v0) (node (node v1 v1) v3)))) (node (node v0 v0) v4)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := e2.2
  subst e4
  have e5 := Tr.node.inj e1.2
  have e6 := Tr.node.inj e5.1
  exact absurd (congrArg sz e6.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _))))))))

theorem ref235 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node (node v0 v0) (node (node (node (node v1 v1) (node (node (node v2 (node (node v0 v0) (node (node v1 v1) v3))) (node v2 (node (node v0 v0) (node (node v1 v1) v3)))) (node (node v0 v0) v4))) (node (node v1 v1) (node (node (node v2 (node (node v0 v0) (node (node v1 v1) v3))) (node v2 (node (node v0 v0) (node (node v1 v1) v3)))) (node (node v0 v0) v4)))) (node (node (node v2 (node (node v0 v0) (node (node v1 v1) v3))) (node v2 (node (node v0 v0) (node (node v1 v1) v3)))) (node v0 v0)))) (node (node (node v1 v1) (node (node (node v2 (node (node v0 v0) (node (node v1 v1) v3))) (node v2 (node (node v0 v0) (node (node v1 v1) v3)))) (node (node v0 v0) v4))) (node (node v1 v1) (node (node (node v2 (node (node v0 v0) (node (node v1 v1) v3))) (node v2 (node (node v0 v0) (node (node v1 v1) v3)))) (node (node v0 v0) v4)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := (e2.2).symm
  subst e4
  have e5 := Tr.node.inj e1.2
  have e6 := Tr.node.inj e5.1
  have e7 := Tr.node.inj e6.1
  have e8 := e7.1
  subst e8
  have e9 := Tr.node.inj e7.2
  exact absurd (congrArg sz e9.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))

theorem ref236 (v0 v1 v2 v3 v4 : Tr) (hn : ¬ c3 v0 (node (node v1 (node (node v2 v2) (node (node v3 v3) v4))) (node v1 (node (node v2 v2) (node (node v3 v3) v4))))) : ¬ c4 v0 (node (node v1 (node (node v2 v2) (node (node v3 v3) v4))) (node v1 (node (node v2 v2) (node (node v3 v3) v4)))) := by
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
  have e8 := Tr.node.inj e5.2
  have e9 := e8.1
  subst e9
  have e10 := (e8.2).symm
  subst e10
  exact hn (c3_intro v3 (node v2 (node v3 v3)) v2 (node p1503 (node v3 v3)) p1504)

theorem ref237 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node (node v0 (node (node v1 v1) (node (node v2 v2) v3))) (node v0 (node (node v1 v1) (node (node v2 v2) v3)))) (node (node v4 v4) (node v4 v4)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := e2.2
  subst e4
  have e5 := Tr.node.inj e1.2
  exact absurd (congrArg sz e5.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref238 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node (node v0 (node (node v1 v1) (node (node v2 v2) v3))) (node v0 (node (node v1 v1) (node (node v2 v2) v3)))) (node (node v4 v4) (node v4 v4)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := e6.1
  subst e7
  have e8 := (e6.2).symm
  subst e8
  have e9 := Tr.node.inj e1.2
  exact absurd (congrArg sz e9.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref239 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node (node v0 (node (node v1 v1) (node (node v2 v2) v3))) (node v0 (node (node v1 v1) (node (node v2 v2) v3)))) (node (node v4 v4) (node v4 v4)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := e2.2
  subst e4
  have e5 := Tr.node.inj e1.2
  have e6 := Tr.node.inj e5.1
  have e7 := Tr.node.inj e6.1
  have e8 := e7.1
  subst e8
  exact absurd (congrArg sz e7.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref240 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node (node v0 (node (node v1 v1) (node (node v2 v2) v3))) (node v0 (node (node v1 v1) (node (node v2 v2) v3)))) (node (node v4 v4) (node v4 v4)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _))))))

theorem ref241 (v0 v1 v2 v3 v4 : Tr) : ¬ c5 (node (node v0 (node (node v1 v1) (node (node v2 v2) v3))) (node v0 (node (node v1 v1) (node (node v2 v2) v3)))) (node (node v4 v4) (node v4 v4)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := e2.2
  subst e4
  have e5 := Tr.node.inj e1.2
  have e6 := Tr.node.inj e5.1
  have e7 := e6.1
  subst e7
  have e8 := Tr.node.inj e6.2
  have e9 := e8.1
  subst e9
  have e10 := (e8.2).symm
  subst e10
  have e11 := Tr.node.inj e5.2
  have e12 := Tr.node.inj e11.1
  have e13 := Tr.node.inj e12.1
  exact absurd (congrArg sz e13.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref242 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 (node (node (node v0 v0) (node (node (node v1 (node (node v2 v2) (node (node v0 v0) v3))) (node v1 (node (node v2 v2) (node (node v0 v0) v3)))) (node (node v2 v2) v4))) (node (node v0 v0) (node (node (node v1 (node (node v2 v2) (node (node v0 v0) v3))) (node v1 (node (node v2 v2) (node (node v0 v0) v3)))) (node (node v2 v2) v4)))) (node (node (node v1 (node (node v2 v2) (node (node v0 v0) v3))) (node v1 (node (node v2 v2) (node (node v0 v0) v3)))) (node (node v5 v5) (node v5 v5))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := e2.2
  subst e4
  have e5 := Tr.node.inj e1.2
  have e6 := Tr.node.inj e5.1
  exact absurd (congrArg sz e6.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref243 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 (node (node (node v0 v0) (node (node (node v1 (node (node v2 v2) (node (node v0 v0) v3))) (node v1 (node (node v2 v2) (node (node v0 v0) v3)))) (node (node v2 v2) v4))) (node (node v0 v0) (node (node (node v1 (node (node v2 v2) (node (node v0 v0) v3))) (node v1 (node (node v2 v2) (node (node v0 v0) v3)))) (node (node v2 v2) v4)))) (node (node (node v1 (node (node v2 v2) (node (node v0 v0) v3))) (node v1 (node (node v2 v2) (node (node v0 v0) v3)))) (node (node v5 v5) (node v5 v5))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := Tr.node.inj e6.1
  have e8 := (e7.1).symm
  subst e8
  exact absurd (congrArg sz e7.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref244 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c3 (node (node (node v0 v0) (node (node (node v1 (node (node v2 v2) (node (node v0 v0) v3))) (node v1 (node (node v2 v2) (node (node v0 v0) v3)))) (node (node v2 v2) v4))) (node (node v0 v0) (node (node (node v1 (node (node v2 v2) (node (node v0 v0) v3))) (node v1 (node (node v2 v2) (node (node v0 v0) v3)))) (node (node v2 v2) v4)))) (node (node (node v1 (node (node v2 v2) (node (node v0 v0) v3))) (node v1 (node (node v2 v2) (node (node v0 v0) v3)))) (node (node v5 v5) (node v5 v5))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tr (Psub.tl (Psub.l _ _)))))))

theorem ref245 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c4 (node (node (node v0 v0) (node (node (node v1 (node (node v2 v2) (node (node v0 v0) v3))) (node v1 (node (node v2 v2) (node (node v0 v0) v3)))) (node (node v2 v2) v4))) (node (node v0 v0) (node (node (node v1 (node (node v2 v2) (node (node v0 v0) v3))) (node v1 (node (node v2 v2) (node (node v0 v0) v3)))) (node (node v2 v2) v4)))) (node (node (node v1 (node (node v2 v2) (node (node v0 v0) v3))) (node v1 (node (node v2 v2) (node (node v0 v0) v3)))) (node (node v5 v5) (node v5 v5))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref246 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c5 (node (node (node v0 v0) (node (node (node v1 (node (node v2 v2) (node (node v0 v0) v3))) (node v1 (node (node v2 v2) (node (node v0 v0) v3)))) (node (node v2 v2) v4))) (node (node v0 v0) (node (node (node v1 (node (node v2 v2) (node (node v0 v0) v3))) (node v1 (node (node v2 v2) (node (node v0 v0) v3)))) (node (node v2 v2) v4)))) (node (node (node v1 (node (node v2 v2) (node (node v0 v0) v3))) (node v1 (node (node v2 v2) (node (node v0 v0) v3)))) (node (node v5 v5) (node v5 v5))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tr (Psub.tl (Psub.l _ _)))))))

theorem ref247 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 (node v0 v0) (node (node (node (node v1 v1) (node (node (node v2 (node (node v0 v0) (node (node v1 v1) v3))) (node v2 (node (node v0 v0) (node (node v1 v1) v3)))) (node (node v0 v0) v4))) (node (node v1 v1) (node (node (node v2 (node (node v0 v0) (node (node v1 v1) v3))) (node v2 (node (node v0 v0) (node (node v1 v1) v3)))) (node (node v0 v0) v4)))) (node (node (node v2 (node (node v0 v0) (node (node v1 v1) v3))) (node v2 (node (node v0 v0) (node (node v1 v1) v3)))) (node (node v5 v5) (node v5 v5)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref248 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 (node v0 v0) (node (node (node (node v1 v1) (node (node (node v2 (node (node v0 v0) (node (node v1 v1) v3))) (node v2 (node (node v0 v0) (node (node v1 v1) v3)))) (node (node v0 v0) v4))) (node (node v1 v1) (node (node (node v2 (node (node v0 v0) (node (node v1 v1) v3))) (node v2 (node (node v0 v0) (node (node v1 v1) v3)))) (node (node v0 v0) v4)))) (node (node (node v2 (node (node v0 v0) (node (node v1 v1) v3))) (node v2 (node (node v0 v0) (node (node v1 v1) v3)))) (node (node v5 v5) (node v5 v5)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref249 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c3 (node v0 v0) (node (node (node (node v1 v1) (node (node (node v2 (node (node v0 v0) (node (node v1 v1) v3))) (node v2 (node (node v0 v0) (node (node v1 v1) v3)))) (node (node v0 v0) v4))) (node (node v1 v1) (node (node (node v2 (node (node v0 v0) (node (node v1 v1) v3))) (node v2 (node (node v0 v0) (node (node v1 v1) v3)))) (node (node v0 v0) v4)))) (node (node (node v2 (node (node v0 v0) (node (node v1 v1) v3))) (node v2 (node (node v0 v0) (node (node v1 v1) v3)))) (node (node v5 v5) (node v5 v5)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tr (Psub.tl (Psub.l _ _)))))))

theorem ref250 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c4 (node v0 v0) (node (node (node (node v1 v1) (node (node (node v2 (node (node v0 v0) (node (node v1 v1) v3))) (node v2 (node (node v0 v0) (node (node v1 v1) v3)))) (node (node v0 v0) v4))) (node (node v1 v1) (node (node (node v2 (node (node v0 v0) (node (node v1 v1) v3))) (node v2 (node (node v0 v0) (node (node v1 v1) v3)))) (node (node v0 v0) v4)))) (node (node (node v2 (node (node v0 v0) (node (node v1 v1) v3))) (node v2 (node (node v0 v0) (node (node v1 v1) v3)))) (node (node v5 v5) (node v5 v5)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.r _ _))))))

theorem ref251 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c5 (node v0 v0) (node (node (node (node v1 v1) (node (node (node v2 (node (node v0 v0) (node (node v1 v1) v3))) (node v2 (node (node v0 v0) (node (node v1 v1) v3)))) (node (node v0 v0) v4))) (node (node v1 v1) (node (node (node v2 (node (node v0 v0) (node (node v1 v1) v3))) (node v2 (node (node v0 v0) (node (node v1 v1) v3)))) (node (node v0 v0) v4)))) (node (node (node v2 (node (node v0 v0) (node (node v1 v1) v3))) (node v2 (node (node v0 v0) (node (node v1 v1) v3)))) (node (node v5 v5) (node v5 v5)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := (e3.1).symm
  subst e4
  have e5 := Tr.node.inj e3.2
  exact absurd (congrArg sz e5.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref252 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 (node (node v0 v0) (node (node (node (node v1 v1) (node (node (node v2 (node (node v0 v0) (node (node v1 v1) v3))) (node v2 (node (node v0 v0) (node (node v1 v1) v3)))) (node (node v0 v0) v4))) (node (node v1 v1) (node (node (node v2 (node (node v0 v0) (node (node v1 v1) v3))) (node v2 (node (node v0 v0) (node (node v1 v1) v3)))) (node (node v0 v0) v4)))) (node (node (node v2 (node (node v0 v0) (node (node v1 v1) v3))) (node v2 (node (node v0 v0) (node (node v1 v1) v3)))) (node (node v5 v5) (node v5 v5))))) (node (node (node v1 v1) (node (node (node v2 (node (node v0 v0) (node (node v1 v1) v3))) (node v2 (node (node v0 v0) (node (node v1 v1) v3)))) (node (node v0 v0) v4))) (node (node v1 v1) (node (node (node v2 (node (node v0 v0) (node (node v1 v1) v3))) (node v2 (node (node v0 v0) (node (node v1 v1) v3)))) (node (node v0 v0) v4)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := e2.2
  subst e4
  have e5 := Tr.node.inj e1.2
  have e6 := Tr.node.inj e5.1
  exact absurd (congrArg sz e6.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _))))))))

theorem ref253 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 (node (node v0 v0) (node (node (node (node v1 v1) (node (node (node v2 (node (node v0 v0) (node (node v1 v1) v3))) (node v2 (node (node v0 v0) (node (node v1 v1) v3)))) (node (node v0 v0) v4))) (node (node v1 v1) (node (node (node v2 (node (node v0 v0) (node (node v1 v1) v3))) (node v2 (node (node v0 v0) (node (node v1 v1) v3)))) (node (node v0 v0) v4)))) (node (node (node v2 (node (node v0 v0) (node (node v1 v1) v3))) (node v2 (node (node v0 v0) (node (node v1 v1) v3)))) (node (node v5 v5) (node v5 v5))))) (node (node (node v1 v1) (node (node (node v2 (node (node v0 v0) (node (node v1 v1) v3))) (node v2 (node (node v0 v0) (node (node v1 v1) v3)))) (node (node v0 v0) v4))) (node (node v1 v1) (node (node (node v2 (node (node v0 v0) (node (node v1 v1) v3))) (node v2 (node (node v0 v0) (node (node v1 v1) v3)))) (node (node v0 v0) v4)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := (e2.2).symm
  subst e4
  have e5 := Tr.node.inj e1.2
  have e6 := Tr.node.inj e5.1
  have e7 := Tr.node.inj e6.1
  have e8 := e7.1
  subst e8
  have e9 := Tr.node.inj e7.2
  exact absurd (congrArg sz e9.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))

theorem ref254 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node (node v0 (node (node v1 v1) (node (node v2 v2) v3))) (node v0 (node (node v1 v1) (node (node v2 v2) v3)))) (node v4 (node (node v0 (node (node v1 v1) (node (node v2 v2) v3))) (node v0 (node (node v1 v1) (node (node v2 v2) v3))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := e2.2
  subst e4
  have e5 := Tr.node.inj e1.2
  exact absurd (congrArg sz e5.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref255 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node (node v0 (node (node v1 v1) (node (node v2 v2) v3))) (node v0 (node (node v1 v1) (node (node v2 v2) v3)))) (node v4 (node (node v0 (node (node v1 v1) (node (node v2 v2) v3))) (node v0 (node (node v1 v1) (node (node v2 v2) v3))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := e6.1
  subst e7
  have e8 := (e6.2).symm
  subst e8
  have e9 := Tr.node.inj e1.2
  exact absurd (congrArg sz e9.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref256 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node (node v0 (node (node v1 v1) (node (node v2 v2) v3))) (node v0 (node (node v1 v1) (node (node v2 v2) v3)))) (node v4 (node (node v0 (node (node v1 v1) (node (node v2 v2) v3))) (node v0 (node (node v1 v1) (node (node v2 v2) v3))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := e2.2
  subst e4
  have e5 := Tr.node.inj e1.2
  have e6 := Tr.node.inj e5.1
  have e7 := Tr.node.inj e6.1
  have e8 := e7.1
  subst e8
  exact absurd (congrArg sz e7.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref257 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node (node v0 (node (node v1 v1) (node (node v2 v2) v3))) (node v0 (node (node v1 v1) (node (node v2 v2) v3)))) (node v4 (node (node v0 (node (node v1 v1) (node (node v2 v2) v3))) (node v0 (node (node v1 v1) (node (node v2 v2) v3))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _))))))

theorem ref258 (v0 v1 v2 v3 v4 : Tr) : ¬ c5 (node (node v0 (node (node v1 v1) (node (node v2 v2) v3))) (node v0 (node (node v1 v1) (node (node v2 v2) v3)))) (node v4 (node (node v0 (node (node v1 v1) (node (node v2 v2) v3))) (node v0 (node (node v1 v1) (node (node v2 v2) v3))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := e2.2
  subst e4
  have e5 := Tr.node.inj e1.2
  have e6 := Tr.node.inj e5.1
  have e7 := e6.1
  subst e7
  have e8 := Tr.node.inj e6.2
  have e9 := e8.1
  subst e9
  have e10 := (e8.2).symm
  subst e10
  have e11 := Tr.node.inj e5.2
  have e12 := Tr.node.inj e11.1
  have e13 := Tr.node.inj e12.1
  exact absurd (congrArg sz e13.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref259 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 (node (node (node v0 v0) (node (node (node v1 (node (node v2 v2) (node (node v0 v0) v3))) (node v1 (node (node v2 v2) (node (node v0 v0) v3)))) (node (node v2 v2) v4))) (node (node v0 v0) (node (node (node v1 (node (node v2 v2) (node (node v0 v0) v3))) (node v1 (node (node v2 v2) (node (node v0 v0) v3)))) (node (node v2 v2) v4)))) (node (node (node v1 (node (node v2 v2) (node (node v0 v0) v3))) (node v1 (node (node v2 v2) (node (node v0 v0) v3)))) (node v5 (node (node v1 (node (node v2 v2) (node (node v0 v0) v3))) (node v1 (node (node v2 v2) (node (node v0 v0) v3)))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := e2.2
  subst e4
  have e5 := Tr.node.inj e1.2
  have e6 := Tr.node.inj e5.1
  exact absurd (congrArg sz e6.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref260 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 (node (node (node v0 v0) (node (node (node v1 (node (node v2 v2) (node (node v0 v0) v3))) (node v1 (node (node v2 v2) (node (node v0 v0) v3)))) (node (node v2 v2) v4))) (node (node v0 v0) (node (node (node v1 (node (node v2 v2) (node (node v0 v0) v3))) (node v1 (node (node v2 v2) (node (node v0 v0) v3)))) (node (node v2 v2) v4)))) (node (node (node v1 (node (node v2 v2) (node (node v0 v0) v3))) (node v1 (node (node v2 v2) (node (node v0 v0) v3)))) (node v5 (node (node v1 (node (node v2 v2) (node (node v0 v0) v3))) (node v1 (node (node v2 v2) (node (node v0 v0) v3)))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := Tr.node.inj e6.1
  have e8 := (e7.1).symm
  subst e8
  exact absurd (congrArg sz e7.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref261 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c3 (node (node (node v0 v0) (node (node (node v1 (node (node v2 v2) (node (node v0 v0) v3))) (node v1 (node (node v2 v2) (node (node v0 v0) v3)))) (node (node v2 v2) v4))) (node (node v0 v0) (node (node (node v1 (node (node v2 v2) (node (node v0 v0) v3))) (node v1 (node (node v2 v2) (node (node v0 v0) v3)))) (node (node v2 v2) v4)))) (node (node (node v1 (node (node v2 v2) (node (node v0 v0) v3))) (node v1 (node (node v2 v2) (node (node v0 v0) v3)))) (node v5 (node (node v1 (node (node v2 v2) (node (node v0 v0) v3))) (node v1 (node (node v2 v2) (node (node v0 v0) v3)))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tr (Psub.tl (Psub.l _ _)))))))

theorem ref262 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c4 (node (node (node v0 v0) (node (node (node v1 (node (node v2 v2) (node (node v0 v0) v3))) (node v1 (node (node v2 v2) (node (node v0 v0) v3)))) (node (node v2 v2) v4))) (node (node v0 v0) (node (node (node v1 (node (node v2 v2) (node (node v0 v0) v3))) (node v1 (node (node v2 v2) (node (node v0 v0) v3)))) (node (node v2 v2) v4)))) (node (node (node v1 (node (node v2 v2) (node (node v0 v0) v3))) (node v1 (node (node v2 v2) (node (node v0 v0) v3)))) (node v5 (node (node v1 (node (node v2 v2) (node (node v0 v0) v3))) (node v1 (node (node v2 v2) (node (node v0 v0) v3)))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref263 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c5 (node (node (node v0 v0) (node (node (node v1 (node (node v2 v2) (node (node v0 v0) v3))) (node v1 (node (node v2 v2) (node (node v0 v0) v3)))) (node (node v2 v2) v4))) (node (node v0 v0) (node (node (node v1 (node (node v2 v2) (node (node v0 v0) v3))) (node v1 (node (node v2 v2) (node (node v0 v0) v3)))) (node (node v2 v2) v4)))) (node (node (node v1 (node (node v2 v2) (node (node v0 v0) v3))) (node v1 (node (node v2 v2) (node (node v0 v0) v3)))) (node v5 (node (node v1 (node (node v2 v2) (node (node v0 v0) v3))) (node v1 (node (node v2 v2) (node (node v0 v0) v3)))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tr (Psub.tl (Psub.l _ _)))))))

theorem ref264 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 (node v0 v0) (node (node (node (node v1 v1) (node (node (node v2 (node (node v0 v0) (node (node v1 v1) v3))) (node v2 (node (node v0 v0) (node (node v1 v1) v3)))) (node (node v0 v0) v4))) (node (node v1 v1) (node (node (node v2 (node (node v0 v0) (node (node v1 v1) v3))) (node v2 (node (node v0 v0) (node (node v1 v1) v3)))) (node (node v0 v0) v4)))) (node (node (node v2 (node (node v0 v0) (node (node v1 v1) v3))) (node v2 (node (node v0 v0) (node (node v1 v1) v3)))) (node v5 (node (node v2 (node (node v0 v0) (node (node v1 v1) v3))) (node v2 (node (node v0 v0) (node (node v1 v1) v3))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref265 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 (node v0 v0) (node (node (node (node v1 v1) (node (node (node v2 (node (node v0 v0) (node (node v1 v1) v3))) (node v2 (node (node v0 v0) (node (node v1 v1) v3)))) (node (node v0 v0) v4))) (node (node v1 v1) (node (node (node v2 (node (node v0 v0) (node (node v1 v1) v3))) (node v2 (node (node v0 v0) (node (node v1 v1) v3)))) (node (node v0 v0) v4)))) (node (node (node v2 (node (node v0 v0) (node (node v1 v1) v3))) (node v2 (node (node v0 v0) (node (node v1 v1) v3)))) (node v5 (node (node v2 (node (node v0 v0) (node (node v1 v1) v3))) (node v2 (node (node v0 v0) (node (node v1 v1) v3))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref266 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c3 (node v0 v0) (node (node (node (node v1 v1) (node (node (node v2 (node (node v0 v0) (node (node v1 v1) v3))) (node v2 (node (node v0 v0) (node (node v1 v1) v3)))) (node (node v0 v0) v4))) (node (node v1 v1) (node (node (node v2 (node (node v0 v0) (node (node v1 v1) v3))) (node v2 (node (node v0 v0) (node (node v1 v1) v3)))) (node (node v0 v0) v4)))) (node (node (node v2 (node (node v0 v0) (node (node v1 v1) v3))) (node v2 (node (node v0 v0) (node (node v1 v1) v3)))) (node v5 (node (node v2 (node (node v0 v0) (node (node v1 v1) v3))) (node v2 (node (node v0 v0) (node (node v1 v1) v3))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tr (Psub.tl (Psub.l _ _)))))))

theorem ref267 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c4 (node v0 v0) (node (node (node (node v1 v1) (node (node (node v2 (node (node v0 v0) (node (node v1 v1) v3))) (node v2 (node (node v0 v0) (node (node v1 v1) v3)))) (node (node v0 v0) v4))) (node (node v1 v1) (node (node (node v2 (node (node v0 v0) (node (node v1 v1) v3))) (node v2 (node (node v0 v0) (node (node v1 v1) v3)))) (node (node v0 v0) v4)))) (node (node (node v2 (node (node v0 v0) (node (node v1 v1) v3))) (node v2 (node (node v0 v0) (node (node v1 v1) v3)))) (node v5 (node (node v2 (node (node v0 v0) (node (node v1 v1) v3))) (node v2 (node (node v0 v0) (node (node v1 v1) v3))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.r _ _))))))

theorem ref268 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c5 (node v0 v0) (node (node (node (node v1 v1) (node (node (node v2 (node (node v0 v0) (node (node v1 v1) v3))) (node v2 (node (node v0 v0) (node (node v1 v1) v3)))) (node (node v0 v0) v4))) (node (node v1 v1) (node (node (node v2 (node (node v0 v0) (node (node v1 v1) v3))) (node v2 (node (node v0 v0) (node (node v1 v1) v3)))) (node (node v0 v0) v4)))) (node (node (node v2 (node (node v0 v0) (node (node v1 v1) v3))) (node v2 (node (node v0 v0) (node (node v1 v1) v3)))) (node v5 (node (node v2 (node (node v0 v0) (node (node v1 v1) v3))) (node v2 (node (node v0 v0) (node (node v1 v1) v3))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := (e3.1).symm
  subst e4
  have e5 := Tr.node.inj e3.2
  exact absurd (congrArg sz e5.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref269 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 (node (node v0 v0) (node (node (node (node v1 v1) (node (node (node v2 (node (node v0 v0) (node (node v1 v1) v3))) (node v2 (node (node v0 v0) (node (node v1 v1) v3)))) (node (node v0 v0) v4))) (node (node v1 v1) (node (node (node v2 (node (node v0 v0) (node (node v1 v1) v3))) (node v2 (node (node v0 v0) (node (node v1 v1) v3)))) (node (node v0 v0) v4)))) (node (node (node v2 (node (node v0 v0) (node (node v1 v1) v3))) (node v2 (node (node v0 v0) (node (node v1 v1) v3)))) (node v5 (node (node v2 (node (node v0 v0) (node (node v1 v1) v3))) (node v2 (node (node v0 v0) (node (node v1 v1) v3)))))))) (node (node (node v1 v1) (node (node (node v2 (node (node v0 v0) (node (node v1 v1) v3))) (node v2 (node (node v0 v0) (node (node v1 v1) v3)))) (node (node v0 v0) v4))) (node (node v1 v1) (node (node (node v2 (node (node v0 v0) (node (node v1 v1) v3))) (node v2 (node (node v0 v0) (node (node v1 v1) v3)))) (node (node v0 v0) v4)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := e2.2
  subst e4
  have e5 := Tr.node.inj e1.2
  have e6 := Tr.node.inj e5.1
  exact absurd (congrArg sz e6.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _))))))))

theorem ref270 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 (node (node v0 v0) (node (node (node (node v1 v1) (node (node (node v2 (node (node v0 v0) (node (node v1 v1) v3))) (node v2 (node (node v0 v0) (node (node v1 v1) v3)))) (node (node v0 v0) v4))) (node (node v1 v1) (node (node (node v2 (node (node v0 v0) (node (node v1 v1) v3))) (node v2 (node (node v0 v0) (node (node v1 v1) v3)))) (node (node v0 v0) v4)))) (node (node (node v2 (node (node v0 v0) (node (node v1 v1) v3))) (node v2 (node (node v0 v0) (node (node v1 v1) v3)))) (node v5 (node (node v2 (node (node v0 v0) (node (node v1 v1) v3))) (node v2 (node (node v0 v0) (node (node v1 v1) v3)))))))) (node (node (node v1 v1) (node (node (node v2 (node (node v0 v0) (node (node v1 v1) v3))) (node v2 (node (node v0 v0) (node (node v1 v1) v3)))) (node (node v0 v0) v4))) (node (node v1 v1) (node (node (node v2 (node (node v0 v0) (node (node v1 v1) v3))) (node v2 (node (node v0 v0) (node (node v1 v1) v3)))) (node (node v0 v0) v4)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := (e2.2).symm
  subst e4
  have e5 := Tr.node.inj e1.2
  have e6 := Tr.node.inj e5.1
  have e7 := Tr.node.inj e6.1
  have e8 := e7.1
  subst e8
  have e9 := Tr.node.inj e7.2
  exact absurd (congrArg sz e9.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))

theorem ref271 (v0 v1 v2 v3 : Tr) : ¬ c1 (node v0 (node (node (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0)))) (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0))))) (node (node v1 v1) v3))) (node v0 (node (node (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0)))) (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0))))) (node (node v1 v1) v3))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.l _ _)))))

theorem ref272 (v0 v1 v2 v3 : Tr) : ¬ c2 (node v0 (node (node (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0)))) (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0))))) (node (node v1 v1) v3))) (node v0 (node (node (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0)))) (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0))))) (node (node v1 v1) v3))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.l _ _)))))

theorem ref273 (v0 v1 v2 v3 : Tr) : ¬ c3 (node v0 (node (node (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0)))) (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0))))) (node (node v1 v1) v3))) (node v0 (node (node (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0)))) (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0))))) (node (node v1 v1) v3))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  have e7 := Tr.node.inj e5.2
  have e8 := Tr.node.inj e7.1
  have e9 := e8.1
  subst e9
  have e10 := Tr.node.inj e7.2
  have e11 := e10.2
  subst e11
  have e12 := Tr.node.inj e3.2
  have e13 := e12.2
  subst e13
  have e14 := Tr.node.inj eb
  have e15 := Tr.node.inj e14.1
  exact absurd (congrArg sz e15.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref274 (v0 v1 v2 v3 : Tr) : ¬ c4 (node v0 (node (node (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0)))) (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0))))) (node (node v1 v1) v3))) (node v0 (node (node (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0)))) (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0))))) (node (node v1 v1) v3))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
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
  have e9 := Tr.node.inj e8.2
  have e10 := Tr.node.inj e9.2
  have e11 := e10.1
  subst e11
  have e12 := Tr.node.inj e3.2
  have e13 := e12.2
  subst e13
  have e14 := Tr.node.inj eb
  exact absurd (congrArg sz e14.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref275 (v0 v1 v2 v3 : Tr) : ¬ c5 (node v0 (node (node (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0)))) (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0))))) (node (node v1 v1) v3))) (node v0 (node (node (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0)))) (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0))))) (node (node v1 v1) v3))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e3.2
  have e7 := Tr.node.inj e6.1
  have e8 := (e7.1).symm
  subst e8
  have e9 := e6.2
  subst e9
  have e10 := Tr.node.inj eb
  have e11 := Tr.node.inj e10.1
  exact absurd (congrArg sz e11.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref276 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1))))) v3 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := e2.2
  subst e4
  have e5 := Tr.node.inj e1.2
  have e6 := Tr.node.inj e5.1
  exact absurd (congrArg sz e6.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref277 (v0 v1 v2 v3 : Tr) : ¬ c2 (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1))))) v3 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := (e6.1).symm
  subst e7
  exact absurd (congrArg sz e6.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.r _ _)))

theorem ref278 (v0 v1 v2 v3 : Tr) : ¬ c3 (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1))))) v3 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref279 (v0 v1 v2 v3 : Tr) : ¬ c4 (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1))))) v3 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref280 (v0 v1 v2 v3 : Tr) : ¬ c5 (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1))))) v3 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref281 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node (node v0 (node (node (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0)))) (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0))))) (node (node v1 v1) v3))) (node v0 (node (node (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0)))) (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0))))) (node (node v1 v1) v3)))) (node (node (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0)))) (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0))))) v4) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := e2.2
  subst e4
  have e5 := Tr.node.inj e1.2
  exact absurd (congrArg sz e5.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref282 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node (node v0 (node (node (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0)))) (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0))))) (node (node v1 v1) v3))) (node v0 (node (node (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0)))) (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0))))) (node (node v1 v1) v3)))) (node (node (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0)))) (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0))))) v4) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := Tr.node.inj e6.1
  exact absurd (congrArg sz e7.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref283 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node (node v0 (node (node (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0)))) (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0))))) (node (node v1 v1) v3))) (node v0 (node (node (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0)))) (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0))))) (node (node v1 v1) v3)))) (node (node (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0)))) (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0))))) v4) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  exact absurd (congrArg sz e2.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.r _ _))))))

theorem ref284 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node (node v0 (node (node (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0)))) (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0))))) (node (node v1 v1) v3))) (node v0 (node (node (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0)))) (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0))))) (node (node v1 v1) v3)))) (node (node (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0)))) (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0))))) v4) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _))))))

theorem ref285 (v0 v1 v2 v3 v4 : Tr) : ¬ c5 (node (node v0 (node (node (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0)))) (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0))))) (node (node v1 v1) v3))) (node v0 (node (node (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0)))) (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0))))) (node (node v1 v1) v3)))) (node (node (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0)))) (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0))))) v4) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  exact absurd (congrArg sz e2.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.r _ _))))))

theorem ref286 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node v0 v0) (node (node (node v1 (node (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1))))) (node (node v0 v0) v3))) (node v1 (node (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1))))) (node (node v0 v0) v3)))) (node (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1))))) v4)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref287 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node v0 v0) (node (node (node v1 (node (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1))))) (node (node v0 v0) v3))) (node v1 (node (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1))))) (node (node v0 v0) v3)))) (node (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1))))) v4)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref288 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node v0 v0) (node (node (node v1 (node (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1))))) (node (node v0 v0) v3))) (node v1 (node (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1))))) (node (node v0 v0) v3)))) (node (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1))))) v4)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tr (Psub.tl (Psub.l _ _)))))))

theorem ref289 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node v0 v0) (node (node (node v1 (node (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1))))) (node (node v0 v0) v3))) (node v1 (node (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1))))) (node (node v0 v0) v3)))) (node (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1))))) v4)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.r _ _))))))

theorem ref290 (v0 v1 v2 v3 v4 : Tr) : ¬ c5 (node v0 v0) (node (node (node v1 (node (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1))))) (node (node v0 v0) v3))) (node v1 (node (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1))))) (node (node v0 v0) v3)))) (node (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1))))) v4)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := (e3.1).symm
  subst e4
  have e5 := Tr.node.inj e3.2
  exact absurd (congrArg sz e5.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref291 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node (node v0 v0) (node (node (node v1 (node (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1))))) (node (node v0 v0) v3))) (node v1 (node (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1))))) (node (node v0 v0) v3)))) (node (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1))))) v4))) (node (node v1 (node (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1))))) (node (node v0 v0) v3))) (node v1 (node (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1))))) (node (node v0 v0) v3)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := e2.2
  subst e4
  have e5 := Tr.node.inj e1.2
  have e6 := Tr.node.inj e5.1
  exact absurd (congrArg sz e6.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref292 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node (node v0 v0) (node (node (node v1 (node (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1))))) (node (node v0 v0) v3))) (node v1 (node (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1))))) (node (node v0 v0) v3)))) (node (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1))))) v4))) (node (node v1 (node (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1))))) (node (node v0 v0) v3))) (node v1 (node (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1))))) (node (node v0 v0) v3)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := (e2.2).symm
  subst e4
  have e5 := Tr.node.inj e1.2
  have e6 := Tr.node.inj e5.1
  have e7 := Tr.node.inj e6.1
  have e8 := e7.1
  subst e8
  exact absurd (congrArg sz e7.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref293 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1))))) (node v3 v3) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := e2.2
  subst e4
  have e5 := Tr.node.inj e1.2
  have e6 := Tr.node.inj e5.1
  exact absurd (congrArg sz e6.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref294 (v0 v1 v2 v3 : Tr) : ¬ c2 (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1))))) (node v3 v3) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := (e6.1).symm
  subst e7
  exact absurd (congrArg sz e6.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.r _ _)))

theorem ref295 (v0 v1 v2 v3 : Tr) : ¬ c3 (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1))))) (node v3 v3) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref296 (v0 v1 v2 v3 : Tr) : ¬ c4 (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1))))) (node v3 v3) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref297 (v0 v1 v2 v3 : Tr) : ¬ c5 (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1))))) (node v3 v3) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref298 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node (node v0 (node (node (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0)))) (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0))))) (node (node v1 v1) v3))) (node v0 (node (node (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0)))) (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0))))) (node (node v1 v1) v3)))) (node (node (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0)))) (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0))))) (node v4 v4)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := e2.2
  subst e4
  have e5 := Tr.node.inj e1.2
  exact absurd (congrArg sz e5.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref299 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node (node v0 (node (node (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0)))) (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0))))) (node (node v1 v1) v3))) (node v0 (node (node (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0)))) (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0))))) (node (node v1 v1) v3)))) (node (node (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0)))) (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0))))) (node v4 v4)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := Tr.node.inj e6.1
  exact absurd (congrArg sz e7.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref300 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node (node v0 (node (node (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0)))) (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0))))) (node (node v1 v1) v3))) (node v0 (node (node (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0)))) (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0))))) (node (node v1 v1) v3)))) (node (node (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0)))) (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0))))) (node v4 v4)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  exact absurd (congrArg sz e2.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.r _ _))))))

theorem ref301 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node (node v0 (node (node (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0)))) (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0))))) (node (node v1 v1) v3))) (node v0 (node (node (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0)))) (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0))))) (node (node v1 v1) v3)))) (node (node (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0)))) (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0))))) (node v4 v4)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _))))))

theorem ref302 (v0 v1 v2 v3 v4 : Tr) : ¬ c5 (node (node v0 (node (node (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0)))) (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0))))) (node (node v1 v1) v3))) (node v0 (node (node (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0)))) (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0))))) (node (node v1 v1) v3)))) (node (node (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0)))) (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0))))) (node v4 v4)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  exact absurd (congrArg sz e2.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.r _ _))))))

theorem ref303 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node v0 v0) (node (node (node v1 (node (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1))))) (node (node v0 v0) v3))) (node v1 (node (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1))))) (node (node v0 v0) v3)))) (node (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1))))) (node v4 v4))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref304 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node v0 v0) (node (node (node v1 (node (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1))))) (node (node v0 v0) v3))) (node v1 (node (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1))))) (node (node v0 v0) v3)))) (node (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1))))) (node v4 v4))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref305 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node v0 v0) (node (node (node v1 (node (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1))))) (node (node v0 v0) v3))) (node v1 (node (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1))))) (node (node v0 v0) v3)))) (node (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1))))) (node v4 v4))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tr (Psub.tl (Psub.l _ _)))))))

theorem ref306 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node v0 v0) (node (node (node v1 (node (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1))))) (node (node v0 v0) v3))) (node v1 (node (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1))))) (node (node v0 v0) v3)))) (node (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1))))) (node v4 v4))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.r _ _))))))

theorem ref307 (v0 v1 v2 v3 v4 : Tr) : ¬ c5 (node v0 v0) (node (node (node v1 (node (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1))))) (node (node v0 v0) v3))) (node v1 (node (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1))))) (node (node v0 v0) v3)))) (node (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1))))) (node v4 v4))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := (e3.1).symm
  subst e4
  have e5 := Tr.node.inj e3.2
  exact absurd (congrArg sz e5.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref308 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node (node v0 v0) (node (node (node v1 (node (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1))))) (node (node v0 v0) v3))) (node v1 (node (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1))))) (node (node v0 v0) v3)))) (node (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1))))) (node v4 v4)))) (node (node v1 (node (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1))))) (node (node v0 v0) v3))) (node v1 (node (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1))))) (node (node v0 v0) v3)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := e2.2
  subst e4
  have e5 := Tr.node.inj e1.2
  have e6 := Tr.node.inj e5.1
  exact absurd (congrArg sz e6.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref309 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node (node v0 v0) (node (node (node v1 (node (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1))))) (node (node v0 v0) v3))) (node v1 (node (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1))))) (node (node v0 v0) v3)))) (node (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1))))) (node v4 v4)))) (node (node v1 (node (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1))))) (node (node v0 v0) v3))) (node v1 (node (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1))))) (node (node v0 v0) v3)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := (e2.2).symm
  subst e4
  have e5 := Tr.node.inj e1.2
  have e6 := Tr.node.inj e5.1
  have e7 := Tr.node.inj e6.1
  have e8 := e7.1
  subst e8
  exact absurd (congrArg sz e7.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref310 (v0 v1 v2 v3 v4 : Tr) (hn : ¬ c3 (node v2 (node (node (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2)))) (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2))))) (node (node v1 v1) v4))) (node (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2)))) (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2)))))) : ¬ c3 v0 (node (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2)))) (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, ea, eb⟩ := c3_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := e3.1
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := Tr.node.inj e5.1
  have e7 := e6.1
  subst e7
  have e8 := Tr.node.inj e5.2
  have e9 := (e8.1).symm
  subst e9
  have e10 := e8.2
  subst e10
  exact hn (c3_intro p1501 (node v1 (node p1501 p1501)) v1 (node v3 (node p1501 p1501)) v4)

theorem ref311 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node v0 (node (node (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0)))) (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0))))) (node (node v1 v1) v3))) (node v0 (node (node (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0)))) (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0))))) (node (node v1 v1) v3)))) (node (node (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0)))) (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0))))) (node v1 v1)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := e2.2
  subst e4
  have e5 := Tr.node.inj e1.2
  exact absurd (congrArg sz e5.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref312 (v0 v1 v2 v3 : Tr) : ¬ c2 (node (node v0 (node (node (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0)))) (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0))))) (node (node v1 v1) v3))) (node v0 (node (node (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0)))) (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0))))) (node (node v1 v1) v3)))) (node (node (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0)))) (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0))))) (node v1 v1)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := Tr.node.inj e6.1
  exact absurd (congrArg sz e7.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref313 (v0 v1 v2 v3 : Tr) : ¬ c3 (node (node v0 (node (node (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0)))) (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0))))) (node (node v1 v1) v3))) (node v0 (node (node (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0)))) (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0))))) (node (node v1 v1) v3)))) (node (node (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0)))) (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0))))) (node v1 v1)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  exact absurd (congrArg sz e2.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.r _ _))))))

theorem ref314 (v0 v1 v2 v3 : Tr) : ¬ c4 (node (node v0 (node (node (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0)))) (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0))))) (node (node v1 v1) v3))) (node v0 (node (node (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0)))) (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0))))) (node (node v1 v1) v3)))) (node (node (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0)))) (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0))))) (node v1 v1)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _))))))

theorem ref315 (v0 v1 v2 v3 : Tr) : ¬ c5 (node (node v0 (node (node (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0)))) (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0))))) (node (node v1 v1) v3))) (node v0 (node (node (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0)))) (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0))))) (node (node v1 v1) v3)))) (node (node (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0)))) (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0))))) (node v1 v1)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  exact absurd (congrArg sz e2.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.r _ _))))))

theorem ref316 (v0 v1 v2 v3 : Tr) : ¬ c1 (node v0 v0) (node (node (node v1 (node (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1))))) (node (node v0 v0) v3))) (node v1 (node (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1))))) (node (node v0 v0) v3)))) (node (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1))))) (node v0 v0))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref317 (v0 v1 v2 v3 : Tr) : ¬ c2 (node v0 v0) (node (node (node v1 (node (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1))))) (node (node v0 v0) v3))) (node v1 (node (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1))))) (node (node v0 v0) v3)))) (node (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1))))) (node v0 v0))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref318 (v0 v1 v2 v3 : Tr) : ¬ c3 (node v0 v0) (node (node (node v1 (node (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1))))) (node (node v0 v0) v3))) (node v1 (node (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1))))) (node (node v0 v0) v3)))) (node (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1))))) (node v0 v0))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tr (Psub.tl (Psub.l _ _)))))))

theorem ref319 (v0 v1 v2 v3 : Tr) : ¬ c4 (node v0 v0) (node (node (node v1 (node (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1))))) (node (node v0 v0) v3))) (node v1 (node (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1))))) (node (node v0 v0) v3)))) (node (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1))))) (node v0 v0))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.r _ _))))))

theorem ref320 (v0 v1 v2 v3 : Tr) : ¬ c5 (node v0 v0) (node (node (node v1 (node (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1))))) (node (node v0 v0) v3))) (node v1 (node (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1))))) (node (node v0 v0) v3)))) (node (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1))))) (node v0 v0))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := (e3.1).symm
  subst e4
  have e5 := Tr.node.inj e3.2
  exact absurd (congrArg sz e5.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref321 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node v0 v0) (node (node (node v1 (node (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1))))) (node (node v0 v0) v3))) (node v1 (node (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1))))) (node (node v0 v0) v3)))) (node (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1))))) (node v0 v0)))) (node (node v1 (node (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1))))) (node (node v0 v0) v3))) (node v1 (node (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1))))) (node (node v0 v0) v3)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := e2.2
  subst e4
  have e5 := Tr.node.inj e1.2
  have e6 := Tr.node.inj e5.1
  exact absurd (congrArg sz e6.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref322 (v0 v1 v2 v3 : Tr) : ¬ c2 (node (node v0 v0) (node (node (node v1 (node (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1))))) (node (node v0 v0) v3))) (node v1 (node (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1))))) (node (node v0 v0) v3)))) (node (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1))))) (node v0 v0)))) (node (node v1 (node (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1))))) (node (node v0 v0) v3))) (node v1 (node (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1))))) (node (node v0 v0) v3)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := (e2.2).symm
  subst e4
  have e5 := Tr.node.inj e1.2
  have e6 := Tr.node.inj e5.1
  have e7 := Tr.node.inj e6.1
  have e8 := e7.1
  subst e8
  exact absurd (congrArg sz e7.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref323 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1))))) (node (node v3 v3) (node v3 v3)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := e2.2
  subst e4
  have e5 := Tr.node.inj e1.2
  have e6 := Tr.node.inj e5.1
  exact absurd (congrArg sz e6.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref324 (v0 v1 v2 v3 : Tr) : ¬ c2 (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1))))) (node (node v3 v3) (node v3 v3)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := (e6.1).symm
  subst e7
  exact absurd (congrArg sz e6.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.r _ _)))

theorem ref325 (v0 v1 v2 v3 : Tr) : ¬ c3 (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1))))) (node (node v3 v3) (node v3 v3)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref326 (v0 v1 v2 v3 : Tr) : ¬ c4 (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1))))) (node (node v3 v3) (node v3 v3)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref327 (v0 v1 v2 v3 : Tr) : ¬ c5 (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1))))) (node (node v3 v3) (node v3 v3)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref328 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node (node v0 (node (node (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0)))) (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0))))) (node (node v1 v1) v3))) (node v0 (node (node (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0)))) (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0))))) (node (node v1 v1) v3)))) (node (node (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0)))) (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0))))) (node (node v4 v4) (node v4 v4))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := e2.2
  subst e4
  have e5 := Tr.node.inj e1.2
  exact absurd (congrArg sz e5.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref329 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node (node v0 (node (node (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0)))) (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0))))) (node (node v1 v1) v3))) (node v0 (node (node (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0)))) (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0))))) (node (node v1 v1) v3)))) (node (node (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0)))) (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0))))) (node (node v4 v4) (node v4 v4))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := Tr.node.inj e6.1
  exact absurd (congrArg sz e7.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref330 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node (node v0 (node (node (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0)))) (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0))))) (node (node v1 v1) v3))) (node v0 (node (node (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0)))) (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0))))) (node (node v1 v1) v3)))) (node (node (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0)))) (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0))))) (node (node v4 v4) (node v4 v4))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  exact absurd (congrArg sz e2.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.r _ _))))))

theorem ref331 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node (node v0 (node (node (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0)))) (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0))))) (node (node v1 v1) v3))) (node v0 (node (node (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0)))) (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0))))) (node (node v1 v1) v3)))) (node (node (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0)))) (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0))))) (node (node v4 v4) (node v4 v4))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _))))))

theorem ref332 (v0 v1 v2 v3 v4 : Tr) : ¬ c5 (node (node v0 (node (node (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0)))) (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0))))) (node (node v1 v1) v3))) (node v0 (node (node (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0)))) (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0))))) (node (node v1 v1) v3)))) (node (node (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0)))) (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0))))) (node (node v4 v4) (node v4 v4))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  exact absurd (congrArg sz e2.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.r _ _))))))

theorem ref333 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node v0 v0) (node (node (node v1 (node (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1))))) (node (node v0 v0) v3))) (node v1 (node (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1))))) (node (node v0 v0) v3)))) (node (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1))))) (node (node v4 v4) (node v4 v4)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref334 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node v0 v0) (node (node (node v1 (node (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1))))) (node (node v0 v0) v3))) (node v1 (node (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1))))) (node (node v0 v0) v3)))) (node (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1))))) (node (node v4 v4) (node v4 v4)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref335 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node v0 v0) (node (node (node v1 (node (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1))))) (node (node v0 v0) v3))) (node v1 (node (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1))))) (node (node v0 v0) v3)))) (node (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1))))) (node (node v4 v4) (node v4 v4)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tr (Psub.tl (Psub.l _ _)))))))

theorem ref336 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node v0 v0) (node (node (node v1 (node (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1))))) (node (node v0 v0) v3))) (node v1 (node (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1))))) (node (node v0 v0) v3)))) (node (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1))))) (node (node v4 v4) (node v4 v4)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.r _ _))))))

theorem ref337 (v0 v1 v2 v3 v4 : Tr) : ¬ c5 (node v0 v0) (node (node (node v1 (node (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1))))) (node (node v0 v0) v3))) (node v1 (node (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1))))) (node (node v0 v0) v3)))) (node (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1))))) (node (node v4 v4) (node v4 v4)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := (e3.1).symm
  subst e4
  have e5 := Tr.node.inj e3.2
  exact absurd (congrArg sz e5.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref338 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node (node v0 v0) (node (node (node v1 (node (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1))))) (node (node v0 v0) v3))) (node v1 (node (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1))))) (node (node v0 v0) v3)))) (node (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1))))) (node (node v4 v4) (node v4 v4))))) (node (node v1 (node (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1))))) (node (node v0 v0) v3))) (node v1 (node (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1))))) (node (node v0 v0) v3)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := e2.2
  subst e4
  have e5 := Tr.node.inj e1.2
  have e6 := Tr.node.inj e5.1
  exact absurd (congrArg sz e6.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref339 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node (node v0 v0) (node (node (node v1 (node (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1))))) (node (node v0 v0) v3))) (node v1 (node (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1))))) (node (node v0 v0) v3)))) (node (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1))))) (node (node v4 v4) (node v4 v4))))) (node (node v1 (node (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1))))) (node (node v0 v0) v3))) (node v1 (node (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1))))) (node (node v0 v0) v3)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := (e2.2).symm
  subst e4
  have e5 := Tr.node.inj e1.2
  have e6 := Tr.node.inj e5.1
  have e7 := Tr.node.inj e6.1
  have e8 := e7.1
  subst e8
  exact absurd (congrArg sz e7.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref340 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1))))) (node v3 (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := e2.2
  subst e4
  have e5 := Tr.node.inj e1.2
  have e6 := Tr.node.inj e5.1
  exact absurd (congrArg sz e6.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref341 (v0 v1 v2 v3 : Tr) : ¬ c2 (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1))))) (node v3 (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := (e6.1).symm
  subst e7
  exact absurd (congrArg sz e6.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.r _ _)))

theorem ref342 (v0 v1 v2 v3 : Tr) : ¬ c3 (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1))))) (node v3 (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref343 (v0 v1 v2 v3 : Tr) : ¬ c4 (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1))))) (node v3 (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref344 (v0 v1 v2 v3 : Tr) : ¬ c5 (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1))))) (node v3 (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref345 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node (node v0 (node (node (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0)))) (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0))))) (node (node v1 v1) v3))) (node v0 (node (node (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0)))) (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0))))) (node (node v1 v1) v3)))) (node (node (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0)))) (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0))))) (node v4 (node (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0)))) (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := e2.2
  subst e4
  have e5 := Tr.node.inj e1.2
  exact absurd (congrArg sz e5.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref346 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node (node v0 (node (node (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0)))) (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0))))) (node (node v1 v1) v3))) (node v0 (node (node (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0)))) (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0))))) (node (node v1 v1) v3)))) (node (node (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0)))) (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0))))) (node v4 (node (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0)))) (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := Tr.node.inj e6.1
  exact absurd (congrArg sz e7.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref347 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node (node v0 (node (node (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0)))) (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0))))) (node (node v1 v1) v3))) (node v0 (node (node (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0)))) (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0))))) (node (node v1 v1) v3)))) (node (node (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0)))) (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0))))) (node v4 (node (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0)))) (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  exact absurd (congrArg sz e2.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.r _ _))))))

theorem ref348 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node (node v0 (node (node (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0)))) (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0))))) (node (node v1 v1) v3))) (node v0 (node (node (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0)))) (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0))))) (node (node v1 v1) v3)))) (node (node (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0)))) (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0))))) (node v4 (node (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0)))) (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _))))))

theorem ref349 (v0 v1 v2 v3 v4 : Tr) : ¬ c5 (node (node v0 (node (node (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0)))) (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0))))) (node (node v1 v1) v3))) (node v0 (node (node (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0)))) (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0))))) (node (node v1 v1) v3)))) (node (node (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0)))) (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0))))) (node v4 (node (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0)))) (node (node v1 v0) (node (node v1 v1) (node v0 (node v2 v0))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  exact absurd (congrArg sz e2.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.r _ _))))))

theorem ref350 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node v0 v0) (node (node (node v1 (node (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1))))) (node (node v0 v0) v3))) (node v1 (node (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1))))) (node (node v0 v0) v3)))) (node (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1))))) (node v4 (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref351 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node v0 v0) (node (node (node v1 (node (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1))))) (node (node v0 v0) v3))) (node v1 (node (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1))))) (node (node v0 v0) v3)))) (node (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1))))) (node v4 (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref352 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node v0 v0) (node (node (node v1 (node (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1))))) (node (node v0 v0) v3))) (node v1 (node (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1))))) (node (node v0 v0) v3)))) (node (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1))))) (node v4 (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tr (Psub.tl (Psub.l _ _)))))))

theorem ref353 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node v0 v0) (node (node (node v1 (node (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1))))) (node (node v0 v0) v3))) (node v1 (node (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1))))) (node (node v0 v0) v3)))) (node (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1))))) (node v4 (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.r _ _))))))

theorem ref354 (v0 v1 v2 v3 v4 : Tr) : ¬ c5 (node v0 v0) (node (node (node v1 (node (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1))))) (node (node v0 v0) v3))) (node v1 (node (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1))))) (node (node v0 v0) v3)))) (node (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1))))) (node v4 (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := (e3.1).symm
  subst e4
  have e5 := Tr.node.inj e3.2
  exact absurd (congrArg sz e5.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref355 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node (node v0 v0) (node (node (node v1 (node (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1))))) (node (node v0 v0) v3))) (node v1 (node (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1))))) (node (node v0 v0) v3)))) (node (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1))))) (node v4 (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1))))))))) (node (node v1 (node (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1))))) (node (node v0 v0) v3))) (node v1 (node (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1))))) (node (node v0 v0) v3)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := e2.2
  subst e4
  have e5 := Tr.node.inj e1.2
  have e6 := Tr.node.inj e5.1
  exact absurd (congrArg sz e6.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref356 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node (node v0 v0) (node (node (node v1 (node (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1))))) (node (node v0 v0) v3))) (node v1 (node (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1))))) (node (node v0 v0) v3)))) (node (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1))))) (node v4 (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1))))))))) (node (node v1 (node (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1))))) (node (node v0 v0) v3))) (node v1 (node (node (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1)))) (node (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1))))) (node (node v0 v0) v3)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := (e2.2).symm
  subst e4
  have e5 := Tr.node.inj e1.2
  have e6 := Tr.node.inj e5.1
  have e7 := Tr.node.inj e6.1
  have e8 := e7.1
  subst e8
  exact absurd (congrArg sz e7.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref357 (v0 v1 v2 : Tr) : ¬ c1 (node (node v0 v0) (node (node v1 v1) (node (node (node v0 v0) (node v0 v0)) v2))) (node (node v0 v0) (node (node v1 v1) (node (node (node v0 v0) (node v0 v0)) v2))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := e2.2
  subst e4
  have e5 := Tr.node.inj e1.2
  have e6 := Tr.node.inj e5.1
  have e7 := (e6.1).symm
  subst e7
  have e8 := Tr.node.inj e5.2
  exact absurd (congrArg sz e8.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref358 (v0 v1 v2 : Tr) : ¬ c2 (node (node v0 v0) (node (node v1 v1) (node (node (node v0 v0) (node v0 v0)) v2))) (node (node v0 v0) (node (node v1 v1) (node (node (node v0 v0) (node v0 v0)) v2))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := (e2.2).symm
  subst e4
  have e5 := Tr.node.inj e1.2
  have e6 := Tr.node.inj e5.1
  have e7 := (e6.1).symm
  subst e7
  have e8 := Tr.node.inj e5.2
  have e9 := Tr.node.inj e8.1
  exact absurd (congrArg sz e9.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref359 (v0 v1 v2 : Tr) : ¬ c3 (node (node v0 v0) (node (node v1 v1) (node (node (node v0 v0) (node v0 v0)) v2))) (node (node v0 v0) (node (node v1 v1) (node (node (node v0 v0) (node v0 v0)) v2))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e1.2
  have e5 := Tr.node.inj e4.1
  have e6 := (e5.1).symm
  subst e6
  have e7 := Tr.node.inj e4.2
  have e8 := Tr.node.inj e7.1
  have e9 := e8.1
  subst e9
  have e10 := e7.2
  subst e10
  have e11 := Tr.node.inj eb
  have e12 := Tr.node.inj e11.1
  have e13 := e12.1
  subst e13
  exact absurd (congrArg sz e12.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref360 (v0 v1 v2 : Tr) : ¬ c4 (node (node v0 v0) (node (node v1 v1) (node (node (node v0 v0) (node v0 v0)) v2))) (node (node v0 v0) (node (node v1 v1) (node (node (node v0 v0) (node v0 v0)) v2))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  have e5 := (e4.1).symm
  subst e5
  have e6 := Tr.node.inj e3.2
  have e7 := Tr.node.inj e6.1
  have e8 := e7.1
  subst e8
  have e9 := e6.2
  subst e9
  have e10 := Tr.node.inj eb
  have e11 := Tr.node.inj e10.1
  exact absurd (congrArg sz e11.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref361 (v0 v1 v2 : Tr) : ¬ c5 (node (node v0 v0) (node (node v1 v1) (node (node (node v0 v0) (node v0 v0)) v2))) (node (node v0 v0) (node (node v1 v1) (node (node (node v0 v0) (node v0 v0)) v2))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e1.2
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  have e7 := Tr.node.inj e4.2
  have e8 := e7.2
  subst e8
  have e9 := Tr.node.inj eb
  have e10 := e9.1
  subst e10
  have e11 := Tr.node.inj e9.2
  exact absurd (congrArg sz e11.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref362 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node (node v0 v0) (node (node v1 v1) (node (node (node v0 v0) (node v0 v0)) v2))) (node (node v0 v0) (node (node v1 v1) (node (node (node v0 v0) (node v0 v0)) v2)))) (node (node v1 v1) v3) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := e2.2
  subst e4
  have e5 := Tr.node.inj e1.2
  have e6 := Tr.node.inj e5.1
  exact absurd (congrArg sz e6.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref363 (v0 v1 v2 v3 : Tr) : ¬ c2 (node (node (node v0 v0) (node (node v1 v1) (node (node (node v0 v0) (node v0 v0)) v2))) (node (node v0 v0) (node (node v1 v1) (node (node (node v0 v0) (node v0 v0)) v2)))) (node (node v1 v1) v3) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := e6.1
  subst e7
  have e8 := (e6.2).symm
  subst e8
  have e9 := Tr.node.inj e1.2
  have e10 := Tr.node.inj e9.1
  exact absurd (congrArg sz e10.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref364 (v0 v1 v2 v3 : Tr) : ¬ c3 (node (node (node v0 v0) (node (node v1 v1) (node (node (node v0 v0) (node v0 v0)) v2))) (node (node v0 v0) (node (node v1 v1) (node (node (node v0 v0) (node v0 v0)) v2)))) (node (node v1 v1) v3) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  exact absurd (congrArg sz e6.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref365 (v0 v1 v2 v3 : Tr) : ¬ c4 (node (node (node v0 v0) (node (node v1 v1) (node (node (node v0 v0) (node v0 v0)) v2))) (node (node v0 v0) (node (node v1 v1) (node (node (node v0 v0) (node v0 v0)) v2)))) (node (node v1 v1) v3) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref366 (v0 v1 v2 v3 : Tr) : ¬ c5 (node (node (node v0 v0) (node (node v1 v1) (node (node (node v0 v0) (node v0 v0)) v2))) (node (node v0 v0) (node (node v1 v1) (node (node (node v0 v0) (node v0 v0)) v2)))) (node (node v1 v1) v3) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  exact absurd (congrArg sz e6.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref367 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) (node (node v1 v1) (node (node (node v0 v0) (node v0 v0)) v2))) (node (node v0 v0) (node (node v1 v1) (node (node (node v0 v0) (node v0 v0)) v2)))) (node (node v1 v1) v3)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := e2.2
  subst e4
  have e5 := Tr.node.inj e1.2
  exact absurd (congrArg sz e5.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref368 (v0 v1 v2 v3 : Tr) : ¬ c2 (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) (node (node v1 v1) (node (node (node v0 v0) (node v0 v0)) v2))) (node (node v0 v0) (node (node v1 v1) (node (node (node v0 v0) (node v0 v0)) v2)))) (node (node v1 v1) v3)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := (e2.2).symm
  subst e4
  have e5 := Tr.node.inj e1.2
  have e6 := Tr.node.inj e5.1
  exact absurd (congrArg sz e6.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref369 (v0 v1 v2 v3 : Tr) : ¬ c3 (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) (node (node v1 v1) (node (node (node v0 v0) (node v0 v0)) v2))) (node (node v0 v0) (node (node v1 v1) (node (node (node v0 v0) (node v0 v0)) v2)))) (node (node v1 v1) v3)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e1.2
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tr (Psub.tl (Psub.l _ _)))))))

theorem ref370 (v0 v1 v2 v3 : Tr) : ¬ c4 (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) (node (node v1 v1) (node (node (node v0 v0) (node v0 v0)) v2))) (node (node v0 v0) (node (node v1 v1) (node (node (node v0 v0) (node v0 v0)) v2)))) (node (node v1 v1) v3)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _))))))

theorem ref371 (v0 v1 v2 v3 : Tr) : ¬ c5 (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) (node (node v1 v1) (node (node (node v0 v0) (node v0 v0)) v2))) (node (node v0 v0) (node (node v1 v1) (node (node (node v0 v0) (node v0 v0)) v2)))) (node (node v1 v1) v3)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e1.2
  have e5 := (e4.1).symm
  subst e5
  have e6 := Tr.node.inj e4.2
  exact absurd (congrArg sz e6.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref372 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) (node (node v1 v1) (node (node (node v0 v0) (node v0 v0)) v2))) (node (node v0 v0) (node (node v1 v1) (node (node (node v0 v0) (node v0 v0)) v2)))) (node (node v1 v1) v3))) (node (node (node v0 v0) (node (node v1 v1) (node (node (node v0 v0) (node v0 v0)) v2))) (node (node v0 v0) (node (node v1 v1) (node (node (node v0 v0) (node v0 v0)) v2)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := e2.2
  subst e4
  have e5 := Tr.node.inj e1.2
  have e6 := Tr.node.inj e5.1
  have e7 := Tr.node.inj e6.1
  exact absurd (congrArg sz e7.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref373 (v0 v1 v2 v3 : Tr) : ¬ c2 (node (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) (node (node v1 v1) (node (node (node v0 v0) (node v0 v0)) v2))) (node (node v0 v0) (node (node v1 v1) (node (node (node v0 v0) (node v0 v0)) v2)))) (node (node v1 v1) v3))) (node (node (node v0 v0) (node (node v1 v1) (node (node (node v0 v0) (node v0 v0)) v2))) (node (node v0 v0) (node (node v1 v1) (node (node (node v0 v0) (node v0 v0)) v2)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e1.2
  have e7 := Tr.node.inj e6.1
  have e8 := Tr.node.inj e7.1
  exact absurd (congrArg sz e8.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref374 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node (node v0 v0) (node (node v1 v1) (node (node (node v0 v0) (node v0 v0)) v2))) (node (node v0 v0) (node (node v1 v1) (node (node (node v0 v0) (node v0 v0)) v2)))) (node (node v1 v1) (node v3 v3)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := e2.2
  subst e4
  have e5 := Tr.node.inj e1.2
  have e6 := Tr.node.inj e5.1
  exact absurd (congrArg sz e6.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref375 (v0 v1 v2 v3 : Tr) : ¬ c2 (node (node (node v0 v0) (node (node v1 v1) (node (node (node v0 v0) (node v0 v0)) v2))) (node (node v0 v0) (node (node v1 v1) (node (node (node v0 v0) (node v0 v0)) v2)))) (node (node v1 v1) (node v3 v3)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := e6.1
  subst e7
  have e8 := (e6.2).symm
  subst e8
  have e9 := Tr.node.inj e1.2
  have e10 := Tr.node.inj e9.1
  exact absurd (congrArg sz e10.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref376 (v0 v1 v2 v3 : Tr) : ¬ c3 (node (node (node v0 v0) (node (node v1 v1) (node (node (node v0 v0) (node v0 v0)) v2))) (node (node v0 v0) (node (node v1 v1) (node (node (node v0 v0) (node v0 v0)) v2)))) (node (node v1 v1) (node v3 v3)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  exact absurd (congrArg sz e6.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref377 (v0 v1 v2 v3 : Tr) : ¬ c4 (node (node (node v0 v0) (node (node v1 v1) (node (node (node v0 v0) (node v0 v0)) v2))) (node (node v0 v0) (node (node v1 v1) (node (node (node v0 v0) (node v0 v0)) v2)))) (node (node v1 v1) (node v3 v3)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref378 (v0 v1 v2 v3 : Tr) : ¬ c5 (node (node (node v0 v0) (node (node v1 v1) (node (node (node v0 v0) (node v0 v0)) v2))) (node (node v0 v0) (node (node v1 v1) (node (node (node v0 v0) (node v0 v0)) v2)))) (node (node v1 v1) (node v3 v3)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  exact absurd (congrArg sz e6.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref379 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) (node (node v1 v1) (node (node (node v0 v0) (node v0 v0)) v2))) (node (node v0 v0) (node (node v1 v1) (node (node (node v0 v0) (node v0 v0)) v2)))) (node (node v1 v1) (node v3 v3))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := e2.2
  subst e4
  have e5 := Tr.node.inj e1.2
  exact absurd (congrArg sz e5.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref380 (v0 v1 v2 v3 : Tr) : ¬ c2 (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) (node (node v1 v1) (node (node (node v0 v0) (node v0 v0)) v2))) (node (node v0 v0) (node (node v1 v1) (node (node (node v0 v0) (node v0 v0)) v2)))) (node (node v1 v1) (node v3 v3))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := (e2.2).symm
  subst e4
  have e5 := Tr.node.inj e1.2
  have e6 := Tr.node.inj e5.1
  exact absurd (congrArg sz e6.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref381 (v0 v1 v2 v3 : Tr) : ¬ c3 (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) (node (node v1 v1) (node (node (node v0 v0) (node v0 v0)) v2))) (node (node v0 v0) (node (node v1 v1) (node (node (node v0 v0) (node v0 v0)) v2)))) (node (node v1 v1) (node v3 v3))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e1.2
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tr (Psub.tl (Psub.l _ _)))))))

theorem ref382 (v0 v1 v2 v3 : Tr) : ¬ c4 (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) (node (node v1 v1) (node (node (node v0 v0) (node v0 v0)) v2))) (node (node v0 v0) (node (node v1 v1) (node (node (node v0 v0) (node v0 v0)) v2)))) (node (node v1 v1) (node v3 v3))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _))))))

theorem ref383 (v0 v1 v2 v3 : Tr) : ¬ c5 (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) (node (node v1 v1) (node (node (node v0 v0) (node v0 v0)) v2))) (node (node v0 v0) (node (node v1 v1) (node (node (node v0 v0) (node v0 v0)) v2)))) (node (node v1 v1) (node v3 v3))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e1.2
  have e5 := (e4.1).symm
  subst e5
  have e6 := Tr.node.inj e4.2
  exact absurd (congrArg sz e6.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref384 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) (node (node v1 v1) (node (node (node v0 v0) (node v0 v0)) v2))) (node (node v0 v0) (node (node v1 v1) (node (node (node v0 v0) (node v0 v0)) v2)))) (node (node v1 v1) (node v3 v3)))) (node (node (node v0 v0) (node (node v1 v1) (node (node (node v0 v0) (node v0 v0)) v2))) (node (node v0 v0) (node (node v1 v1) (node (node (node v0 v0) (node v0 v0)) v2)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := e2.2
  subst e4
  have e5 := Tr.node.inj e1.2
  have e6 := Tr.node.inj e5.1
  have e7 := Tr.node.inj e6.1
  exact absurd (congrArg sz e7.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref385 (v0 v1 v2 v3 : Tr) : ¬ c2 (node (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) (node (node v1 v1) (node (node (node v0 v0) (node v0 v0)) v2))) (node (node v0 v0) (node (node v1 v1) (node (node (node v0 v0) (node v0 v0)) v2)))) (node (node v1 v1) (node v3 v3)))) (node (node (node v0 v0) (node (node v1 v1) (node (node (node v0 v0) (node v0 v0)) v2))) (node (node v0 v0) (node (node v1 v1) (node (node (node v0 v0) (node v0 v0)) v2)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e1.2
  have e7 := Tr.node.inj e6.1
  have e8 := Tr.node.inj e7.1
  exact absurd (congrArg sz e8.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref386 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 (node (node (node v0 v0) (node (node (node v1 (node (node v2 v2) (node (node v3 v3) v4))) (node v1 (node (node v2 v2) (node (node v3 v3) v4)))) (node (node (node v0 v0) (node v0 v0)) v5))) (node (node v0 v0) (node (node (node v1 (node (node v2 v2) (node (node v3 v3) v4))) (node v1 (node (node v2 v2) (node (node v3 v3) v4)))) (node (node (node v0 v0) (node v0 v0)) v5)))) (node (node (node v1 (node (node v2 v2) (node (node v3 v3) v4))) (node v1 (node (node v2 v2) (node (node v3 v3) v4)))) (node v2 v2)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := e2.2
  subst e4
  have e5 := Tr.node.inj e1.2
  have e6 := Tr.node.inj e5.1
  exact absurd (congrArg sz e6.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref387 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 (node (node (node v0 v0) (node (node (node v1 (node (node v2 v2) (node (node v3 v3) v4))) (node v1 (node (node v2 v2) (node (node v3 v3) v4)))) (node (node (node v0 v0) (node v0 v0)) v5))) (node (node v0 v0) (node (node (node v1 (node (node v2 v2) (node (node v3 v3) v4))) (node v1 (node (node v2 v2) (node (node v3 v3) v4)))) (node (node (node v0 v0) (node v0 v0)) v5)))) (node (node (node v1 (node (node v2 v2) (node (node v3 v3) v4))) (node v1 (node (node v2 v2) (node (node v3 v3) v4)))) (node v2 v2)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := Tr.node.inj e6.1
  have e8 := e7.1
  subst e8
  have e9 := Tr.node.inj e7.2
  have e10 := (e9.1).symm
  subst e10
  have e11 := Tr.node.inj e9.2
  have e12 := (e11.1).symm
  subst e12
  have e13 := e11.2
  subst e13
  have e14 := (e6.2).symm
  subst e14
  have e15 := Tr.node.inj e1.2
  have e16 := Tr.node.inj e15.1
  have e17 := Tr.node.inj e16.1
  have e18 := Tr.node.inj e17.1
  exact absurd (congrArg sz e18.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref388 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c3 (node (node (node v0 v0) (node (node (node v1 (node (node v2 v2) (node (node v3 v3) v4))) (node v1 (node (node v2 v2) (node (node v3 v3) v4)))) (node (node (node v0 v0) (node v0 v0)) v5))) (node (node v0 v0) (node (node (node v1 (node (node v2 v2) (node (node v3 v3) v4))) (node v1 (node (node v2 v2) (node (node v3 v3) v4)))) (node (node (node v0 v0) (node v0 v0)) v5)))) (node (node (node v1 (node (node v2 v2) (node (node v3 v3) v4))) (node v1 (node (node v2 v2) (node (node v3 v3) v4)))) (node v2 v2)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := Tr.node.inj e6.1
  exact absurd (congrArg sz e7.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref389 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c4 (node (node (node v0 v0) (node (node (node v1 (node (node v2 v2) (node (node v3 v3) v4))) (node v1 (node (node v2 v2) (node (node v3 v3) v4)))) (node (node (node v0 v0) (node v0 v0)) v5))) (node (node v0 v0) (node (node (node v1 (node (node v2 v2) (node (node v3 v3) v4))) (node v1 (node (node v2 v2) (node (node v3 v3) v4)))) (node (node (node v0 v0) (node v0 v0)) v5)))) (node (node (node v1 (node (node v2 v2) (node (node v3 v3) v4))) (node v1 (node (node v2 v2) (node (node v3 v3) v4)))) (node v2 v2)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref390 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c5 (node (node (node v0 v0) (node (node (node v1 (node (node v2 v2) (node (node v3 v3) v4))) (node v1 (node (node v2 v2) (node (node v3 v3) v4)))) (node (node (node v0 v0) (node v0 v0)) v5))) (node (node v0 v0) (node (node (node v1 (node (node v2 v2) (node (node v3 v3) v4))) (node v1 (node (node v2 v2) (node (node v3 v3) v4)))) (node (node (node v0 v0) (node v0 v0)) v5)))) (node (node (node v1 (node (node v2 v2) (node (node v3 v3) v4))) (node v1 (node (node v2 v2) (node (node v3 v3) v4)))) (node v2 v2)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := Tr.node.inj e6.1
  exact absurd (congrArg sz e7.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref391 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) (node (node (node v1 (node (node v2 v2) (node (node v3 v3) v4))) (node v1 (node (node v2 v2) (node (node v3 v3) v4)))) (node (node (node v0 v0) (node v0 v0)) v5))) (node (node v0 v0) (node (node (node v1 (node (node v2 v2) (node (node v3 v3) v4))) (node v1 (node (node v2 v2) (node (node v3 v3) v4)))) (node (node (node v0 v0) (node v0 v0)) v5)))) (node (node (node v1 (node (node v2 v2) (node (node v3 v3) v4))) (node v1 (node (node v2 v2) (node (node v3 v3) v4)))) (node v2 v2))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := e2.2
  subst e4
  have e5 := Tr.node.inj e1.2
  exact absurd (congrArg sz e5.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref392 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) (node (node (node v1 (node (node v2 v2) (node (node v3 v3) v4))) (node v1 (node (node v2 v2) (node (node v3 v3) v4)))) (node (node (node v0 v0) (node v0 v0)) v5))) (node (node v0 v0) (node (node (node v1 (node (node v2 v2) (node (node v3 v3) v4))) (node v1 (node (node v2 v2) (node (node v3 v3) v4)))) (node (node (node v0 v0) (node v0 v0)) v5)))) (node (node (node v1 (node (node v2 v2) (node (node v3 v3) v4))) (node v1 (node (node v2 v2) (node (node v3 v3) v4)))) (node v2 v2))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := (e2.2).symm
  subst e4
  have e5 := Tr.node.inj e1.2
  have e6 := Tr.node.inj e5.1
  exact absurd (congrArg sz e6.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref393 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c3 (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) (node (node (node v1 (node (node v2 v2) (node (node v3 v3) v4))) (node v1 (node (node v2 v2) (node (node v3 v3) v4)))) (node (node (node v0 v0) (node v0 v0)) v5))) (node (node v0 v0) (node (node (node v1 (node (node v2 v2) (node (node v3 v3) v4))) (node v1 (node (node v2 v2) (node (node v3 v3) v4)))) (node (node (node v0 v0) (node v0 v0)) v5)))) (node (node (node v1 (node (node v2 v2) (node (node v3 v3) v4))) (node v1 (node (node v2 v2) (node (node v3 v3) v4)))) (node v2 v2))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e1.2
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tr (Psub.tl (Psub.l _ _)))))))

theorem ref394 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c4 (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) (node (node (node v1 (node (node v2 v2) (node (node v3 v3) v4))) (node v1 (node (node v2 v2) (node (node v3 v3) v4)))) (node (node (node v0 v0) (node v0 v0)) v5))) (node (node v0 v0) (node (node (node v1 (node (node v2 v2) (node (node v3 v3) v4))) (node v1 (node (node v2 v2) (node (node v3 v3) v4)))) (node (node (node v0 v0) (node v0 v0)) v5)))) (node (node (node v1 (node (node v2 v2) (node (node v3 v3) v4))) (node v1 (node (node v2 v2) (node (node v3 v3) v4)))) (node v2 v2))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _))))))

theorem ref395 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c5 (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) (node (node (node v1 (node (node v2 v2) (node (node v3 v3) v4))) (node v1 (node (node v2 v2) (node (node v3 v3) v4)))) (node (node (node v0 v0) (node v0 v0)) v5))) (node (node v0 v0) (node (node (node v1 (node (node v2 v2) (node (node v3 v3) v4))) (node v1 (node (node v2 v2) (node (node v3 v3) v4)))) (node (node (node v0 v0) (node v0 v0)) v5)))) (node (node (node v1 (node (node v2 v2) (node (node v3 v3) v4))) (node v1 (node (node v2 v2) (node (node v3 v3) v4)))) (node v2 v2))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e1.2
  have e5 := (e4.1).symm
  subst e5
  have e6 := Tr.node.inj e4.2
  exact absurd (congrArg sz e6.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref396 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 (node (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) (node (node (node v1 (node (node v2 v2) (node (node v3 v3) v4))) (node v1 (node (node v2 v2) (node (node v3 v3) v4)))) (node (node (node v0 v0) (node v0 v0)) v5))) (node (node v0 v0) (node (node (node v1 (node (node v2 v2) (node (node v3 v3) v4))) (node v1 (node (node v2 v2) (node (node v3 v3) v4)))) (node (node (node v0 v0) (node v0 v0)) v5)))) (node (node (node v1 (node (node v2 v2) (node (node v3 v3) v4))) (node v1 (node (node v2 v2) (node (node v3 v3) v4)))) (node v2 v2)))) (node (node (node v0 v0) (node (node (node v1 (node (node v2 v2) (node (node v3 v3) v4))) (node v1 (node (node v2 v2) (node (node v3 v3) v4)))) (node (node (node v0 v0) (node v0 v0)) v5))) (node (node v0 v0) (node (node (node v1 (node (node v2 v2) (node (node v3 v3) v4))) (node v1 (node (node v2 v2) (node (node v3 v3) v4)))) (node (node (node v0 v0) (node v0 v0)) v5)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := e2.2
  subst e4
  have e5 := Tr.node.inj e1.2
  have e6 := Tr.node.inj e5.1
  have e7 := Tr.node.inj e6.1
  exact absurd (congrArg sz e7.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref397 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 (node (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) (node (node (node v1 (node (node v2 v2) (node (node v3 v3) v4))) (node v1 (node (node v2 v2) (node (node v3 v3) v4)))) (node (node (node v0 v0) (node v0 v0)) v5))) (node (node v0 v0) (node (node (node v1 (node (node v2 v2) (node (node v3 v3) v4))) (node v1 (node (node v2 v2) (node (node v3 v3) v4)))) (node (node (node v0 v0) (node v0 v0)) v5)))) (node (node (node v1 (node (node v2 v2) (node (node v3 v3) v4))) (node v1 (node (node v2 v2) (node (node v3 v3) v4)))) (node v2 v2)))) (node (node (node v0 v0) (node (node (node v1 (node (node v2 v2) (node (node v3 v3) v4))) (node v1 (node (node v2 v2) (node (node v3 v3) v4)))) (node (node (node v0 v0) (node v0 v0)) v5))) (node (node v0 v0) (node (node (node v1 (node (node v2 v2) (node (node v3 v3) v4))) (node v1 (node (node v2 v2) (node (node v3 v3) v4)))) (node (node (node v0 v0) (node v0 v0)) v5)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e1.2
  have e7 := Tr.node.inj e6.1
  have e8 := Tr.node.inj e7.1
  exact absurd (congrArg sz e8.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref398 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node (node (node v0 v0) (node (node (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2)))) (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2))))) (node (node (node v0 v0) (node v0 v0)) v4))) (node (node v0 v0) (node (node (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2)))) (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2))))) (node (node (node v0 v0) (node v0 v0)) v4)))) (node (node (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2)))) (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2))))) (node v1 v1)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := e2.2
  subst e4
  have e5 := Tr.node.inj e1.2
  have e6 := Tr.node.inj e5.1
  exact absurd (congrArg sz e6.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref399 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node (node (node v0 v0) (node (node (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2)))) (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2))))) (node (node (node v0 v0) (node v0 v0)) v4))) (node (node v0 v0) (node (node (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2)))) (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2))))) (node (node (node v0 v0) (node v0 v0)) v4)))) (node (node (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2)))) (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2))))) (node v1 v1)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := Tr.node.inj e6.1
  have e8 := Tr.node.inj e7.1
  have e9 := e8.1
  subst e9
  have e10 := e8.2
  subst e10
  have e11 := Tr.node.inj e7.2
  exact absurd (congrArg sz e11.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref400 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node (node (node v0 v0) (node (node (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2)))) (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2))))) (node (node (node v0 v0) (node v0 v0)) v4))) (node (node v0 v0) (node (node (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2)))) (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2))))) (node (node (node v0 v0) (node v0 v0)) v4)))) (node (node (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2)))) (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2))))) (node v1 v1)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := Tr.node.inj e6.1
  have e8 := Tr.node.inj e7.1
  exact absurd (congrArg sz e8.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref401 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node (node (node v0 v0) (node (node (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2)))) (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2))))) (node (node (node v0 v0) (node v0 v0)) v4))) (node (node v0 v0) (node (node (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2)))) (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2))))) (node (node (node v0 v0) (node v0 v0)) v4)))) (node (node (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2)))) (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2))))) (node v1 v1)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref402 (v0 v1 v2 v3 v4 : Tr) : ¬ c5 (node (node (node v0 v0) (node (node (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2)))) (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2))))) (node (node (node v0 v0) (node v0 v0)) v4))) (node (node v0 v0) (node (node (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2)))) (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2))))) (node (node (node v0 v0) (node v0 v0)) v4)))) (node (node (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2)))) (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2))))) (node v1 v1)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := Tr.node.inj e6.1
  have e8 := Tr.node.inj e7.1
  exact absurd (congrArg sz e8.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref403 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) (node (node (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2)))) (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2))))) (node (node (node v0 v0) (node v0 v0)) v4))) (node (node v0 v0) (node (node (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2)))) (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2))))) (node (node (node v0 v0) (node v0 v0)) v4)))) (node (node (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2)))) (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2))))) (node v1 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := e2.2
  subst e4
  have e5 := Tr.node.inj e1.2
  exact absurd (congrArg sz e5.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref404 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) (node (node (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2)))) (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2))))) (node (node (node v0 v0) (node v0 v0)) v4))) (node (node v0 v0) (node (node (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2)))) (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2))))) (node (node (node v0 v0) (node v0 v0)) v4)))) (node (node (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2)))) (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2))))) (node v1 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := (e2.2).symm
  subst e4
  have e5 := Tr.node.inj e1.2
  have e6 := Tr.node.inj e5.1
  exact absurd (congrArg sz e6.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref405 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) (node (node (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2)))) (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2))))) (node (node (node v0 v0) (node v0 v0)) v4))) (node (node v0 v0) (node (node (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2)))) (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2))))) (node (node (node v0 v0) (node v0 v0)) v4)))) (node (node (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2)))) (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2))))) (node v1 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e1.2
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tr (Psub.tl (Psub.l _ _)))))))

theorem ref406 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) (node (node (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2)))) (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2))))) (node (node (node v0 v0) (node v0 v0)) v4))) (node (node v0 v0) (node (node (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2)))) (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2))))) (node (node (node v0 v0) (node v0 v0)) v4)))) (node (node (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2)))) (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2))))) (node v1 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _))))))

theorem ref407 (v0 v1 v2 v3 v4 : Tr) : ¬ c5 (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) (node (node (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2)))) (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2))))) (node (node (node v0 v0) (node v0 v0)) v4))) (node (node v0 v0) (node (node (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2)))) (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2))))) (node (node (node v0 v0) (node v0 v0)) v4)))) (node (node (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2)))) (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2))))) (node v1 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e1.2
  have e5 := (e4.1).symm
  subst e5
  have e6 := Tr.node.inj e4.2
  exact absurd (congrArg sz e6.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref408 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) (node (node (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2)))) (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2))))) (node (node (node v0 v0) (node v0 v0)) v4))) (node (node v0 v0) (node (node (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2)))) (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2))))) (node (node (node v0 v0) (node v0 v0)) v4)))) (node (node (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2)))) (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2))))) (node v1 v1)))) (node (node (node v0 v0) (node (node (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2)))) (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2))))) (node (node (node v0 v0) (node v0 v0)) v4))) (node (node v0 v0) (node (node (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2)))) (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2))))) (node (node (node v0 v0) (node v0 v0)) v4)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := e2.2
  subst e4
  have e5 := Tr.node.inj e1.2
  have e6 := Tr.node.inj e5.1
  have e7 := Tr.node.inj e6.1
  exact absurd (congrArg sz e7.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref409 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) (node (node (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2)))) (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2))))) (node (node (node v0 v0) (node v0 v0)) v4))) (node (node v0 v0) (node (node (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2)))) (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2))))) (node (node (node v0 v0) (node v0 v0)) v4)))) (node (node (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2)))) (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2))))) (node v1 v1)))) (node (node (node v0 v0) (node (node (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2)))) (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2))))) (node (node (node v0 v0) (node v0 v0)) v4))) (node (node v0 v0) (node (node (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2)))) (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2))))) (node (node (node v0 v0) (node v0 v0)) v4)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e1.2
  have e7 := Tr.node.inj e6.1
  have e8 := Tr.node.inj e7.1
  exact absurd (congrArg sz e8.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref410 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node (node v0 v0) (node (node v1 v1) (node (node (node v0 v0) (node v0 v0)) v2))) (node (node v0 v0) (node (node v1 v1) (node (node (node v0 v0) (node v0 v0)) v2)))) (node (node v1 v1) (node (node v3 v3) (node v3 v3))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := e2.2
  subst e4
  have e5 := Tr.node.inj e1.2
  have e6 := Tr.node.inj e5.1
  exact absurd (congrArg sz e6.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref411 (v0 v1 v2 v3 : Tr) : ¬ c2 (node (node (node v0 v0) (node (node v1 v1) (node (node (node v0 v0) (node v0 v0)) v2))) (node (node v0 v0) (node (node v1 v1) (node (node (node v0 v0) (node v0 v0)) v2)))) (node (node v1 v1) (node (node v3 v3) (node v3 v3))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := e6.1
  subst e7
  have e8 := (e6.2).symm
  subst e8
  have e9 := Tr.node.inj e1.2
  have e10 := Tr.node.inj e9.1
  exact absurd (congrArg sz e10.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref412 (v0 v1 v2 v3 : Tr) : ¬ c3 (node (node (node v0 v0) (node (node v1 v1) (node (node (node v0 v0) (node v0 v0)) v2))) (node (node v0 v0) (node (node v1 v1) (node (node (node v0 v0) (node v0 v0)) v2)))) (node (node v1 v1) (node (node v3 v3) (node v3 v3))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  exact absurd (congrArg sz e6.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref413 (v0 v1 v2 v3 : Tr) : ¬ c4 (node (node (node v0 v0) (node (node v1 v1) (node (node (node v0 v0) (node v0 v0)) v2))) (node (node v0 v0) (node (node v1 v1) (node (node (node v0 v0) (node v0 v0)) v2)))) (node (node v1 v1) (node (node v3 v3) (node v3 v3))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref414 (v0 v1 v2 v3 : Tr) : ¬ c5 (node (node (node v0 v0) (node (node v1 v1) (node (node (node v0 v0) (node v0 v0)) v2))) (node (node v0 v0) (node (node v1 v1) (node (node (node v0 v0) (node v0 v0)) v2)))) (node (node v1 v1) (node (node v3 v3) (node v3 v3))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  exact absurd (congrArg sz e6.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref415 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) (node (node v1 v1) (node (node (node v0 v0) (node v0 v0)) v2))) (node (node v0 v0) (node (node v1 v1) (node (node (node v0 v0) (node v0 v0)) v2)))) (node (node v1 v1) (node (node v3 v3) (node v3 v3)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := e2.2
  subst e4
  have e5 := Tr.node.inj e1.2
  exact absurd (congrArg sz e5.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref416 (v0 v1 v2 v3 : Tr) : ¬ c2 (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) (node (node v1 v1) (node (node (node v0 v0) (node v0 v0)) v2))) (node (node v0 v0) (node (node v1 v1) (node (node (node v0 v0) (node v0 v0)) v2)))) (node (node v1 v1) (node (node v3 v3) (node v3 v3)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := (e2.2).symm
  subst e4
  have e5 := Tr.node.inj e1.2
  have e6 := Tr.node.inj e5.1
  exact absurd (congrArg sz e6.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref417 (v0 v1 v2 v3 : Tr) : ¬ c3 (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) (node (node v1 v1) (node (node (node v0 v0) (node v0 v0)) v2))) (node (node v0 v0) (node (node v1 v1) (node (node (node v0 v0) (node v0 v0)) v2)))) (node (node v1 v1) (node (node v3 v3) (node v3 v3)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e1.2
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tr (Psub.tl (Psub.l _ _)))))))

theorem ref418 (v0 v1 v2 v3 : Tr) : ¬ c4 (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) (node (node v1 v1) (node (node (node v0 v0) (node v0 v0)) v2))) (node (node v0 v0) (node (node v1 v1) (node (node (node v0 v0) (node v0 v0)) v2)))) (node (node v1 v1) (node (node v3 v3) (node v3 v3)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _))))))

theorem ref419 (v0 v1 v2 v3 : Tr) : ¬ c5 (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) (node (node v1 v1) (node (node (node v0 v0) (node v0 v0)) v2))) (node (node v0 v0) (node (node v1 v1) (node (node (node v0 v0) (node v0 v0)) v2)))) (node (node v1 v1) (node (node v3 v3) (node v3 v3)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e1.2
  have e5 := (e4.1).symm
  subst e5
  have e6 := Tr.node.inj e4.2
  exact absurd (congrArg sz e6.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref420 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) (node (node v1 v1) (node (node (node v0 v0) (node v0 v0)) v2))) (node (node v0 v0) (node (node v1 v1) (node (node (node v0 v0) (node v0 v0)) v2)))) (node (node v1 v1) (node (node v3 v3) (node v3 v3))))) (node (node (node v0 v0) (node (node v1 v1) (node (node (node v0 v0) (node v0 v0)) v2))) (node (node v0 v0) (node (node v1 v1) (node (node (node v0 v0) (node v0 v0)) v2)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := e2.2
  subst e4
  have e5 := Tr.node.inj e1.2
  have e6 := Tr.node.inj e5.1
  have e7 := Tr.node.inj e6.1
  exact absurd (congrArg sz e7.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref421 (v0 v1 v2 v3 : Tr) : ¬ c2 (node (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) (node (node v1 v1) (node (node (node v0 v0) (node v0 v0)) v2))) (node (node v0 v0) (node (node v1 v1) (node (node (node v0 v0) (node v0 v0)) v2)))) (node (node v1 v1) (node (node v3 v3) (node v3 v3))))) (node (node (node v0 v0) (node (node v1 v1) (node (node (node v0 v0) (node v0 v0)) v2))) (node (node v0 v0) (node (node v1 v1) (node (node (node v0 v0) (node v0 v0)) v2)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e1.2
  have e7 := Tr.node.inj e6.1
  have e8 := Tr.node.inj e7.1
  exact absurd (congrArg sz e8.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref422 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node (node v0 v0) (node (node v1 v1) (node (node (node v0 v0) (node v0 v0)) v2))) (node (node v0 v0) (node (node v1 v1) (node (node (node v0 v0) (node v0 v0)) v2)))) (node (node v1 v1) (node v3 (node v1 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := e2.2
  subst e4
  have e5 := Tr.node.inj e1.2
  have e6 := Tr.node.inj e5.1
  exact absurd (congrArg sz e6.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref423 (v0 v1 v2 v3 : Tr) : ¬ c2 (node (node (node v0 v0) (node (node v1 v1) (node (node (node v0 v0) (node v0 v0)) v2))) (node (node v0 v0) (node (node v1 v1) (node (node (node v0 v0) (node v0 v0)) v2)))) (node (node v1 v1) (node v3 (node v1 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := e6.1
  subst e7
  have e8 := (e6.2).symm
  subst e8
  have e9 := Tr.node.inj e1.2
  have e10 := Tr.node.inj e9.1
  exact absurd (congrArg sz e10.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref424 (v0 v1 v2 v3 : Tr) : ¬ c3 (node (node (node v0 v0) (node (node v1 v1) (node (node (node v0 v0) (node v0 v0)) v2))) (node (node v0 v0) (node (node v1 v1) (node (node (node v0 v0) (node v0 v0)) v2)))) (node (node v1 v1) (node v3 (node v1 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  exact absurd (congrArg sz e6.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref425 (v0 v1 v2 v3 : Tr) : ¬ c4 (node (node (node v0 v0) (node (node v1 v1) (node (node (node v0 v0) (node v0 v0)) v2))) (node (node v0 v0) (node (node v1 v1) (node (node (node v0 v0) (node v0 v0)) v2)))) (node (node v1 v1) (node v3 (node v1 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref426 (v0 v1 v2 v3 : Tr) : ¬ c5 (node (node (node v0 v0) (node (node v1 v1) (node (node (node v0 v0) (node v0 v0)) v2))) (node (node v0 v0) (node (node v1 v1) (node (node (node v0 v0) (node v0 v0)) v2)))) (node (node v1 v1) (node v3 (node v1 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  exact absurd (congrArg sz e6.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref427 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) (node (node v1 v1) (node (node (node v0 v0) (node v0 v0)) v2))) (node (node v0 v0) (node (node v1 v1) (node (node (node v0 v0) (node v0 v0)) v2)))) (node (node v1 v1) (node v3 (node v1 v1)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := e2.2
  subst e4
  have e5 := Tr.node.inj e1.2
  exact absurd (congrArg sz e5.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref428 (v0 v1 v2 v3 : Tr) : ¬ c2 (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) (node (node v1 v1) (node (node (node v0 v0) (node v0 v0)) v2))) (node (node v0 v0) (node (node v1 v1) (node (node (node v0 v0) (node v0 v0)) v2)))) (node (node v1 v1) (node v3 (node v1 v1)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := (e2.2).symm
  subst e4
  have e5 := Tr.node.inj e1.2
  have e6 := Tr.node.inj e5.1
  exact absurd (congrArg sz e6.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref429 (v0 v1 v2 v3 : Tr) : ¬ c3 (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) (node (node v1 v1) (node (node (node v0 v0) (node v0 v0)) v2))) (node (node v0 v0) (node (node v1 v1) (node (node (node v0 v0) (node v0 v0)) v2)))) (node (node v1 v1) (node v3 (node v1 v1)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e1.2
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tr (Psub.tl (Psub.l _ _)))))))

theorem ref430 (v0 v1 v2 v3 : Tr) : ¬ c4 (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) (node (node v1 v1) (node (node (node v0 v0) (node v0 v0)) v2))) (node (node v0 v0) (node (node v1 v1) (node (node (node v0 v0) (node v0 v0)) v2)))) (node (node v1 v1) (node v3 (node v1 v1)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _))))))

theorem ref431 (v0 v1 v2 v3 : Tr) : ¬ c5 (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) (node (node v1 v1) (node (node (node v0 v0) (node v0 v0)) v2))) (node (node v0 v0) (node (node v1 v1) (node (node (node v0 v0) (node v0 v0)) v2)))) (node (node v1 v1) (node v3 (node v1 v1)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e1.2
  have e5 := (e4.1).symm
  subst e5
  have e6 := Tr.node.inj e4.2
  exact absurd (congrArg sz e6.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref432 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) (node (node v1 v1) (node (node (node v0 v0) (node v0 v0)) v2))) (node (node v0 v0) (node (node v1 v1) (node (node (node v0 v0) (node v0 v0)) v2)))) (node (node v1 v1) (node v3 (node v1 v1))))) (node (node (node v0 v0) (node (node v1 v1) (node (node (node v0 v0) (node v0 v0)) v2))) (node (node v0 v0) (node (node v1 v1) (node (node (node v0 v0) (node v0 v0)) v2)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := e2.2
  subst e4
  have e5 := Tr.node.inj e1.2
  have e6 := Tr.node.inj e5.1
  have e7 := Tr.node.inj e6.1
  exact absurd (congrArg sz e7.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref433 (v0 v1 v2 v3 : Tr) : ¬ c2 (node (node (node v0 v0) (node v0 v0)) (node (node (node (node v0 v0) (node (node v1 v1) (node (node (node v0 v0) (node v0 v0)) v2))) (node (node v0 v0) (node (node v1 v1) (node (node (node v0 v0) (node v0 v0)) v2)))) (node (node v1 v1) (node v3 (node v1 v1))))) (node (node (node v0 v0) (node (node v1 v1) (node (node (node v0 v0) (node v0 v0)) v2))) (node (node v0 v0) (node (node v1 v1) (node (node (node v0 v0) (node v0 v0)) v2)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e1.2
  have e7 := Tr.node.inj e6.1
  have e8 := Tr.node.inj e7.1
  exact absurd (congrArg sz e8.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref434 (v0 : Tr) : ¬ c1 v0 v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref435 (v0 : Tr) : ¬ c2 v0 v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref436 (v0 : Tr) : ¬ c3 v0 v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, ea, eb⟩ := c3_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := e3.1
  subst e4
  exact absurd (congrArg sz e3.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.l _ _)))))

theorem ref437 (v0 : Tr) : ¬ c4 v0 v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref438 (v0 : Tr) : ¬ c5 v0 v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c5_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref439 (v0 v1 v2 : Tr) : ¬ c1 (node v0 v0) (node (node v1 v1) v2) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref440 (v0 v1 v2 : Tr) : ¬ c2 (node v0 v0) (node (node v1 v1) v2) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref441 (v0 v1 v2 : Tr) : ¬ c3 (node v0 v0) (node (node v1 v1) v2) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tr (Psub.tl (Psub.l _ _)))))))

theorem ref442 (v0 v1 v2 : Tr) : ¬ c4 (node v0 v0) (node (node v1 v1) v2) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.r _ _))))))

theorem ref443 (v0 v1 v2 : Tr) : ¬ c5 (node v0 v0) (node (node v1 v1) v2) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := (e3.1).symm
  subst e4
  have e5 := Tr.node.inj e3.2
  exact absurd (congrArg sz e5.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref444 (v0 v1 v2 : Tr) : ¬ c1 (node v0 (node v1 v1)) (node (node v0 v0) (node (node v1 v1) v2)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := (e3.1).symm
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := e5.1
  subst e6
  exact absurd (congrArg sz e5.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.r _ _)))

theorem ref445 (v0 v1 v2 : Tr) : ¬ c2 (node v0 (node v1 v1)) (node (node v0 v0) (node (node v1 v1) v2)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := (e3.1).symm
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := (e5.1).symm
  subst e6
  have e7 := e5.2
  subst e7
  have e8 := Tr.node.inj eb
  have e9 := Tr.node.inj e8.1
  exact absurd (congrArg sz e9.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref446 (v0 v1 v2 : Tr) : ¬ c3 (node v0 (node v1 v1)) (node (node v0 v0) (node (node v1 v1) v2)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := (e3.1).symm
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := Tr.node.inj e5.1
  have e7 := e6.1
  subst e7
  exact absurd (congrArg sz e6.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref447 (v0 v1 v2 : Tr) : ¬ c4 (node v0 (node v1 v1)) (node (node v0 v0) (node (node v1 v1) v2)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := (e3.1).symm
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := Tr.node.inj e5.1
  exact absurd (congrArg sz e6.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref448 (v0 v1 v2 : Tr) : ¬ c5 (node v0 (node v1 v1)) (node (node v0 v0) (node (node v1 v1) v2)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := (e3.1).symm
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := (e5.1).symm
  subst e6
  have e7 := e5.2
  subst e7
  have e8 := Tr.node.inj eb
  have e9 := Tr.node.inj e8.2
  have e10 := Tr.node.inj e9.1
  exact absurd (congrArg sz e10.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref449 (v0 v1 v2 : Tr) : ¬ c1 (node v0 v0) (node (node v1 v1) (node v2 v2)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref450 (v0 v1 v2 : Tr) : ¬ c2 (node v0 v0) (node (node v1 v1) (node v2 v2)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref451 (v0 v1 v2 : Tr) : ¬ c3 (node v0 v0) (node (node v1 v1) (node v2 v2)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tr (Psub.tl (Psub.l _ _)))))))

theorem ref452 (v0 v1 v2 : Tr) : ¬ c4 (node v0 v0) (node (node v1 v1) (node v2 v2)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.r _ _))))))

theorem ref453 (v0 v1 v2 : Tr) : ¬ c5 (node v0 v0) (node (node v1 v1) (node v2 v2)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := (e3.1).symm
  subst e4
  have e5 := Tr.node.inj e3.2
  exact absurd (congrArg sz e5.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref454 (v0 v1 v2 : Tr) : ¬ c1 (node v0 (node v1 v1)) (node (node v0 v0) (node (node v1 v1) (node v2 v2))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := (e3.1).symm
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := e5.1
  subst e6
  exact absurd (congrArg sz e5.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.r _ _)))

theorem ref455 (v0 v1 v2 : Tr) : ¬ c2 (node v0 (node v1 v1)) (node (node v0 v0) (node (node v1 v1) (node v2 v2))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := (e3.1).symm
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := (e5.1).symm
  subst e6
  have e7 := e5.2
  subst e7
  have e8 := Tr.node.inj eb
  have e9 := Tr.node.inj e8.1
  exact absurd (congrArg sz e9.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref456 (v0 v1 v2 : Tr) : ¬ c3 (node v0 (node v1 v1)) (node (node v0 v0) (node (node v1 v1) (node v2 v2))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := (e3.1).symm
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := Tr.node.inj e5.1
  have e7 := e6.1
  subst e7
  exact absurd (congrArg sz e6.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref457 (v0 v1 v2 : Tr) : ¬ c4 (node v0 (node v1 v1)) (node (node v0 v0) (node (node v1 v1) (node v2 v2))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := (e3.1).symm
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := Tr.node.inj e5.1
  exact absurd (congrArg sz e6.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref458 (v0 v1 v2 : Tr) : ¬ c5 (node v0 (node v1 v1)) (node (node v0 v0) (node (node v1 v1) (node v2 v2))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := (e3.1).symm
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := (e5.1).symm
  subst e6
  have e7 := e5.2
  subst e7
  have e8 := Tr.node.inj eb
  have e9 := Tr.node.inj e8.2
  have e10 := Tr.node.inj e9.1
  exact absurd (congrArg sz e10.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref459 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node v0 v0) (node (node (node v1 (node (node v2 v2) (node (node v3 v3) v4))) (node v1 (node (node v2 v2) (node (node v3 v3) v4)))) (node v2 v2)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref460 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node v0 v0) (node (node (node v1 (node (node v2 v2) (node (node v3 v3) v4))) (node v1 (node (node v2 v2) (node (node v3 v3) v4)))) (node v2 v2)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref461 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node v0 v0) (node (node (node v1 (node (node v2 v2) (node (node v3 v3) v4))) (node v1 (node (node v2 v2) (node (node v3 v3) v4)))) (node v2 v2)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tr (Psub.tl (Psub.l _ _)))))))

theorem ref462 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node v0 v0) (node (node (node v1 (node (node v2 v2) (node (node v3 v3) v4))) (node v1 (node (node v2 v2) (node (node v3 v3) v4)))) (node v2 v2)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.r _ _))))))

theorem ref463 (v0 v1 v2 v3 v4 : Tr) : ¬ c5 (node v0 v0) (node (node (node v1 (node (node v2 v2) (node (node v3 v3) v4))) (node v1 (node (node v2 v2) (node (node v3 v3) v4)))) (node v2 v2)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := (e3.1).symm
  subst e4
  have e5 := Tr.node.inj e3.2
  exact absurd (congrArg sz e5.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref464 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node v0 (node (node v1 (node (node v2 v2) (node (node v3 v3) v4))) (node v1 (node (node v2 v2) (node (node v3 v3) v4))))) (node (node v0 v0) (node (node (node v1 (node (node v2 v2) (node (node v3 v3) v4))) (node v1 (node (node v2 v2) (node (node v3 v3) v4)))) (node v2 v2))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  have e5 := e4.1
  subst e5
  have e6 := e4.2
  subst e6
  have e7 := Tr.node.inj e3.2
  have e8 := e7.1
  subst e8
  have e9 := Tr.node.inj e7.2
  have e10 := e9.1
  subst e10
  have e11 := Tr.node.inj e9.2
  have e12 := Tr.node.inj e11.1
  have e13 := (e12.1).symm
  subst e13
  exact absurd (congrArg sz e11.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.r _ _)))

theorem ref465 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node v0 (node (node v1 (node (node v2 v2) (node (node v3 v3) v4))) (node v1 (node (node v2 v2) (node (node v3 v3) v4))))) (node (node v0 v0) (node (node (node v1 (node (node v2 v2) (node (node v3 v3) v4))) (node v1 (node (node v2 v2) (node (node v3 v3) v4)))) (node v2 v2))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  have e5 := e4.1
  subst e5
  have e6 := e4.2
  subst e6
  have e7 := Tr.node.inj e3.2
  have e8 := Tr.node.inj e7.1
  have e9 := e8.1
  subst e9
  have e10 := Tr.node.inj e8.2
  have e11 := e10.1
  subst e11
  have e12 := (e10.2).symm
  subst e12
  have e13 := e7.2
  subst e13
  have e14 := Tr.node.inj eb
  have e15 := Tr.node.inj e14.1
  have e16 := Tr.node.inj e15.1
  have e17 := Tr.node.inj e16.1
  exact absurd (congrArg sz e17.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref466 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node v0 (node (node v1 (node (node v2 v2) (node (node v3 v3) v4))) (node v1 (node (node v2 v2) (node (node v3 v3) v4))))) (node (node v0 v0) (node (node (node v1 (node (node v2 v2) (node (node v3 v3) v4))) (node v1 (node (node v2 v2) (node (node v3 v3) v4)))) (node v2 v2))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  have e5 := (e4.1).symm
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := e6.1
  subst e7
  have e8 := Tr.node.inj e6.2
  have e9 := Tr.node.inj e8.1
  have e10 := e9.1
  subst e10
  have e11 := (e8.2).symm
  subst e11
  have e12 := Tr.node.inj e3.2
  have e13 := Tr.node.inj e12.1
  have e14 := e13.1
  subst e14
  have e15 := Tr.node.inj e13.2
  exact absurd (congrArg sz e15.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref467 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node v0 (node (node v1 (node (node v2 v2) (node (node v3 v3) v4))) (node v1 (node (node v2 v2) (node (node v3 v3) v4))))) (node (node v0 v0) (node (node (node v1 (node (node v2 v2) (node (node v3 v3) v4))) (node v1 (node (node v2 v2) (node (node v3 v3) v4)))) (node v2 v2))) := by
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
  have e7 := Tr.node.inj e6.1
  have e8 := e7.1
  subst e8
  have e9 := (e7.2).symm
  subst e9
  have e10 := Tr.node.inj e6.2
  have e11 := Tr.node.inj e10.1
  have e12 := (e11.1).symm
  subst e12
  have e13 := (e10.2).symm
  subst e13
  have e14 := Tr.node.inj e3.2
  have e15 := Tr.node.inj e14.1
  exact absurd (congrArg sz e15.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref468 (v0 v1 v2 v3 v4 : Tr) : ¬ c5 (node v0 (node (node v1 (node (node v2 v2) (node (node v3 v3) v4))) (node v1 (node (node v2 v2) (node (node v3 v3) v4))))) (node (node v0 v0) (node (node (node v1 (node (node v2 v2) (node (node v3 v3) v4))) (node v1 (node (node v2 v2) (node (node v3 v3) v4)))) (node v2 v2))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  have e5 := e4.1
  subst e5
  have e6 := e4.2
  subst e6
  have e7 := Tr.node.inj e3.2
  have e8 := Tr.node.inj e7.1
  have e9 := Tr.node.inj e8.1
  have e10 := e9.1
  subst e10
  have e11 := Tr.node.inj e8.2
  have e12 := e11.1
  subst e12
  have e13 := (e11.2).symm
  subst e13
  have e14 := e7.2
  subst e14
  have e15 := Tr.node.inj eb
  have e16 := Tr.node.inj e15.2
  have e17 := Tr.node.inj e16.1
  have e18 := Tr.node.inj e17.1
  exact absurd (congrArg sz e18.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref469 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node (node v0 (node (node v1 (node (node v2 v2) (node (node v3 v3) v4))) (node v1 (node (node v2 v2) (node (node v3 v3) v4))))) (node (node v0 v0) (node (node (node v1 (node (node v2 v2) (node (node v3 v3) v4))) (node v1 (node (node v2 v2) (node (node v3 v3) v4)))) (node v2 v2)))) (node v0 v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := e2.2
  subst e4
  have e5 := Tr.node.inj e1.2
  have e6 := Tr.node.inj e5.2
  have e7 := Tr.node.inj e6.2
  have e8 := e7.1
  subst e8
  exact absurd (congrArg sz e7.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref470 (v0 v1 v2 v3 : Tr) : ¬ c1 (node v0 v0) (node (node (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2)))) (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2))))) (node v1 v1)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref471 (v0 v1 v2 v3 : Tr) : ¬ c2 (node v0 v0) (node (node (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2)))) (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2))))) (node v1 v1)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref472 (v0 v1 v2 v3 : Tr) : ¬ c3 (node v0 v0) (node (node (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2)))) (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2))))) (node v1 v1)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tr (Psub.tl (Psub.l _ _)))))))

theorem ref473 (v0 v1 v2 v3 : Tr) : ¬ c4 (node v0 v0) (node (node (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2)))) (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2))))) (node v1 v1)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.r _ _))))))

theorem ref474 (v0 v1 v2 v3 : Tr) : ¬ c5 (node v0 v0) (node (node (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2)))) (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2))))) (node v1 v1)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := (e3.1).symm
  subst e4
  have e5 := Tr.node.inj e3.2
  exact absurd (congrArg sz e5.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref475 (v0 v1 v2 v3 : Tr) : ¬ c1 (node v0 (node (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2)))) (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2)))))) (node (node v0 v0) (node (node (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2)))) (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2))))) (node v1 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  exact absurd (congrArg sz e6.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref476 (v0 v1 v2 v3 : Tr) : ¬ c2 (node v0 (node (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2)))) (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2)))))) (node (node v0 v0) (node (node (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2)))) (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2))))) (node v1 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  exact absurd (congrArg sz e6.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref477 (v0 v1 v2 v3 : Tr) : ¬ c3 (node v0 (node (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2)))) (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2)))))) (node (node v0 v0) (node (node (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2)))) (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2))))) (node v1 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  have e7 := (e5.2).symm
  subst e7
  have e8 := Tr.node.inj e4.2
  exact absurd (congrArg sz e8.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref478 (v0 v1 v2 v3 : Tr) : ¬ c4 (node v0 (node (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2)))) (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2)))))) (node (node v0 v0) (node (node (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2)))) (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2))))) (node v1 v1))) := by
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
  have e7 := (e5.2).symm
  subst e7
  have e8 := Tr.node.inj e4.2
  have e9 := Tr.node.inj e8.1
  exact absurd (congrArg sz e9.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref479 (v0 v1 v2 v3 : Tr) : ¬ c5 (node v0 (node (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2)))) (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2)))))) (node (node v0 v0) (node (node (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2)))) (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2))))) (node v1 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  exact absurd (congrArg sz e6.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref480 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node v0 (node (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2)))) (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2)))))) (node (node v0 v0) (node (node (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2)))) (node (node v1 v2) (node (node v1 v1) (node v2 (node v3 v2))))) (node v1 v1)))) (node v0 v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := e2.2
  subst e4
  have e5 := Tr.node.inj e1.2
  have e6 := Tr.node.inj e5.2
  have e7 := Tr.node.inj e6.2
  have e8 := e7.1
  subst e8
  exact absurd (congrArg sz e7.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref481 (v0 v1 v2 : Tr) : ¬ c1 (node v0 v0) (node (node v1 v1) (node (node v2 v2) (node v2 v2))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref482 (v0 v1 v2 : Tr) : ¬ c2 (node v0 v0) (node (node v1 v1) (node (node v2 v2) (node v2 v2))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref483 (v0 v1 v2 : Tr) : ¬ c3 (node v0 v0) (node (node v1 v1) (node (node v2 v2) (node v2 v2))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tr (Psub.tl (Psub.l _ _)))))))

theorem ref484 (v0 v1 v2 : Tr) : ¬ c4 (node v0 v0) (node (node v1 v1) (node (node v2 v2) (node v2 v2))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.r _ _))))))

theorem ref485 (v0 v1 v2 : Tr) : ¬ c5 (node v0 v0) (node (node v1 v1) (node (node v2 v2) (node v2 v2))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := (e3.1).symm
  subst e4
  have e5 := Tr.node.inj e3.2
  exact absurd (congrArg sz e5.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref486 (v0 v1 v2 : Tr) : ¬ c1 (node v0 (node v1 v1)) (node (node v0 v0) (node (node v1 v1) (node (node v2 v2) (node v2 v2)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := (e3.1).symm
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := e5.1
  subst e6
  exact absurd (congrArg sz e5.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.r _ _)))

theorem ref487 (v0 v1 v2 : Tr) : ¬ c2 (node v0 (node v1 v1)) (node (node v0 v0) (node (node v1 v1) (node (node v2 v2) (node v2 v2)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := (e3.1).symm
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := (e5.1).symm
  subst e6
  have e7 := e5.2
  subst e7
  have e8 := Tr.node.inj eb
  have e9 := Tr.node.inj e8.1
  exact absurd (congrArg sz e9.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref488 (v0 v1 v2 : Tr) : ¬ c3 (node v0 (node v1 v1)) (node (node v0 v0) (node (node v1 v1) (node (node v2 v2) (node v2 v2)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := (e3.1).symm
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := Tr.node.inj e5.1
  have e7 := e6.1
  subst e7
  exact absurd (congrArg sz e6.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref489 (v0 v1 v2 : Tr) : ¬ c4 (node v0 (node v1 v1)) (node (node v0 v0) (node (node v1 v1) (node (node v2 v2) (node v2 v2)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := (e3.1).symm
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := Tr.node.inj e5.1
  exact absurd (congrArg sz e6.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref490 (v0 v1 v2 : Tr) : ¬ c5 (node v0 (node v1 v1)) (node (node v0 v0) (node (node v1 v1) (node (node v2 v2) (node v2 v2)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := (e3.1).symm
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := (e5.1).symm
  subst e6
  have e7 := e5.2
  subst e7
  have e8 := Tr.node.inj eb
  have e9 := Tr.node.inj e8.2
  have e10 := Tr.node.inj e9.1
  exact absurd (congrArg sz e10.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref491 (v0 v1 : Tr) : ¬ c1 v0 (node v1 v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  exact absurd (congrArg sz e2.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref492 (v0 v1 : Tr) : ¬ c2 v0 (node v1 v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  exact absurd (congrArg sz e2.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref493 (v0 v1 : Tr) : ¬ c3 v0 (node v1 v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, ea, eb⟩ := c3_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := Tr.node.inj e6.1
  exact absurd (congrArg sz e7.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.l _ _)))))

theorem ref494 (v0 v1 : Tr) : ¬ c4 v0 (node v1 v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.r _ _)))

theorem ref495 (v0 v1 : Tr) : ¬ c5 v0 (node v1 v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c5_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  exact absurd (congrArg sz e2.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.l _ _)))))

theorem ref496 (v0 v1 v2 : Tr) : ¬ c1 (node v0 v0) (node v1 (node v2 v1)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref497 (v0 v1 v2 : Tr) : ¬ c2 (node v0 v0) (node v1 (node v2 v1)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref498 (v0 v1 v2 : Tr) : ¬ c3 (node v0 v0) (node v1 (node v2 v1)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tr (Psub.tl (Psub.l _ _)))))))

theorem ref499 (v0 v1 v2 : Tr) : ¬ c4 (node v0 v0) (node v1 (node v2 v1)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.r _ _))))))

theorem ref500 (v0 v1 v2 : Tr) : ¬ c5 (node v0 v0) (node v1 (node v2 v1)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := (e3.1).symm
  subst e4
  have e5 := Tr.node.inj e3.2
  exact absurd (congrArg sz e5.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref501 (v0 v1 v2 : Tr) : ¬ c1 (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := (e1.2).symm
  subst e3
  have e4 := Tr.node.inj eb
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref502 (v0 v1 v2 : Tr) : ¬ c2 (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := (e1.2).symm
  subst e3
  have e4 := Tr.node.inj eb
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref503 (v0 v1 v2 : Tr) : ¬ c3 (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := (e1.2).symm
  subst e3
  have e4 := Tr.node.inj eb
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  have e7 := Tr.node.inj e5.2
  have e8 := (e7.1).symm
  subst e8
  have e9 := Tr.node.inj e7.2
  exact absurd (congrArg sz e9.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref504 (v0 v1 v2 : Tr) : ¬ c4 (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := (e1.2).symm
  subst e3
  have e4 := Tr.node.inj eb
  have e5 := Tr.node.inj e4.1
  exact absurd (congrArg sz e5.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.r _ _)))

theorem ref505 (v0 v1 v2 : Tr) : ¬ c5 (node v0 v1) (node (node v0 v0) (node v1 (node v2 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := (e1.2).symm
  subst e3
  have e4 := Tr.node.inj eb
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := Tr.node.inj e6.1
  exact absurd (congrArg sz e7.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem op_nf {v0 v1 : Tr} (hv0 : NF v0) (hv1 : NF v1) : NF (op v0 v1) := by
  by_cases hc1 : c1 v0 v1
  · obtain ⟨p1001, p1002, p1003, ea, eb⟩ := c1_elim hc1
    have e1 := (ea).symm
    subst e1
    have e2 := (eb).symm
    subst e2
    rw [op_c1 p1001 p1002 p1003]
    exact (nf_r (nf_l hv0))
  by_cases hc2 : c2 v0 v1
  · obtain ⟨p1004, p1005, p1006, ea, eb⟩ := c2_elim hc2
    have e3 := (ea).symm
    subst e3
    have e4 := (eb).symm
    subst e4
    rw [op_c2 p1004 p1005 p1006 hc1]
    exact (nf_mk (nf_l (nf_r (nf_l hv0))) (nf_l (nf_r (nf_l hv0))) (nf_c1 (nf_r (nf_l hv0))) (nf_c2 (nf_r (nf_l hv0))) (nf_c3 (nf_r (nf_l hv0))) (nf_c4 (nf_r (nf_l hv0))) (nf_c5 (nf_r (nf_l hv0))))
  by_cases hc3 : c3 v0 v1
  · obtain ⟨p1007, p1008, p1009, p1010, p1011, ea, eb⟩ := c3_elim hc3
    have e5 := (ea).symm
    subst e5
    have e6 := (eb).symm
    subst e6
    rw [op_c3 p1007 p1008 p1009 p1010 p1011 hc1 hc2]
    exact (nf_mk (nf_l (nf_l (nf_r (nf_l (nf_l (nf_r hv0)))))) (nf_l (nf_l (nf_r (nf_l (nf_l (nf_r hv0)))))) (nf_c1 (nf_l (nf_r (nf_l (nf_l (nf_r hv0)))))) (nf_c2 (nf_l (nf_r (nf_l (nf_l (nf_r hv0)))))) (nf_c3 (nf_l (nf_r (nf_l (nf_l (nf_r hv0)))))) (nf_c4 (nf_l (nf_r (nf_l (nf_l (nf_r hv0)))))) (nf_c5 (nf_l (nf_r (nf_l (nf_l (nf_r hv0)))))))
  by_cases hc4 : c4 v0 v1
  · obtain ⟨p1012, p1013, p1014, p1015, ea, eb⟩ := c4_elim hc4
    have e7 := (ea).symm
    subst e7
    have e8 := (eb).symm
    subst e8
    rw [op_c4 p1012 p1013 p1014 p1015 hc1 hc2 hc3]
    exact (nf_mk (nf_l (nf_l (nf_l (nf_l (nf_r hv0))))) (nf_l (nf_l (nf_l (nf_l (nf_r hv0))))) (nf_c1 (nf_l (nf_r (nf_l (nf_l (nf_r hv0)))))) (nf_c2 (nf_l (nf_r (nf_l (nf_l (nf_r hv0)))))) (nf_c3 (nf_l (nf_r (nf_l (nf_l (nf_r hv0)))))) (nf_c4 (nf_l (nf_r (nf_l (nf_l (nf_r hv0)))))) (nf_c5 (nf_l (nf_r (nf_l (nf_l (nf_r hv0)))))))
  by_cases hc5 : c5 v0 v1
  · obtain ⟨p1016, p1017, p1018, ea, eb⟩ := c5_elim hc5
    have e9 := (ea).symm
    subst e9
    have e10 := (eb).symm
    subst e10
    rw [op_c5 p1016 p1017 p1018 hc1 hc2 hc3 hc4]
    exact (nf_mk (nf_mk (nf_l (nf_l hv0)) (nf_l (nf_l hv0)) (nf_c1 (nf_l hv0)) (nf_c2 (nf_l hv0)) (nf_c3 (nf_l hv0)) (nf_c4 (nf_l hv0)) (nf_c5 (nf_l hv0))) (nf_mk (nf_l (nf_l hv0)) (nf_l (nf_l hv0)) (nf_c1 (nf_l hv0)) (nf_c2 (nf_l hv0)) (nf_c3 (nf_l hv0)) (nf_c4 (nf_l hv0)) (nf_c5 (nf_l hv0))) (nf_c1 (nf_l (nf_r (nf_r hv0)))) (nf_c2 (nf_l (nf_r (nf_r hv0)))) (nf_c3 (nf_l (nf_r (nf_r hv0)))) (nf_c4 (nf_l (nf_r (nf_r hv0)))) (nf_c5 (nf_l (nf_r (nf_r hv0)))))
  rw [op_free hc1 hc2 hc3 hc4 hc5]
  exact nf_mk hv0 hv1 hc1 hc2 hc3 hc4 hc5

theorem law (v0 v1 v2 : Tr) (hv0 : NF v0) (hv1 : NF v1) (hv2 : NF v2) : v0 = (op (op (op v1 v0) (op (op v1 v1) (op v0 (op v2 v0)))) (op v1 v1)) := by
  by_cases hm11 : c1 v1 v0
  · obtain ⟨p1019, p1020, p1021, ea12, eb13⟩ := c1_elim hm11
    have e14 := (ea12).symm
    subst e14
    have e15 := (eb13).symm
    subst e15
    rw [op_c1 p1019 p1020 p1021]
    have hn16 := ref1 p1019 p1020 p1021
    have hn17 := ref2 p1019 p1020 p1021
    have hn18 := ref3 p1019 p1020 p1021
    have hn19 := ref4 p1019 p1020 p1021
    have hn20 := ref5 p1019 p1020 p1021
    rw [op_free hn16 hn17 hn18 hn19 hn20]
    by_cases hm21 : c1 v2 (node p1019 p1019)
    · obtain ⟨p1022, p1023, p1024, ea22, eb23⟩ := c1_elim hm21
      have e24 := (ea22).symm
      subst e24
      have e25 := Tr.node.inj eb23
      have e26 := e25.1
      subst e26
      rw [op_c1 p1019 p1023 p1024]
      have hn27 := ref6 p1019 p1023
      have hn28 := ref7 p1019 p1023
      have hn29 := ref8 p1019 p1023
      have hn30 := ref9 p1019 p1023
      have hn31 := ref10 p1019 p1023
      rw [op_free hn27 hn28 hn29 hn30 hn31]
      have hn32 := ref11 p1019 p1020 p1021 p1023
      have hn33 := ref12 p1019 p1020 p1021 p1023
      have hn34 := ref13 p1019 p1020 p1021 p1023
      have hn35 := ref14 p1019 p1020 p1021 p1023
      have hn36 := ref15 p1019 p1020 p1021 p1023
      rw [op_free hn32 hn33 hn34 hn35 hn36]
      have hn37 := ref16 p1020 p1019 p1021 p1023
      have hn38 := ref17 p1020 p1019 p1021 p1023
      have hn39 := ref18 p1020 p1019 p1021 p1023
      have hn40 := ref19 p1020 p1019 p1021 p1023
      have hn41 := ref20 p1020 p1019 p1021 p1023
      rw [op_free hn37 hn38 hn39 hn40 hn41]
      have hn42 := ref21 p1020 p1019 p1021 p1023
      have hn43 := ref22 p1020 p1019 p1021 p1023
      by_cases hm44 : c3 (node p1020 (node (node (node (node p1019 p1020) (node (node p1019 p1019) (node p1020 (node p1021 p1020)))) (node (node p1019 p1020) (node (node p1019 p1019) (node p1020 (node p1021 p1020))))) (node (node p1019 p1019) p1023))) (node (node (node p1019 p1020) (node (node p1019 p1019) (node p1020 (node p1021 p1020)))) (node (node p1019 p1020) (node (node p1019 p1019) (node p1020 (node p1021 p1020)))))
      · obtain ⟨p1025, p1026, p1027, p1028, p1029, ea45, eb46⟩ := c3_elim hm44
        have e47 := Tr.node.inj ea45
        have e48 := (e47.1).symm
        subst e48
        have e49 := Tr.node.inj e47.2
        have e50 := Tr.node.inj e49.1
        have e51 := Tr.node.inj e50.1
        have e52 := e51.1
        subst e52
        have e53 := Tr.node.inj e51.2
        have e54 := Tr.node.inj e53.1
        have e55 := e54.1
        subst e55
        have e56 := Tr.node.inj e53.2
        have e57 := e56.2
        subst e57
        have e58 := Tr.node.inj e49.2
        have e59 := e58.2
        subst e59
        rw [op_c3 p1025 (node p1019 (node p1025 p1025)) p1019 (node p1021 (node p1025 p1025)) p1023 hn42 hn43]
      rw [op_c4 p1020 p1019 p1021 p1023 hn42 hn43 hm44]
    by_cases hm60 : c2 v2 (node p1019 p1019)
    · obtain ⟨p1030, p1031, p1032, ea61, eb62⟩ := c2_elim hm60
      have e63 := (ea61).symm
      subst e63
      have e64 := Tr.node.inj eb62
      have e65 := e64.1
      subst e65
      rw [op_c2 p1019 p1031 p1032 hm21]
      have hn66 := ref23 p1019 p1031
      have hn67 := ref24 p1019 p1031
      have hn68 := ref25 p1019 p1031
      have hn69 := ref26 p1019 p1031
      have hn70 := ref27 p1019 p1031
      rw [op_free hn66 hn67 hn68 hn69 hn70]
      have hn71 := ref28 p1019 p1020 p1021 p1031
      have hn72 := ref29 p1019 p1020 p1021 p1031
      have hn73 := ref30 p1019 p1020 p1021 p1031
      have hn74 := ref31 p1019 p1020 p1021 p1031
      have hn75 := ref32 p1019 p1020 p1021 p1031
      rw [op_free hn71 hn72 hn73 hn74 hn75]
      have hn76 := ref33 p1020 p1019 p1021 p1031
      have hn77 := ref34 p1020 p1019 p1021 p1031
      have hn78 := ref35 p1020 p1019 p1021 p1031
      have hn79 := ref36 p1020 p1019 p1021 p1031
      have hn80 := ref37 p1020 p1019 p1021 p1031
      rw [op_free hn76 hn77 hn78 hn79 hn80]
      have hn81 := ref38 p1020 p1019 p1021 p1031
      have hn82 := ref39 p1020 p1019 p1021 p1031
      by_cases hm83 : c3 (node p1020 (node (node (node (node p1019 p1020) (node (node p1019 p1019) (node p1020 (node p1021 p1020)))) (node (node p1019 p1020) (node (node p1019 p1019) (node p1020 (node p1021 p1020))))) (node (node p1019 p1019) (node p1031 p1031)))) (node (node (node p1019 p1020) (node (node p1019 p1019) (node p1020 (node p1021 p1020)))) (node (node p1019 p1020) (node (node p1019 p1019) (node p1020 (node p1021 p1020)))))
      · obtain ⟨p1033, p1034, p1035, p1036, p1037, ea84, eb85⟩ := c3_elim hm83
        have e86 := Tr.node.inj ea84
        have e87 := (e86.1).symm
        subst e87
        have e88 := Tr.node.inj e86.2
        have e89 := Tr.node.inj e88.1
        have e90 := Tr.node.inj e89.1
        have e91 := e90.1
        subst e91
        have e92 := Tr.node.inj e90.2
        have e93 := Tr.node.inj e92.1
        have e94 := e93.1
        subst e94
        have e95 := Tr.node.inj e92.2
        have e96 := e95.2
        subst e96
        have e97 := Tr.node.inj e88.2
        have e98 := e97.2
        subst e98
        rw [op_c3 p1033 (node p1019 (node p1033 p1033)) p1019 (node p1021 (node p1033 p1033)) (node p1031 p1031) hn81 hn82]
      rw [op_c4 p1020 p1019 p1021 (node p1031 p1031) hn81 hn82 hm83]
    by_cases hm99 : c3 v2 (node p1019 p1019)
    · obtain ⟨p1038, p1039, p1040, p1041, p1042, ea100, eb101⟩ := c3_elim hm99
      have e102 := (ea100).symm
      subst e102
      have e103 := Tr.node.inj eb101
      have e104 := (e103.1).symm
      subst e104
      rw [op_c3 p1038 p1039 p1040 p1041 p1042 hm21 hm60]
      have hn105 := ref40 p1039 p1040 p1038 p1041
      have hn106 := ref41 p1039 p1040 p1038 p1041
      have hn107 := ref42 p1039 p1040 p1038 p1041
      have hn108 := ref43 p1039 p1040 p1038 p1041
      have hn109 := ref44 p1039 p1040 p1038 p1041
      rw [op_free hn105 hn106 hn107 hn108 hn109]
      have hn110 := ref45 p1039 p1040 p1038 p1041 p1020 p1021
      have hn111 := ref46 p1039 p1040 p1038 p1041 p1020 p1021
      have hn112 := ref47 p1039 p1040 p1038 p1041 p1020 p1021
      have hn113 := ref48 p1039 p1040 p1038 p1041 p1020 p1021
      have hn114 := ref49 p1039 p1040 p1038 p1041 p1020 p1021
      rw [op_free hn110 hn111 hn112 hn113 hn114]
      have hn115 := ref50 p1020 p1039 p1040 p1038 p1041 p1021
      have hn116 := ref51 p1020 p1039 p1040 p1038 p1041 p1021
      have hn117 := ref52 p1020 p1039 p1040 p1038 p1041 p1021
      have hn118 := ref53 p1020 p1039 p1040 p1038 p1041 p1021
      have hn119 := ref54 p1020 p1039 p1040 p1038 p1041 p1021
      rw [op_free hn115 hn116 hn117 hn118 hn119]
      have hn120 := ref55 p1020 p1039 p1040 p1038 p1041 p1021
      have hn121 := ref56 p1020 p1039 p1040 p1038 p1041 p1021
      by_cases hm122 : c3 (node p1020 (node (node (node (node (node p1039 (node (node p1040 p1040) (node (node p1038 p1038) p1041))) p1020) (node (node (node p1039 (node (node p1040 p1040) (node (node p1038 p1038) p1041))) (node p1039 (node (node p1040 p1040) (node (node p1038 p1038) p1041)))) (node p1020 (node p1021 p1020)))) (node (node (node p1039 (node (node p1040 p1040) (node (node p1038 p1038) p1041))) p1020) (node (node (node p1039 (node (node p1040 p1040) (node (node p1038 p1038) p1041))) (node p1039 (node (node p1040 p1040) (node (node p1038 p1038) p1041)))) (node p1020 (node p1021 p1020))))) (node (node (node p1039 (node (node p1040 p1040) (node (node p1038 p1038) p1041))) (node p1039 (node (node p1040 p1040) (node (node p1038 p1038) p1041)))) (node p1040 p1040)))) (node (node (node (node p1039 (node (node p1040 p1040) (node (node p1038 p1038) p1041))) p1020) (node (node (node p1039 (node (node p1040 p1040) (node (node p1038 p1038) p1041))) (node p1039 (node (node p1040 p1040) (node (node p1038 p1038) p1041)))) (node p1020 (node p1021 p1020)))) (node (node (node p1039 (node (node p1040 p1040) (node (node p1038 p1038) p1041))) p1020) (node (node (node p1039 (node (node p1040 p1040) (node (node p1038 p1038) p1041))) (node p1039 (node (node p1040 p1040) (node (node p1038 p1038) p1041)))) (node p1020 (node p1021 p1020)))))
      · obtain ⟨p1043, p1044, p1045, p1046, p1047, ea123, eb124⟩ := c3_elim hm122
        have e125 := Tr.node.inj ea123
        have e126 := (e125.1).symm
        subst e126
        have e127 := Tr.node.inj e125.2
        have e128 := Tr.node.inj e127.1
        have e129 := Tr.node.inj e128.1
        have e130 := e129.1
        subst e130
        have e131 := Tr.node.inj e129.2
        have e132 := Tr.node.inj e131.1
        have e133 := e132.1
        subst e133
        have e134 := Tr.node.inj e131.2
        have e135 := e134.2
        subst e135
        have e136 := Tr.node.inj e127.2
        have e137 := e136.2
        subst e137
        rw [op_c3 p1043 (node (node p1039 (node (node p1040 p1040) (node (node p1038 p1038) p1041))) (node p1043 p1043)) (node p1039 (node (node p1040 p1040) (node (node p1038 p1038) p1041))) (node p1021 (node p1043 p1043)) (node p1040 p1040) hn120 hn121]
      rw [op_c4 p1020 (node p1039 (node (node p1040 p1040) (node (node p1038 p1038) p1041))) p1021 (node p1040 p1040) hn120 hn121 hm122]
    by_cases hm138 : c4 v2 (node p1019 p1019)
    · obtain ⟨p1048, p1049, p1050, p1051, ea139, eb140⟩ := c4_elim hm138
      have e141 := (ea139).symm
      subst e141
      have e142 := Tr.node.inj eb140
      have e143 := (e142.1).symm
      subst e143
      rw [op_c4 p1048 p1049 p1050 p1051 hm21 hm60 hm99]
      have hn144 := ref57 p1049 p1048 p1050
      have hn145 := ref58 p1049 p1048 p1050
      have hn146 := ref59 p1049 p1048 p1050
      have hn147 := ref60 p1049 p1048 p1050
      have hn148 := ref61 p1049 p1048 p1050
      rw [op_free hn144 hn145 hn146 hn147 hn148]
      have hn149 := ref62 p1049 p1048 p1050 p1020 p1021
      have hn150 := ref63 p1049 p1048 p1050 p1020 p1021
      have hn151 := ref64 p1049 p1048 p1050 p1020 p1021
      have hn152 := ref65 p1049 p1048 p1050 p1020 p1021
      have hn153 := ref66 p1049 p1048 p1050 p1020 p1021
      rw [op_free hn149 hn150 hn151 hn152 hn153]
      have hn154 := ref67 p1020 p1049 p1048 p1050 p1021
      have hn155 := ref68 p1020 p1049 p1048 p1050 p1021
      have hn156 := ref69 p1020 p1049 p1048 p1050 p1021
      have hn157 := ref70 p1020 p1049 p1048 p1050 p1021
      have hn158 := ref71 p1020 p1049 p1048 p1050 p1021
      rw [op_free hn154 hn155 hn156 hn157 hn158]
      have hn159 := ref72 p1020 p1049 p1048 p1050 p1021
      have hn160 := ref73 p1020 p1049 p1048 p1050 p1021
      by_cases hm161 : c3 (node p1020 (node (node (node (node (node (node p1049 p1048) (node (node p1049 p1049) (node p1048 (node p1050 p1048)))) p1020) (node (node (node (node p1049 p1048) (node (node p1049 p1049) (node p1048 (node p1050 p1048)))) (node (node p1049 p1048) (node (node p1049 p1049) (node p1048 (node p1050 p1048))))) (node p1020 (node p1021 p1020)))) (node (node (node (node p1049 p1048) (node (node p1049 p1049) (node p1048 (node p1050 p1048)))) p1020) (node (node (node (node p1049 p1048) (node (node p1049 p1049) (node p1048 (node p1050 p1048)))) (node (node p1049 p1048) (node (node p1049 p1049) (node p1048 (node p1050 p1048))))) (node p1020 (node p1021 p1020))))) (node (node (node (node p1049 p1048) (node (node p1049 p1049) (node p1048 (node p1050 p1048)))) (node (node p1049 p1048) (node (node p1049 p1049) (node p1048 (node p1050 p1048))))) (node p1049 p1049)))) (node (node (node (node (node p1049 p1048) (node (node p1049 p1049) (node p1048 (node p1050 p1048)))) p1020) (node (node (node (node p1049 p1048) (node (node p1049 p1049) (node p1048 (node p1050 p1048)))) (node (node p1049 p1048) (node (node p1049 p1049) (node p1048 (node p1050 p1048))))) (node p1020 (node p1021 p1020)))) (node (node (node (node p1049 p1048) (node (node p1049 p1049) (node p1048 (node p1050 p1048)))) p1020) (node (node (node (node p1049 p1048) (node (node p1049 p1049) (node p1048 (node p1050 p1048)))) (node (node p1049 p1048) (node (node p1049 p1049) (node p1048 (node p1050 p1048))))) (node p1020 (node p1021 p1020)))))
      · obtain ⟨p1052, p1053, p1054, p1055, p1056, ea162, eb163⟩ := c3_elim hm161
        have e164 := Tr.node.inj ea162
        have e165 := (e164.1).symm
        subst e165
        have e166 := Tr.node.inj e164.2
        have e167 := Tr.node.inj e166.1
        have e168 := Tr.node.inj e167.1
        have e169 := e168.1
        subst e169
        have e170 := Tr.node.inj e168.2
        have e171 := Tr.node.inj e170.1
        have e172 := e171.1
        subst e172
        have e173 := Tr.node.inj e170.2
        have e174 := e173.2
        subst e174
        have e175 := Tr.node.inj e166.2
        have e176 := e175.2
        subst e176
        rw [op_c3 p1052 (node (node (node p1049 p1048) (node (node p1049 p1049) (node p1048 (node p1050 p1048)))) (node p1052 p1052)) (node (node p1049 p1048) (node (node p1049 p1049) (node p1048 (node p1050 p1048)))) (node p1021 (node p1052 p1052)) (node p1049 p1049) hn159 hn160]
      rw [op_c4 p1020 (node (node p1049 p1048) (node (node p1049 p1049) (node p1048 (node p1050 p1048)))) p1021 (node p1049 p1049) hn159 hn160 hm161]
    by_cases hm177 : c5 v2 (node p1019 p1019)
    · obtain ⟨p1057, p1058, p1059, ea178, eb179⟩ := c5_elim hm177
      have e180 := (ea178).symm
      subst e180
      have e181 := Tr.node.inj eb179
      have e182 := e181.1
      subst e182
      rw [op_c5 p1057 p1019 p1059 hm21 hm60 hm99 hm138]
      have hn183 := ref74 p1019 p1057
      have hn184 := ref75 p1019 p1057
      have hn185 := ref76 p1019 p1057
      have hn186 := ref77 p1019 p1057
      have hn187 := ref78 p1019 p1057
      rw [op_free hn183 hn184 hn185 hn186 hn187]
      have hn188 := ref79 p1019 p1020 p1021 p1057
      have hn189 := ref80 p1019 p1020 p1021 p1057
      have hn190 := ref81 p1019 p1020 p1021 p1057
      have hn191 := ref82 p1019 p1020 p1021 p1057
      have hn192 := ref83 p1019 p1020 p1021 p1057
      rw [op_free hn188 hn189 hn190 hn191 hn192]
      have hn193 := ref84 p1020 p1019 p1021 p1057
      have hn194 := ref85 p1020 p1019 p1021 p1057
      have hn195 := ref86 p1020 p1019 p1021 p1057
      have hn196 := ref87 p1020 p1019 p1021 p1057
      have hn197 := ref88 p1020 p1019 p1021 p1057
      rw [op_free hn193 hn194 hn195 hn196 hn197]
      have hn198 := ref89 p1020 p1019 p1021 p1057
      have hn199 := ref90 p1020 p1019 p1021 p1057
      by_cases hm200 : c3 (node p1020 (node (node (node (node p1019 p1020) (node (node p1019 p1019) (node p1020 (node p1021 p1020)))) (node (node p1019 p1020) (node (node p1019 p1019) (node p1020 (node p1021 p1020))))) (node (node p1019 p1019) (node (node p1057 p1057) (node p1057 p1057))))) (node (node (node p1019 p1020) (node (node p1019 p1019) (node p1020 (node p1021 p1020)))) (node (node p1019 p1020) (node (node p1019 p1019) (node p1020 (node p1021 p1020)))))
      · obtain ⟨p1060, p1061, p1062, p1063, p1064, ea201, eb202⟩ := c3_elim hm200
        have e203 := Tr.node.inj ea201
        have e204 := (e203.1).symm
        subst e204
        have e205 := Tr.node.inj e203.2
        have e206 := Tr.node.inj e205.1
        have e207 := Tr.node.inj e206.1
        have e208 := e207.1
        subst e208
        have e209 := Tr.node.inj e207.2
        have e210 := Tr.node.inj e209.1
        have e211 := e210.1
        subst e211
        have e212 := Tr.node.inj e209.2
        have e213 := e212.2
        subst e213
        have e214 := Tr.node.inj e205.2
        have e215 := e214.2
        subst e215
        rw [op_c3 p1060 (node p1019 (node p1060 p1060)) p1019 (node p1021 (node p1060 p1060)) (node (node p1057 p1057) (node p1057 p1057)) hn198 hn199]
      rw [op_c4 p1020 p1019 p1021 (node (node p1057 p1057) (node p1057 p1057)) hn198 hn199 hm200]
    rw [op_free hm21 hm60 hm99 hm138 hm177]
    have hn216 := ref91 p1019 v2
    have hn217 := ref92 p1019 v2
    have hn218 := ref93 p1019 v2
    have hn219 := ref94 p1019 v2
    have hn220 := ref95 p1019 v2
    rw [op_free hn216 hn217 hn218 hn219 hn220]
    have hn221 := ref96 p1019 p1020 p1021 v2
    have hn222 := ref97 p1019 p1020 p1021 v2
    have hn223 := ref98 p1019 p1020 p1021 v2
    have hn224 := ref99 p1019 p1020 p1021 v2
    have hn225 := ref100 p1019 p1020 p1021 v2
    rw [op_free hn221 hn222 hn223 hn224 hn225]
    have hn226 := ref101 p1020 p1019 p1021 v2
    have hn227 := ref102 p1020 p1019 p1021 v2
    have hn228 := ref103 p1020 p1019 p1021 v2
    have hn229 := ref104 p1020 p1019 p1021 v2
    have hn230 := ref105 p1020 p1019 p1021 v2
    rw [op_free hn226 hn227 hn228 hn229 hn230]
    have hn231 := ref106 p1020 p1019 p1021 v2
    have hn232 := ref107 p1020 p1019 p1021 v2
    by_cases hm233 : c3 (node p1020 (node (node (node (node p1019 p1020) (node (node p1019 p1019) (node p1020 (node p1021 p1020)))) (node (node p1019 p1020) (node (node p1019 p1019) (node p1020 (node p1021 p1020))))) (node (node p1019 p1019) (node v2 (node p1019 p1019))))) (node (node (node p1019 p1020) (node (node p1019 p1019) (node p1020 (node p1021 p1020)))) (node (node p1019 p1020) (node (node p1019 p1019) (node p1020 (node p1021 p1020)))))
    · obtain ⟨p1065, p1066, p1067, p1068, p1069, ea234, eb235⟩ := c3_elim hm233
      have e236 := Tr.node.inj ea234
      have e237 := (e236.1).symm
      subst e237
      have e238 := Tr.node.inj e236.2
      have e239 := Tr.node.inj e238.1
      have e240 := Tr.node.inj e239.1
      have e241 := e240.1
      subst e241
      have e242 := Tr.node.inj e240.2
      have e243 := Tr.node.inj e242.1
      have e244 := e243.1
      subst e244
      have e245 := Tr.node.inj e242.2
      have e246 := e245.2
      subst e246
      have e247 := Tr.node.inj e238.2
      have e248 := e247.2
      subst e248
      rw [op_c3 p1065 (node p1019 (node p1065 p1065)) p1019 (node p1021 (node p1065 p1065)) (node v2 (node p1019 p1019)) hn231 hn232]
    rw [op_c4 p1020 p1019 p1021 (node v2 (node p1019 p1019)) hn231 hn232 hm233]
  by_cases hm249 : c2 v1 v0
  · obtain ⟨p1070, p1071, p1072, ea250, eb251⟩ := c2_elim hm249
    have e252 := (ea250).symm
    subst e252
    have e253 := (eb251).symm
    subst e253
    rw [op_c2 p1070 p1071 p1072 hm11]
    have hn254 := ref108 p1070 p1071 p1072
    have hn255 := ref109 p1070 p1071 p1072
    have hn256 := ref110 p1070 p1071 p1072
    have hn257 := ref111 p1070 p1071 p1072
    have hn258 := ref112 p1070 p1071 p1072
    rw [op_free hn254 hn255 hn256 hn257 hn258]
    by_cases hm259 : c1 v2 (node p1070 p1070)
    · obtain ⟨p1073, p1074, p1075, ea260, eb261⟩ := c1_elim hm259
      have e262 := (ea260).symm
      subst e262
      have e263 := Tr.node.inj eb261
      have e264 := e263.1
      subst e264
      rw [op_c1 p1070 p1074 p1075]
      have hn265 := ref6 p1070 p1074
      have hn266 := ref7 p1070 p1074
      have hn267 := ref8 p1070 p1074
      have hn268 := ref9 p1070 p1074
      have hn269 := ref10 p1070 p1074
      rw [op_free hn265 hn266 hn267 hn268 hn269]
      have hn270 := ref113 p1070 p1071 p1072 p1074
      have hn271 := ref114 p1070 p1071 p1072 p1074
      have hn272 := ref115 p1070 p1071 p1072 p1074
      have hn273 := ref116 p1070 p1071 p1072 p1074
      have hn274 := ref117 p1070 p1071 p1072 p1074
      rw [op_free hn270 hn271 hn272 hn273 hn274]
      have hn275 := ref118 p1071 p1070 p1072 p1074
      have hn276 := ref119 p1071 p1070 p1072 p1074
      have hn277 := ref120 p1071 p1070 p1072 p1074
      have hn278 := ref121 p1071 p1070 p1072 p1074
      have hn279 := ref122 p1071 p1070 p1072 p1074
      rw [op_free hn275 hn276 hn277 hn278 hn279]
      have hn280 := ref123 p1071 p1070 p1072 p1074
      have hn281 := ref124 p1071 p1070 p1072 p1074
      rw [op_c3 p1071 (node p1070 (node p1071 p1071)) p1070 p1072 p1074 hn280 hn281]
    by_cases hm282 : c2 v2 (node p1070 p1070)
    · obtain ⟨p1076, p1077, p1078, ea283, eb284⟩ := c2_elim hm282
      have e285 := (ea283).symm
      subst e285
      have e286 := Tr.node.inj eb284
      have e287 := e286.1
      subst e287
      rw [op_c2 p1070 p1077 p1078 hm259]
      have hn288 := ref23 p1070 p1077
      have hn289 := ref24 p1070 p1077
      have hn290 := ref25 p1070 p1077
      have hn291 := ref26 p1070 p1077
      have hn292 := ref27 p1070 p1077
      rw [op_free hn288 hn289 hn290 hn291 hn292]
      have hn293 := ref125 p1070 p1071 p1072 p1077
      have hn294 := ref126 p1070 p1071 p1072 p1077
      have hn295 := ref127 p1070 p1071 p1072 p1077
      have hn296 := ref128 p1070 p1071 p1072 p1077
      have hn297 := ref129 p1070 p1071 p1072 p1077
      rw [op_free hn293 hn294 hn295 hn296 hn297]
      have hn298 := ref130 p1071 p1070 p1072 p1077
      have hn299 := ref131 p1071 p1070 p1072 p1077
      have hn300 := ref132 p1071 p1070 p1072 p1077
      have hn301 := ref133 p1071 p1070 p1072 p1077
      have hn302 := ref134 p1071 p1070 p1072 p1077
      rw [op_free hn298 hn299 hn300 hn301 hn302]
      have hn303 := ref135 p1071 p1070 p1072 p1077
      have hn304 := ref136 p1071 p1070 p1072 p1077
      rw [op_c3 p1071 (node p1070 (node p1071 p1071)) p1070 p1072 (node p1077 p1077) hn303 hn304]
    by_cases hm305 : c3 v2 (node p1070 p1070)
    · obtain ⟨p1079, p1080, p1081, p1082, p1083, ea306, eb307⟩ := c3_elim hm305
      have e308 := (ea306).symm
      subst e308
      have e309 := Tr.node.inj eb307
      have e310 := (e309.1).symm
      subst e310
      rw [op_c3 p1079 p1080 p1081 p1082 p1083 hm259 hm282]
      have hn311 := ref40 p1080 p1081 p1079 p1082
      have hn312 := ref41 p1080 p1081 p1079 p1082
      have hn313 := ref42 p1080 p1081 p1079 p1082
      have hn314 := ref43 p1080 p1081 p1079 p1082
      have hn315 := ref44 p1080 p1081 p1079 p1082
      rw [op_free hn311 hn312 hn313 hn314 hn315]
      have hn316 := ref137 p1080 p1081 p1079 p1082 p1071 p1072
      have hn317 := ref138 p1080 p1081 p1079 p1082 p1071 p1072
      have hn318 := ref139 p1080 p1081 p1079 p1082 p1071 p1072
      have hn319 := ref140 p1080 p1081 p1079 p1082 p1071 p1072
      have hn320 := ref141 p1080 p1081 p1079 p1082 p1071 p1072
      rw [op_free hn316 hn317 hn318 hn319 hn320]
      have hn321 := ref142 p1071 p1080 p1081 p1079 p1082 p1072
      have hn322 := ref143 p1071 p1080 p1081 p1079 p1082 p1072
      have hn323 := ref144 p1071 p1080 p1081 p1079 p1082 p1072
      have hn324 := ref145 p1071 p1080 p1081 p1079 p1082 p1072
      have hn325 := ref146 p1071 p1080 p1081 p1079 p1082 p1072
      rw [op_free hn321 hn322 hn323 hn324 hn325]
      have hn326 := ref147 p1071 p1080 p1081 p1079 p1082 p1072
      have hn327 := ref148 p1071 p1080 p1081 p1079 p1082 p1072
      rw [op_c3 p1071 (node (node p1080 (node (node p1081 p1081) (node (node p1079 p1079) p1082))) (node p1071 p1071)) (node p1080 (node (node p1081 p1081) (node (node p1079 p1079) p1082))) p1072 (node p1081 p1081) hn326 hn327]
    by_cases hm328 : c4 v2 (node p1070 p1070)
    · obtain ⟨p1084, p1085, p1086, p1087, ea329, eb330⟩ := c4_elim hm328
      have e331 := (ea329).symm
      subst e331
      have e332 := Tr.node.inj eb330
      have e333 := (e332.1).symm
      subst e333
      rw [op_c4 p1084 p1085 p1086 p1087 hm259 hm282 hm305]
      have hn334 := ref57 p1085 p1084 p1086
      have hn335 := ref58 p1085 p1084 p1086
      have hn336 := ref59 p1085 p1084 p1086
      have hn337 := ref60 p1085 p1084 p1086
      have hn338 := ref61 p1085 p1084 p1086
      rw [op_free hn334 hn335 hn336 hn337 hn338]
      have hn339 := ref149 p1085 p1084 p1086 p1071 p1072
      have hn340 := ref150 p1085 p1084 p1086 p1071 p1072
      have hn341 := ref151 p1085 p1084 p1086 p1071 p1072
      have hn342 := ref152 p1085 p1084 p1086 p1071 p1072
      have hn343 := ref153 p1085 p1084 p1086 p1071 p1072
      rw [op_free hn339 hn340 hn341 hn342 hn343]
      have hn344 := ref154 p1071 p1085 p1084 p1086 p1072
      have hn345 := ref155 p1071 p1085 p1084 p1086 p1072
      have hn346 := ref156 p1071 p1085 p1084 p1086 p1072
      have hn347 := ref157 p1071 p1085 p1084 p1086 p1072
      have hn348 := ref158 p1071 p1085 p1084 p1086 p1072
      rw [op_free hn344 hn345 hn346 hn347 hn348]
      have hn349 := ref159 p1071 p1085 p1084 p1086 p1072
      have hn350 := ref160 p1071 p1085 p1084 p1086 p1072
      rw [op_c3 p1071 (node (node (node p1085 p1084) (node (node p1085 p1085) (node p1084 (node p1086 p1084)))) (node p1071 p1071)) (node (node p1085 p1084) (node (node p1085 p1085) (node p1084 (node p1086 p1084)))) p1072 (node p1085 p1085) hn349 hn350]
    by_cases hm351 : c5 v2 (node p1070 p1070)
    · obtain ⟨p1088, p1089, p1090, ea352, eb353⟩ := c5_elim hm351
      have e354 := (ea352).symm
      subst e354
      have e355 := Tr.node.inj eb353
      have e356 := e355.1
      subst e356
      rw [op_c5 p1088 p1070 p1090 hm259 hm282 hm305 hm328]
      have hn357 := ref74 p1070 p1088
      have hn358 := ref75 p1070 p1088
      have hn359 := ref76 p1070 p1088
      have hn360 := ref77 p1070 p1088
      have hn361 := ref78 p1070 p1088
      rw [op_free hn357 hn358 hn359 hn360 hn361]
      have hn362 := ref161 p1070 p1071 p1072 p1088
      have hn363 := ref162 p1070 p1071 p1072 p1088
      have hn364 := ref163 p1070 p1071 p1072 p1088
      have hn365 := ref164 p1070 p1071 p1072 p1088
      have hn366 := ref165 p1070 p1071 p1072 p1088
      rw [op_free hn362 hn363 hn364 hn365 hn366]
      have hn367 := ref166 p1071 p1070 p1072 p1088
      have hn368 := ref167 p1071 p1070 p1072 p1088
      have hn369 := ref168 p1071 p1070 p1072 p1088
      have hn370 := ref169 p1071 p1070 p1072 p1088
      have hn371 := ref170 p1071 p1070 p1072 p1088
      rw [op_free hn367 hn368 hn369 hn370 hn371]
      have hn372 := ref171 p1071 p1070 p1072 p1088
      have hn373 := ref172 p1071 p1070 p1072 p1088
      rw [op_c3 p1071 (node p1070 (node p1071 p1071)) p1070 p1072 (node (node p1088 p1088) (node p1088 p1088)) hn372 hn373]
    rw [op_free hm259 hm282 hm305 hm328 hm351]
    have hn374 := ref91 p1070 v2
    have hn375 := ref92 p1070 v2
    have hn376 := ref93 p1070 v2
    have hn377 := ref94 p1070 v2
    have hn378 := ref95 p1070 v2
    rw [op_free hn374 hn375 hn376 hn377 hn378]
    have hn379 := ref173 p1070 p1071 p1072 v2
    have hn380 := ref174 p1070 p1071 p1072 v2
    have hn381 := ref175 p1070 p1071 p1072 v2
    have hn382 := ref176 p1070 p1071 p1072 v2
    have hn383 := ref177 p1070 p1071 p1072 v2
    rw [op_free hn379 hn380 hn381 hn382 hn383]
    have hn384 := ref178 p1071 p1070 p1072 v2
    have hn385 := ref179 p1071 p1070 p1072 v2
    have hn386 := ref180 p1071 p1070 p1072 v2
    have hn387 := ref181 p1071 p1070 p1072 v2
    have hn388 := ref182 p1071 p1070 p1072 v2
    rw [op_free hn384 hn385 hn386 hn387 hn388]
    have hn389 := ref183 p1071 p1070 p1072 v2
    have hn390 := ref184 p1071 p1070 p1072 v2
    rw [op_c3 p1071 (node p1070 (node p1071 p1071)) p1070 p1072 (node v2 (node p1070 p1070)) hn389 hn390]
  by_cases hm391 : c3 v1 v0
  · obtain ⟨p1091, p1092, p1093, p1094, p1095, ea392, eb393⟩ := c3_elim hm391
    have e394 := (ea392).symm
    subst e394
    have e395 := (eb393).symm
    subst e395
    rw [op_c3 p1091 p1092 p1093 p1094 p1095 hm11 hm249]
    have hn396 := ref185 p1091 p1092 p1093 p1094 p1095
    have hn397 := ref186 p1091 p1092 p1093 p1094 p1095
    have hn398 := ref187 p1091 p1092 p1093 p1094 p1095
    have hn399 := ref188 p1091 p1092 p1093 p1094 p1095
    have hn400 := ref189 p1091 p1092 p1093 p1094 p1095
    rw [op_free hn396 hn397 hn398 hn399 hn400]
    by_cases hm401 : c1 v2 (node (node p1092 (node (node p1093 p1093) (node (node p1091 p1091) p1094))) (node p1092 (node (node p1093 p1093) (node (node p1091 p1091) p1094))))
    · obtain ⟨p1096, p1097, p1098, ea402, eb403⟩ := c1_elim hm401
      have e404 := (ea402).symm
      subst e404
      have e405 := Tr.node.inj eb403
      have e406 := e405.1
      subst e406
      rw [op_c1 (node p1092 (node (node p1093 p1093) (node (node p1091 p1091) p1094))) p1097 p1098]
      have hn407 := ref190 p1092 p1093 p1091 p1094 p1097
      have hn408 := ref191 p1092 p1093 p1091 p1094 p1097
      have hn409 := ref192 p1092 p1093 p1091 p1094 p1097
      have hn410 := ref193 p1092 p1093 p1091 p1094 p1097
      have hn411 := ref194 p1092 p1093 p1091 p1094 p1097
      rw [op_free hn407 hn408 hn409 hn410 hn411]
      have hn412 := ref195 p1091 p1092 p1093 p1094 p1095 p1097
      have hn413 := ref196 p1091 p1092 p1093 p1094 p1095 p1097
      have hn414 := ref197 p1091 p1092 p1093 p1094 p1095 p1097
      have hn415 := ref198 p1091 p1092 p1093 p1094 p1095 p1097
      have hn416 := ref199 p1091 p1092 p1093 p1094 p1095 p1097
      rw [op_free hn412 hn413 hn414 hn415 hn416]
      have hn417 := ref200 p1093 p1091 p1092 p1094 p1095 p1097
      have hn418 := ref201 p1093 p1091 p1092 p1094 p1095 p1097
      have hn419 := ref202 p1093 p1091 p1092 p1094 p1095 p1097
      have hn420 := ref203 p1093 p1091 p1092 p1094 p1095 p1097
      have hn421 := ref204 p1093 p1091 p1092 p1094 p1095 p1097
      rw [op_free hn417 hn418 hn419 hn420 hn421]
      have hn422 := ref205 p1093 p1091 p1092 p1094 p1095 p1097
      have hn423 := ref206 p1093 p1091 p1092 p1094 p1095 p1097
      rw [op_c3 p1093 (node p1091 p1091) (node p1092 (node (node p1093 p1093) (node (node p1091 p1091) p1094))) p1095 p1097 hn422 hn423]
    by_cases hm424 : c2 v2 (node (node p1092 (node (node p1093 p1093) (node (node p1091 p1091) p1094))) (node p1092 (node (node p1093 p1093) (node (node p1091 p1091) p1094))))
    · obtain ⟨p1099, p1100, p1101, ea425, eb426⟩ := c2_elim hm424
      have e427 := (ea425).symm
      subst e427
      have e428 := Tr.node.inj eb426
      have e429 := e428.1
      subst e429
      rw [op_c2 (node p1092 (node (node p1093 p1093) (node (node p1091 p1091) p1094))) p1100 p1101 hm401]
      have hn430 := ref207 p1092 p1093 p1091 p1094 p1100
      have hn431 := ref208 p1092 p1093 p1091 p1094 p1100
      have hn432 := ref209 p1092 p1093 p1091 p1094 p1100
      have hn433 := ref210 p1092 p1093 p1091 p1094 p1100
      have hn434 := ref211 p1092 p1093 p1091 p1094 p1100
      rw [op_free hn430 hn431 hn432 hn433 hn434]
      have hn435 := ref212 p1091 p1092 p1093 p1094 p1095 p1100
      have hn436 := ref213 p1091 p1092 p1093 p1094 p1095 p1100
      have hn437 := ref214 p1091 p1092 p1093 p1094 p1095 p1100
      have hn438 := ref215 p1091 p1092 p1093 p1094 p1095 p1100
      have hn439 := ref216 p1091 p1092 p1093 p1094 p1095 p1100
      rw [op_free hn435 hn436 hn437 hn438 hn439]
      have hn440 := ref217 p1093 p1091 p1092 p1094 p1095 p1100
      have hn441 := ref218 p1093 p1091 p1092 p1094 p1095 p1100
      have hn442 := ref219 p1093 p1091 p1092 p1094 p1095 p1100
      have hn443 := ref220 p1093 p1091 p1092 p1094 p1095 p1100
      have hn444 := ref221 p1093 p1091 p1092 p1094 p1095 p1100
      rw [op_free hn440 hn441 hn442 hn443 hn444]
      have hn445 := ref222 p1093 p1091 p1092 p1094 p1095 p1100
      have hn446 := ref223 p1093 p1091 p1092 p1094 p1095 p1100
      rw [op_c3 p1093 (node p1091 p1091) (node p1092 (node (node p1093 p1093) (node (node p1091 p1091) p1094))) p1095 (node p1100 p1100) hn445 hn446]
    by_cases hm447 : c3 v2 (node (node p1092 (node (node p1093 p1093) (node (node p1091 p1091) p1094))) (node p1092 (node (node p1093 p1093) (node (node p1091 p1091) p1094))))
    · obtain ⟨p1102, p1103, p1104, p1105, p1106, ea448, eb449⟩ := c3_elim hm447
      have e450 := (ea448).symm
      subst e450
      have e451 := Tr.node.inj eb449
      have e452 := Tr.node.inj e451.1
      have e453 := e452.1
      subst e453
      have e454 := Tr.node.inj e452.2
      have e455 := Tr.node.inj e454.1
      have e456 := e455.1
      subst e456
      have e457 := Tr.node.inj e454.2
      have e458 := Tr.node.inj e457.1
      have e459 := e458.1
      subst e459
      have e460 := e457.2
      subst e460
      rw [op_c3 p1091 p1092 p1093 p1094 p1106 hm401 hm424]
      have hn461 := ref40 p1092 p1093 p1091 p1094
      have hn462 := ref41 p1092 p1093 p1091 p1094
      have hn463 := ref42 p1092 p1093 p1091 p1094
      have hn464 := ref43 p1092 p1093 p1091 p1094
      have hn465 := ref44 p1092 p1093 p1091 p1094
      rw [op_free hn461 hn462 hn463 hn464 hn465]
      have hn466 := ref224 p1091 p1092 p1093 p1094 p1095
      have hn467 := ref225 p1091 p1092 p1093 p1094 p1095
      have hn468 := ref226 p1091 p1092 p1093 p1094 p1095
      have hn469 := ref227 p1091 p1092 p1093 p1094 p1095
      have hn470 := ref228 p1091 p1092 p1093 p1094 p1095
      rw [op_free hn466 hn467 hn468 hn469 hn470]
      have hn471 := ref229 p1093 p1091 p1092 p1094 p1095
      have hn472 := ref230 p1093 p1091 p1092 p1094 p1095
      have hn473 := ref231 p1093 p1091 p1092 p1094 p1095
      have hn474 := ref232 p1093 p1091 p1092 p1094 p1095
      have hn475 := ref233 p1093 p1091 p1092 p1094 p1095
      rw [op_free hn471 hn472 hn473 hn474 hn475]
      have hn476 := ref234 p1093 p1091 p1092 p1094 p1095
      have hn477 := ref235 p1093 p1091 p1092 p1094 p1095
      rw [op_c3 p1093 (node p1091 p1091) (node p1092 (node (node p1093 p1093) (node (node p1091 p1091) p1094))) p1095 (node p1093 p1093) hn476 hn477]
    have hn478 := ref236 v2 p1092 p1093 p1091 p1094 hm447
    by_cases hm479 : c5 v2 (node (node p1092 (node (node p1093 p1093) (node (node p1091 p1091) p1094))) (node p1092 (node (node p1093 p1093) (node (node p1091 p1091) p1094))))
    · obtain ⟨p1107, p1108, p1109, ea480, eb481⟩ := c5_elim hm479
      have e482 := (ea480).symm
      subst e482
      have e483 := Tr.node.inj eb481
      have e484 := e483.1
      subst e484
      rw [op_c5 p1107 (node p1092 (node (node p1093 p1093) (node (node p1091 p1091) p1094))) p1109 hm401 hm424 hm447 hn478]
      have hn485 := ref237 p1092 p1093 p1091 p1094 p1107
      have hn486 := ref238 p1092 p1093 p1091 p1094 p1107
      have hn487 := ref239 p1092 p1093 p1091 p1094 p1107
      have hn488 := ref240 p1092 p1093 p1091 p1094 p1107
      have hn489 := ref241 p1092 p1093 p1091 p1094 p1107
      rw [op_free hn485 hn486 hn487 hn488 hn489]
      have hn490 := ref242 p1091 p1092 p1093 p1094 p1095 p1107
      have hn491 := ref243 p1091 p1092 p1093 p1094 p1095 p1107
      have hn492 := ref244 p1091 p1092 p1093 p1094 p1095 p1107
      have hn493 := ref245 p1091 p1092 p1093 p1094 p1095 p1107
      have hn494 := ref246 p1091 p1092 p1093 p1094 p1095 p1107
      rw [op_free hn490 hn491 hn492 hn493 hn494]
      have hn495 := ref247 p1093 p1091 p1092 p1094 p1095 p1107
      have hn496 := ref248 p1093 p1091 p1092 p1094 p1095 p1107
      have hn497 := ref249 p1093 p1091 p1092 p1094 p1095 p1107
      have hn498 := ref250 p1093 p1091 p1092 p1094 p1095 p1107
      have hn499 := ref251 p1093 p1091 p1092 p1094 p1095 p1107
      rw [op_free hn495 hn496 hn497 hn498 hn499]
      have hn500 := ref252 p1093 p1091 p1092 p1094 p1095 p1107
      have hn501 := ref253 p1093 p1091 p1092 p1094 p1095 p1107
      rw [op_c3 p1093 (node p1091 p1091) (node p1092 (node (node p1093 p1093) (node (node p1091 p1091) p1094))) p1095 (node (node p1107 p1107) (node p1107 p1107)) hn500 hn501]
    rw [op_free hm401 hm424 hm447 hn478 hm479]
    have hn502 := ref254 p1092 p1093 p1091 p1094 v2
    have hn503 := ref255 p1092 p1093 p1091 p1094 v2
    have hn504 := ref256 p1092 p1093 p1091 p1094 v2
    have hn505 := ref257 p1092 p1093 p1091 p1094 v2
    have hn506 := ref258 p1092 p1093 p1091 p1094 v2
    rw [op_free hn502 hn503 hn504 hn505 hn506]
    have hn507 := ref259 p1091 p1092 p1093 p1094 p1095 v2
    have hn508 := ref260 p1091 p1092 p1093 p1094 p1095 v2
    have hn509 := ref261 p1091 p1092 p1093 p1094 p1095 v2
    have hn510 := ref262 p1091 p1092 p1093 p1094 p1095 v2
    have hn511 := ref263 p1091 p1092 p1093 p1094 p1095 v2
    rw [op_free hn507 hn508 hn509 hn510 hn511]
    have hn512 := ref264 p1093 p1091 p1092 p1094 p1095 v2
    have hn513 := ref265 p1093 p1091 p1092 p1094 p1095 v2
    have hn514 := ref266 p1093 p1091 p1092 p1094 p1095 v2
    have hn515 := ref267 p1093 p1091 p1092 p1094 p1095 v2
    have hn516 := ref268 p1093 p1091 p1092 p1094 p1095 v2
    rw [op_free hn512 hn513 hn514 hn515 hn516]
    have hn517 := ref269 p1093 p1091 p1092 p1094 p1095 v2
    have hn518 := ref270 p1093 p1091 p1092 p1094 p1095 v2
    rw [op_c3 p1093 (node p1091 p1091) (node p1092 (node (node p1093 p1093) (node (node p1091 p1091) p1094))) p1095 (node v2 (node (node p1092 (node (node p1093 p1093) (node (node p1091 p1091) p1094))) (node p1092 (node (node p1093 p1093) (node (node p1091 p1091) p1094))))) hn517 hn518]
  by_cases hm519 : c4 v1 v0
  · obtain ⟨p1110, p1111, p1112, p1113, ea520, eb521⟩ := c4_elim hm519
    have e522 := (ea520).symm
    subst e522
    have e523 := (eb521).symm
    subst e523
    rw [op_c4 p1110 p1111 p1112 p1113 hm11 hm249 hm391]
    have hn524 := ref271 p1110 p1111 p1112 p1113
    have hn525 := ref272 p1110 p1111 p1112 p1113
    have hn526 := ref273 p1110 p1111 p1112 p1113
    have hn527 := ref274 p1110 p1111 p1112 p1113
    have hn528 := ref275 p1110 p1111 p1112 p1113
    rw [op_free hn524 hn525 hn526 hn527 hn528]
    by_cases hm529 : c1 v2 (node (node (node p1111 p1110) (node (node p1111 p1111) (node p1110 (node p1112 p1110)))) (node (node p1111 p1110) (node (node p1111 p1111) (node p1110 (node p1112 p1110)))))
    · obtain ⟨p1114, p1115, p1116, ea530, eb531⟩ := c1_elim hm529
      have e532 := (ea530).symm
      subst e532
      have e533 := Tr.node.inj eb531
      have e534 := e533.1
      subst e534
      rw [op_c1 (node (node p1111 p1110) (node (node p1111 p1111) (node p1110 (node p1112 p1110)))) p1115 p1116]
      have hn535 := ref276 p1111 p1110 p1112 p1115
      have hn536 := ref277 p1111 p1110 p1112 p1115
      have hn537 := ref278 p1111 p1110 p1112 p1115
      have hn538 := ref279 p1111 p1110 p1112 p1115
      have hn539 := ref280 p1111 p1110 p1112 p1115
      rw [op_free hn535 hn536 hn537 hn538 hn539]
      have hn540 := ref281 p1110 p1111 p1112 p1113 p1115
      have hn541 := ref282 p1110 p1111 p1112 p1113 p1115
      have hn542 := ref283 p1110 p1111 p1112 p1113 p1115
      have hn543 := ref284 p1110 p1111 p1112 p1113 p1115
      have hn544 := ref285 p1110 p1111 p1112 p1113 p1115
      rw [op_free hn540 hn541 hn542 hn543 hn544]
      have hn545 := ref286 p1111 p1110 p1112 p1113 p1115
      have hn546 := ref287 p1111 p1110 p1112 p1113 p1115
      have hn547 := ref288 p1111 p1110 p1112 p1113 p1115
      have hn548 := ref289 p1111 p1110 p1112 p1113 p1115
      have hn549 := ref290 p1111 p1110 p1112 p1113 p1115
      rw [op_free hn545 hn546 hn547 hn548 hn549]
      have hn550 := ref291 p1111 p1110 p1112 p1113 p1115
      have hn551 := ref292 p1111 p1110 p1112 p1113 p1115
      rw [op_c3 p1111 p1110 (node (node p1111 p1110) (node (node p1111 p1111) (node p1110 (node p1112 p1110)))) p1113 p1115 hn550 hn551]
    by_cases hm552 : c2 v2 (node (node (node p1111 p1110) (node (node p1111 p1111) (node p1110 (node p1112 p1110)))) (node (node p1111 p1110) (node (node p1111 p1111) (node p1110 (node p1112 p1110)))))
    · obtain ⟨p1117, p1118, p1119, ea553, eb554⟩ := c2_elim hm552
      have e555 := (ea553).symm
      subst e555
      have e556 := Tr.node.inj eb554
      have e557 := e556.1
      subst e557
      rw [op_c2 (node (node p1111 p1110) (node (node p1111 p1111) (node p1110 (node p1112 p1110)))) p1118 p1119 hm529]
      have hn558 := ref293 p1111 p1110 p1112 p1118
      have hn559 := ref294 p1111 p1110 p1112 p1118
      have hn560 := ref295 p1111 p1110 p1112 p1118
      have hn561 := ref296 p1111 p1110 p1112 p1118
      have hn562 := ref297 p1111 p1110 p1112 p1118
      rw [op_free hn558 hn559 hn560 hn561 hn562]
      have hn563 := ref298 p1110 p1111 p1112 p1113 p1118
      have hn564 := ref299 p1110 p1111 p1112 p1113 p1118
      have hn565 := ref300 p1110 p1111 p1112 p1113 p1118
      have hn566 := ref301 p1110 p1111 p1112 p1113 p1118
      have hn567 := ref302 p1110 p1111 p1112 p1113 p1118
      rw [op_free hn563 hn564 hn565 hn566 hn567]
      have hn568 := ref303 p1111 p1110 p1112 p1113 p1118
      have hn569 := ref304 p1111 p1110 p1112 p1113 p1118
      have hn570 := ref305 p1111 p1110 p1112 p1113 p1118
      have hn571 := ref306 p1111 p1110 p1112 p1113 p1118
      have hn572 := ref307 p1111 p1110 p1112 p1113 p1118
      rw [op_free hn568 hn569 hn570 hn571 hn572]
      have hn573 := ref308 p1111 p1110 p1112 p1113 p1118
      have hn574 := ref309 p1111 p1110 p1112 p1113 p1118
      rw [op_c3 p1111 p1110 (node (node p1111 p1110) (node (node p1111 p1111) (node p1110 (node p1112 p1110)))) p1113 (node p1118 p1118) hn573 hn574]
    have hn575 := ref310 v2 p1111 p1110 p1112 p1113 hm391
    by_cases hm576 : c4 v2 (node (node (node p1111 p1110) (node (node p1111 p1111) (node p1110 (node p1112 p1110)))) (node (node p1111 p1110) (node (node p1111 p1111) (node p1110 (node p1112 p1110)))))
    · obtain ⟨p1120, p1121, p1122, p1123, ea577, eb578⟩ := c4_elim hm576
      have e579 := (ea577).symm
      subst e579
      have e580 := Tr.node.inj eb578
      have e581 := Tr.node.inj e580.1
      have e582 := Tr.node.inj e581.1
      have e583 := e582.1
      subst e583
      have e584 := e582.2
      subst e584
      have e585 := Tr.node.inj e581.2
      have e586 := Tr.node.inj e585.2
      have e587 := Tr.node.inj e586.2
      have e588 := e587.1
      subst e588
      rw [op_c4 p1110 p1111 p1112 p1123 hm529 hm552 hn575]
      have hn589 := ref57 p1111 p1110 p1112
      have hn590 := ref58 p1111 p1110 p1112
      have hn591 := ref59 p1111 p1110 p1112
      have hn592 := ref60 p1111 p1110 p1112
      have hn593 := ref61 p1111 p1110 p1112
      rw [op_free hn589 hn590 hn591 hn592 hn593]
      have hn594 := ref311 p1110 p1111 p1112 p1113
      have hn595 := ref312 p1110 p1111 p1112 p1113
      have hn596 := ref313 p1110 p1111 p1112 p1113
      have hn597 := ref314 p1110 p1111 p1112 p1113
      have hn598 := ref315 p1110 p1111 p1112 p1113
      rw [op_free hn594 hn595 hn596 hn597 hn598]
      have hn599 := ref316 p1111 p1110 p1112 p1113
      have hn600 := ref317 p1111 p1110 p1112 p1113
      have hn601 := ref318 p1111 p1110 p1112 p1113
      have hn602 := ref319 p1111 p1110 p1112 p1113
      have hn603 := ref320 p1111 p1110 p1112 p1113
      rw [op_free hn599 hn600 hn601 hn602 hn603]
      have hn604 := ref321 p1111 p1110 p1112 p1113
      have hn605 := ref322 p1111 p1110 p1112 p1113
      rw [op_c3 p1111 p1110 (node (node p1111 p1110) (node (node p1111 p1111) (node p1110 (node p1112 p1110)))) p1113 (node p1111 p1111) hn604 hn605]
    by_cases hm606 : c5 v2 (node (node (node p1111 p1110) (node (node p1111 p1111) (node p1110 (node p1112 p1110)))) (node (node p1111 p1110) (node (node p1111 p1111) (node p1110 (node p1112 p1110)))))
    · obtain ⟨p1124, p1125, p1126, ea607, eb608⟩ := c5_elim hm606
      have e609 := (ea607).symm
      subst e609
      have e610 := Tr.node.inj eb608
      have e611 := e610.1
      subst e611
      rw [op_c5 p1124 (node (node p1111 p1110) (node (node p1111 p1111) (node p1110 (node p1112 p1110)))) p1126 hm529 hm552 hn575 hm576]
      have hn612 := ref323 p1111 p1110 p1112 p1124
      have hn613 := ref324 p1111 p1110 p1112 p1124
      have hn614 := ref325 p1111 p1110 p1112 p1124
      have hn615 := ref326 p1111 p1110 p1112 p1124
      have hn616 := ref327 p1111 p1110 p1112 p1124
      rw [op_free hn612 hn613 hn614 hn615 hn616]
      have hn617 := ref328 p1110 p1111 p1112 p1113 p1124
      have hn618 := ref329 p1110 p1111 p1112 p1113 p1124
      have hn619 := ref330 p1110 p1111 p1112 p1113 p1124
      have hn620 := ref331 p1110 p1111 p1112 p1113 p1124
      have hn621 := ref332 p1110 p1111 p1112 p1113 p1124
      rw [op_free hn617 hn618 hn619 hn620 hn621]
      have hn622 := ref333 p1111 p1110 p1112 p1113 p1124
      have hn623 := ref334 p1111 p1110 p1112 p1113 p1124
      have hn624 := ref335 p1111 p1110 p1112 p1113 p1124
      have hn625 := ref336 p1111 p1110 p1112 p1113 p1124
      have hn626 := ref337 p1111 p1110 p1112 p1113 p1124
      rw [op_free hn622 hn623 hn624 hn625 hn626]
      have hn627 := ref338 p1111 p1110 p1112 p1113 p1124
      have hn628 := ref339 p1111 p1110 p1112 p1113 p1124
      rw [op_c3 p1111 p1110 (node (node p1111 p1110) (node (node p1111 p1111) (node p1110 (node p1112 p1110)))) p1113 (node (node p1124 p1124) (node p1124 p1124)) hn627 hn628]
    rw [op_free hm529 hm552 hn575 hm576 hm606]
    have hn629 := ref340 p1111 p1110 p1112 v2
    have hn630 := ref341 p1111 p1110 p1112 v2
    have hn631 := ref342 p1111 p1110 p1112 v2
    have hn632 := ref343 p1111 p1110 p1112 v2
    have hn633 := ref344 p1111 p1110 p1112 v2
    rw [op_free hn629 hn630 hn631 hn632 hn633]
    have hn634 := ref345 p1110 p1111 p1112 p1113 v2
    have hn635 := ref346 p1110 p1111 p1112 p1113 v2
    have hn636 := ref347 p1110 p1111 p1112 p1113 v2
    have hn637 := ref348 p1110 p1111 p1112 p1113 v2
    have hn638 := ref349 p1110 p1111 p1112 p1113 v2
    rw [op_free hn634 hn635 hn636 hn637 hn638]
    have hn639 := ref350 p1111 p1110 p1112 p1113 v2
    have hn640 := ref351 p1111 p1110 p1112 p1113 v2
    have hn641 := ref352 p1111 p1110 p1112 p1113 v2
    have hn642 := ref353 p1111 p1110 p1112 p1113 v2
    have hn643 := ref354 p1111 p1110 p1112 p1113 v2
    rw [op_free hn639 hn640 hn641 hn642 hn643]
    have hn644 := ref355 p1111 p1110 p1112 p1113 v2
    have hn645 := ref356 p1111 p1110 p1112 p1113 v2
    rw [op_c3 p1111 p1110 (node (node p1111 p1110) (node (node p1111 p1111) (node p1110 (node p1112 p1110)))) p1113 (node v2 (node (node (node p1111 p1110) (node (node p1111 p1111) (node p1110 (node p1112 p1110)))) (node (node p1111 p1110) (node (node p1111 p1111) (node p1110 (node p1112 p1110)))))) hn644 hn645]
  by_cases hm646 : c5 v1 v0
  · obtain ⟨p1127, p1128, p1129, ea647, eb648⟩ := c5_elim hm646
    have e649 := (ea647).symm
    subst e649
    have e650 := (eb648).symm
    subst e650
    rw [op_c5 p1127 p1128 p1129 hm11 hm249 hm391 hm519]
    have hn651 := ref357 p1127 p1128 p1129
    have hn652 := ref358 p1127 p1128 p1129
    have hn653 := ref359 p1127 p1128 p1129
    have hn654 := ref360 p1127 p1128 p1129
    have hn655 := ref361 p1127 p1128 p1129
    rw [op_free hn651 hn652 hn653 hn654 hn655]
    by_cases hm656 : c1 v2 (node p1128 p1128)
    · obtain ⟨p1130, p1131, p1132, ea657, eb658⟩ := c1_elim hm656
      have e659 := (ea657).symm
      subst e659
      have e660 := Tr.node.inj eb658
      have e661 := e660.1
      subst e661
      rw [op_c1 p1128 p1131 p1132]
      have hn662 := ref6 p1128 p1131
      have hn663 := ref7 p1128 p1131
      have hn664 := ref8 p1128 p1131
      have hn665 := ref9 p1128 p1131
      have hn666 := ref10 p1128 p1131
      rw [op_free hn662 hn663 hn664 hn665 hn666]
      have hn667 := ref362 p1127 p1128 p1129 p1131
      have hn668 := ref363 p1127 p1128 p1129 p1131
      have hn669 := ref364 p1127 p1128 p1129 p1131
      have hn670 := ref365 p1127 p1128 p1129 p1131
      have hn671 := ref366 p1127 p1128 p1129 p1131
      rw [op_free hn667 hn668 hn669 hn670 hn671]
      have hn672 := ref367 p1127 p1128 p1129 p1131
      have hn673 := ref368 p1127 p1128 p1129 p1131
      have hn674 := ref369 p1127 p1128 p1129 p1131
      have hn675 := ref370 p1127 p1128 p1129 p1131
      have hn676 := ref371 p1127 p1128 p1129 p1131
      rw [op_free hn672 hn673 hn674 hn675 hn676]
      have hn677 := ref372 p1127 p1128 p1129 p1131
      have hn678 := ref373 p1127 p1128 p1129 p1131
      rw [op_c3 (node p1127 p1127) (node p1127 p1127) p1128 p1129 p1131 hn677 hn678]
    by_cases hm679 : c2 v2 (node p1128 p1128)
    · obtain ⟨p1133, p1134, p1135, ea680, eb681⟩ := c2_elim hm679
      have e682 := (ea680).symm
      subst e682
      have e683 := Tr.node.inj eb681
      have e684 := e683.1
      subst e684
      rw [op_c2 p1128 p1134 p1135 hm656]
      have hn685 := ref23 p1128 p1134
      have hn686 := ref24 p1128 p1134
      have hn687 := ref25 p1128 p1134
      have hn688 := ref26 p1128 p1134
      have hn689 := ref27 p1128 p1134
      rw [op_free hn685 hn686 hn687 hn688 hn689]
      have hn690 := ref374 p1127 p1128 p1129 p1134
      have hn691 := ref375 p1127 p1128 p1129 p1134
      have hn692 := ref376 p1127 p1128 p1129 p1134
      have hn693 := ref377 p1127 p1128 p1129 p1134
      have hn694 := ref378 p1127 p1128 p1129 p1134
      rw [op_free hn690 hn691 hn692 hn693 hn694]
      have hn695 := ref379 p1127 p1128 p1129 p1134
      have hn696 := ref380 p1127 p1128 p1129 p1134
      have hn697 := ref381 p1127 p1128 p1129 p1134
      have hn698 := ref382 p1127 p1128 p1129 p1134
      have hn699 := ref383 p1127 p1128 p1129 p1134
      rw [op_free hn695 hn696 hn697 hn698 hn699]
      have hn700 := ref384 p1127 p1128 p1129 p1134
      have hn701 := ref385 p1127 p1128 p1129 p1134
      rw [op_c3 (node p1127 p1127) (node p1127 p1127) p1128 p1129 (node p1134 p1134) hn700 hn701]
    by_cases hm702 : c3 v2 (node p1128 p1128)
    · obtain ⟨p1136, p1137, p1138, p1139, p1140, ea703, eb704⟩ := c3_elim hm702
      have e705 := (ea703).symm
      subst e705
      have e706 := Tr.node.inj eb704
      have e707 := (e706.1).symm
      subst e707
      rw [op_c3 p1136 p1137 p1138 p1139 p1140 hm656 hm679]
      have hn708 := ref40 p1137 p1138 p1136 p1139
      have hn709 := ref41 p1137 p1138 p1136 p1139
      have hn710 := ref42 p1137 p1138 p1136 p1139
      have hn711 := ref43 p1137 p1138 p1136 p1139
      have hn712 := ref44 p1137 p1138 p1136 p1139
      rw [op_free hn708 hn709 hn710 hn711 hn712]
      have hn713 := ref386 p1127 p1137 p1138 p1136 p1139 p1129
      have hn714 := ref387 p1127 p1137 p1138 p1136 p1139 p1129
      have hn715 := ref388 p1127 p1137 p1138 p1136 p1139 p1129
      have hn716 := ref389 p1127 p1137 p1138 p1136 p1139 p1129
      have hn717 := ref390 p1127 p1137 p1138 p1136 p1139 p1129
      rw [op_free hn713 hn714 hn715 hn716 hn717]
      have hn718 := ref391 p1127 p1137 p1138 p1136 p1139 p1129
      have hn719 := ref392 p1127 p1137 p1138 p1136 p1139 p1129
      have hn720 := ref393 p1127 p1137 p1138 p1136 p1139 p1129
      have hn721 := ref394 p1127 p1137 p1138 p1136 p1139 p1129
      have hn722 := ref395 p1127 p1137 p1138 p1136 p1139 p1129
      rw [op_free hn718 hn719 hn720 hn721 hn722]
      have hn723 := ref396 p1127 p1137 p1138 p1136 p1139 p1129
      have hn724 := ref397 p1127 p1137 p1138 p1136 p1139 p1129
      rw [op_c3 (node p1127 p1127) (node p1127 p1127) (node p1137 (node (node p1138 p1138) (node (node p1136 p1136) p1139))) p1129 (node p1138 p1138) hn723 hn724]
    by_cases hm725 : c4 v2 (node p1128 p1128)
    · obtain ⟨p1141, p1142, p1143, p1144, ea726, eb727⟩ := c4_elim hm725
      have e728 := (ea726).symm
      subst e728
      have e729 := Tr.node.inj eb727
      have e730 := (e729.1).symm
      subst e730
      rw [op_c4 p1141 p1142 p1143 p1144 hm656 hm679 hm702]
      have hn731 := ref57 p1142 p1141 p1143
      have hn732 := ref58 p1142 p1141 p1143
      have hn733 := ref59 p1142 p1141 p1143
      have hn734 := ref60 p1142 p1141 p1143
      have hn735 := ref61 p1142 p1141 p1143
      rw [op_free hn731 hn732 hn733 hn734 hn735]
      have hn736 := ref398 p1127 p1142 p1141 p1143 p1129
      have hn737 := ref399 p1127 p1142 p1141 p1143 p1129
      have hn738 := ref400 p1127 p1142 p1141 p1143 p1129
      have hn739 := ref401 p1127 p1142 p1141 p1143 p1129
      have hn740 := ref402 p1127 p1142 p1141 p1143 p1129
      rw [op_free hn736 hn737 hn738 hn739 hn740]
      have hn741 := ref403 p1127 p1142 p1141 p1143 p1129
      have hn742 := ref404 p1127 p1142 p1141 p1143 p1129
      have hn743 := ref405 p1127 p1142 p1141 p1143 p1129
      have hn744 := ref406 p1127 p1142 p1141 p1143 p1129
      have hn745 := ref407 p1127 p1142 p1141 p1143 p1129
      rw [op_free hn741 hn742 hn743 hn744 hn745]
      have hn746 := ref408 p1127 p1142 p1141 p1143 p1129
      have hn747 := ref409 p1127 p1142 p1141 p1143 p1129
      rw [op_c3 (node p1127 p1127) (node p1127 p1127) (node (node p1142 p1141) (node (node p1142 p1142) (node p1141 (node p1143 p1141)))) p1129 (node p1142 p1142) hn746 hn747]
    by_cases hm748 : c5 v2 (node p1128 p1128)
    · obtain ⟨p1145, p1146, p1147, ea749, eb750⟩ := c5_elim hm748
      have e751 := (ea749).symm
      subst e751
      have e752 := Tr.node.inj eb750
      have e753 := e752.1
      subst e753
      rw [op_c5 p1145 p1128 p1147 hm656 hm679 hm702 hm725]
      have hn754 := ref74 p1128 p1145
      have hn755 := ref75 p1128 p1145
      have hn756 := ref76 p1128 p1145
      have hn757 := ref77 p1128 p1145
      have hn758 := ref78 p1128 p1145
      rw [op_free hn754 hn755 hn756 hn757 hn758]
      have hn759 := ref410 p1127 p1128 p1129 p1145
      have hn760 := ref411 p1127 p1128 p1129 p1145
      have hn761 := ref412 p1127 p1128 p1129 p1145
      have hn762 := ref413 p1127 p1128 p1129 p1145
      have hn763 := ref414 p1127 p1128 p1129 p1145
      rw [op_free hn759 hn760 hn761 hn762 hn763]
      have hn764 := ref415 p1127 p1128 p1129 p1145
      have hn765 := ref416 p1127 p1128 p1129 p1145
      have hn766 := ref417 p1127 p1128 p1129 p1145
      have hn767 := ref418 p1127 p1128 p1129 p1145
      have hn768 := ref419 p1127 p1128 p1129 p1145
      rw [op_free hn764 hn765 hn766 hn767 hn768]
      have hn769 := ref420 p1127 p1128 p1129 p1145
      have hn770 := ref421 p1127 p1128 p1129 p1145
      rw [op_c3 (node p1127 p1127) (node p1127 p1127) p1128 p1129 (node (node p1145 p1145) (node p1145 p1145)) hn769 hn770]
    rw [op_free hm656 hm679 hm702 hm725 hm748]
    have hn771 := ref91 p1128 v2
    have hn772 := ref92 p1128 v2
    have hn773 := ref93 p1128 v2
    have hn774 := ref94 p1128 v2
    have hn775 := ref95 p1128 v2
    rw [op_free hn771 hn772 hn773 hn774 hn775]
    have hn776 := ref422 p1127 p1128 p1129 v2
    have hn777 := ref423 p1127 p1128 p1129 v2
    have hn778 := ref424 p1127 p1128 p1129 v2
    have hn779 := ref425 p1127 p1128 p1129 v2
    have hn780 := ref426 p1127 p1128 p1129 v2
    rw [op_free hn776 hn777 hn778 hn779 hn780]
    have hn781 := ref427 p1127 p1128 p1129 v2
    have hn782 := ref428 p1127 p1128 p1129 v2
    have hn783 := ref429 p1127 p1128 p1129 v2
    have hn784 := ref430 p1127 p1128 p1129 v2
    have hn785 := ref431 p1127 p1128 p1129 v2
    rw [op_free hn781 hn782 hn783 hn784 hn785]
    have hn786 := ref432 p1127 p1128 p1129 v2
    have hn787 := ref433 p1127 p1128 p1129 v2
    rw [op_c3 (node p1127 p1127) (node p1127 p1127) p1128 p1129 (node v2 (node p1128 p1128)) hn786 hn787]
  rw [op_free hm11 hm249 hm391 hm519 hm646]
  have hn788 := ref434 v1
  have hn789 := ref435 v1
  have hn790 := ref436 v1
  have hn791 := ref437 v1
  have hn792 := ref438 v1
  rw [op_free hn788 hn789 hn790 hn791 hn792]
  by_cases hm793 : c1 v2 v0
  · obtain ⟨p1148, p1149, p1150, ea794, eb795⟩ := c1_elim hm793
    have e796 := (ea794).symm
    subst e796
    have e797 := (eb795).symm
    subst e797
    rw [op_c1 p1148 p1149 p1150]
    have hn798 := ref6 p1148 p1149
    have hn799 := ref7 p1148 p1149
    have hn800 := ref8 p1148 p1149
    have hn801 := ref9 p1148 p1149
    have hn802 := ref10 p1148 p1149
    rw [op_free hn798 hn799 hn800 hn801 hn802]
    have hn803 := ref439 v1 p1148 p1149
    have hn804 := ref440 v1 p1148 p1149
    have hn805 := ref441 v1 p1148 p1149
    have hn806 := ref442 v1 p1148 p1149
    have hn807 := ref443 v1 p1148 p1149
    rw [op_free hn803 hn804 hn805 hn806 hn807]
    have hn808 := ref444 v1 p1148 p1149
    have hn809 := ref445 v1 p1148 p1149
    have hn810 := ref446 v1 p1148 p1149
    have hn811 := ref447 v1 p1148 p1149
    have hn812 := ref448 v1 p1148 p1149
    rw [op_free hn808 hn809 hn810 hn811 hn812]
    by_cases hm813 : c1 (node (node v1 (node p1148 p1148)) (node (node v1 v1) (node (node p1148 p1148) p1149))) (node v1 v1)
    · obtain ⟨p1151, p1152, p1153, ea814, eb815⟩ := c1_elim hm813
      have e816 := Tr.node.inj ea814
      have e817 := Tr.node.inj e816.1
      have e818 := e817.1
      subst e818
      have e819 := e817.2
      subst e819
      have e820 := Tr.node.inj e816.2
      have e821 := Tr.node.inj e820.2
      have e822 := (e821.2).symm
      subst e822
      rw [op_c1 v1 (node p1148 p1148) p1153]
    rw [op_c2 v1 p1148 p1149 hm813]
  by_cases hm823 : c2 v2 v0
  · obtain ⟨p1154, p1155, p1156, ea824, eb825⟩ := c2_elim hm823
    have e826 := (ea824).symm
    subst e826
    have e827 := (eb825).symm
    subst e827
    rw [op_c2 p1154 p1155 p1156 hm793]
    have hn828 := ref23 p1154 p1155
    have hn829 := ref24 p1154 p1155
    have hn830 := ref25 p1154 p1155
    have hn831 := ref26 p1154 p1155
    have hn832 := ref27 p1154 p1155
    rw [op_free hn828 hn829 hn830 hn831 hn832]
    have hn833 := ref449 v1 p1154 p1155
    have hn834 := ref450 v1 p1154 p1155
    have hn835 := ref451 v1 p1154 p1155
    have hn836 := ref452 v1 p1154 p1155
    have hn837 := ref453 v1 p1154 p1155
    rw [op_free hn833 hn834 hn835 hn836 hn837]
    have hn838 := ref454 v1 p1154 p1155
    have hn839 := ref455 v1 p1154 p1155
    have hn840 := ref456 v1 p1154 p1155
    have hn841 := ref457 v1 p1154 p1155
    have hn842 := ref458 v1 p1154 p1155
    rw [op_free hn838 hn839 hn840 hn841 hn842]
    by_cases hm843 : c1 (node (node v1 (node p1154 p1154)) (node (node v1 v1) (node (node p1154 p1154) (node p1155 p1155)))) (node v1 v1)
    · obtain ⟨p1157, p1158, p1159, ea844, eb845⟩ := c1_elim hm843
      have e846 := Tr.node.inj ea844
      have e847 := Tr.node.inj e846.1
      have e848 := e847.1
      subst e848
      have e849 := e847.2
      subst e849
      have e850 := Tr.node.inj e846.2
      have e851 := Tr.node.inj e850.2
      have e852 := Tr.node.inj e851.2
      have e853 := e852.1
      subst e853
      have e854 := (e852.2).symm
      subst e854
      rw [op_c1 v1 (node p1154 p1154) (node p1154 p1154)]
    rw [op_c2 v1 p1154 (node p1155 p1155) hm843]
  by_cases hm855 : c3 v2 v0
  · obtain ⟨p1160, p1161, p1162, p1163, p1164, ea856, eb857⟩ := c3_elim hm855
    have e858 := (ea856).symm
    subst e858
    have e859 := (eb857).symm
    subst e859
    rw [op_c3 p1160 p1161 p1162 p1163 p1164 hm793 hm823]
    have hn860 := ref40 p1161 p1162 p1160 p1163
    have hn861 := ref41 p1161 p1162 p1160 p1163
    have hn862 := ref42 p1161 p1162 p1160 p1163
    have hn863 := ref43 p1161 p1162 p1160 p1163
    have hn864 := ref44 p1161 p1162 p1160 p1163
    rw [op_free hn860 hn861 hn862 hn863 hn864]
    have hn865 := ref459 v1 p1161 p1162 p1160 p1163
    have hn866 := ref460 v1 p1161 p1162 p1160 p1163
    have hn867 := ref461 v1 p1161 p1162 p1160 p1163
    have hn868 := ref462 v1 p1161 p1162 p1160 p1163
    have hn869 := ref463 v1 p1161 p1162 p1160 p1163
    rw [op_free hn865 hn866 hn867 hn868 hn869]
    have hn870 := ref464 v1 p1161 p1162 p1160 p1163
    have hn871 := ref465 v1 p1161 p1162 p1160 p1163
    have hn872 := ref466 v1 p1161 p1162 p1160 p1163
    have hn873 := ref467 v1 p1161 p1162 p1160 p1163
    have hn874 := ref468 v1 p1161 p1162 p1160 p1163
    rw [op_free hn870 hn871 hn872 hn873 hn874]
    have hn875 := ref469 v1 p1161 p1162 p1160 p1163
    rw [op_c2 v1 (node p1161 (node (node p1162 p1162) (node (node p1160 p1160) p1163))) (node p1162 p1162) hn875]
  by_cases hm876 : c4 v2 v0
  · obtain ⟨p1165, p1166, p1167, p1168, ea877, eb878⟩ := c4_elim hm876
    have e879 := (ea877).symm
    subst e879
    have e880 := (eb878).symm
    subst e880
    rw [op_c4 p1165 p1166 p1167 p1168 hm793 hm823 hm855]
    have hn881 := ref57 p1166 p1165 p1167
    have hn882 := ref58 p1166 p1165 p1167
    have hn883 := ref59 p1166 p1165 p1167
    have hn884 := ref60 p1166 p1165 p1167
    have hn885 := ref61 p1166 p1165 p1167
    rw [op_free hn881 hn882 hn883 hn884 hn885]
    have hn886 := ref470 v1 p1166 p1165 p1167
    have hn887 := ref471 v1 p1166 p1165 p1167
    have hn888 := ref472 v1 p1166 p1165 p1167
    have hn889 := ref473 v1 p1166 p1165 p1167
    have hn890 := ref474 v1 p1166 p1165 p1167
    rw [op_free hn886 hn887 hn888 hn889 hn890]
    have hn891 := ref475 v1 p1166 p1165 p1167
    have hn892 := ref476 v1 p1166 p1165 p1167
    have hn893 := ref477 v1 p1166 p1165 p1167
    have hn894 := ref478 v1 p1166 p1165 p1167
    have hn895 := ref479 v1 p1166 p1165 p1167
    rw [op_free hn891 hn892 hn893 hn894 hn895]
    have hn896 := ref480 v1 p1166 p1165 p1167
    rw [op_c2 v1 (node (node p1166 p1165) (node (node p1166 p1166) (node p1165 (node p1167 p1165)))) (node p1166 p1166) hn896]
  by_cases hm897 : c5 v2 v0
  · obtain ⟨p1169, p1170, p1171, ea898, eb899⟩ := c5_elim hm897
    have e900 := (ea898).symm
    subst e900
    have e901 := (eb899).symm
    subst e901
    rw [op_c5 p1169 p1170 p1171 hm793 hm823 hm855 hm876]
    have hn902 := ref74 p1170 p1169
    have hn903 := ref75 p1170 p1169
    have hn904 := ref76 p1170 p1169
    have hn905 := ref77 p1170 p1169
    have hn906 := ref78 p1170 p1169
    rw [op_free hn902 hn903 hn904 hn905 hn906]
    have hn907 := ref481 v1 p1170 p1169
    have hn908 := ref482 v1 p1170 p1169
    have hn909 := ref483 v1 p1170 p1169
    have hn910 := ref484 v1 p1170 p1169
    have hn911 := ref485 v1 p1170 p1169
    rw [op_free hn907 hn908 hn909 hn910 hn911]
    have hn912 := ref486 v1 p1170 p1169
    have hn913 := ref487 v1 p1170 p1169
    have hn914 := ref488 v1 p1170 p1169
    have hn915 := ref489 v1 p1170 p1169
    have hn916 := ref490 v1 p1170 p1169
    rw [op_free hn912 hn913 hn914 hn915 hn916]
    by_cases hm917 : c1 (node (node v1 (node p1170 p1170)) (node (node v1 v1) (node (node p1170 p1170) (node (node p1169 p1169) (node p1169 p1169))))) (node v1 v1)
    · obtain ⟨p1172, p1173, p1174, ea918, eb919⟩ := c1_elim hm917
      have e920 := Tr.node.inj ea918
      have e921 := Tr.node.inj e920.1
      have e922 := e921.1
      subst e922
      have e923 := e921.2
      subst e923
      have e924 := Tr.node.inj e920.2
      have e925 := Tr.node.inj e924.2
      have e926 := Tr.node.inj e925.2
      have e927 := e926.1
      subst e927
      have e928 := Tr.node.inj e926.2
      have e929 := e928.1
      subst e929
      rw [op_c1 v1 (node p1169 p1169) (node p1169 p1169)]
    rw [op_c2 v1 p1170 (node (node p1169 p1169) (node p1169 p1169)) hm917]
  rw [op_free hm793 hm823 hm855 hm876 hm897]
  have hn930 := ref491 v0 v2
  have hn931 := ref492 v0 v2
  have hn932 := ref493 v0 v2
  have hn933 := ref494 v0 v2
  have hn934 := ref495 v0 v2
  rw [op_free hn930 hn931 hn932 hn933 hn934]
  have hn935 := ref496 v1 v0 v2
  have hn936 := ref497 v1 v0 v2
  have hn937 := ref498 v1 v0 v2
  have hn938 := ref499 v1 v0 v2
  have hn939 := ref500 v1 v0 v2
  rw [op_free hn935 hn936 hn937 hn938 hn939]
  have hn940 := ref501 v1 v0 v2
  have hn941 := ref502 v1 v0 v2
  have hn942 := ref503 v1 v0 v2
  have hn943 := ref504 v1 v0 v2
  have hn944 := ref505 v1 v0 v2
  rw [op_free hn940 hn941 hn942 hn943 hn944]
  rw [op_c1 v1 v0 v2]

abbrev M : Type := {t : Tr // NF t}
def mop (a b : M) : M := ⟨op a.1 b.1, op_nf a.2 b.2⟩
theorem law_M (v0 v1 v2 : M) : v0 = (mop (mop (mop v1 v0) (mop (mop v1 v1) (mop v0 (mop v2 v0)))) (mop v1 v1)) :=
  Subtype.ext (law v0.1 v1.1 v2.1 v0.2 v1.2 v2.2)

/-- the model: an infinite magma (a copy of Nat inside) in which  x = ((y*x)*((y*y)*(x*(z*x))))*(y*y)  holds -/
theorem model : ∃ (M : Type) (f : M → M → M) (e : Nat → M), (∀ i j : Nat, e i = e j → i = j) ∧
    ∀ (v0 v1 v2 : M), v0 = (f (f (f v1 v0) (f (f v1 v1) (f v0 (f v2 v0)))) (f v1 v1)) :=
  ⟨M, mop, fun i => ⟨leaf i, trivial⟩, fun i j h => Tr.leaf.inj (congrArg Subtype.val h), law_M⟩

end MDLab.TM10.A7166a514eb

#print axioms MDLab.TM10.A7166a514eb.model
