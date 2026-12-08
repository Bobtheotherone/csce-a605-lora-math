/-!
# A term model for  x = y*(y*(((z*w)*(x*x))*y))  (5 rules; mode nf; the law itself)

Written by p8/leanmodel10.py from an exact completion (p8/kb9.py).  Carrier: the binary trees in normal form (no subterm is an instance of a left side);
product: the first rule whose left side the pair matches, else the node.  Core Lean 4, no imports.
-/

set_option linter.unusedVariables false

namespace MDLab.TM10.Aefdba6d550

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

/-- rule 1:  X0 * (node X0 (node (node (node X1 X2) (node X3 X3)) X0))  ->  X3 -/
def c1 (a b : Tr) : Prop := b = (node a (node (node (node (l (l (l (r b)))) (r (l (l (r b))))) (node (l (r (l (r b)))) (l (r (l (r b)))))) a))

instance (a b : Tr) : Decidable (c1 a b) := by unfold c1; exact inferInstance

theorem c1_elim {a b : Tr} (h : c1 a b) : ∃ X0 X1 X2 X3, a = X0 ∧ b = (node X0 (node (node (node X1 X2) (node X3 X3)) X0)) :=
  ⟨a, (l (l (l (r b)))), (r (l (l (r b)))), (l (r (l (r b)))), rfl, h⟩

theorem c1_intro (X0 X1 X2 X3 : Tr) : c1 X0 (node X0 (node (node (node X1 X2) (node X3 X3)) X0)) := by
  simp [c1, l, r]

/-- rule 2:  X0 * (node X0 (node (node X1 (node X2 X2)) X0))  ->  X2 -/
def c2 (a b : Tr) : Prop := b = (node a (node (node (l (l (r b))) (node (l (r (l (r b)))) (l (r (l (r b)))))) a))

instance (a b : Tr) : Decidable (c2 a b) := by unfold c2; exact inferInstance

theorem c2_elim {a b : Tr} (h : c2 a b) : ∃ X0 X1 X2, a = X0 ∧ b = (node X0 (node (node X1 (node X2 X2)) X0)) :=
  ⟨a, (l (l (r b))), (l (r (l (r b)))), rfl, h⟩

theorem c2_intro (X0 X1 X2 : Tr) : c2 X0 (node X0 (node (node X1 (node X2 X2)) X0)) := by
  simp [c2, l, r]

/-- rule 3:  (node (node (node (node X0 (node X1 X1)) (node X2 X2)) (node X3 X3)) X1) * (node (node (node (node (node X0 (node X1 X1)) (node X2 X2)) (node X3 X3)) X1) X2)  ->  X3 -/
def c3 (a b : Tr) : Prop := a = (node (node (node (node (l (l (l (l a)))) (node (l (r (l (l (l a))))) (l (r (l (l (l a))))))) (node (l (r (l (l a)))) (l (r (l (l a)))))) (node (l (r (l a))) (l (r (l a))))) (l (r (l (l (l a)))))) ∧ b = (node (node (node (node (node (l (l (l (l a)))) (node (l (r (l (l (l a))))) (l (r (l (l (l a))))))) (node (l (r (l (l a)))) (l (r (l (l a)))))) (node (l (r (l a))) (l (r (l a))))) (l (r (l (l (l a)))))) (l (r (l (l a)))))

instance (a b : Tr) : Decidable (c3 a b) := by unfold c3; exact inferInstance

theorem c3_elim {a b : Tr} (h : c3 a b) : ∃ X0 X1 X2 X3, a = (node (node (node (node X0 (node X1 X1)) (node X2 X2)) (node X3 X3)) X1) ∧ b = (node (node (node (node (node X0 (node X1 X1)) (node X2 X2)) (node X3 X3)) X1) X2) :=
  ⟨(l (l (l (l a)))), (l (r (l (l (l a))))), (l (r (l (l a)))), (l (r (l a))), h.1, h.2⟩

theorem c3_intro (X0 X1 X2 X3 : Tr) : c3 (node (node (node (node X0 (node X1 X1)) (node X2 X2)) (node X3 X3)) X1) (node (node (node (node (node X0 (node X1 X1)) (node X2 X2)) (node X3 X3)) X1) X2) := by
  simp [c3, l, r]

/-- rule 4:  (node (node X0 (node X1 X1)) (node (node X2 (node X3 X3)) (node X0 (node X1 X1)))) * (node (node (node X0 (node X1 X1)) (node (node X2 (node X3 X3)) (node X0 (node X1 X1)))) X3)  ->  X1 -/
def c4 (a b : Tr) : Prop := a = (node (node (l (l a)) (node (l (r (l a))) (l (r (l a))))) (node (node (l (l (r a))) (node (l (r (l (r a)))) (l (r (l (r a)))))) (node (l (l a)) (node (l (r (l a))) (l (r (l a))))))) ∧ b = (node (node (node (l (l a)) (node (l (r (l a))) (l (r (l a))))) (node (node (l (l (r a))) (node (l (r (l (r a)))) (l (r (l (r a)))))) (node (l (l a)) (node (l (r (l a))) (l (r (l a))))))) (l (r (l (r a)))))

instance (a b : Tr) : Decidable (c4 a b) := by unfold c4; exact inferInstance

theorem c4_elim {a b : Tr} (h : c4 a b) : ∃ X0 X1 X2 X3, a = (node (node X0 (node X1 X1)) (node (node X2 (node X3 X3)) (node X0 (node X1 X1)))) ∧ b = (node (node (node X0 (node X1 X1)) (node (node X2 (node X3 X3)) (node X0 (node X1 X1)))) X3) :=
  ⟨(l (l a)), (l (r (l a))), (l (l (r a))), (l (r (l (r a)))), h.1, h.2⟩

theorem c4_intro (X0 X1 X2 X3 : Tr) : c4 (node (node X0 (node X1 X1)) (node (node X2 (node X3 X3)) (node X0 (node X1 X1)))) (node (node (node X0 (node X1 X1)) (node (node X2 (node X3 X3)) (node X0 (node X1 X1)))) X3) := by
  simp [c4, l, r]

/-- rule 5:  (node (node (node X0 (node X1 X1)) (node (node X0 (node X1 X1)) (node X0 (node X1 X1)))) X1) * (node (node (node (node X0 (node X1 X1)) (node (node X0 (node X1 X1)) (node X0 (node X1 X1)))) X1) X1)  ->  (node X0 (node X1 X1)) -/
def c5 (a b : Tr) : Prop := a = (node (node (node (l (l (l a))) (node (l (r (l (l a)))) (l (r (l (l a)))))) (node (node (l (l (l a))) (node (l (r (l (l a)))) (l (r (l (l a)))))) (node (l (l (l a))) (node (l (r (l (l a)))) (l (r (l (l a)))))))) (l (r (l (l a))))) ∧ b = (node (node (node (node (l (l (l a))) (node (l (r (l (l a)))) (l (r (l (l a)))))) (node (node (l (l (l a))) (node (l (r (l (l a)))) (l (r (l (l a)))))) (node (l (l (l a))) (node (l (r (l (l a)))) (l (r (l (l a)))))))) (l (r (l (l a))))) (l (r (l (l a)))))

instance (a b : Tr) : Decidable (c5 a b) := by unfold c5; exact inferInstance

theorem c5_elim {a b : Tr} (h : c5 a b) : ∃ X0 X1, a = (node (node (node X0 (node X1 X1)) (node (node X0 (node X1 X1)) (node X0 (node X1 X1)))) X1) ∧ b = (node (node (node (node X0 (node X1 X1)) (node (node X0 (node X1 X1)) (node X0 (node X1 X1)))) X1) X1) :=
  ⟨(l (l (l a))), (l (r (l (l a)))), h.1, h.2⟩

theorem c5_intro (X0 X1 : Tr) : c5 (node (node (node X0 (node X1 X1)) (node (node X0 (node X1 X1)) (node X0 (node X1 X1)))) X1) (node (node (node (node X0 (node X1 X1)) (node (node X0 (node X1 X1)) (node X0 (node X1 X1)))) X1) X1) := by
  simp [c5, l, r]

def op (a b : Tr) : Tr := if c1 a b then (l (r (l (r b)))) else if c2 a b then (l (r (l (r b)))) else if c3 a b then (l (r (l a))) else if c4 a b then (l (r (l a))) else if c5 a b then (node (l (l (l a))) (node (l (r (l (l a)))) (l (r (l (l a)))))) else node a b

theorem op_free {a b : Tr} (h1 : ¬ c1 a b) (h2 : ¬ c2 a b) (h3 : ¬ c3 a b) (h4 : ¬ c4 a b) (h5 : ¬ c5 a b) : op a b = node a b := by
  rw [op, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_right h5]

theorem op_c1 (X0 X1 X2 X3 : Tr)  : op X0 (node X0 (node (node (node X1 X2) (node X3 X3)) X0)) = X3 := by
  rw [op, if_pos (c1_intro X0 X1 X2 X3)] <;> rfl

theorem op_c2 (X0 X1 X2 : Tr) (h1 : ¬ c1 X0 (node X0 (node (node X1 (node X2 X2)) X0))) : op X0 (node X0 (node (node X1 (node X2 X2)) X0)) = X2 := by
  rw [op, ite_eq_right h1, if_pos (c2_intro X0 X1 X2)] <;> rfl

theorem op_c3 (X0 X1 X2 X3 : Tr) (h1 : ¬ c1 (node (node (node (node X0 (node X1 X1)) (node X2 X2)) (node X3 X3)) X1) (node (node (node (node (node X0 (node X1 X1)) (node X2 X2)) (node X3 X3)) X1) X2)) (h2 : ¬ c2 (node (node (node (node X0 (node X1 X1)) (node X2 X2)) (node X3 X3)) X1) (node (node (node (node (node X0 (node X1 X1)) (node X2 X2)) (node X3 X3)) X1) X2)) : op (node (node (node (node X0 (node X1 X1)) (node X2 X2)) (node X3 X3)) X1) (node (node (node (node (node X0 (node X1 X1)) (node X2 X2)) (node X3 X3)) X1) X2) = X3 := by
  rw [op, ite_eq_right h1, ite_eq_right h2, if_pos (c3_intro X0 X1 X2 X3)] <;> rfl

theorem op_c4 (X0 X1 X2 X3 : Tr) (h1 : ¬ c1 (node (node X0 (node X1 X1)) (node (node X2 (node X3 X3)) (node X0 (node X1 X1)))) (node (node (node X0 (node X1 X1)) (node (node X2 (node X3 X3)) (node X0 (node X1 X1)))) X3)) (h2 : ¬ c2 (node (node X0 (node X1 X1)) (node (node X2 (node X3 X3)) (node X0 (node X1 X1)))) (node (node (node X0 (node X1 X1)) (node (node X2 (node X3 X3)) (node X0 (node X1 X1)))) X3)) (h3 : ¬ c3 (node (node X0 (node X1 X1)) (node (node X2 (node X3 X3)) (node X0 (node X1 X1)))) (node (node (node X0 (node X1 X1)) (node (node X2 (node X3 X3)) (node X0 (node X1 X1)))) X3)) : op (node (node X0 (node X1 X1)) (node (node X2 (node X3 X3)) (node X0 (node X1 X1)))) (node (node (node X0 (node X1 X1)) (node (node X2 (node X3 X3)) (node X0 (node X1 X1)))) X3) = X1 := by
  rw [op, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, if_pos (c4_intro X0 X1 X2 X3)] <;> rfl

theorem op_c5 (X0 X1 : Tr) (h1 : ¬ c1 (node (node (node X0 (node X1 X1)) (node (node X0 (node X1 X1)) (node X0 (node X1 X1)))) X1) (node (node (node (node X0 (node X1 X1)) (node (node X0 (node X1 X1)) (node X0 (node X1 X1)))) X1) X1)) (h2 : ¬ c2 (node (node (node X0 (node X1 X1)) (node (node X0 (node X1 X1)) (node X0 (node X1 X1)))) X1) (node (node (node (node X0 (node X1 X1)) (node (node X0 (node X1 X1)) (node X0 (node X1 X1)))) X1) X1)) (h3 : ¬ c3 (node (node (node X0 (node X1 X1)) (node (node X0 (node X1 X1)) (node X0 (node X1 X1)))) X1) (node (node (node (node X0 (node X1 X1)) (node (node X0 (node X1 X1)) (node X0 (node X1 X1)))) X1) X1)) (h4 : ¬ c4 (node (node (node X0 (node X1 X1)) (node (node X0 (node X1 X1)) (node X0 (node X1 X1)))) X1) (node (node (node (node X0 (node X1 X1)) (node (node X0 (node X1 X1)) (node X0 (node X1 X1)))) X1) X1)) : op (node (node (node X0 (node X1 X1)) (node (node X0 (node X1 X1)) (node X0 (node X1 X1)))) X1) (node (node (node (node X0 (node X1 X1)) (node (node X0 (node X1 X1)) (node X0 (node X1 X1)))) X1) X1) = (node X0 (node X1 X1)) := by
  rw [op, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, if_pos (c5_intro X0 X1)] <;> rfl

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
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  exact absurd (congrArg sz eb) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref2 (v0 : Tr) : ¬ c2 v0 v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  exact absurd (congrArg sz eb) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref3 (v0 : Tr) : ¬ c3 v0 v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  exact absurd (congrArg sz e5.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref4 (v0 : Tr) : ¬ c4 v0 v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref5 (v0 : Tr) : ¬ c5 v0 v0 := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c5_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref6 (v0 v1 : Tr) : ¬ c1 v0 (node v1 v1) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  exact absurd (congrArg sz e2.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.r _ _)))

theorem ref7 (v0 v1 : Tr) : ¬ c2 v0 (node v1 v1) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  exact absurd (congrArg sz e2.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.r _ _)))

theorem ref8 (v0 v1 : Tr) : ¬ c3 v0 (node v1 v1) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  exact absurd (congrArg sz e2.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _))))))

theorem ref9 (v0 v1 : Tr) : ¬ c4 v0 (node v1 v1) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  exact absurd (congrArg sz e2.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tr (Psub.l _ _))))))

theorem ref10 (v0 v1 : Tr) : ¬ c5 v0 (node v1 v1) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c5_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  exact absurd (congrArg sz e2.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _))))))

theorem ref11 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node (node v0 (node v1 v1)) (node (node (node v2 v3) (node v4 v4)) (node v0 (node v1 v1)))) v4 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  exact absurd (congrArg sz eb) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tr (Psub.l _ _)))))))

theorem ref12 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node (node v0 (node v1 v1)) (node (node (node v2 v3) (node v4 v4)) (node v0 (node v1 v1)))) v4 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  exact absurd (congrArg sz eb) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tr (Psub.l _ _)))))))

theorem ref13 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node (node v0 (node v1 v1)) (node (node (node v2 v3) (node v4 v4)) (node v0 (node v1 v1)))) v4 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := e4.1
  subst e5
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _)))))))

theorem ref14 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node (node v0 (node v1 v1)) (node (node (node v2 v3) (node v4 v4)) (node v0 (node v1 v1)))) v4 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e1.2
  have e7 := Tr.node.inj e6.1
  have e8 := e7.1
  subst e8
  have e9 := Tr.node.inj e7.2
  have e10 := e9.1
  subst e10
  exact absurd (congrArg sz eb) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tr (Psub.l _ _)))))))

theorem ref15 (v0 v1 v2 v3 v4 : Tr) : ¬ c5 (node (node v0 (node v1 v1)) (node (node (node v2 v3) (node v4 v4)) (node v0 (node v1 v1)))) v4 := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := (e4.1).symm
  subst e5
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tr (Psub.l _ _))))))

theorem ref16 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node (node v0 (node v1 v1)) (node (node (node v2 v3) (node v4 v4)) (node v0 (node v1 v1)))) (node (node (node v0 (node v1 v1)) (node (node (node v2 v3) (node v4 v4)) (node v0 (node v1 v1)))) v4) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.tl (Psub.tr (Psub.l _ _)))))))

theorem ref17 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node (node v0 (node v1 v1)) (node (node (node v2 v3) (node v4 v4)) (node v0 (node v1 v1)))) (node (node (node v0 (node v1 v1)) (node (node (node v2 v3) (node v4 v4)) (node v0 (node v1 v1)))) v4) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.tl (Psub.tr (Psub.l _ _)))))))

theorem ref18 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node (node v0 (node v1 v1)) (node (node (node v2 v3) (node v4 v4)) (node v0 (node v1 v1)))) (node (node (node v0 (node v1 v1)) (node (node (node v2 v3) (node v4 v4)) (node v0 (node v1 v1)))) v4) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := e4.1
  subst e5
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _)))))))

theorem ref19 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node v0 (node v1 v1)) (node (node v2 (node v3 v3)) (node v0 (node v1 v1)))) v3 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  exact absurd (congrArg sz eb) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tr (Psub.l _ _)))))))

theorem ref20 (v0 v1 v2 v3 : Tr) : ¬ c2 (node (node v0 (node v1 v1)) (node (node v2 (node v3 v3)) (node v0 (node v1 v1)))) v3 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  exact absurd (congrArg sz eb) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tr (Psub.l _ _)))))))

theorem ref21 (v0 v1 v2 v3 : Tr) : ¬ c3 (node (node v0 (node v1 v1)) (node (node v2 (node v3 v3)) (node v0 (node v1 v1)))) v3 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := e4.1
  subst e5
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _)))))))

theorem ref22 (v0 v1 v2 v3 : Tr) : ¬ c4 (node (node v0 (node v1 v1)) (node (node v2 (node v3 v3)) (node v0 (node v1 v1)))) v3 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e1.2
  have e7 := Tr.node.inj e6.1
  have e8 := e7.1
  subst e8
  have e9 := Tr.node.inj e7.2
  have e10 := e9.1
  subst e10
  exact absurd (congrArg sz eb) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tr (Psub.l _ _)))))))

theorem ref23 (v0 v1 v2 v3 : Tr) : ¬ c5 (node (node v0 (node v1 v1)) (node (node v2 (node v3 v3)) (node v0 (node v1 v1)))) v3 := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := (e4.1).symm
  subst e5
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tr (Psub.l _ _))))))

theorem ref24 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node v0 (node v1 v1)) (node (node v2 (node v3 v3)) (node v0 (node v1 v1)))) (node (node (node v0 (node v1 v1)) (node (node v2 (node v3 v3)) (node v0 (node v1 v1)))) v3) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.tl (Psub.tr (Psub.l _ _)))))))

theorem ref25 (v0 v1 v2 v3 : Tr) : ¬ c2 (node (node v0 (node v1 v1)) (node (node v2 (node v3 v3)) (node v0 (node v1 v1)))) (node (node (node v0 (node v1 v1)) (node (node v2 (node v3 v3)) (node v0 (node v1 v1)))) v3) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.tl (Psub.tr (Psub.l _ _)))))))

theorem ref26 (v0 v1 v2 v3 : Tr) : ¬ c3 (node (node v0 (node v1 v1)) (node (node v2 (node v3 v3)) (node v0 (node v1 v1)))) (node (node (node v0 (node v1 v1)) (node (node v2 (node v3 v3)) (node v0 (node v1 v1)))) v3) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := e4.1
  subst e5
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _)))))))

theorem ref27 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node (node (node (node v0 (node (node v1 v1) (node v1 v1))) (node v2 v2)) (node v3 v3)) (node v1 v1)) v2) v3 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  exact absurd (congrArg sz eb) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _)))))))

theorem ref28 (v0 v1 v2 v3 : Tr) : ¬ c2 (node (node (node (node (node v0 (node (node v1 v1) (node v1 v1))) (node v2 v2)) (node v3 v3)) (node v1 v1)) v2) v3 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  exact absurd (congrArg sz eb) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _)))))))

theorem ref29 (v0 v1 v2 v3 : Tr) : ¬ c3 (node (node (node (node (node v0 (node (node v1 v1) (node v1 v1))) (node v2 v2)) (node v3 v3)) (node v1 v1)) v2) v3 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := e6.1
  subst e7
  have e8 := Tr.node.inj e3.2
  have e9 := e8.1
  subst e9
  have e10 := Tr.node.inj e2.2
  have e11 := e10.1
  subst e11
  exact absurd (congrArg sz eb) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _)))))))

theorem ref30 (v0 v1 v2 v3 : Tr) : ¬ c4 (node (node (node (node (node v0 (node (node v1 v1) (node v1 v1))) (node v2 v2)) (node v3 v3)) (node v1 v1)) v2) v3 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := e4.1
  subst e5
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _)))))))

theorem ref31 (v0 v1 v2 v3 : Tr) : ¬ c5 (node (node (node (node (node v0 (node (node v1 v1) (node v1 v1))) (node v2 v2)) (node v3 v3)) (node v1 v1)) v2) v3 := by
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
  have e7 := Tr.node.inj e2.2
  exact absurd (congrArg sz e7.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _)))))))

theorem ref32 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node (node (node (node v0 (node (node v1 v1) (node v1 v1))) (node v2 v2)) (node v3 v3)) (node v1 v1)) v2) (node (node (node (node (node (node v0 (node (node v1 v1) (node v1 v1))) (node v2 v2)) (node v3 v3)) (node v1 v1)) v2) v3) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _)))))))

theorem ref33 (v0 v1 v2 v3 : Tr) : ¬ c2 (node (node (node (node (node v0 (node (node v1 v1) (node v1 v1))) (node v2 v2)) (node v3 v3)) (node v1 v1)) v2) (node (node (node (node (node (node v0 (node (node v1 v1) (node v1 v1))) (node v2 v2)) (node v3 v3)) (node v1 v1)) v2) v3) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _)))))))

theorem ref34 (v0 v1 : Tr) : ¬ c1 (node (node (node v0 (node v1 v1)) (node (node v0 (node v1 v1)) (node v0 (node v1 v1)))) v1) v1 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  exact absurd (congrArg sz eb) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _)))))))

theorem ref35 (v0 v1 : Tr) : ¬ c2 (node (node (node v0 (node v1 v1)) (node (node v0 (node v1 v1)) (node v0 (node v1 v1)))) v1) v1 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  exact absurd (congrArg sz eb) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _)))))))

theorem ref36 (v0 v1 : Tr) : ¬ c3 (node (node (node v0 (node v1 v1)) (node (node v0 (node v1 v1)) (node v0 (node v1 v1)))) v1) v1 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := (e3.1).symm
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := e5.1
  subst e6
  have e7 := Tr.node.inj e2.2
  have e8 := e7.1
  subst e8
  have e9 := e1.2
  subst e9
  exact absurd (congrArg sz eb) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _))))))))

theorem ref37 (v0 v1 : Tr) : ¬ c4 (node (node (node v0 (node v1 v1)) (node (node v0 (node v1 v1)) (node v0 (node v1 v1)))) v1) v1 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := e4.1
  subst e5
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tr (Psub.l _ _))))))

theorem ref38 (v0 v1 : Tr) : ¬ c5 (node (node (node v0 (node v1 v1)) (node (node v0 (node v1 v1)) (node v0 (node v1 v1)))) v1) v1 := by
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
  exact absurd (congrArg sz eb) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _)))))))

theorem ref39 (v0 v1 : Tr) : ¬ c1 (node (node (node v0 (node v1 v1)) (node (node v0 (node v1 v1)) (node v0 (node v1 v1)))) v1) (node (node (node (node v0 (node v1 v1)) (node (node v0 (node v1 v1)) (node v0 (node v1 v1)))) v1) v1) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _)))))))

theorem ref40 (v0 v1 : Tr) : ¬ c2 (node (node (node v0 (node v1 v1)) (node (node v0 (node v1 v1)) (node v0 (node v1 v1)))) v1) (node (node (node (node v0 (node v1 v1)) (node (node v0 (node v1 v1)) (node v0 (node v1 v1)))) v1) v1) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _)))))))

theorem ref41 (v0 v1 : Tr) : ¬ c4 (node (node (node v0 (node v1 v1)) (node (node v0 (node v1 v1)) (node v0 (node v1 v1)))) v1) (node (node (node (node v0 (node v1 v1)) (node (node v0 (node v1 v1)) (node v0 (node v1 v1)))) v1) v1) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := e4.1
  subst e5
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tr (Psub.l _ _))))))

theorem ref42 (v0 v1 : Tr) : ¬ c1 (node (node (node (node v0 (node (node v1 v1) (node v1 v1))) (node (node v0 (node (node v1 v1) (node v1 v1))) (node v0 (node (node v1 v1) (node v1 v1))))) (node v1 v1)) (node v1 v1)) (node v0 (node (node v1 v1) (node v1 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref43 (v0 v1 : Tr) : ¬ c2 (node (node (node (node v0 (node (node v1 v1) (node v1 v1))) (node (node v0 (node (node v1 v1) (node v1 v1))) (node v0 (node (node v1 v1) (node v1 v1))))) (node v1 v1)) (node v1 v1)) (node v0 (node (node v1 v1) (node v1 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref44 (v0 v1 : Tr) : ¬ c3 (node (node (node (node v0 (node (node v1 v1) (node v1 v1))) (node (node v0 (node (node v1 v1) (node v1 v1))) (node v0 (node (node v1 v1) (node v1 v1))))) (node v1 v1)) (node v1 v1)) (node v0 (node (node v1 v1) (node v1 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := e6.1
  subst e7
  have e8 := Tr.node.inj e3.2
  have e9 := e8.1
  subst e9
  have e10 := Tr.node.inj e2.2
  have e11 := e10.1
  subst e11
  have e12 := Tr.node.inj eb
  exact absurd (congrArg sz e12.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref45 (v0 v1 : Tr) : ¬ c4 (node (node (node (node v0 (node (node v1 v1) (node v1 v1))) (node (node v0 (node (node v1 v1) (node v1 v1))) (node v0 (node (node v1 v1) (node v1 v1))))) (node v1 v1)) (node v1 v1)) (node v0 (node (node v1 v1) (node v1 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e1.2
  have e7 := (e6.1).symm
  subst e7
  have e8 := Tr.node.inj e6.2
  exact absurd (congrArg sz e8.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref46 (v0 v1 : Tr) : ¬ c5 (node (node (node (node v0 (node (node v1 v1) (node v1 v1))) (node (node v0 (node (node v1 v1) (node v1 v1))) (node v0 (node (node v1 v1) (node v1 v1))))) (node v1 v1)) (node v1 v1)) (node v0 (node (node v1 v1) (node v1 v1))) := by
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
  have e7 := Tr.node.inj e2.2
  exact absurd (congrArg sz e7.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref47 (v0 v1 : Tr) : ¬ c1 (node (node (node (node v0 (node (node v1 v1) (node v1 v1))) (node (node v0 (node (node v1 v1) (node v1 v1))) (node v0 (node (node v1 v1) (node v1 v1))))) (node v1 v1)) (node v1 v1)) (node (node (node (node (node v0 (node (node v1 v1) (node v1 v1))) (node (node v0 (node (node v1 v1) (node v1 v1))) (node v0 (node (node v1 v1) (node v1 v1))))) (node v1 v1)) (node v1 v1)) (node v0 (node (node v1 v1) (node v1 v1)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.2
  have e4 := (e3.1).symm
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := Tr.node.inj e5.1
  exact absurd (congrArg sz e6.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref48 (v0 v1 : Tr) : ¬ c2 (node (node (node (node v0 (node (node v1 v1) (node v1 v1))) (node (node v0 (node (node v1 v1) (node v1 v1))) (node v0 (node (node v1 v1) (node v1 v1))))) (node v1 v1)) (node v1 v1)) (node (node (node (node (node v0 (node (node v1 v1) (node v1 v1))) (node (node v0 (node (node v1 v1) (node v1 v1))) (node v0 (node (node v1 v1) (node v1 v1))))) (node v1 v1)) (node v1 v1)) (node v0 (node (node v1 v1) (node v1 v1)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.2
  have e4 := (e3.1).symm
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := Tr.node.inj e5.1
  exact absurd (congrArg sz e6.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref49 (v0 v1 v2 : Tr) : ¬ c1 v0 (node (node v1 (node v2 v2)) v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := (e4.1).symm
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := (e6.1).symm
  subst e7
  have e8 := Tr.node.inj e6.2
  have e9 := Tr.node.inj e8.1
  exact absurd (congrArg sz e9.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref50 (v0 v1 v2 : Tr) : ¬ c2 v0 (node (node v1 (node v2 v2)) v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := (e4.1).symm
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := (e6.1).symm
  subst e7
  have e8 := Tr.node.inj e6.2
  exact absurd (congrArg sz e8.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref51 (v0 v1 v2 : Tr) : ¬ c3 v0 (node (node v1 (node v2 v2)) v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := (e3.1).symm
  subst e4
  have e5 := e3.2
  subst e5
  exact absurd (congrArg sz e2.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _))))))

theorem ref52 (v0 v1 v2 : Tr) : ¬ c4 v0 (node (node v1 (node v2 v2)) v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := (e3.1).symm
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := (e5.1).symm
  subst e6
  have e7 := Tr.node.inj e5.2
  have e8 := (e7.1).symm
  subst e8
  have e9 := Tr.node.inj e7.2
  have e10 := (e9.1).symm
  subst e10
  exact absurd (congrArg sz e2.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.l _ _)))))

theorem ref53 (v0 v1 v2 : Tr) : ¬ c5 v0 (node (node v1 (node v2 v2)) v0) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c5_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := (e3.1).symm
  subst e4
  have e5 := e3.2
  subst e5
  have e6 := Tr.node.inj e2.2
  exact absurd (congrArg sz e6.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref54 (v0 v1 v2 : Tr) : ¬ c1 (node v0 (node v1 v1)) (node v2 v2) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := (e4.1).symm
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := (e6.1).symm
  subst e7
  have e8 := Tr.node.inj e6.2
  have e9 := Tr.node.inj e8.1
  exact absurd (congrArg sz e9.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref55 (v0 v1 v2 : Tr) : ¬ c2 (node v0 (node v1 v1)) (node v2 v2) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := (e4.1).symm
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := (e6.1).symm
  subst e7
  have e8 := Tr.node.inj e6.2
  exact absurd (congrArg sz e8.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref56 (v0 v1 v2 : Tr) : ¬ c3 (node v0 (node v1 v1)) (node v2 v2) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := e1.2
  subst e3
  have e4 := Tr.node.inj eb
  have e5 := (e4.1).symm
  subst e5
  exact absurd (congrArg sz e4.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _))))))

theorem ref57 (v0 v1 v2 : Tr) : ¬ c4 (node v0 (node v1 v1)) (node v2 v2) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := (e3.1).symm
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := (e5.1).symm
  subst e6
  have e7 := Tr.node.inj e5.2
  have e8 := (e7.1).symm
  subst e8
  have e9 := Tr.node.inj eb
  have e10 := (e9.1).symm
  subst e10
  exact absurd (congrArg sz e9.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.l _ _)))))

theorem ref58 (v0 v1 v2 : Tr) : ¬ c5 (node v0 (node v1 v1)) (node v2 v2) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := e1.2
  subst e3
  have e4 := Tr.node.inj eb
  have e5 := (e4.1).symm
  subst e5
  have e6 := Tr.node.inj e4.2
  exact absurd (congrArg sz e6.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref59 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 (node (node (node v0 (node v1 v1)) (node v2 v2)) (node (node (node v3 v4) (node v5 v5)) (node (node v0 (node v1 v1)) (node v2 v2)))) v5 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  exact absurd (congrArg sz eb) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tr (Psub.l _ _)))))))

theorem ref60 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 (node (node (node v0 (node v1 v1)) (node v2 v2)) (node (node (node v3 v4) (node v5 v5)) (node (node v0 (node v1 v1)) (node v2 v2)))) v5 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  exact absurd (congrArg sz eb) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tr (Psub.l _ _)))))))

theorem ref61 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c3 (node (node (node v0 (node v1 v1)) (node v2 v2)) (node (node (node v3 v4) (node v5 v5)) (node (node v0 (node v1 v1)) (node v2 v2)))) v5 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := (e3.1).symm
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := e5.1
  subst e6
  have e7 := Tr.node.inj e2.2
  have e8 := e7.1
  subst e8
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _)))))))

theorem ref62 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c4 (node (node (node v0 (node v1 v1)) (node v2 v2)) (node (node (node v3 v4) (node v5 v5)) (node (node v0 (node v1 v1)) (node v2 v2)))) v5 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e1.2
  have e7 := Tr.node.inj e6.1
  have e8 := e7.1
  subst e8
  have e9 := Tr.node.inj e7.2
  have e10 := e9.1
  subst e10
  exact absurd (congrArg sz eb) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tr (Psub.l _ _)))))))

theorem ref63 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c5 (node (node (node v0 (node v1 v1)) (node v2 v2)) (node (node (node v3 v4) (node v5 v5)) (node (node v0 (node v1 v1)) (node v2 v2)))) v5 := by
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
  have e7 := Tr.node.inj e2.2
  have e8 := (e7.1).symm
  subst e8
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tr (Psub.l _ _))))))

theorem ref64 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 (node (node (node v0 (node v1 v1)) (node v2 v2)) (node (node (node v3 v4) (node v5 v5)) (node (node v0 (node v1 v1)) (node v2 v2)))) (node (node (node (node v0 (node v1 v1)) (node v2 v2)) (node (node (node v3 v4) (node v5 v5)) (node (node v0 (node v1 v1)) (node v2 v2)))) v5) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.tl (Psub.tr (Psub.l _ _)))))))

theorem ref65 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 (node (node (node v0 (node v1 v1)) (node v2 v2)) (node (node (node v3 v4) (node v5 v5)) (node (node v0 (node v1 v1)) (node v2 v2)))) (node (node (node (node v0 (node v1 v1)) (node v2 v2)) (node (node (node v3 v4) (node v5 v5)) (node (node v0 (node v1 v1)) (node v2 v2)))) v5) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.tl (Psub.tr (Psub.l _ _)))))))

theorem ref66 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c3 (node (node (node v0 (node v1 v1)) (node v2 v2)) (node (node (node v3 v4) (node v5 v5)) (node (node v0 (node v1 v1)) (node v2 v2)))) (node (node (node (node v0 (node v1 v1)) (node v2 v2)) (node (node (node v3 v4) (node v5 v5)) (node (node v0 (node v1 v1)) (node v2 v2)))) v5) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := (e3.1).symm
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := e5.1
  subst e6
  have e7 := Tr.node.inj e2.2
  have e8 := e7.1
  subst e8
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _)))))))

theorem ref67 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node (node (node v0 (node v1 v1)) (node v2 v2)) (node (node v3 (node v4 v4)) (node (node v0 (node v1 v1)) (node v2 v2)))) v4 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  exact absurd (congrArg sz eb) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tr (Psub.l _ _)))))))

theorem ref68 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node (node (node v0 (node v1 v1)) (node v2 v2)) (node (node v3 (node v4 v4)) (node (node v0 (node v1 v1)) (node v2 v2)))) v4 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  exact absurd (congrArg sz eb) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tr (Psub.l _ _)))))))

theorem ref69 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node (node (node v0 (node v1 v1)) (node v2 v2)) (node (node v3 (node v4 v4)) (node (node v0 (node v1 v1)) (node v2 v2)))) v4 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := (e3.1).symm
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := e5.1
  subst e6
  have e7 := Tr.node.inj e2.2
  have e8 := e7.1
  subst e8
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _)))))))

theorem ref70 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node (node (node v0 (node v1 v1)) (node v2 v2)) (node (node v3 (node v4 v4)) (node (node v0 (node v1 v1)) (node v2 v2)))) v4 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e1.2
  have e7 := Tr.node.inj e6.1
  have e8 := e7.1
  subst e8
  have e9 := Tr.node.inj e7.2
  have e10 := e9.1
  subst e10
  exact absurd (congrArg sz eb) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tr (Psub.l _ _)))))))

theorem ref71 (v0 v1 v2 v3 v4 : Tr) : ¬ c5 (node (node (node v0 (node v1 v1)) (node v2 v2)) (node (node v3 (node v4 v4)) (node (node v0 (node v1 v1)) (node v2 v2)))) v4 := by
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
  have e7 := Tr.node.inj e2.2
  have e8 := (e7.1).symm
  subst e8
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tr (Psub.l _ _))))))

theorem ref72 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node (node (node v0 (node v1 v1)) (node v2 v2)) (node (node v3 (node v4 v4)) (node (node v0 (node v1 v1)) (node v2 v2)))) (node (node (node (node v0 (node v1 v1)) (node v2 v2)) (node (node v3 (node v4 v4)) (node (node v0 (node v1 v1)) (node v2 v2)))) v4) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.tl (Psub.tr (Psub.l _ _)))))))

theorem ref73 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node (node (node v0 (node v1 v1)) (node v2 v2)) (node (node v3 (node v4 v4)) (node (node v0 (node v1 v1)) (node v2 v2)))) (node (node (node (node v0 (node v1 v1)) (node v2 v2)) (node (node v3 (node v4 v4)) (node (node v0 (node v1 v1)) (node v2 v2)))) v4) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.tl (Psub.tr (Psub.l _ _)))))))

theorem ref74 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node (node (node v0 (node v1 v1)) (node v2 v2)) (node (node v3 (node v4 v4)) (node (node v0 (node v1 v1)) (node v2 v2)))) (node (node (node (node v0 (node v1 v1)) (node v2 v2)) (node (node v3 (node v4 v4)) (node (node v0 (node v1 v1)) (node v2 v2)))) v4) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := (e3.1).symm
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := e5.1
  subst e6
  have e7 := Tr.node.inj e2.2
  have e8 := e7.1
  subst e8
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _)))))))

theorem ref75 (v0 v1 v2 v3 : Tr) : ¬ c1 v0 (node (node (node v1 (node v2 v2)) (node v3 v3)) v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := (e5.1).symm
  subst e6
  have e7 := Tr.node.inj e5.2
  have e8 := e7.1
  subst e8
  have e9 := Tr.node.inj e4.2
  have e10 := (e9.1).symm
  subst e10
  have e11 := Tr.node.inj e9.2
  have e12 := Tr.node.inj e11.1
  exact absurd (congrArg sz e12.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref76 (v0 v1 v2 v3 : Tr) : ¬ c2 v0 (node (node (node v1 (node v2 v2)) (node v3 v3)) v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  have e7 := Tr.node.inj e5.2
  have e8 := e7.1
  subst e8
  have e9 := Tr.node.inj e4.2
  have e10 := (e9.1).symm
  subst e10
  have e11 := Tr.node.inj e9.2
  exact absurd (congrArg sz e11.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref77 (v0 v1 v2 v3 : Tr) : ¬ c3 v0 (node (node (node v1 (node v2 v2)) (node v3 v3)) v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := (e4.1).symm
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := e6.1
  subst e7
  have e8 := e3.2
  subst e8
  exact absurd (congrArg sz e2.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _))))))

theorem ref78 (v0 v1 v2 v3 : Tr) : ¬ c4 v0 (node (node (node v1 (node v2 v2)) (node v3 v3)) v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := e6.1
  subst e7
  have e8 := Tr.node.inj e3.2
  have e9 := (e8.1).symm
  subst e9
  have e10 := Tr.node.inj e8.2
  have e11 := (e10.1).symm
  subst e11
  have e12 := Tr.node.inj e10.2
  have e13 := (e12.1).symm
  subst e13
  exact absurd (congrArg sz e2.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.l _ _)))))

theorem ref79 (v0 v1 v2 v3 : Tr) : ¬ c5 v0 (node (node (node v1 (node v2 v2)) (node v3 v3)) v0) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c5_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := (e4.1).symm
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := (e6.1).symm
  subst e7
  have e8 := e3.2
  subst e8
  have e9 := Tr.node.inj e2.2
  exact absurd (congrArg sz e9.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref80 (v0 v1 v2 : Tr) : ¬ c1 (node v0 v1) (node v2 v2) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := (e4.1).symm
  subst e5
  exact absurd (congrArg sz e4.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.r _ _)))

theorem ref81 (v0 v1 v2 : Tr) : ¬ c2 (node v0 v1) (node v2 v2) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := (e4.1).symm
  subst e5
  exact absurd (congrArg sz e4.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.r _ _)))

theorem ref82 (v0 v1 v2 : Tr) : ¬ c3 (node v0 v1) (node v2 v2) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := e1.2
  subst e3
  have e4 := Tr.node.inj eb
  have e5 := (e4.1).symm
  subst e5
  exact absurd (congrArg sz e4.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _))))))

theorem ref83 (v0 v1 v2 : Tr) : ¬ c4 (node v0 v1) (node v2 v2) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := (e1.2).symm
  subst e3
  have e4 := Tr.node.inj eb
  have e5 := (e4.1).symm
  subst e5
  exact absurd (congrArg sz e4.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tr (Psub.l _ _))))))

theorem ref84 (v0 v1 v2 : Tr) : ¬ c5 (node v0 v1) (node v2 v2) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := e1.2
  subst e3
  have e4 := Tr.node.inj eb
  have e5 := (e4.1).symm
  subst e5
  exact absurd (congrArg sz e4.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _))))))

theorem ref85 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 (node (node (node v0 v1) (node v2 v2)) (node (node (node v3 v4) (node v5 v5)) (node (node v0 v1) (node v2 v2)))) v5 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  exact absurd (congrArg sz eb) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tr (Psub.l _ _)))))))

theorem ref86 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 (node (node (node v0 v1) (node v2 v2)) (node (node (node v3 v4) (node v5 v5)) (node (node v0 v1) (node v2 v2)))) v5 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  exact absurd (congrArg sz eb) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tr (Psub.l _ _)))))))

theorem ref87 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c3 (node (node (node v0 v1) (node v2 v2)) (node (node (node v3 v4) (node v5 v5)) (node (node v0 v1) (node v2 v2)))) v5 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := (e3.1).symm
  subst e4
  have e5 := (e3.2).symm
  subst e5
  have e6 := Tr.node.inj e2.2
  have e7 := e6.1
  subst e7
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _)))))))

theorem ref88 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c4 (node (node (node v0 v1) (node v2 v2)) (node (node (node v3 v4) (node v5 v5)) (node (node v0 v1) (node v2 v2)))) v5 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e1.2
  have e7 := Tr.node.inj e6.1
  have e8 := e7.1
  subst e8
  have e9 := Tr.node.inj e7.2
  have e10 := e9.1
  subst e10
  exact absurd (congrArg sz eb) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tr (Psub.l _ _)))))))

theorem ref89 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c5 (node (node (node v0 v1) (node v2 v2)) (node (node (node v3 v4) (node v5 v5)) (node (node v0 v1) (node v2 v2)))) v5 := by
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
  have e7 := (e6.1).symm
  subst e7
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tr (Psub.l _ _))))))

theorem ref90 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 (node (node (node v0 v1) (node v2 v2)) (node (node (node v3 v4) (node v5 v5)) (node (node v0 v1) (node v2 v2)))) (node (node (node (node v0 v1) (node v2 v2)) (node (node (node v3 v4) (node v5 v5)) (node (node v0 v1) (node v2 v2)))) v5) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.tl (Psub.tr (Psub.l _ _)))))))

theorem ref91 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 (node (node (node v0 v1) (node v2 v2)) (node (node (node v3 v4) (node v5 v5)) (node (node v0 v1) (node v2 v2)))) (node (node (node (node v0 v1) (node v2 v2)) (node (node (node v3 v4) (node v5 v5)) (node (node v0 v1) (node v2 v2)))) v5) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.tl (Psub.tr (Psub.l _ _)))))))

theorem ref92 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c3 (node (node (node v0 v1) (node v2 v2)) (node (node (node v3 v4) (node v5 v5)) (node (node v0 v1) (node v2 v2)))) (node (node (node (node v0 v1) (node v2 v2)) (node (node (node v3 v4) (node v5 v5)) (node (node v0 v1) (node v2 v2)))) v5) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := (e3.1).symm
  subst e4
  have e5 := (e3.2).symm
  subst e5
  have e6 := Tr.node.inj e2.2
  have e7 := e6.1
  subst e7
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _)))))))

theorem ref93 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node (node (node v0 v1) (node v2 v2)) (node (node v3 (node v4 v4)) (node (node v0 v1) (node v2 v2)))) v4 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  exact absurd (congrArg sz eb) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tr (Psub.l _ _)))))))

theorem ref94 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node (node (node v0 v1) (node v2 v2)) (node (node v3 (node v4 v4)) (node (node v0 v1) (node v2 v2)))) v4 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  exact absurd (congrArg sz eb) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tr (Psub.l _ _)))))))

theorem ref95 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node (node (node v0 v1) (node v2 v2)) (node (node v3 (node v4 v4)) (node (node v0 v1) (node v2 v2)))) v4 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := (e3.1).symm
  subst e4
  have e5 := (e3.2).symm
  subst e5
  have e6 := Tr.node.inj e2.2
  have e7 := e6.1
  subst e7
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _)))))))

theorem ref96 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node (node (node v0 v1) (node v2 v2)) (node (node v3 (node v4 v4)) (node (node v0 v1) (node v2 v2)))) v4 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e1.2
  have e7 := Tr.node.inj e6.1
  have e8 := e7.1
  subst e8
  have e9 := Tr.node.inj e7.2
  have e10 := e9.1
  subst e10
  exact absurd (congrArg sz eb) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tr (Psub.l _ _)))))))

theorem ref97 (v0 v1 v2 v3 v4 : Tr) : ¬ c5 (node (node (node v0 v1) (node v2 v2)) (node (node v3 (node v4 v4)) (node (node v0 v1) (node v2 v2)))) v4 := by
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
  have e7 := (e6.1).symm
  subst e7
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tr (Psub.l _ _))))))

theorem ref98 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node (node (node v0 v1) (node v2 v2)) (node (node v3 (node v4 v4)) (node (node v0 v1) (node v2 v2)))) (node (node (node (node v0 v1) (node v2 v2)) (node (node v3 (node v4 v4)) (node (node v0 v1) (node v2 v2)))) v4) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.tl (Psub.tr (Psub.l _ _)))))))

theorem ref99 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node (node (node v0 v1) (node v2 v2)) (node (node v3 (node v4 v4)) (node (node v0 v1) (node v2 v2)))) (node (node (node (node v0 v1) (node v2 v2)) (node (node v3 (node v4 v4)) (node (node v0 v1) (node v2 v2)))) v4) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.tl (Psub.tr (Psub.l _ _)))))))

theorem ref100 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node (node (node v0 v1) (node v2 v2)) (node (node v3 (node v4 v4)) (node (node v0 v1) (node v2 v2)))) (node (node (node (node v0 v1) (node v2 v2)) (node (node v3 (node v4 v4)) (node (node v0 v1) (node v2 v2)))) v4) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := (e3.1).symm
  subst e4
  have e5 := (e3.2).symm
  subst e5
  have e6 := Tr.node.inj e2.2
  have e7 := e6.1
  subst e7
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _)))))))

theorem ref101 (v0 v1 v2 v3 : Tr) : ¬ c1 v0 (node (node (node v1 v2) (node v3 v3)) v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := (e5.1).symm
  subst e6
  have e7 := (e5.2).symm
  subst e7
  have e8 := Tr.node.inj e4.2
  have e9 := (e8.1).symm
  subst e9
  have e10 := Tr.node.inj e8.2
  have e11 := Tr.node.inj e10.1
  exact absurd (congrArg sz e11.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref102 (v0 v1 v2 v3 : Tr) : ¬ c2 v0 (node (node (node v1 v2) (node v3 v3)) v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  have e7 := (e5.2).symm
  subst e7
  have e8 := Tr.node.inj e4.2
  have e9 := (e8.1).symm
  subst e9
  have e10 := Tr.node.inj e8.2
  exact absurd (congrArg sz e10.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref103 (v0 v1 v2 v3 : Tr) : ¬ c3 v0 (node (node (node v1 v2) (node v3 v3)) v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := (e4.1).symm
  subst e5
  have e6 := (e4.2).symm
  subst e6
  have e7 := e3.2
  subst e7
  exact absurd (congrArg sz e2.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _))))))

theorem ref104 (v0 v1 v2 v3 : Tr) : ¬ c4 v0 (node (node (node v1 v2) (node v3 v3)) v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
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
  have e8 := (e7.1).symm
  subst e8
  have e9 := Tr.node.inj e7.2
  have e10 := (e9.1).symm
  subst e10
  have e11 := Tr.node.inj e9.2
  have e12 := (e11.1).symm
  subst e12
  exact absurd (congrArg sz e2.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.l _ _)))))

theorem ref105 (v0 v1 v2 v3 : Tr) : ¬ c5 v0 (node (node (node v1 v2) (node v3 v3)) v0) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c5_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := (e4.1).symm
  subst e5
  have e6 := (e4.2).symm
  subst e6
  have e7 := e3.2
  subst e7
  have e8 := Tr.node.inj e2.2
  exact absurd (congrArg sz e8.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem op_nf {v0 v1 : Tr} (hv0 : NF v0) (hv1 : NF v1) : NF (op v0 v1) := by
  by_cases hc1 : c1 v0 v1
  · obtain ⟨p1001, p1002, p1003, p1004, ea, eb⟩ := c1_elim hc1
    have e1 := ea
    subst e1
    have e2 := (eb).symm
    subst e2
    rw [op_c1 v0 p1002 p1003 p1004]
    exact (nf_l (nf_r (nf_l (nf_r hv1))))
  by_cases hc2 : c2 v0 v1
  · obtain ⟨p1005, p1006, p1007, ea, eb⟩ := c2_elim hc2
    have e3 := ea
    subst e3
    have e4 := (eb).symm
    subst e4
    rw [op_c2 v0 p1006 p1007 hc1]
    exact (nf_l (nf_r (nf_l (nf_r hv1))))
  by_cases hc3 : c3 v0 v1
  · obtain ⟨p1008, p1009, p1010, p1011, ea, eb⟩ := c3_elim hc3
    have e5 := (ea).symm
    subst e5
    have e6 := (eb).symm
    subst e6
    rw [op_c3 p1008 p1009 p1010 p1011 hc1 hc2]
    exact (nf_l (nf_r (nf_l hv0)))
  by_cases hc4 : c4 v0 v1
  · obtain ⟨p1012, p1013, p1014, p1015, ea, eb⟩ := c4_elim hc4
    have e7 := (ea).symm
    subst e7
    have e8 := (eb).symm
    subst e8
    rw [op_c4 p1012 p1013 p1014 p1015 hc1 hc2 hc3]
    exact (nf_l (nf_r (nf_l hv0)))
  by_cases hc5 : c5 v0 v1
  · obtain ⟨p1016, p1017, ea, eb⟩ := c5_elim hc5
    have e9 := (ea).symm
    subst e9
    have e10 := (eb).symm
    subst e10
    rw [op_c5 p1016 p1017 hc1 hc2 hc3 hc4]
    exact (nf_mk (nf_l (nf_l (nf_l hv0))) (nf_mk (nf_l (nf_r (nf_l (nf_l hv0)))) (nf_l (nf_r (nf_l (nf_l hv0)))) (nf_c1 (nf_r (nf_l (nf_l hv0)))) (nf_c2 (nf_r (nf_l (nf_l hv0)))) (nf_c3 (nf_r (nf_l (nf_l hv0)))) (nf_c4 (nf_r (nf_l (nf_l hv0)))) (nf_c5 (nf_r (nf_l (nf_l hv0))))) (nf_c1 (nf_l (nf_l hv0))) (nf_c2 (nf_l (nf_l hv0))) (nf_c3 (nf_l (nf_l hv0))) (nf_c4 (nf_l (nf_l hv0))) (nf_c5 (nf_l (nf_l hv0))))
  rw [op_free hc1 hc2 hc3 hc4 hc5]
  exact nf_mk hv0 hv1 hc1 hc2 hc3 hc4 hc5

theorem law (v0 v1 v2 v3 : Tr) (hv0 : NF v0) (hv1 : NF v1) (hv2 : NF v2) (hv3 : NF v3) : v0 = (op v1 (op v1 (op (op (op v2 v3) (op v0 v0)) v1))) := by
  by_cases hm11 : c1 v2 v3
  · obtain ⟨p1018, p1019, p1020, p1021, ea12, eb13⟩ := c1_elim hm11
    have e14 := ea12
    subst e14
    have e15 := (eb13).symm
    subst e15
    rw [op_c1 v2 p1019 p1020 p1021]
    have hn16 := ref1 v0
    have hn17 := ref2 v0
    have hn18 := ref3 v0
    have hn19 := ref4 v0
    have hn20 := ref5 v0
    rw [op_free hn16 hn17 hn18 hn19 hn20]
    have hn21 := ref6 p1021 v0
    have hn22 := ref7 p1021 v0
    have hn23 := ref8 p1021 v0
    have hn24 := ref9 p1021 v0
    have hn25 := ref10 p1021 v0
    rw [op_free hn21 hn22 hn23 hn24 hn25]
    by_cases hm26 : c1 (node p1021 (node v0 v0)) v1
    · obtain ⟨p1022, p1023, p1024, p1025, ea27, eb28⟩ := c1_elim hm26
      have e29 := ea27
      subst e29
      have e30 := (eb28).symm
      subst e30
      rw [op_c1 (node p1021 (node v0 v0)) p1023 p1024 p1025]
      have hn31 := ref11 p1021 v0 p1023 p1024 p1025
      have hn32 := ref12 p1021 v0 p1023 p1024 p1025
      have hn33 := ref13 p1021 v0 p1023 p1024 p1025
      have hn34 := ref14 p1021 v0 p1023 p1024 p1025
      have hn35 := ref15 p1021 v0 p1023 p1024 p1025
      rw [op_free hn31 hn32 hn33 hn34 hn35]
      have hn36 := ref16 p1021 v0 p1023 p1024 p1025
      have hn37 := ref17 p1021 v0 p1023 p1024 p1025
      have hn38 := ref18 p1021 v0 p1023 p1024 p1025
      rw [op_c4 p1021 v0 (node p1023 p1024) p1025 hn36 hn37 hn38]
    by_cases hm39 : c2 (node p1021 (node v0 v0)) v1
    · obtain ⟨p1026, p1027, p1028, ea40, eb41⟩ := c2_elim hm39
      have e42 := ea40
      subst e42
      have e43 := (eb41).symm
      subst e43
      rw [op_c2 (node p1021 (node v0 v0)) p1027 p1028 hm26]
      have hn44 := ref19 p1021 v0 p1027 p1028
      have hn45 := ref20 p1021 v0 p1027 p1028
      have hn46 := ref21 p1021 v0 p1027 p1028
      have hn47 := ref22 p1021 v0 p1027 p1028
      have hn48 := ref23 p1021 v0 p1027 p1028
      rw [op_free hn44 hn45 hn46 hn47 hn48]
      have hn49 := ref24 p1021 v0 p1027 p1028
      have hn50 := ref25 p1021 v0 p1027 p1028
      have hn51 := ref26 p1021 v0 p1027 p1028
      rw [op_c4 p1021 v0 p1027 p1028 hn49 hn50 hn51]
    by_cases hm52 : c3 (node p1021 (node v0 v0)) v1
    · obtain ⟨p1029, p1030, p1031, p1032, ea53, eb54⟩ := c3_elim hm52
      have e55 := Tr.node.inj ea53
      have e56 := (e55.1).symm
      subst e56
      have e57 := e55.2
      subst e57
      have e58 := (eb54).symm
      subst e58
      rw [op_c3 p1029 (node v0 v0) p1031 p1032 hm26 hm39]
      have hn59 := ref27 p1029 v0 p1031 p1032
      have hn60 := ref28 p1029 v0 p1031 p1032
      have hn61 := ref29 p1029 v0 p1031 p1032
      have hn62 := ref30 p1029 v0 p1031 p1032
      have hn63 := ref31 p1029 v0 p1031 p1032
      rw [op_free hn59 hn60 hn61 hn62 hn63]
      have hn64 := ref32 p1029 v0 p1031 p1032
      have hn65 := ref33 p1029 v0 p1031 p1032
      rw [op_c3 (node p1029 (node (node v0 v0) (node v0 v0))) p1031 p1032 v0 hn64 hn65]
    by_cases hm66 : c4 (node p1021 (node v0 v0)) v1
    · obtain ⟨p1033, p1034, p1035, p1036, ea67, eb68⟩ := c4_elim hm66
      have e69 := Tr.node.inj ea67
      have e70 := (e69.1).symm
      subst e70
      have e71 := Tr.node.inj e69.2
      have e72 := (e71.1).symm
      subst e72
      have e73 := Tr.node.inj e71.2
      have e74 := (e73.1).symm
      subst e74
      have e75 := Tr.node.inj e73.2
      have e76 := (e75.1).symm
      subst e76
      have e77 := (eb68).symm
      subst e77
      rw [op_c4 p1033 p1034 p1033 p1034 hm26 hm39 hm52]
      have hn78 := ref34 p1033 p1034
      have hn79 := ref35 p1033 p1034
      have hn80 := ref36 p1033 p1034
      have hn81 := ref37 p1033 p1034
      have hn82 := ref38 p1033 p1034
      rw [op_free hn78 hn79 hn80 hn81 hn82]
      have hn83 := ref39 p1033 p1034
      have hn84 := ref40 p1033 p1034
      by_cases hm85 : c3 (node (node (node p1033 (node p1034 p1034)) (node (node p1033 (node p1034 p1034)) (node p1033 (node p1034 p1034)))) p1034) (node (node (node (node p1033 (node p1034 p1034)) (node (node p1033 (node p1034 p1034)) (node p1033 (node p1034 p1034)))) p1034) p1034)
      · obtain ⟨p1037, p1038, p1039, p1040, ea86, eb87⟩ := c3_elim hm85
        have e88 := Tr.node.inj ea86
        have e89 := Tr.node.inj e88.1
        have e90 := Tr.node.inj e89.1
        have e91 := (e90.1).symm
        subst e91
        have e92 := Tr.node.inj e90.2
        have e93 := e92.1
        subst e93
        have e94 := Tr.node.inj e89.2
        have e95 := e94.1
        subst e95
        have e96 := e88.2
        subst e96
        rw [op_c3 p1037 p1034 p1034 (node (node p1037 (node p1034 p1034)) (node p1034 p1034)) hn83 hn84]
      have hn97 := ref41 p1033 p1034
      rw [op_c5 p1033 p1034 hn83 hn84 hm85 hn97]
    by_cases hm98 : c5 (node p1021 (node v0 v0)) v1
    · obtain ⟨p1041, p1042, ea99, eb100⟩ := c5_elim hm98
      have e101 := Tr.node.inj ea99
      have e102 := (e101.1).symm
      subst e102
      have e103 := e101.2
      subst e103
      have e104 := (eb100).symm
      subst e104
      rw [op_c5 p1041 (node v0 v0) hm26 hm39 hm52 hm66]
      have hn105 := ref42 p1041 v0
      have hn106 := ref43 p1041 v0
      have hn107 := ref44 p1041 v0
      have hn108 := ref45 p1041 v0
      have hn109 := ref46 p1041 v0
      rw [op_free hn105 hn106 hn107 hn108 hn109]
      have hn110 := ref47 p1041 v0
      have hn111 := ref48 p1041 v0
      rw [op_c3 p1041 (node v0 v0) (node p1041 (node (node v0 v0) (node v0 v0))) v0 hn110 hn111]
    rw [op_free hm26 hm39 hm52 hm66 hm98]
    have hn112 := ref49 v1 p1021 v0
    have hn113 := ref50 v1 p1021 v0
    have hn114 := ref51 v1 p1021 v0
    have hn115 := ref52 v1 p1021 v0
    have hn116 := ref53 v1 p1021 v0
    rw [op_free hn112 hn113 hn114 hn115 hn116]
    by_cases hm117 : c1 v1 (node v1 (node (node p1021 (node v0 v0)) v1))
    · obtain ⟨p1043, p1044, p1045, p1046, ea118, eb119⟩ := c1_elim hm117
      have e120 := ea118
      subst e120
      have e121 := Tr.node.inj eb119
      have e122 := Tr.node.inj e121.2
      have e123 := Tr.node.inj e122.1
      have e124 := (e123.1).symm
      subst e124
      have e125 := Tr.node.inj e123.2
      have e126 := e125.1
      subst e126
      rw [op_c1 v1 p1044 p1045 v0]
    rw [op_c2 v1 p1021 v0 hm117]
  by_cases hm127 : c2 v2 v3
  · obtain ⟨p1047, p1048, p1049, ea128, eb129⟩ := c2_elim hm127
    have e130 := ea128
    subst e130
    have e131 := (eb129).symm
    subst e131
    rw [op_c2 v2 p1048 p1049 hm11]
    have hn132 := ref1 v0
    have hn133 := ref2 v0
    have hn134 := ref3 v0
    have hn135 := ref4 v0
    have hn136 := ref5 v0
    rw [op_free hn132 hn133 hn134 hn135 hn136]
    have hn137 := ref6 p1049 v0
    have hn138 := ref7 p1049 v0
    have hn139 := ref8 p1049 v0
    have hn140 := ref9 p1049 v0
    have hn141 := ref10 p1049 v0
    rw [op_free hn137 hn138 hn139 hn140 hn141]
    by_cases hm142 : c1 (node p1049 (node v0 v0)) v1
    · obtain ⟨p1050, p1051, p1052, p1053, ea143, eb144⟩ := c1_elim hm142
      have e145 := ea143
      subst e145
      have e146 := (eb144).symm
      subst e146
      rw [op_c1 (node p1049 (node v0 v0)) p1051 p1052 p1053]
      have hn147 := ref11 p1049 v0 p1051 p1052 p1053
      have hn148 := ref12 p1049 v0 p1051 p1052 p1053
      have hn149 := ref13 p1049 v0 p1051 p1052 p1053
      have hn150 := ref14 p1049 v0 p1051 p1052 p1053
      have hn151 := ref15 p1049 v0 p1051 p1052 p1053
      rw [op_free hn147 hn148 hn149 hn150 hn151]
      have hn152 := ref16 p1049 v0 p1051 p1052 p1053
      have hn153 := ref17 p1049 v0 p1051 p1052 p1053
      have hn154 := ref18 p1049 v0 p1051 p1052 p1053
      rw [op_c4 p1049 v0 (node p1051 p1052) p1053 hn152 hn153 hn154]
    by_cases hm155 : c2 (node p1049 (node v0 v0)) v1
    · obtain ⟨p1054, p1055, p1056, ea156, eb157⟩ := c2_elim hm155
      have e158 := ea156
      subst e158
      have e159 := (eb157).symm
      subst e159
      rw [op_c2 (node p1049 (node v0 v0)) p1055 p1056 hm142]
      have hn160 := ref19 p1049 v0 p1055 p1056
      have hn161 := ref20 p1049 v0 p1055 p1056
      have hn162 := ref21 p1049 v0 p1055 p1056
      have hn163 := ref22 p1049 v0 p1055 p1056
      have hn164 := ref23 p1049 v0 p1055 p1056
      rw [op_free hn160 hn161 hn162 hn163 hn164]
      have hn165 := ref24 p1049 v0 p1055 p1056
      have hn166 := ref25 p1049 v0 p1055 p1056
      have hn167 := ref26 p1049 v0 p1055 p1056
      rw [op_c4 p1049 v0 p1055 p1056 hn165 hn166 hn167]
    by_cases hm168 : c3 (node p1049 (node v0 v0)) v1
    · obtain ⟨p1057, p1058, p1059, p1060, ea169, eb170⟩ := c3_elim hm168
      have e171 := Tr.node.inj ea169
      have e172 := (e171.1).symm
      subst e172
      have e173 := e171.2
      subst e173
      have e174 := (eb170).symm
      subst e174
      rw [op_c3 p1057 (node v0 v0) p1059 p1060 hm142 hm155]
      have hn175 := ref27 p1057 v0 p1059 p1060
      have hn176 := ref28 p1057 v0 p1059 p1060
      have hn177 := ref29 p1057 v0 p1059 p1060
      have hn178 := ref30 p1057 v0 p1059 p1060
      have hn179 := ref31 p1057 v0 p1059 p1060
      rw [op_free hn175 hn176 hn177 hn178 hn179]
      have hn180 := ref32 p1057 v0 p1059 p1060
      have hn181 := ref33 p1057 v0 p1059 p1060
      rw [op_c3 (node p1057 (node (node v0 v0) (node v0 v0))) p1059 p1060 v0 hn180 hn181]
    by_cases hm182 : c4 (node p1049 (node v0 v0)) v1
    · obtain ⟨p1061, p1062, p1063, p1064, ea183, eb184⟩ := c4_elim hm182
      have e185 := Tr.node.inj ea183
      have e186 := (e185.1).symm
      subst e186
      have e187 := Tr.node.inj e185.2
      have e188 := (e187.1).symm
      subst e188
      have e189 := Tr.node.inj e187.2
      have e190 := (e189.1).symm
      subst e190
      have e191 := Tr.node.inj e189.2
      have e192 := (e191.1).symm
      subst e192
      have e193 := (eb184).symm
      subst e193
      rw [op_c4 p1061 p1062 p1061 p1062 hm142 hm155 hm168]
      have hn194 := ref34 p1061 p1062
      have hn195 := ref35 p1061 p1062
      have hn196 := ref36 p1061 p1062
      have hn197 := ref37 p1061 p1062
      have hn198 := ref38 p1061 p1062
      rw [op_free hn194 hn195 hn196 hn197 hn198]
      have hn199 := ref39 p1061 p1062
      have hn200 := ref40 p1061 p1062
      by_cases hm201 : c3 (node (node (node p1061 (node p1062 p1062)) (node (node p1061 (node p1062 p1062)) (node p1061 (node p1062 p1062)))) p1062) (node (node (node (node p1061 (node p1062 p1062)) (node (node p1061 (node p1062 p1062)) (node p1061 (node p1062 p1062)))) p1062) p1062)
      · obtain ⟨p1065, p1066, p1067, p1068, ea202, eb203⟩ := c3_elim hm201
        have e204 := Tr.node.inj ea202
        have e205 := Tr.node.inj e204.1
        have e206 := Tr.node.inj e205.1
        have e207 := (e206.1).symm
        subst e207
        have e208 := Tr.node.inj e206.2
        have e209 := e208.1
        subst e209
        have e210 := Tr.node.inj e205.2
        have e211 := e210.1
        subst e211
        have e212 := e204.2
        subst e212
        rw [op_c3 p1065 p1062 p1062 (node (node p1065 (node p1062 p1062)) (node p1062 p1062)) hn199 hn200]
      have hn213 := ref41 p1061 p1062
      rw [op_c5 p1061 p1062 hn199 hn200 hm201 hn213]
    by_cases hm214 : c5 (node p1049 (node v0 v0)) v1
    · obtain ⟨p1069, p1070, ea215, eb216⟩ := c5_elim hm214
      have e217 := Tr.node.inj ea215
      have e218 := (e217.1).symm
      subst e218
      have e219 := e217.2
      subst e219
      have e220 := (eb216).symm
      subst e220
      rw [op_c5 p1069 (node v0 v0) hm142 hm155 hm168 hm182]
      have hn221 := ref42 p1069 v0
      have hn222 := ref43 p1069 v0
      have hn223 := ref44 p1069 v0
      have hn224 := ref45 p1069 v0
      have hn225 := ref46 p1069 v0
      rw [op_free hn221 hn222 hn223 hn224 hn225]
      have hn226 := ref47 p1069 v0
      have hn227 := ref48 p1069 v0
      rw [op_c3 p1069 (node v0 v0) (node p1069 (node (node v0 v0) (node v0 v0))) v0 hn226 hn227]
    rw [op_free hm142 hm155 hm168 hm182 hm214]
    have hn228 := ref49 v1 p1049 v0
    have hn229 := ref50 v1 p1049 v0
    have hn230 := ref51 v1 p1049 v0
    have hn231 := ref52 v1 p1049 v0
    have hn232 := ref53 v1 p1049 v0
    rw [op_free hn228 hn229 hn230 hn231 hn232]
    by_cases hm233 : c1 v1 (node v1 (node (node p1049 (node v0 v0)) v1))
    · obtain ⟨p1071, p1072, p1073, p1074, ea234, eb235⟩ := c1_elim hm233
      have e236 := ea234
      subst e236
      have e237 := Tr.node.inj eb235
      have e238 := Tr.node.inj e237.2
      have e239 := Tr.node.inj e238.1
      have e240 := (e239.1).symm
      subst e240
      have e241 := Tr.node.inj e239.2
      have e242 := e241.1
      subst e242
      rw [op_c1 v1 p1072 p1073 v0]
    rw [op_c2 v1 p1049 v0 hm233]
  by_cases hm243 : c3 v2 v3
  · obtain ⟨p1075, p1076, p1077, p1078, ea244, eb245⟩ := c3_elim hm243
    have e246 := (ea244).symm
    subst e246
    have e247 := (eb245).symm
    subst e247
    rw [op_c3 p1075 p1076 p1077 p1078 hm11 hm127]
    have hn248 := ref1 v0
    have hn249 := ref2 v0
    have hn250 := ref3 v0
    have hn251 := ref4 v0
    have hn252 := ref5 v0
    rw [op_free hn248 hn249 hn250 hn251 hn252]
    have hn253 := ref6 p1078 v0
    have hn254 := ref7 p1078 v0
    have hn255 := ref8 p1078 v0
    have hn256 := ref9 p1078 v0
    have hn257 := ref10 p1078 v0
    rw [op_free hn253 hn254 hn255 hn256 hn257]
    by_cases hm258 : c1 (node p1078 (node v0 v0)) v1
    · obtain ⟨p1079, p1080, p1081, p1082, ea259, eb260⟩ := c1_elim hm258
      have e261 := ea259
      subst e261
      have e262 := (eb260).symm
      subst e262
      rw [op_c1 (node p1078 (node v0 v0)) p1080 p1081 p1082]
      have hn263 := ref11 p1078 v0 p1080 p1081 p1082
      have hn264 := ref12 p1078 v0 p1080 p1081 p1082
      have hn265 := ref13 p1078 v0 p1080 p1081 p1082
      have hn266 := ref14 p1078 v0 p1080 p1081 p1082
      have hn267 := ref15 p1078 v0 p1080 p1081 p1082
      rw [op_free hn263 hn264 hn265 hn266 hn267]
      have hn268 := ref16 p1078 v0 p1080 p1081 p1082
      have hn269 := ref17 p1078 v0 p1080 p1081 p1082
      have hn270 := ref18 p1078 v0 p1080 p1081 p1082
      rw [op_c4 p1078 v0 (node p1080 p1081) p1082 hn268 hn269 hn270]
    by_cases hm271 : c2 (node p1078 (node v0 v0)) v1
    · obtain ⟨p1083, p1084, p1085, ea272, eb273⟩ := c2_elim hm271
      have e274 := ea272
      subst e274
      have e275 := (eb273).symm
      subst e275
      rw [op_c2 (node p1078 (node v0 v0)) p1084 p1085 hm258]
      have hn276 := ref19 p1078 v0 p1084 p1085
      have hn277 := ref20 p1078 v0 p1084 p1085
      have hn278 := ref21 p1078 v0 p1084 p1085
      have hn279 := ref22 p1078 v0 p1084 p1085
      have hn280 := ref23 p1078 v0 p1084 p1085
      rw [op_free hn276 hn277 hn278 hn279 hn280]
      have hn281 := ref24 p1078 v0 p1084 p1085
      have hn282 := ref25 p1078 v0 p1084 p1085
      have hn283 := ref26 p1078 v0 p1084 p1085
      rw [op_c4 p1078 v0 p1084 p1085 hn281 hn282 hn283]
    by_cases hm284 : c3 (node p1078 (node v0 v0)) v1
    · obtain ⟨p1086, p1087, p1088, p1089, ea285, eb286⟩ := c3_elim hm284
      have e287 := Tr.node.inj ea285
      have e288 := (e287.1).symm
      subst e288
      have e289 := e287.2
      subst e289
      have e290 := (eb286).symm
      subst e290
      rw [op_c3 p1086 (node v0 v0) p1088 p1089 hm258 hm271]
      have hn291 := ref27 p1086 v0 p1088 p1089
      have hn292 := ref28 p1086 v0 p1088 p1089
      have hn293 := ref29 p1086 v0 p1088 p1089
      have hn294 := ref30 p1086 v0 p1088 p1089
      have hn295 := ref31 p1086 v0 p1088 p1089
      rw [op_free hn291 hn292 hn293 hn294 hn295]
      have hn296 := ref32 p1086 v0 p1088 p1089
      have hn297 := ref33 p1086 v0 p1088 p1089
      rw [op_c3 (node p1086 (node (node v0 v0) (node v0 v0))) p1088 p1089 v0 hn296 hn297]
    by_cases hm298 : c4 (node p1078 (node v0 v0)) v1
    · obtain ⟨p1090, p1091, p1092, p1093, ea299, eb300⟩ := c4_elim hm298
      have e301 := Tr.node.inj ea299
      have e302 := (e301.1).symm
      subst e302
      have e303 := Tr.node.inj e301.2
      have e304 := (e303.1).symm
      subst e304
      have e305 := Tr.node.inj e303.2
      have e306 := (e305.1).symm
      subst e306
      have e307 := Tr.node.inj e305.2
      have e308 := (e307.1).symm
      subst e308
      have e309 := (eb300).symm
      subst e309
      rw [op_c4 p1090 p1091 p1090 p1091 hm258 hm271 hm284]
      have hn310 := ref34 p1090 p1091
      have hn311 := ref35 p1090 p1091
      have hn312 := ref36 p1090 p1091
      have hn313 := ref37 p1090 p1091
      have hn314 := ref38 p1090 p1091
      rw [op_free hn310 hn311 hn312 hn313 hn314]
      have hn315 := ref39 p1090 p1091
      have hn316 := ref40 p1090 p1091
      by_cases hm317 : c3 (node (node (node p1090 (node p1091 p1091)) (node (node p1090 (node p1091 p1091)) (node p1090 (node p1091 p1091)))) p1091) (node (node (node (node p1090 (node p1091 p1091)) (node (node p1090 (node p1091 p1091)) (node p1090 (node p1091 p1091)))) p1091) p1091)
      · obtain ⟨p1094, p1095, p1096, p1097, ea318, eb319⟩ := c3_elim hm317
        have e320 := Tr.node.inj ea318
        have e321 := Tr.node.inj e320.1
        have e322 := Tr.node.inj e321.1
        have e323 := (e322.1).symm
        subst e323
        have e324 := Tr.node.inj e322.2
        have e325 := e324.1
        subst e325
        have e326 := Tr.node.inj e321.2
        have e327 := e326.1
        subst e327
        have e328 := e320.2
        subst e328
        rw [op_c3 p1094 p1091 p1091 (node (node p1094 (node p1091 p1091)) (node p1091 p1091)) hn315 hn316]
      have hn329 := ref41 p1090 p1091
      rw [op_c5 p1090 p1091 hn315 hn316 hm317 hn329]
    by_cases hm330 : c5 (node p1078 (node v0 v0)) v1
    · obtain ⟨p1098, p1099, ea331, eb332⟩ := c5_elim hm330
      have e333 := Tr.node.inj ea331
      have e334 := (e333.1).symm
      subst e334
      have e335 := e333.2
      subst e335
      have e336 := (eb332).symm
      subst e336
      rw [op_c5 p1098 (node v0 v0) hm258 hm271 hm284 hm298]
      have hn337 := ref42 p1098 v0
      have hn338 := ref43 p1098 v0
      have hn339 := ref44 p1098 v0
      have hn340 := ref45 p1098 v0
      have hn341 := ref46 p1098 v0
      rw [op_free hn337 hn338 hn339 hn340 hn341]
      have hn342 := ref47 p1098 v0
      have hn343 := ref48 p1098 v0
      rw [op_c3 p1098 (node v0 v0) (node p1098 (node (node v0 v0) (node v0 v0))) v0 hn342 hn343]
    rw [op_free hm258 hm271 hm284 hm298 hm330]
    have hn344 := ref49 v1 p1078 v0
    have hn345 := ref50 v1 p1078 v0
    have hn346 := ref51 v1 p1078 v0
    have hn347 := ref52 v1 p1078 v0
    have hn348 := ref53 v1 p1078 v0
    rw [op_free hn344 hn345 hn346 hn347 hn348]
    by_cases hm349 : c1 v1 (node v1 (node (node p1078 (node v0 v0)) v1))
    · obtain ⟨p1100, p1101, p1102, p1103, ea350, eb351⟩ := c1_elim hm349
      have e352 := ea350
      subst e352
      have e353 := Tr.node.inj eb351
      have e354 := Tr.node.inj e353.2
      have e355 := Tr.node.inj e354.1
      have e356 := (e355.1).symm
      subst e356
      have e357 := Tr.node.inj e355.2
      have e358 := e357.1
      subst e358
      rw [op_c1 v1 p1101 p1102 v0]
    rw [op_c2 v1 p1078 v0 hm349]
  by_cases hm359 : c4 v2 v3
  · obtain ⟨p1104, p1105, p1106, p1107, ea360, eb361⟩ := c4_elim hm359
    have e362 := (ea360).symm
    subst e362
    have e363 := (eb361).symm
    subst e363
    rw [op_c4 p1104 p1105 p1106 p1107 hm11 hm127 hm243]
    have hn364 := ref1 v0
    have hn365 := ref2 v0
    have hn366 := ref3 v0
    have hn367 := ref4 v0
    have hn368 := ref5 v0
    rw [op_free hn364 hn365 hn366 hn367 hn368]
    have hn369 := ref6 p1105 v0
    have hn370 := ref7 p1105 v0
    have hn371 := ref8 p1105 v0
    have hn372 := ref9 p1105 v0
    have hn373 := ref10 p1105 v0
    rw [op_free hn369 hn370 hn371 hn372 hn373]
    by_cases hm374 : c1 (node p1105 (node v0 v0)) v1
    · obtain ⟨p1108, p1109, p1110, p1111, ea375, eb376⟩ := c1_elim hm374
      have e377 := ea375
      subst e377
      have e378 := (eb376).symm
      subst e378
      rw [op_c1 (node p1105 (node v0 v0)) p1109 p1110 p1111]
      have hn379 := ref11 p1105 v0 p1109 p1110 p1111
      have hn380 := ref12 p1105 v0 p1109 p1110 p1111
      have hn381 := ref13 p1105 v0 p1109 p1110 p1111
      have hn382 := ref14 p1105 v0 p1109 p1110 p1111
      have hn383 := ref15 p1105 v0 p1109 p1110 p1111
      rw [op_free hn379 hn380 hn381 hn382 hn383]
      have hn384 := ref16 p1105 v0 p1109 p1110 p1111
      have hn385 := ref17 p1105 v0 p1109 p1110 p1111
      have hn386 := ref18 p1105 v0 p1109 p1110 p1111
      rw [op_c4 p1105 v0 (node p1109 p1110) p1111 hn384 hn385 hn386]
    by_cases hm387 : c2 (node p1105 (node v0 v0)) v1
    · obtain ⟨p1112, p1113, p1114, ea388, eb389⟩ := c2_elim hm387
      have e390 := ea388
      subst e390
      have e391 := (eb389).symm
      subst e391
      rw [op_c2 (node p1105 (node v0 v0)) p1113 p1114 hm374]
      have hn392 := ref19 p1105 v0 p1113 p1114
      have hn393 := ref20 p1105 v0 p1113 p1114
      have hn394 := ref21 p1105 v0 p1113 p1114
      have hn395 := ref22 p1105 v0 p1113 p1114
      have hn396 := ref23 p1105 v0 p1113 p1114
      rw [op_free hn392 hn393 hn394 hn395 hn396]
      have hn397 := ref24 p1105 v0 p1113 p1114
      have hn398 := ref25 p1105 v0 p1113 p1114
      have hn399 := ref26 p1105 v0 p1113 p1114
      rw [op_c4 p1105 v0 p1113 p1114 hn397 hn398 hn399]
    by_cases hm400 : c3 (node p1105 (node v0 v0)) v1
    · obtain ⟨p1115, p1116, p1117, p1118, ea401, eb402⟩ := c3_elim hm400
      have e403 := Tr.node.inj ea401
      have e404 := (e403.1).symm
      subst e404
      have e405 := e403.2
      subst e405
      have e406 := (eb402).symm
      subst e406
      rw [op_c3 p1115 (node v0 v0) p1117 p1118 hm374 hm387]
      have hn407 := ref27 p1115 v0 p1117 p1118
      have hn408 := ref28 p1115 v0 p1117 p1118
      have hn409 := ref29 p1115 v0 p1117 p1118
      have hn410 := ref30 p1115 v0 p1117 p1118
      have hn411 := ref31 p1115 v0 p1117 p1118
      rw [op_free hn407 hn408 hn409 hn410 hn411]
      have hn412 := ref32 p1115 v0 p1117 p1118
      have hn413 := ref33 p1115 v0 p1117 p1118
      rw [op_c3 (node p1115 (node (node v0 v0) (node v0 v0))) p1117 p1118 v0 hn412 hn413]
    by_cases hm414 : c4 (node p1105 (node v0 v0)) v1
    · obtain ⟨p1119, p1120, p1121, p1122, ea415, eb416⟩ := c4_elim hm414
      have e417 := Tr.node.inj ea415
      have e418 := (e417.1).symm
      subst e418
      have e419 := Tr.node.inj e417.2
      have e420 := (e419.1).symm
      subst e420
      have e421 := Tr.node.inj e419.2
      have e422 := (e421.1).symm
      subst e422
      have e423 := Tr.node.inj e421.2
      have e424 := (e423.1).symm
      subst e424
      have e425 := (eb416).symm
      subst e425
      rw [op_c4 p1119 p1120 p1119 p1120 hm374 hm387 hm400]
      have hn426 := ref34 p1119 p1120
      have hn427 := ref35 p1119 p1120
      have hn428 := ref36 p1119 p1120
      have hn429 := ref37 p1119 p1120
      have hn430 := ref38 p1119 p1120
      rw [op_free hn426 hn427 hn428 hn429 hn430]
      have hn431 := ref39 p1119 p1120
      have hn432 := ref40 p1119 p1120
      by_cases hm433 : c3 (node (node (node p1119 (node p1120 p1120)) (node (node p1119 (node p1120 p1120)) (node p1119 (node p1120 p1120)))) p1120) (node (node (node (node p1119 (node p1120 p1120)) (node (node p1119 (node p1120 p1120)) (node p1119 (node p1120 p1120)))) p1120) p1120)
      · obtain ⟨p1123, p1124, p1125, p1126, ea434, eb435⟩ := c3_elim hm433
        have e436 := Tr.node.inj ea434
        have e437 := Tr.node.inj e436.1
        have e438 := Tr.node.inj e437.1
        have e439 := (e438.1).symm
        subst e439
        have e440 := Tr.node.inj e438.2
        have e441 := e440.1
        subst e441
        have e442 := Tr.node.inj e437.2
        have e443 := e442.1
        subst e443
        have e444 := e436.2
        subst e444
        rw [op_c3 p1123 p1120 p1120 (node (node p1123 (node p1120 p1120)) (node p1120 p1120)) hn431 hn432]
      have hn445 := ref41 p1119 p1120
      rw [op_c5 p1119 p1120 hn431 hn432 hm433 hn445]
    by_cases hm446 : c5 (node p1105 (node v0 v0)) v1
    · obtain ⟨p1127, p1128, ea447, eb448⟩ := c5_elim hm446
      have e449 := Tr.node.inj ea447
      have e450 := (e449.1).symm
      subst e450
      have e451 := e449.2
      subst e451
      have e452 := (eb448).symm
      subst e452
      rw [op_c5 p1127 (node v0 v0) hm374 hm387 hm400 hm414]
      have hn453 := ref42 p1127 v0
      have hn454 := ref43 p1127 v0
      have hn455 := ref44 p1127 v0
      have hn456 := ref45 p1127 v0
      have hn457 := ref46 p1127 v0
      rw [op_free hn453 hn454 hn455 hn456 hn457]
      have hn458 := ref47 p1127 v0
      have hn459 := ref48 p1127 v0
      rw [op_c3 p1127 (node v0 v0) (node p1127 (node (node v0 v0) (node v0 v0))) v0 hn458 hn459]
    rw [op_free hm374 hm387 hm400 hm414 hm446]
    have hn460 := ref49 v1 p1105 v0
    have hn461 := ref50 v1 p1105 v0
    have hn462 := ref51 v1 p1105 v0
    have hn463 := ref52 v1 p1105 v0
    have hn464 := ref53 v1 p1105 v0
    rw [op_free hn460 hn461 hn462 hn463 hn464]
    by_cases hm465 : c1 v1 (node v1 (node (node p1105 (node v0 v0)) v1))
    · obtain ⟨p1129, p1130, p1131, p1132, ea466, eb467⟩ := c1_elim hm465
      have e468 := ea466
      subst e468
      have e469 := Tr.node.inj eb467
      have e470 := Tr.node.inj e469.2
      have e471 := Tr.node.inj e470.1
      have e472 := (e471.1).symm
      subst e472
      have e473 := Tr.node.inj e471.2
      have e474 := e473.1
      subst e474
      rw [op_c1 v1 p1130 p1131 v0]
    rw [op_c2 v1 p1105 v0 hm465]
  by_cases hm475 : c5 v2 v3
  · obtain ⟨p1133, p1134, ea476, eb477⟩ := c5_elim hm475
    have e478 := (ea476).symm
    subst e478
    have e479 := (eb477).symm
    subst e479
    rw [op_c5 p1133 p1134 hm11 hm127 hm243 hm359]
    have hn480 := ref1 v0
    have hn481 := ref2 v0
    have hn482 := ref3 v0
    have hn483 := ref4 v0
    have hn484 := ref5 v0
    rw [op_free hn480 hn481 hn482 hn483 hn484]
    have hn485 := ref54 p1133 p1134 v0
    have hn486 := ref55 p1133 p1134 v0
    have hn487 := ref56 p1133 p1134 v0
    have hn488 := ref57 p1133 p1134 v0
    have hn489 := ref58 p1133 p1134 v0
    rw [op_free hn485 hn486 hn487 hn488 hn489]
    by_cases hm490 : c1 (node (node p1133 (node p1134 p1134)) (node v0 v0)) v1
    · obtain ⟨p1135, p1136, p1137, p1138, ea491, eb492⟩ := c1_elim hm490
      have e493 := ea491
      subst e493
      have e494 := (eb492).symm
      subst e494
      rw [op_c1 (node (node p1133 (node p1134 p1134)) (node v0 v0)) p1136 p1137 p1138]
      have hn495 := ref59 p1133 p1134 v0 p1136 p1137 p1138
      have hn496 := ref60 p1133 p1134 v0 p1136 p1137 p1138
      have hn497 := ref61 p1133 p1134 v0 p1136 p1137 p1138
      have hn498 := ref62 p1133 p1134 v0 p1136 p1137 p1138
      have hn499 := ref63 p1133 p1134 v0 p1136 p1137 p1138
      rw [op_free hn495 hn496 hn497 hn498 hn499]
      have hn500 := ref64 p1133 p1134 v0 p1136 p1137 p1138
      have hn501 := ref65 p1133 p1134 v0 p1136 p1137 p1138
      have hn502 := ref66 p1133 p1134 v0 p1136 p1137 p1138
      rw [op_c4 (node p1133 (node p1134 p1134)) v0 (node p1136 p1137) p1138 hn500 hn501 hn502]
    by_cases hm503 : c2 (node (node p1133 (node p1134 p1134)) (node v0 v0)) v1
    · obtain ⟨p1139, p1140, p1141, ea504, eb505⟩ := c2_elim hm503
      have e506 := ea504
      subst e506
      have e507 := (eb505).symm
      subst e507
      rw [op_c2 (node (node p1133 (node p1134 p1134)) (node v0 v0)) p1140 p1141 hm490]
      have hn508 := ref67 p1133 p1134 v0 p1140 p1141
      have hn509 := ref68 p1133 p1134 v0 p1140 p1141
      have hn510 := ref69 p1133 p1134 v0 p1140 p1141
      have hn511 := ref70 p1133 p1134 v0 p1140 p1141
      have hn512 := ref71 p1133 p1134 v0 p1140 p1141
      rw [op_free hn508 hn509 hn510 hn511 hn512]
      have hn513 := ref72 p1133 p1134 v0 p1140 p1141
      have hn514 := ref73 p1133 p1134 v0 p1140 p1141
      have hn515 := ref74 p1133 p1134 v0 p1140 p1141
      rw [op_c4 (node p1133 (node p1134 p1134)) v0 p1140 p1141 hn513 hn514 hn515]
    by_cases hm516 : c3 (node (node p1133 (node p1134 p1134)) (node v0 v0)) v1
    · obtain ⟨p1142, p1143, p1144, p1145, ea517, eb518⟩ := c3_elim hm516
      have e519 := Tr.node.inj ea517
      have e520 := Tr.node.inj e519.1
      have e521 := (e520.1).symm
      subst e521
      have e522 := Tr.node.inj e520.2
      have e523 := e522.1
      subst e523
      have e524 := e519.2
      subst e524
      have e525 := (eb518).symm
      subst e525
      rw [op_c3 p1142 (node v0 v0) p1144 p1134 hm490 hm503]
      have hn526 := ref27 p1142 v0 p1144 p1134
      have hn527 := ref28 p1142 v0 p1144 p1134
      have hn528 := ref29 p1142 v0 p1144 p1134
      have hn529 := ref30 p1142 v0 p1144 p1134
      have hn530 := ref31 p1142 v0 p1144 p1134
      rw [op_free hn526 hn527 hn528 hn529 hn530]
      have hn531 := ref32 p1142 v0 p1144 p1134
      have hn532 := ref33 p1142 v0 p1144 p1134
      rw [op_c3 (node p1142 (node (node v0 v0) (node v0 v0))) p1144 p1134 v0 hn531 hn532]
    by_cases hm533 : c4 (node (node p1133 (node p1134 p1134)) (node v0 v0)) v1
    · obtain ⟨p1146, p1147, p1148, p1149, ea534, eb535⟩ := c4_elim hm533
      have e536 := Tr.node.inj ea534
      have e537 := Tr.node.inj e536.1
      have e538 := e537.1
      subst e538
      have e539 := Tr.node.inj e537.2
      have e540 := e539.1
      subst e540
      have e541 := Tr.node.inj e536.2
      have e542 := (e541.1).symm
      subst e542
      have e543 := Tr.node.inj e541.2
      have e544 := (e543.1).symm
      subst e544
      have e545 := Tr.node.inj e543.2
      have e546 := (e545.1).symm
      subst e546
      have e547 := (eb535).symm
      subst e547
      rw [op_c4 p1133 p1134 p1133 p1134 hm490 hm503 hm516]
      rw [op_free (nf_c1 hv3) (nf_c2 hv3) (nf_c3 hv3) (nf_c4 hv3) (nf_c5 hv3)]
      rw [op_c5 p1133 p1134 hm11 hm127 hm243 hm359]
    by_cases hm548 : c5 (node (node p1133 (node p1134 p1134)) (node v0 v0)) v1
    · obtain ⟨p1150, p1151, ea549, eb550⟩ := c5_elim hm548
      have e551 := Tr.node.inj ea549
      have e552 := Tr.node.inj e551.1
      have e553 := (e552.1).symm
      subst e553
      have e554 := Tr.node.inj e552.2
      have e555 := (e554.1).symm
      subst e555
      have e556 := e551.2
      subst e556
      have e557 := (eb550).symm
      subst e557
      rw [op_c5 p1150 (node v0 v0) hm490 hm503 hm516 hm533]
      have hn558 := ref42 p1150 v0
      have hn559 := ref43 p1150 v0
      have hn560 := ref44 p1150 v0
      have hn561 := ref45 p1150 v0
      have hn562 := ref46 p1150 v0
      rw [op_free hn558 hn559 hn560 hn561 hn562]
      have hn563 := ref47 p1150 v0
      have hn564 := ref48 p1150 v0
      rw [op_c3 p1150 (node v0 v0) (node p1150 (node (node v0 v0) (node v0 v0))) v0 hn563 hn564]
    rw [op_free hm490 hm503 hm516 hm533 hm548]
    have hn565 := ref75 v1 p1133 p1134 v0
    have hn566 := ref76 v1 p1133 p1134 v0
    have hn567 := ref77 v1 p1133 p1134 v0
    have hn568 := ref78 v1 p1133 p1134 v0
    have hn569 := ref79 v1 p1133 p1134 v0
    rw [op_free hn565 hn566 hn567 hn568 hn569]
    rw [op_c1 v1 p1133 (node p1134 p1134) v0]
  rw [op_free hm11 hm127 hm243 hm359 hm475]
  have hn570 := ref1 v0
  have hn571 := ref2 v0
  have hn572 := ref3 v0
  have hn573 := ref4 v0
  have hn574 := ref5 v0
  rw [op_free hn570 hn571 hn572 hn573 hn574]
  have hn575 := ref80 v2 v3 v0
  have hn576 := ref81 v2 v3 v0
  have hn577 := ref82 v2 v3 v0
  have hn578 := ref83 v2 v3 v0
  have hn579 := ref84 v2 v3 v0
  rw [op_free hn575 hn576 hn577 hn578 hn579]
  by_cases hm580 : c1 (node (node v2 v3) (node v0 v0)) v1
  · obtain ⟨p1152, p1153, p1154, p1155, ea581, eb582⟩ := c1_elim hm580
    have e583 := ea581
    subst e583
    have e584 := (eb582).symm
    subst e584
    rw [op_c1 (node (node v2 v3) (node v0 v0)) p1153 p1154 p1155]
    have hn585 := ref85 v2 v3 v0 p1153 p1154 p1155
    have hn586 := ref86 v2 v3 v0 p1153 p1154 p1155
    have hn587 := ref87 v2 v3 v0 p1153 p1154 p1155
    have hn588 := ref88 v2 v3 v0 p1153 p1154 p1155
    have hn589 := ref89 v2 v3 v0 p1153 p1154 p1155
    rw [op_free hn585 hn586 hn587 hn588 hn589]
    have hn590 := ref90 v2 v3 v0 p1153 p1154 p1155
    have hn591 := ref91 v2 v3 v0 p1153 p1154 p1155
    have hn592 := ref92 v2 v3 v0 p1153 p1154 p1155
    rw [op_c4 (node v2 v3) v0 (node p1153 p1154) p1155 hn590 hn591 hn592]
  by_cases hm593 : c2 (node (node v2 v3) (node v0 v0)) v1
  · obtain ⟨p1156, p1157, p1158, ea594, eb595⟩ := c2_elim hm593
    have e596 := ea594
    subst e596
    have e597 := (eb595).symm
    subst e597
    rw [op_c2 (node (node v2 v3) (node v0 v0)) p1157 p1158 hm580]
    have hn598 := ref93 v2 v3 v0 p1157 p1158
    have hn599 := ref94 v2 v3 v0 p1157 p1158
    have hn600 := ref95 v2 v3 v0 p1157 p1158
    have hn601 := ref96 v2 v3 v0 p1157 p1158
    have hn602 := ref97 v2 v3 v0 p1157 p1158
    rw [op_free hn598 hn599 hn600 hn601 hn602]
    have hn603 := ref98 v2 v3 v0 p1157 p1158
    have hn604 := ref99 v2 v3 v0 p1157 p1158
    have hn605 := ref100 v2 v3 v0 p1157 p1158
    rw [op_c4 (node v2 v3) v0 p1157 p1158 hn603 hn604 hn605]
  by_cases hm606 : c3 (node (node v2 v3) (node v0 v0)) v1
  · obtain ⟨p1159, p1160, p1161, p1162, ea607, eb608⟩ := c3_elim hm606
    have e609 := Tr.node.inj ea607
    have e610 := Tr.node.inj e609.1
    have e611 := (e610.1).symm
    subst e611
    have e612 := (e610.2).symm
    subst e612
    have e613 := e609.2
    subst e613
    have e614 := (eb608).symm
    subst e614
    rw [op_c3 p1159 (node v0 v0) p1161 p1162 hm580 hm593]
    have hn615 := ref27 p1159 v0 p1161 p1162
    have hn616 := ref28 p1159 v0 p1161 p1162
    have hn617 := ref29 p1159 v0 p1161 p1162
    have hn618 := ref30 p1159 v0 p1161 p1162
    have hn619 := ref31 p1159 v0 p1161 p1162
    rw [op_free hn615 hn616 hn617 hn618 hn619]
    have hn620 := ref32 p1159 v0 p1161 p1162
    have hn621 := ref33 p1159 v0 p1161 p1162
    rw [op_c3 (node p1159 (node (node v0 v0) (node v0 v0))) p1161 p1162 v0 hn620 hn621]
  by_cases hm622 : c4 (node (node v2 v3) (node v0 v0)) v1
  · obtain ⟨p1163, p1164, p1165, p1166, ea623, eb624⟩ := c4_elim hm622
    have e625 := Tr.node.inj ea623
    have e626 := Tr.node.inj e625.1
    have e627 := e626.1
    subst e627
    have e628 := (e626.2).symm
    subst e628
    have e629 := Tr.node.inj e625.2
    have e630 := (e629.1).symm
    subst e630
    have e631 := Tr.node.inj e629.2
    have e632 := (e631.1).symm
    subst e632
    have e633 := Tr.node.inj e631.2
    have e634 := (e633.1).symm
    subst e634
    have e635 := (eb624).symm
    subst e635
    rw [op_c4 v2 p1164 v2 p1164 hm580 hm593 hm606]
    have hn636 := ref34 v2 p1164
    have hn637 := ref35 v2 p1164
    have hn638 := ref36 v2 p1164
    have hn639 := ref37 v2 p1164
    have hn640 := ref38 v2 p1164
    rw [op_free hn636 hn637 hn638 hn639 hn640]
    have hn641 := ref39 v2 p1164
    have hn642 := ref40 v2 p1164
    by_cases hm643 : c3 (node (node (node v2 (node p1164 p1164)) (node (node v2 (node p1164 p1164)) (node v2 (node p1164 p1164)))) p1164) (node (node (node (node v2 (node p1164 p1164)) (node (node v2 (node p1164 p1164)) (node v2 (node p1164 p1164)))) p1164) p1164)
    · obtain ⟨p1167, p1168, p1169, p1170, ea644, eb645⟩ := c3_elim hm643
      have e646 := Tr.node.inj ea644
      have e647 := Tr.node.inj e646.1
      have e648 := Tr.node.inj e647.1
      have e649 := (e648.1).symm
      subst e649
      have e650 := Tr.node.inj e648.2
      have e651 := e650.1
      subst e651
      have e652 := Tr.node.inj e647.2
      have e653 := e652.1
      subst e653
      have e654 := e646.2
      subst e654
      rw [op_c3 p1167 p1164 p1164 (node (node p1167 (node p1164 p1164)) (node p1164 p1164)) hn641 hn642]
    have hn655 := ref41 v2 p1164
    rw [op_c5 v2 p1164 hn641 hn642 hm643 hn655]
  by_cases hm656 : c5 (node (node v2 v3) (node v0 v0)) v1
  · obtain ⟨p1171, p1172, ea657, eb658⟩ := c5_elim hm656
    have e659 := Tr.node.inj ea657
    have e660 := Tr.node.inj e659.1
    have e661 := (e660.1).symm
    subst e661
    have e662 := (e660.2).symm
    subst e662
    have e663 := e659.2
    subst e663
    have e664 := (eb658).symm
    subst e664
    rw [op_c5 p1171 (node v0 v0) hm580 hm593 hm606 hm622]
    have hn665 := ref42 p1171 v0
    have hn666 := ref43 p1171 v0
    have hn667 := ref44 p1171 v0
    have hn668 := ref45 p1171 v0
    have hn669 := ref46 p1171 v0
    rw [op_free hn665 hn666 hn667 hn668 hn669]
    have hn670 := ref47 p1171 v0
    have hn671 := ref48 p1171 v0
    rw [op_c3 p1171 (node v0 v0) (node p1171 (node (node v0 v0) (node v0 v0))) v0 hn670 hn671]
  rw [op_free hm580 hm593 hm606 hm622 hm656]
  have hn672 := ref101 v1 v2 v3 v0
  have hn673 := ref102 v1 v2 v3 v0
  have hn674 := ref103 v1 v2 v3 v0
  have hn675 := ref104 v1 v2 v3 v0
  have hn676 := ref105 v1 v2 v3 v0
  rw [op_free hn672 hn673 hn674 hn675 hn676]
  rw [op_c1 v1 v2 v3 v0]

abbrev M : Type := {t : Tr // NF t}
def mop (a b : M) : M := ⟨op a.1 b.1, op_nf a.2 b.2⟩
theorem law_M (v0 v1 v2 v3 : M) : v0 = (mop v1 (mop v1 (mop (mop (mop v2 v3) (mop v0 v0)) v1))) :=
  Subtype.ext (law v0.1 v1.1 v2.1 v3.1 v0.2 v1.2 v2.2 v3.2)

/-- the model: an infinite magma (a copy of Nat inside) in which  x = y*(y*(((z*w)*(x*x))*y))  holds -/
theorem model : ∃ (M : Type) (f : M → M → M) (e : Nat → M), (∀ i j : Nat, e i = e j → i = j) ∧
    ∀ (v0 v1 v2 v3 : M), v0 = (f v1 (f v1 (f (f (f v2 v3) (f v0 v0)) v1))) :=
  ⟨M, mop, fun i => ⟨leaf i, trivial⟩, fun i j h => Tr.leaf.inj (congrArg Subtype.val h), law_M⟩

end MDLab.TM10.Aefdba6d550

#print axioms MDLab.TM10.Aefdba6d550.model
