/-!
# A term model for  x = y*(y*(((z*(y*w))*(x*x))*y))  (5 rules; mode nf; the law itself)

Written by p8/leanmodel10.py from an exact completion (p8/kb9.py).  Carrier: the binary trees in normal form (no subterm is an instance of a left side);
product: the first rule whose left side the pair matches, else the node.  Core Lean 4, no imports.
-/

set_option linter.unusedVariables false

namespace MDLab.TM10.A2898bfd583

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

/-- rule 1:  X0 * (node X0 (node (node (node X1 (node X0 X2)) (node X3 X3)) X0))  ->  X3 -/
def c1 (a b : Tr) : Prop := b = (node a (node (node (node (l (l (l (r b)))) (node a (r (r (l (l (r b))))))) (node (l (r (l (r b)))) (l (r (l (r b)))))) a))

instance (a b : Tr) : Decidable (c1 a b) := by unfold c1; exact inferInstance

theorem c1_elim {a b : Tr} (h : c1 a b) : ∃ X0 X1 X2 X3, a = X0 ∧ b = (node X0 (node (node (node X1 (node X0 X2)) (node X3 X3)) X0)) :=
  ⟨a, (l (l (l (r b)))), (r (r (l (l (r b))))), (l (r (l (r b)))), rfl, h⟩

theorem c1_intro (X0 X1 X2 X3 : Tr) : c1 X0 (node X0 (node (node (node X1 (node X0 X2)) (node X3 X3)) X0)) := by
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

theorem op_c1 (X0 X1 X2 X3 : Tr)  : op X0 (node X0 (node (node (node X1 (node X0 X2)) (node X3 X3)) X0)) = X3 := by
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
  exact absurd (congrArg sz e2.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _))))))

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

theorem ref11 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node (node v0 (node v1 v1)) (node (node (node v2 (node (node v0 (node v1 v1)) v3)) (node v4 v4)) (node v0 (node v1 v1)))) v4 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  exact absurd (congrArg sz eb) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tr (Psub.l _ _)))))))

theorem ref12 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node (node v0 (node v1 v1)) (node (node (node v2 (node (node v0 (node v1 v1)) v3)) (node v4 v4)) (node v0 (node v1 v1)))) v4 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  exact absurd (congrArg sz eb) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tr (Psub.l _ _)))))))

theorem ref13 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node (node v0 (node v1 v1)) (node (node (node v2 (node (node v0 (node v1 v1)) v3)) (node v4 v4)) (node v0 (node v1 v1)))) v4 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := e4.1
  subst e5
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _))))))))))

theorem ref14 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node (node v0 (node v1 v1)) (node (node (node v2 (node (node v0 (node v1 v1)) v3)) (node v4 v4)) (node v0 (node v1 v1)))) v4 := by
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

theorem ref15 (v0 v1 v2 v3 v4 : Tr) : ¬ c5 (node (node v0 (node v1 v1)) (node (node (node v2 (node (node v0 (node v1 v1)) v3)) (node v4 v4)) (node v0 (node v1 v1)))) v4 := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := (e4.1).symm
  subst e5
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _)))))))))

theorem ref16 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node (node v0 (node v1 v1)) (node (node (node v2 (node (node v0 (node v1 v1)) v3)) (node v4 v4)) (node v0 (node v1 v1)))) (node (node (node v0 (node v1 v1)) (node (node (node v2 (node (node v0 (node v1 v1)) v3)) (node v4 v4)) (node v0 (node v1 v1)))) v4) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.tr (Psub.tl (Psub.tr (Psub.l _ _))))))))))

theorem ref17 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node (node v0 (node v1 v1)) (node (node (node v2 (node (node v0 (node v1 v1)) v3)) (node v4 v4)) (node v0 (node v1 v1)))) (node (node (node v0 (node v1 v1)) (node (node (node v2 (node (node v0 (node v1 v1)) v3)) (node v4 v4)) (node v0 (node v1 v1)))) v4) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.tl (Psub.tr (Psub.l _ _)))))))

theorem ref18 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node (node v0 (node v1 v1)) (node (node (node v2 (node (node v0 (node v1 v1)) v3)) (node v4 v4)) (node v0 (node v1 v1)))) (node (node (node v0 (node v1 v1)) (node (node (node v2 (node (node v0 (node v1 v1)) v3)) (node v4 v4)) (node v0 (node v1 v1)))) v4) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := e4.1
  subst e5
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _))))))))))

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
  exact absurd (congrArg sz e2.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.tr (Psub.tl (Psub.tr (Psub.l _ _))))))))))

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
  exact absurd (congrArg sz e2.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _))))))))))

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
  exact absurd (congrArg sz e2.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _))))))))))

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
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))))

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
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _))))))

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
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _))))))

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

theorem ref59 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 (node (node (node v0 (node v1 v1)) (node v2 v2)) (node (node (node v3 (node (node (node v0 (node v1 v1)) (node v2 v2)) v4)) (node v5 v5)) (node (node v0 (node v1 v1)) (node v2 v2)))) v5 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  exact absurd (congrArg sz eb) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tr (Psub.l _ _)))))))

theorem ref60 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 (node (node (node v0 (node v1 v1)) (node v2 v2)) (node (node (node v3 (node (node (node v0 (node v1 v1)) (node v2 v2)) v4)) (node v5 v5)) (node (node v0 (node v1 v1)) (node v2 v2)))) v5 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  exact absurd (congrArg sz eb) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tr (Psub.l _ _)))))))

theorem ref61 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c3 (node (node (node v0 (node v1 v1)) (node v2 v2)) (node (node (node v3 (node (node (node v0 (node v1 v1)) (node v2 v2)) v4)) (node v5 v5)) (node (node v0 (node v1 v1)) (node v2 v2)))) v5 := by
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
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _))))))))))

theorem ref62 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c4 (node (node (node v0 (node v1 v1)) (node v2 v2)) (node (node (node v3 (node (node (node v0 (node v1 v1)) (node v2 v2)) v4)) (node v5 v5)) (node (node v0 (node v1 v1)) (node v2 v2)))) v5 := by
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

theorem ref63 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c5 (node (node (node v0 (node v1 v1)) (node v2 v2)) (node (node (node v3 (node (node (node v0 (node v1 v1)) (node v2 v2)) v4)) (node v5 v5)) (node (node v0 (node v1 v1)) (node v2 v2)))) v5 := by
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
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _)))))))))

theorem ref64 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 (node (node (node v0 (node v1 v1)) (node v2 v2)) (node (node (node v3 (node (node (node v0 (node v1 v1)) (node v2 v2)) v4)) (node v5 v5)) (node (node v0 (node v1 v1)) (node v2 v2)))) (node (node (node (node v0 (node v1 v1)) (node v2 v2)) (node (node (node v3 (node (node (node v0 (node v1 v1)) (node v2 v2)) v4)) (node v5 v5)) (node (node v0 (node v1 v1)) (node v2 v2)))) v5) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.tr (Psub.tl (Psub.tr (Psub.l _ _))))))))))

theorem ref65 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 (node (node (node v0 (node v1 v1)) (node v2 v2)) (node (node (node v3 (node (node (node v0 (node v1 v1)) (node v2 v2)) v4)) (node v5 v5)) (node (node v0 (node v1 v1)) (node v2 v2)))) (node (node (node (node v0 (node v1 v1)) (node v2 v2)) (node (node (node v3 (node (node (node v0 (node v1 v1)) (node v2 v2)) v4)) (node v5 v5)) (node (node v0 (node v1 v1)) (node v2 v2)))) v5) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.tl (Psub.tr (Psub.l _ _)))))))

theorem ref66 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c3 (node (node (node v0 (node v1 v1)) (node v2 v2)) (node (node (node v3 (node (node (node v0 (node v1 v1)) (node v2 v2)) v4)) (node v5 v5)) (node (node v0 (node v1 v1)) (node v2 v2)))) (node (node (node (node v0 (node v1 v1)) (node v2 v2)) (node (node (node v3 (node (node (node v0 (node v1 v1)) (node v2 v2)) v4)) (node v5 v5)) (node (node v0 (node v1 v1)) (node v2 v2)))) v5) := by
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
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _))))))))))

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
  exact absurd (congrArg sz e2.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.tr (Psub.tl (Psub.tr (Psub.l _ _))))))))))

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
  exact absurd (congrArg sz e5.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _))))))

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
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _))))))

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

theorem ref85 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 (node (node (node v0 v1) (node v2 v2)) (node (node (node v3 (node (node (node v0 v1) (node v2 v2)) v4)) (node v5 v5)) (node (node v0 v1) (node v2 v2)))) v5 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  exact absurd (congrArg sz eb) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tr (Psub.l _ _)))))))

theorem ref86 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 (node (node (node v0 v1) (node v2 v2)) (node (node (node v3 (node (node (node v0 v1) (node v2 v2)) v4)) (node v5 v5)) (node (node v0 v1) (node v2 v2)))) v5 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  exact absurd (congrArg sz eb) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tr (Psub.l _ _)))))))

theorem ref87 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c3 (node (node (node v0 v1) (node v2 v2)) (node (node (node v3 (node (node (node v0 v1) (node v2 v2)) v4)) (node v5 v5)) (node (node v0 v1) (node v2 v2)))) v5 := by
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
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _))))))))))

theorem ref88 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c4 (node (node (node v0 v1) (node v2 v2)) (node (node (node v3 (node (node (node v0 v1) (node v2 v2)) v4)) (node v5 v5)) (node (node v0 v1) (node v2 v2)))) v5 := by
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

theorem ref89 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c5 (node (node (node v0 v1) (node v2 v2)) (node (node (node v3 (node (node (node v0 v1) (node v2 v2)) v4)) (node v5 v5)) (node (node v0 v1) (node v2 v2)))) v5 := by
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
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _)))))))))

theorem ref90 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 (node (node (node v0 v1) (node v2 v2)) (node (node (node v3 (node (node (node v0 v1) (node v2 v2)) v4)) (node v5 v5)) (node (node v0 v1) (node v2 v2)))) (node (node (node (node v0 v1) (node v2 v2)) (node (node (node v3 (node (node (node v0 v1) (node v2 v2)) v4)) (node v5 v5)) (node (node v0 v1) (node v2 v2)))) v5) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.tr (Psub.tl (Psub.tr (Psub.l _ _))))))))))

theorem ref91 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 (node (node (node v0 v1) (node v2 v2)) (node (node (node v3 (node (node (node v0 v1) (node v2 v2)) v4)) (node v5 v5)) (node (node v0 v1) (node v2 v2)))) (node (node (node (node v0 v1) (node v2 v2)) (node (node (node v3 (node (node (node v0 v1) (node v2 v2)) v4)) (node v5 v5)) (node (node v0 v1) (node v2 v2)))) v5) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.tl (Psub.tr (Psub.l _ _)))))))

theorem ref92 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c3 (node (node (node v0 v1) (node v2 v2)) (node (node (node v3 (node (node (node v0 v1) (node v2 v2)) v4)) (node v5 v5)) (node (node v0 v1) (node v2 v2)))) (node (node (node (node v0 v1) (node v2 v2)) (node (node (node v3 (node (node (node v0 v1) (node v2 v2)) v4)) (node v5 v5)) (node (node v0 v1) (node v2 v2)))) v5) := by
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
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _))))))))))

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
  exact absurd (congrArg sz e2.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.tr (Psub.tl (Psub.tr (Psub.l _ _))))))))))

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
  exact absurd (congrArg sz e5.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _))))))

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

theorem ref106 (v0 v1 v2 v3 v4 v5 v6 v7 : Tr) : ¬ c1 (node v0 (node v1 v1)) (node (node (node (node v2 (node v3 v3)) (node v4 v4)) (node (node v5 (node (node (node v6 (node v5 v7)) (node v0 v0)) v5)) (node v5 (node (node (node v6 (node v5 v7)) (node v0 v0)) v5)))) v3) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := e3.1
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := e5.1
  subst e6
  exact absurd (congrArg sz e2.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _))))))))))

theorem ref107 (v0 v1 v2 v3 v4 v5 v6 v7 : Tr) : ¬ c2 (node v0 (node v1 v1)) (node (node (node (node v2 (node v3 v3)) (node v4 v4)) (node (node v5 (node (node (node v6 (node v5 v7)) (node v0 v0)) v5)) (node v5 (node (node (node v6 (node v5 v7)) (node v0 v0)) v5)))) v3) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := e3.1
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := e5.1
  subst e6
  exact absurd (congrArg sz e2.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _)))))))

theorem ref108 (v0 v1 v2 v3 v4 v5 v6 v7 : Tr) : ¬ c3 (node v0 (node v1 v1)) (node (node (node (node v2 (node v3 v3)) (node v4 v4)) (node (node v5 (node (node (node v6 (node v5 v7)) (node v0 v0)) v5)) (node v5 (node (node (node v6 (node v5 v7)) (node v0 v0)) v5)))) v3) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := e1.2
  subst e3
  have e4 := Tr.node.inj eb
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := Tr.node.inj e6.1
  have e8 := (e7.1).symm
  subst e8
  have e9 := Tr.node.inj e7.2
  have e10 := e9.1
  subst e10
  have e11 := Tr.node.inj e6.2
  have e12 := e11.1
  subst e12
  have e13 := Tr.node.inj e5.2
  exact absurd (congrArg sz e13.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _)))))))))))

theorem ref109 (v0 v1 v2 v3 v4 v5 v6 v7 : Tr) : ¬ c4 (node v0 (node v1 v1)) (node (node (node (node v2 (node v3 v3)) (node v4 v4)) (node (node v5 (node (node (node v6 (node v5 v7)) (node v0 v0)) v5)) (node v5 (node (node (node v6 (node v5 v7)) (node v0 v0)) v5)))) v3) := by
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
  have e10 := Tr.node.inj e9.1
  have e11 := Tr.node.inj e10.1
  have e12 := e11.1
  subst e12
  have e13 := Tr.node.inj e11.2
  have e14 := e13.1
  subst e14
  have e15 := Tr.node.inj e10.2
  have e16 := Tr.node.inj e15.1
  have e17 := (e16.1).symm
  subst e17
  have e18 := Tr.node.inj e16.2
  exact absurd (congrArg sz e18.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tr (Psub.l _ _))))))

theorem ref110 (v0 v1 v2 v3 v4 v5 v6 v7 : Tr) : ¬ c5 (node v0 (node v1 v1)) (node (node (node (node v2 (node v3 v3)) (node v4 v4)) (node (node v5 (node (node (node v6 (node v5 v7)) (node v0 v0)) v5)) (node v5 (node (node (node v6 (node v5 v7)) (node v0 v0)) v5)))) v3) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := e1.2
  subst e3
  have e4 := Tr.node.inj eb
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := Tr.node.inj e6.1
  have e8 := e7.1
  subst e8
  have e9 := Tr.node.inj e7.2
  have e10 := (e9.1).symm
  subst e10
  have e11 := Tr.node.inj e6.2
  have e12 := (e11.1).symm
  subst e12
  have e13 := Tr.node.inj e5.2
  exact absurd (congrArg sz e13.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _))))))))))

theorem ref111 (v0 v1 v2 v3 v4 v5 v6 v7 : Tr) : ¬ c1 (node (node (node (node v0 (node v1 v1)) (node v2 v2)) (node (node v3 (node (node (node v4 (node v3 v5)) (node v6 v6)) v3)) (node v3 (node (node (node v4 (node v3 v5)) (node v6 v6)) v3)))) v1) (node (node v6 (node v7 v7)) (node (node (node (node v0 (node v1 v1)) (node v2 v2)) (node (node v3 (node (node (node v4 (node v3 v5)) (node v6 v6)) v3)) (node v3 (node (node (node v4 (node v3 v5)) (node v6 v6)) v3)))) v1)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tr (Psub.tl (Psub.tr (Psub.l _ _))))))))

theorem ref112 (v0 v1 v2 v3 v4 v5 v6 v7 : Tr) : ¬ c2 (node (node (node (node v0 (node v1 v1)) (node v2 v2)) (node (node v3 (node (node (node v4 (node v3 v5)) (node v6 v6)) v3)) (node v3 (node (node (node v4 (node v3 v5)) (node v6 v6)) v3)))) v1) (node (node v6 (node v7 v7)) (node (node (node (node v0 (node v1 v1)) (node v2 v2)) (node (node v3 (node (node (node v4 (node v3 v5)) (node v6 v6)) v3)) (node v3 (node (node (node v4 (node v3 v5)) (node v6 v6)) v3)))) v1)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tr (Psub.tl (Psub.tr (Psub.l _ _))))))))

theorem ref113 (v0 v1 v2 v3 v4 v5 v6 v7 : Tr) : ¬ c3 (node (node (node (node v0 (node v1 v1)) (node v2 v2)) (node (node v3 (node (node (node v4 (node v3 v5)) (node v6 v6)) v3)) (node v3 (node (node (node v4 (node v3 v5)) (node v6 v6)) v3)))) v1) (node (node v6 (node v7 v7)) (node (node (node (node v0 (node v1 v1)) (node v2 v2)) (node (node v3 (node (node (node v4 (node v3 v5)) (node v6 v6)) v3)) (node v3 (node (node (node v4 (node v3 v5)) (node v6 v6)) v3)))) v1)) := by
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
  have e13 := Tr.node.inj e12.1
  exact absurd (congrArg sz e13.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tr (Psub.tl (Psub.tr (Psub.l _ _))))))))

theorem ref114 (v0 v1 v2 v3 v4 v5 v6 v7 : Tr) : ¬ c4 (node (node (node (node v0 (node v1 v1)) (node v2 v2)) (node (node v3 (node (node (node v4 (node v3 v5)) (node v6 v6)) v3)) (node v3 (node (node (node v4 (node v3 v5)) (node v6 v6)) v3)))) v1) (node (node v6 (node v7 v7)) (node (node (node (node v0 (node v1 v1)) (node v2 v2)) (node (node v3 (node (node (node v4 (node v3 v5)) (node v6 v6)) v3)) (node v3 (node (node (node v4 (node v3 v5)) (node v6 v6)) v3)))) v1)) := by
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

theorem ref115 (v0 v1 v2 v3 v4 v5 v6 v7 : Tr) : ¬ c5 (node (node (node (node v0 (node v1 v1)) (node v2 v2)) (node (node v3 (node (node (node v4 (node v3 v5)) (node v6 v6)) v3)) (node v3 (node (node (node v4 (node v3 v5)) (node v6 v6)) v3)))) v1) (node (node v6 (node v7 v7)) (node (node (node (node v0 (node v1 v1)) (node v2 v2)) (node (node v3 (node (node (node v4 (node v3 v5)) (node v6 v6)) v3)) (node v3 (node (node (node v4 (node v3 v5)) (node v6 v6)) v3)))) v1)) := by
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
  have e8 := Tr.node.inj e7.1
  have e9 := (e8.1).symm
  subst e9
  have e10 := Tr.node.inj e8.2
  have e11 := e10.1
  subst e11
  have e12 := Tr.node.inj e10.2
  exact absurd (congrArg sz e12.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.l _ _)))))

theorem ref116 (v0 v1 v2 v3 v4 v5 v6 v7 : Tr) : ¬ c1 (node (node (node (node v0 (node v1 v1)) (node v2 v2)) (node (node v3 (node (node (node v4 (node v3 v5)) (node v6 v6)) v3)) (node v3 (node (node (node v4 (node v3 v5)) (node v6 v6)) v3)))) v1) (node (node (node (node (node v0 (node v1 v1)) (node v2 v2)) (node (node v3 (node (node (node v4 (node v3 v5)) (node v6 v6)) v3)) (node v3 (node (node (node v4 (node v3 v5)) (node v6 v6)) v3)))) v1) (node (node v6 (node v7 v7)) (node (node (node (node v0 (node v1 v1)) (node v2 v2)) (node (node v3 (node (node (node v4 (node v3 v5)) (node v6 v6)) v3)) (node v3 (node (node (node v4 (node v3 v5)) (node v6 v6)) v3)))) v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.2
  have e4 := Tr.node.inj e3.1
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.tr (Psub.tl (Psub.tr (Psub.l _ _)))))))))))

theorem ref117 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c1 (node v0 (node v1 v1)) (node (node (node (node v2 (node v3 v3)) (node v4 v4)) (node (node v5 (node (node v6 (node v0 v0)) v5)) (node v5 (node (node v6 (node v0 v0)) v5)))) v3) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := e3.1
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := e5.1
  subst e6
  exact absurd (congrArg sz e2.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _))))))))))

theorem ref118 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c2 (node v0 (node v1 v1)) (node (node (node (node v2 (node v3 v3)) (node v4 v4)) (node (node v5 (node (node v6 (node v0 v0)) v5)) (node v5 (node (node v6 (node v0 v0)) v5)))) v3) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := e3.1
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := e5.1
  subst e6
  exact absurd (congrArg sz e2.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _)))))))

theorem ref119 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c3 (node v0 (node v1 v1)) (node (node (node (node v2 (node v3 v3)) (node v4 v4)) (node (node v5 (node (node v6 (node v0 v0)) v5)) (node v5 (node (node v6 (node v0 v0)) v5)))) v3) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := e1.2
  subst e3
  have e4 := Tr.node.inj eb
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := Tr.node.inj e6.1
  have e8 := (e7.1).symm
  subst e8
  have e9 := Tr.node.inj e7.2
  have e10 := e9.1
  subst e10
  have e11 := Tr.node.inj e6.2
  have e12 := e11.1
  subst e12
  have e13 := Tr.node.inj e5.2
  exact absurd (congrArg sz e13.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _)))))))))))

theorem ref120 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c4 (node v0 (node v1 v1)) (node (node (node (node v2 (node v3 v3)) (node v4 v4)) (node (node v5 (node (node v6 (node v0 v0)) v5)) (node v5 (node (node v6 (node v0 v0)) v5)))) v3) := by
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
  have e10 := Tr.node.inj e9.1
  have e11 := Tr.node.inj e10.1
  have e12 := e11.1
  subst e12
  have e13 := Tr.node.inj e11.2
  have e14 := e13.1
  subst e14
  have e15 := Tr.node.inj e10.2
  have e16 := Tr.node.inj e15.1
  have e17 := (e16.1).symm
  subst e17
  have e18 := Tr.node.inj e16.2
  exact absurd (congrArg sz e18.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tr (Psub.l _ _))))))

theorem ref121 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c5 (node v0 (node v1 v1)) (node (node (node (node v2 (node v3 v3)) (node v4 v4)) (node (node v5 (node (node v6 (node v0 v0)) v5)) (node v5 (node (node v6 (node v0 v0)) v5)))) v3) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := e1.2
  subst e3
  have e4 := Tr.node.inj eb
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := Tr.node.inj e6.1
  have e8 := e7.1
  subst e8
  have e9 := Tr.node.inj e7.2
  have e10 := (e9.1).symm
  subst e10
  have e11 := Tr.node.inj e6.2
  have e12 := (e11.1).symm
  subst e12
  have e13 := Tr.node.inj e5.2
  exact absurd (congrArg sz e13.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _))))))))))

theorem ref122 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c1 (node (node (node (node v0 (node v1 v1)) (node v2 v2)) (node (node v3 (node (node v4 (node v5 v5)) v3)) (node v3 (node (node v4 (node v5 v5)) v3)))) v1) (node (node v5 (node v6 v6)) (node (node (node (node v0 (node v1 v1)) (node v2 v2)) (node (node v3 (node (node v4 (node v5 v5)) v3)) (node v3 (node (node v4 (node v5 v5)) v3)))) v1)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tr (Psub.tl (Psub.tr (Psub.l _ _))))))))

theorem ref123 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c2 (node (node (node (node v0 (node v1 v1)) (node v2 v2)) (node (node v3 (node (node v4 (node v5 v5)) v3)) (node v3 (node (node v4 (node v5 v5)) v3)))) v1) (node (node v5 (node v6 v6)) (node (node (node (node v0 (node v1 v1)) (node v2 v2)) (node (node v3 (node (node v4 (node v5 v5)) v3)) (node v3 (node (node v4 (node v5 v5)) v3)))) v1)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tr (Psub.tl (Psub.tr (Psub.l _ _))))))))

theorem ref124 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c3 (node (node (node (node v0 (node v1 v1)) (node v2 v2)) (node (node v3 (node (node v4 (node v5 v5)) v3)) (node v3 (node (node v4 (node v5 v5)) v3)))) v1) (node (node v5 (node v6 v6)) (node (node (node (node v0 (node v1 v1)) (node v2 v2)) (node (node v3 (node (node v4 (node v5 v5)) v3)) (node v3 (node (node v4 (node v5 v5)) v3)))) v1)) := by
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
  have e13 := Tr.node.inj e12.1
  exact absurd (congrArg sz e13.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tr (Psub.tl (Psub.tr (Psub.l _ _))))))))

theorem ref125 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c4 (node (node (node (node v0 (node v1 v1)) (node v2 v2)) (node (node v3 (node (node v4 (node v5 v5)) v3)) (node v3 (node (node v4 (node v5 v5)) v3)))) v1) (node (node v5 (node v6 v6)) (node (node (node (node v0 (node v1 v1)) (node v2 v2)) (node (node v3 (node (node v4 (node v5 v5)) v3)) (node v3 (node (node v4 (node v5 v5)) v3)))) v1)) := by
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

theorem ref126 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c5 (node (node (node (node v0 (node v1 v1)) (node v2 v2)) (node (node v3 (node (node v4 (node v5 v5)) v3)) (node v3 (node (node v4 (node v5 v5)) v3)))) v1) (node (node v5 (node v6 v6)) (node (node (node (node v0 (node v1 v1)) (node v2 v2)) (node (node v3 (node (node v4 (node v5 v5)) v3)) (node v3 (node (node v4 (node v5 v5)) v3)))) v1)) := by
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
  have e8 := Tr.node.inj e7.1
  have e9 := (e8.1).symm
  subst e9
  have e10 := Tr.node.inj e8.2
  have e11 := e10.1
  subst e11
  have e12 := Tr.node.inj e10.2
  have e13 := e12.1
  subst e13
  have e14 := Tr.node.inj e12.2
  have e15 := e14.1
  subst e15
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref127 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c1 (node (node (node (node v0 (node v1 v1)) (node v2 v2)) (node (node v3 (node (node v4 (node v5 v5)) v3)) (node v3 (node (node v4 (node v5 v5)) v3)))) v1) (node (node (node (node (node v0 (node v1 v1)) (node v2 v2)) (node (node v3 (node (node v4 (node v5 v5)) v3)) (node v3 (node (node v4 (node v5 v5)) v3)))) v1) (node (node v5 (node v6 v6)) (node (node (node (node v0 (node v1 v1)) (node v2 v2)) (node (node v3 (node (node v4 (node v5 v5)) v3)) (node v3 (node (node v4 (node v5 v5)) v3)))) v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.2
  have e4 := Tr.node.inj e3.1
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.tr (Psub.tl (Psub.tr (Psub.l _ _)))))))))))

theorem ref128 (v0 v1 v2 v3 v4 v5 v6 v7 : Tr) : ¬ c1 (node v0 (node v1 v1)) (node (node (node (node v2 (node v3 v3)) (node v4 v4)) (node (node (node (node (node (node v5 (node v6 v6)) (node v7 v7)) (node v0 v0)) v6) v7) (node (node (node (node (node v5 (node v6 v6)) (node v7 v7)) (node v0 v0)) v6) v7))) v3) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := e3.1
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := e5.1
  subst e6
  exact absurd (congrArg sz e2.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _))))))))))

theorem ref129 (v0 v1 v2 v3 v4 v5 v6 v7 : Tr) : ¬ c2 (node v0 (node v1 v1)) (node (node (node (node v2 (node v3 v3)) (node v4 v4)) (node (node (node (node (node (node v5 (node v6 v6)) (node v7 v7)) (node v0 v0)) v6) v7) (node (node (node (node (node v5 (node v6 v6)) (node v7 v7)) (node v0 v0)) v6) v7))) v3) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := e3.1
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := e5.1
  subst e6
  exact absurd (congrArg sz e2.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _)))))))

theorem ref130 (v0 v1 v2 v3 v4 v5 v6 v7 : Tr) : ¬ c3 (node v0 (node v1 v1)) (node (node (node (node v2 (node v3 v3)) (node v4 v4)) (node (node (node (node (node (node v5 (node v6 v6)) (node v7 v7)) (node v0 v0)) v6) v7) (node (node (node (node (node v5 (node v6 v6)) (node v7 v7)) (node v0 v0)) v6) v7))) v3) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := e1.2
  subst e3
  have e4 := Tr.node.inj eb
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := Tr.node.inj e6.1
  have e8 := (e7.1).symm
  subst e8
  have e9 := Tr.node.inj e7.2
  have e10 := e9.1
  subst e10
  have e11 := Tr.node.inj e6.2
  have e12 := e11.1
  subst e12
  have e13 := Tr.node.inj e5.2
  exact absurd (congrArg sz e13.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _)))))))))))

theorem ref131 (v0 v1 v2 v3 v4 v5 v6 v7 : Tr) : ¬ c4 (node v0 (node v1 v1)) (node (node (node (node v2 (node v3 v3)) (node v4 v4)) (node (node (node (node (node (node v5 (node v6 v6)) (node v7 v7)) (node v0 v0)) v6) v7) (node (node (node (node (node v5 (node v6 v6)) (node v7 v7)) (node v0 v0)) v6) v7))) v3) := by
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
  have e10 := Tr.node.inj e9.1
  have e11 := Tr.node.inj e10.1
  have e12 := e11.1
  subst e12
  have e13 := Tr.node.inj e11.2
  have e14 := e13.1
  subst e14
  have e15 := Tr.node.inj e10.2
  have e16 := Tr.node.inj e15.1
  have e17 := Tr.node.inj e16.1
  exact absurd (congrArg sz e17.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref132 (v0 v1 v2 v3 v4 v5 v6 v7 : Tr) : ¬ c5 (node v0 (node v1 v1)) (node (node (node (node v2 (node v3 v3)) (node v4 v4)) (node (node (node (node (node (node v5 (node v6 v6)) (node v7 v7)) (node v0 v0)) v6) v7) (node (node (node (node (node v5 (node v6 v6)) (node v7 v7)) (node v0 v0)) v6) v7))) v3) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := e1.2
  subst e3
  have e4 := Tr.node.inj eb
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := Tr.node.inj e6.1
  have e8 := e7.1
  subst e8
  have e9 := Tr.node.inj e7.2
  have e10 := (e9.1).symm
  subst e10
  have e11 := Tr.node.inj e6.2
  have e12 := (e11.1).symm
  subst e12
  have e13 := Tr.node.inj e5.2
  exact absurd (congrArg sz e13.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _))))))))))

theorem ref133 (v0 v1 v2 v3 v4 v5 v6 v7 : Tr) : ¬ c1 (node (node (node (node v0 (node v1 v1)) (node v2 v2)) (node (node (node (node (node (node v3 (node v4 v4)) (node v5 v5)) (node v6 v6)) v4) v5) (node (node (node (node (node v3 (node v4 v4)) (node v5 v5)) (node v6 v6)) v4) v5))) v1) (node (node v6 (node v7 v7)) (node (node (node (node v0 (node v1 v1)) (node v2 v2)) (node (node (node (node (node (node v3 (node v4 v4)) (node v5 v5)) (node v6 v6)) v4) v5) (node (node (node (node (node v3 (node v4 v4)) (node v5 v5)) (node v6 v6)) v4) v5))) v1)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _))))))))

theorem ref134 (v0 v1 v2 v3 v4 v5 v6 v7 : Tr) : ¬ c2 (node (node (node (node v0 (node v1 v1)) (node v2 v2)) (node (node (node (node (node (node v3 (node v4 v4)) (node v5 v5)) (node v6 v6)) v4) v5) (node (node (node (node (node v3 (node v4 v4)) (node v5 v5)) (node v6 v6)) v4) v5))) v1) (node (node v6 (node v7 v7)) (node (node (node (node v0 (node v1 v1)) (node v2 v2)) (node (node (node (node (node (node v3 (node v4 v4)) (node v5 v5)) (node v6 v6)) v4) v5) (node (node (node (node (node v3 (node v4 v4)) (node v5 v5)) (node v6 v6)) v4) v5))) v1)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _))))))))

theorem ref135 (v0 v1 v2 v3 v4 v5 v6 v7 : Tr) : ¬ c3 (node (node (node (node v0 (node v1 v1)) (node v2 v2)) (node (node (node (node (node (node v3 (node v4 v4)) (node v5 v5)) (node v6 v6)) v4) v5) (node (node (node (node (node v3 (node v4 v4)) (node v5 v5)) (node v6 v6)) v4) v5))) v1) (node (node v6 (node v7 v7)) (node (node (node (node v0 (node v1 v1)) (node v2 v2)) (node (node (node (node (node (node v3 (node v4 v4)) (node v5 v5)) (node v6 v6)) v4) v5) (node (node (node (node (node v3 (node v4 v4)) (node v5 v5)) (node v6 v6)) v4) v5))) v1)) := by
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
  have e13 := Tr.node.inj e12.1
  exact absurd (congrArg sz e13.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _))))))))

theorem ref136 (v0 v1 v2 v3 v4 v5 v6 v7 : Tr) : ¬ c4 (node (node (node (node v0 (node v1 v1)) (node v2 v2)) (node (node (node (node (node (node v3 (node v4 v4)) (node v5 v5)) (node v6 v6)) v4) v5) (node (node (node (node (node v3 (node v4 v4)) (node v5 v5)) (node v6 v6)) v4) v5))) v1) (node (node v6 (node v7 v7)) (node (node (node (node v0 (node v1 v1)) (node v2 v2)) (node (node (node (node (node (node v3 (node v4 v4)) (node v5 v5)) (node v6 v6)) v4) v5) (node (node (node (node (node v3 (node v4 v4)) (node v5 v5)) (node v6 v6)) v4) v5))) v1)) := by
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

theorem ref137 (v0 v1 v2 v3 v4 v5 v6 v7 : Tr) : ¬ c5 (node (node (node (node v0 (node v1 v1)) (node v2 v2)) (node (node (node (node (node (node v3 (node v4 v4)) (node v5 v5)) (node v6 v6)) v4) v5) (node (node (node (node (node v3 (node v4 v4)) (node v5 v5)) (node v6 v6)) v4) v5))) v1) (node (node v6 (node v7 v7)) (node (node (node (node v0 (node v1 v1)) (node v2 v2)) (node (node (node (node (node (node v3 (node v4 v4)) (node v5 v5)) (node v6 v6)) v4) v5) (node (node (node (node (node v3 (node v4 v4)) (node v5 v5)) (node v6 v6)) v4) v5))) v1)) := by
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
  have e8 := Tr.node.inj e7.1
  have e9 := Tr.node.inj e8.1
  have e10 := e9.1
  subst e10
  have e11 := (e9.2).symm
  subst e11
  have e12 := (e8.2).symm
  subst e12
  have e13 := e1.2
  subst e13
  have e14 := Tr.node.inj eb
  have e15 := Tr.node.inj e14.1
  exact absurd (congrArg sz e15.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _)))))))

theorem ref138 (v0 v1 v2 v3 v4 v5 v6 v7 : Tr) : ¬ c1 (node (node (node (node v0 (node v1 v1)) (node v2 v2)) (node (node (node (node (node (node v3 (node v4 v4)) (node v5 v5)) (node v6 v6)) v4) v5) (node (node (node (node (node v3 (node v4 v4)) (node v5 v5)) (node v6 v6)) v4) v5))) v1) (node (node (node (node (node v0 (node v1 v1)) (node v2 v2)) (node (node (node (node (node (node v3 (node v4 v4)) (node v5 v5)) (node v6 v6)) v4) v5) (node (node (node (node (node v3 (node v4 v4)) (node v5 v5)) (node v6 v6)) v4) v5))) v1) (node (node v6 (node v7 v7)) (node (node (node (node v0 (node v1 v1)) (node v2 v2)) (node (node (node (node (node (node v3 (node v4 v4)) (node v5 v5)) (node v6 v6)) v4) v5) (node (node (node (node (node v3 (node v4 v4)) (node v5 v5)) (node v6 v6)) v4) v5))) v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.2
  have e4 := Tr.node.inj e3.1
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _)))))))))))

theorem ref139 (v0 v1 v2 v3 v4 v5 v6 v7 : Tr) : ¬ c1 (node v0 (node v1 v1)) (node (node (node (node v2 (node v3 v3)) (node v4 v4)) (node (node (node (node v5 (node v0 v0)) (node (node v6 (node v7 v7)) (node v5 (node v0 v0)))) v7) (node (node (node v5 (node v0 v0)) (node (node v6 (node v7 v7)) (node v5 (node v0 v0)))) v7))) v3) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := e3.1
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := e5.1
  subst e6
  exact absurd (congrArg sz e2.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _))))))))))

theorem ref140 (v0 v1 v2 v3 v4 v5 v6 v7 : Tr) : ¬ c2 (node v0 (node v1 v1)) (node (node (node (node v2 (node v3 v3)) (node v4 v4)) (node (node (node (node v5 (node v0 v0)) (node (node v6 (node v7 v7)) (node v5 (node v0 v0)))) v7) (node (node (node v5 (node v0 v0)) (node (node v6 (node v7 v7)) (node v5 (node v0 v0)))) v7))) v3) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := e3.1
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := e5.1
  subst e6
  exact absurd (congrArg sz e2.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _)))))))

theorem ref141 (v0 v1 v2 v3 v4 v5 v6 v7 : Tr) : ¬ c3 (node v0 (node v1 v1)) (node (node (node (node v2 (node v3 v3)) (node v4 v4)) (node (node (node (node v5 (node v0 v0)) (node (node v6 (node v7 v7)) (node v5 (node v0 v0)))) v7) (node (node (node v5 (node v0 v0)) (node (node v6 (node v7 v7)) (node v5 (node v0 v0)))) v7))) v3) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := e1.2
  subst e3
  have e4 := Tr.node.inj eb
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := Tr.node.inj e6.1
  have e8 := (e7.1).symm
  subst e8
  have e9 := Tr.node.inj e7.2
  have e10 := e9.1
  subst e10
  have e11 := Tr.node.inj e6.2
  have e12 := e11.1
  subst e12
  have e13 := Tr.node.inj e5.2
  exact absurd (congrArg sz e13.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _)))))))))))

theorem ref142 (v0 v1 v2 v3 v4 v5 v6 v7 : Tr) : ¬ c4 (node v0 (node v1 v1)) (node (node (node (node v2 (node v3 v3)) (node v4 v4)) (node (node (node (node v5 (node v0 v0)) (node (node v6 (node v7 v7)) (node v5 (node v0 v0)))) v7) (node (node (node v5 (node v0 v0)) (node (node v6 (node v7 v7)) (node v5 (node v0 v0)))) v7))) v3) := by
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
  have e10 := Tr.node.inj e9.1
  have e11 := Tr.node.inj e10.1
  have e12 := e11.1
  subst e12
  have e13 := Tr.node.inj e11.2
  have e14 := e13.1
  subst e14
  have e15 := Tr.node.inj e10.2
  have e16 := Tr.node.inj e15.1
  have e17 := Tr.node.inj e16.1
  exact absurd (congrArg sz e17.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref143 (v0 v1 v2 v3 v4 v5 v6 v7 : Tr) : ¬ c5 (node v0 (node v1 v1)) (node (node (node (node v2 (node v3 v3)) (node v4 v4)) (node (node (node (node v5 (node v0 v0)) (node (node v6 (node v7 v7)) (node v5 (node v0 v0)))) v7) (node (node (node v5 (node v0 v0)) (node (node v6 (node v7 v7)) (node v5 (node v0 v0)))) v7))) v3) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := e1.2
  subst e3
  have e4 := Tr.node.inj eb
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := Tr.node.inj e6.1
  have e8 := e7.1
  subst e8
  have e9 := Tr.node.inj e7.2
  have e10 := (e9.1).symm
  subst e10
  have e11 := Tr.node.inj e6.2
  have e12 := (e11.1).symm
  subst e12
  have e13 := Tr.node.inj e5.2
  exact absurd (congrArg sz e13.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _))))))))))

theorem ref144 (v0 v1 v2 v3 v4 v5 v6 v7 : Tr) : ¬ c1 (node (node (node (node v0 (node v1 v1)) (node v2 v2)) (node (node (node (node v3 (node v4 v4)) (node (node v5 (node v6 v6)) (node v3 (node v4 v4)))) v6) (node (node (node v3 (node v4 v4)) (node (node v5 (node v6 v6)) (node v3 (node v4 v4)))) v6))) v1) (node (node v4 (node v7 v7)) (node (node (node (node v0 (node v1 v1)) (node v2 v2)) (node (node (node (node v3 (node v4 v4)) (node (node v5 (node v6 v6)) (node v3 (node v4 v4)))) v6) (node (node (node v3 (node v4 v4)) (node (node v5 (node v6 v6)) (node v3 (node v4 v4)))) v6))) v1)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _))))))))

theorem ref145 (v0 v1 v2 v3 v4 v5 v6 v7 : Tr) : ¬ c2 (node (node (node (node v0 (node v1 v1)) (node v2 v2)) (node (node (node (node v3 (node v4 v4)) (node (node v5 (node v6 v6)) (node v3 (node v4 v4)))) v6) (node (node (node v3 (node v4 v4)) (node (node v5 (node v6 v6)) (node v3 (node v4 v4)))) v6))) v1) (node (node v4 (node v7 v7)) (node (node (node (node v0 (node v1 v1)) (node v2 v2)) (node (node (node (node v3 (node v4 v4)) (node (node v5 (node v6 v6)) (node v3 (node v4 v4)))) v6) (node (node (node v3 (node v4 v4)) (node (node v5 (node v6 v6)) (node v3 (node v4 v4)))) v6))) v1)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _))))))))

theorem ref146 (v0 v1 v2 v3 v4 v5 v6 v7 : Tr) : ¬ c3 (node (node (node (node v0 (node v1 v1)) (node v2 v2)) (node (node (node (node v3 (node v4 v4)) (node (node v5 (node v6 v6)) (node v3 (node v4 v4)))) v6) (node (node (node v3 (node v4 v4)) (node (node v5 (node v6 v6)) (node v3 (node v4 v4)))) v6))) v1) (node (node v4 (node v7 v7)) (node (node (node (node v0 (node v1 v1)) (node v2 v2)) (node (node (node (node v3 (node v4 v4)) (node (node v5 (node v6 v6)) (node v3 (node v4 v4)))) v6) (node (node (node v3 (node v4 v4)) (node (node v5 (node v6 v6)) (node v3 (node v4 v4)))) v6))) v1)) := by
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
  have e13 := Tr.node.inj e12.1
  exact absurd (congrArg sz e13.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _))))))))

theorem ref147 (v0 v1 v2 v3 v4 v5 v6 v7 : Tr) : ¬ c4 (node (node (node (node v0 (node v1 v1)) (node v2 v2)) (node (node (node (node v3 (node v4 v4)) (node (node v5 (node v6 v6)) (node v3 (node v4 v4)))) v6) (node (node (node v3 (node v4 v4)) (node (node v5 (node v6 v6)) (node v3 (node v4 v4)))) v6))) v1) (node (node v4 (node v7 v7)) (node (node (node (node v0 (node v1 v1)) (node v2 v2)) (node (node (node (node v3 (node v4 v4)) (node (node v5 (node v6 v6)) (node v3 (node v4 v4)))) v6) (node (node (node v3 (node v4 v4)) (node (node v5 (node v6 v6)) (node v3 (node v4 v4)))) v6))) v1)) := by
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

theorem ref148 (v0 v1 v2 v3 v4 v5 v6 v7 : Tr) : ¬ c5 (node (node (node (node v0 (node v1 v1)) (node v2 v2)) (node (node (node (node v3 (node v4 v4)) (node (node v5 (node v6 v6)) (node v3 (node v4 v4)))) v6) (node (node (node v3 (node v4 v4)) (node (node v5 (node v6 v6)) (node v3 (node v4 v4)))) v6))) v1) (node (node v4 (node v7 v7)) (node (node (node (node v0 (node v1 v1)) (node v2 v2)) (node (node (node (node v3 (node v4 v4)) (node (node v5 (node v6 v6)) (node v3 (node v4 v4)))) v6) (node (node (node v3 (node v4 v4)) (node (node v5 (node v6 v6)) (node v3 (node v4 v4)))) v6))) v1)) := by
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
  have e8 := Tr.node.inj e7.1
  have e9 := Tr.node.inj e8.1
  have e10 := e9.1
  subst e10
  have e11 := Tr.node.inj e9.2
  have e12 := e11.1
  subst e12
  have e13 := Tr.node.inj e11.2
  have e14 := e13.1
  subst e14
  have e15 := Tr.node.inj e13.2
  have e16 := e15.1
  subst e16
  have e17 := (e8.2).symm
  subst e17
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.l _ _)))))

theorem ref149 (v0 v1 v2 v3 v4 v5 v6 v7 : Tr) : ¬ c1 (node (node (node (node v0 (node v1 v1)) (node v2 v2)) (node (node (node (node v3 (node v4 v4)) (node (node v5 (node v6 v6)) (node v3 (node v4 v4)))) v6) (node (node (node v3 (node v4 v4)) (node (node v5 (node v6 v6)) (node v3 (node v4 v4)))) v6))) v1) (node (node (node (node (node v0 (node v1 v1)) (node v2 v2)) (node (node (node (node v3 (node v4 v4)) (node (node v5 (node v6 v6)) (node v3 (node v4 v4)))) v6) (node (node (node v3 (node v4 v4)) (node (node v5 (node v6 v6)) (node v3 (node v4 v4)))) v6))) v1) (node (node v4 (node v7 v7)) (node (node (node (node v0 (node v1 v1)) (node v2 v2)) (node (node (node (node v3 (node v4 v4)) (node (node v5 (node v6 v6)) (node v3 (node v4 v4)))) v6) (node (node (node v3 (node v4 v4)) (node (node v5 (node v6 v6)) (node v3 (node v4 v4)))) v6))) v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.2
  have e4 := Tr.node.inj e3.1
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _)))))))))))

theorem ref150 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 (node (node v0 (node v1 v1)) (node v2 v2)) (node (node (node (node v3 (node v4 v4)) (node v5 v5)) (node (node (node (node (node v0 (node v1 v1)) (node (node v0 (node v1 v1)) (node v0 (node v1 v1)))) v1) v1) (node (node (node (node v0 (node v1 v1)) (node (node v0 (node v1 v1)) (node v0 (node v1 v1)))) v1) v1))) v4) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := (e6.1).symm
  subst e7
  have e8 := Tr.node.inj e3.2
  have e9 := e8.1
  subst e9
  exact absurd (congrArg sz e2.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _))))))))))

theorem ref151 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 (node (node v0 (node v1 v1)) (node v2 v2)) (node (node (node (node v3 (node v4 v4)) (node v5 v5)) (node (node (node (node (node v0 (node v1 v1)) (node (node v0 (node v1 v1)) (node v0 (node v1 v1)))) v1) v1) (node (node (node (node v0 (node v1 v1)) (node (node v0 (node v1 v1)) (node v0 (node v1 v1)))) v1) v1))) v4) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := (e6.1).symm
  subst e7
  have e8 := Tr.node.inj e3.2
  have e9 := e8.1
  subst e9
  exact absurd (congrArg sz e2.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _)))))))

theorem ref152 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c3 (node (node v0 (node v1 v1)) (node v2 v2)) (node (node (node (node v3 (node v4 v4)) (node v5 v5)) (node (node (node (node (node v0 (node v1 v1)) (node (node v0 (node v1 v1)) (node v0 (node v1 v1)))) v1) v1) (node (node (node (node v0 (node v1 v1)) (node (node v0 (node v1 v1)) (node v0 (node v1 v1)))) v1) v1))) v4) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := e4.1
  subst e5
  have e6 := e1.2
  subst e6
  have e7 := Tr.node.inj eb
  have e8 := Tr.node.inj e7.1
  have e9 := Tr.node.inj e8.1
  have e10 := Tr.node.inj e9.1
  have e11 := (e10.1).symm
  subst e11
  have e12 := Tr.node.inj e10.2
  have e13 := e12.1
  subst e13
  have e14 := Tr.node.inj e9.2
  have e15 := (e14.1).symm
  subst e15
  have e16 := Tr.node.inj e8.2
  exact absurd (congrArg sz e16.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _))))))))))

theorem ref153 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c4 (node (node v0 (node v1 v1)) (node v2 v2)) (node (node (node (node v3 (node v4 v4)) (node v5 v5)) (node (node (node (node (node v0 (node v1 v1)) (node (node v0 (node v1 v1)) (node v0 (node v1 v1)))) v1) v1) (node (node (node (node v0 (node v1 v1)) (node (node v0 (node v1 v1)) (node v0 (node v1 v1)))) v1) v1))) v4) := by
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
  have e9 := (e8.1).symm
  subst e9
  have e10 := Tr.node.inj e8.2
  have e11 := (e10.1).symm
  subst e11
  have e12 := Tr.node.inj eb
  have e13 := Tr.node.inj e12.1
  have e14 := Tr.node.inj e13.1
  have e15 := e14.1
  subst e15
  have e16 := Tr.node.inj e14.2
  have e17 := (e16.1).symm
  subst e17
  have e18 := Tr.node.inj e13.2
  have e19 := Tr.node.inj e18.1
  have e20 := Tr.node.inj e19.1
  exact absurd (congrArg sz e20.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref154 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c5 (node (node v0 (node v1 v1)) (node v2 v2)) (node (node (node (node v3 (node v4 v4)) (node v5 v5)) (node (node (node (node (node v0 (node v1 v1)) (node (node v0 (node v1 v1)) (node v0 (node v1 v1)))) v1) v1) (node (node (node (node v0 (node v1 v1)) (node (node v0 (node v1 v1)) (node v0 (node v1 v1)))) v1) v1))) v4) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := (e4.1).symm
  subst e5
  have e6 := e1.2
  subst e6
  have e7 := Tr.node.inj eb
  have e8 := Tr.node.inj e7.1
  have e9 := Tr.node.inj e8.1
  have e10 := Tr.node.inj e9.1
  have e11 := e10.1
  subst e11
  have e12 := Tr.node.inj e10.2
  have e13 := (e12.1).symm
  subst e13
  have e14 := Tr.node.inj e9.2
  have e15 := (e14.1).symm
  subst e15
  have e16 := Tr.node.inj e8.2
  exact absurd (congrArg sz e16.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _)))))))))

theorem ref155 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 (node (node (node (node v0 (node v1 v1)) (node v2 v2)) (node (node (node (node (node v3 (node v4 v4)) (node (node v3 (node v4 v4)) (node v3 (node v4 v4)))) v4) v4) (node (node (node (node v3 (node v4 v4)) (node (node v3 (node v4 v4)) (node v3 (node v4 v4)))) v4) v4))) v1) (node (node (node v3 (node v4 v4)) (node v5 v5)) (node (node (node (node v0 (node v1 v1)) (node v2 v2)) (node (node (node (node (node v3 (node v4 v4)) (node (node v3 (node v4 v4)) (node v3 (node v4 v4)))) v4) v4) (node (node (node (node v3 (node v4 v4)) (node (node v3 (node v4 v4)) (node v3 (node v4 v4)))) v4) v4))) v1)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := (e4.1).symm
  subst e5
  have e6 := Tr.node.inj e4.2
  exact absurd (congrArg sz e6.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _)))))))

theorem ref156 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 (node (node (node (node v0 (node v1 v1)) (node v2 v2)) (node (node (node (node (node v3 (node v4 v4)) (node (node v3 (node v4 v4)) (node v3 (node v4 v4)))) v4) v4) (node (node (node (node v3 (node v4 v4)) (node (node v3 (node v4 v4)) (node v3 (node v4 v4)))) v4) v4))) v1) (node (node (node v3 (node v4 v4)) (node v5 v5)) (node (node (node (node v0 (node v1 v1)) (node v2 v2)) (node (node (node (node (node v3 (node v4 v4)) (node (node v3 (node v4 v4)) (node v3 (node v4 v4)))) v4) v4) (node (node (node (node v3 (node v4 v4)) (node (node v3 (node v4 v4)) (node v3 (node v4 v4)))) v4) v4))) v1)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := (e4.1).symm
  subst e5
  have e6 := Tr.node.inj e4.2
  exact absurd (congrArg sz e6.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _)))))))

theorem ref157 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c3 (node (node (node (node v0 (node v1 v1)) (node v2 v2)) (node (node (node (node (node v3 (node v4 v4)) (node (node v3 (node v4 v4)) (node v3 (node v4 v4)))) v4) v4) (node (node (node (node v3 (node v4 v4)) (node (node v3 (node v4 v4)) (node v3 (node v4 v4)))) v4) v4))) v1) (node (node (node v3 (node v4 v4)) (node v5 v5)) (node (node (node (node v0 (node v1 v1)) (node v2 v2)) (node (node (node (node (node v3 (node v4 v4)) (node (node v3 (node v4 v4)) (node v3 (node v4 v4)))) v4) v4) (node (node (node (node v3 (node v4 v4)) (node (node v3 (node v4 v4)) (node v3 (node v4 v4)))) v4) v4))) v1)) := by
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
  have e13 := Tr.node.inj e12.1
  have e14 := Tr.node.inj e13.1
  have e15 := (e14.1).symm
  subst e15
  have e16 := Tr.node.inj e14.2
  exact absurd (congrArg sz e16.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _)))))))

theorem ref158 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c4 (node (node (node (node v0 (node v1 v1)) (node v2 v2)) (node (node (node (node (node v3 (node v4 v4)) (node (node v3 (node v4 v4)) (node v3 (node v4 v4)))) v4) v4) (node (node (node (node v3 (node v4 v4)) (node (node v3 (node v4 v4)) (node v3 (node v4 v4)))) v4) v4))) v1) (node (node (node v3 (node v4 v4)) (node v5 v5)) (node (node (node (node v0 (node v1 v1)) (node v2 v2)) (node (node (node (node (node v3 (node v4 v4)) (node (node v3 (node v4 v4)) (node v3 (node v4 v4)))) v4) v4) (node (node (node (node v3 (node v4 v4)) (node (node v3 (node v4 v4)) (node v3 (node v4 v4)))) v4) v4))) v1)) := by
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

theorem ref159 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c5 (node (node (node (node v0 (node v1 v1)) (node v2 v2)) (node (node (node (node (node v3 (node v4 v4)) (node (node v3 (node v4 v4)) (node v3 (node v4 v4)))) v4) v4) (node (node (node (node v3 (node v4 v4)) (node (node v3 (node v4 v4)) (node v3 (node v4 v4)))) v4) v4))) v1) (node (node (node v3 (node v4 v4)) (node v5 v5)) (node (node (node (node v0 (node v1 v1)) (node v2 v2)) (node (node (node (node (node v3 (node v4 v4)) (node (node v3 (node v4 v4)) (node v3 (node v4 v4)))) v4) v4) (node (node (node (node v3 (node v4 v4)) (node (node v3 (node v4 v4)) (node v3 (node v4 v4)))) v4) v4))) v1)) := by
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
  have e8 := Tr.node.inj e7.1
  have e9 := Tr.node.inj e8.1
  have e10 := e9.1
  subst e10
  have e11 := (e9.2).symm
  subst e11
  have e12 := Tr.node.inj e8.2
  have e13 := e12.1
  subst e13
  have e14 := Tr.node.inj eb
  have e15 := Tr.node.inj e14.1
  have e16 := Tr.node.inj e15.1
  exact absurd (congrArg sz e16.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref160 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 (node (node (node (node v0 (node v1 v1)) (node v2 v2)) (node (node (node (node (node v3 (node v4 v4)) (node (node v3 (node v4 v4)) (node v3 (node v4 v4)))) v4) v4) (node (node (node (node v3 (node v4 v4)) (node (node v3 (node v4 v4)) (node v3 (node v4 v4)))) v4) v4))) v1) (node (node (node (node (node v0 (node v1 v1)) (node v2 v2)) (node (node (node (node (node v3 (node v4 v4)) (node (node v3 (node v4 v4)) (node v3 (node v4 v4)))) v4) v4) (node (node (node (node v3 (node v4 v4)) (node (node v3 (node v4 v4)) (node v3 (node v4 v4)))) v4) v4))) v1) (node (node (node v3 (node v4 v4)) (node v5 v5)) (node (node (node (node v0 (node v1 v1)) (node v2 v2)) (node (node (node (node (node v3 (node v4 v4)) (node (node v3 (node v4 v4)) (node v3 (node v4 v4)))) v4) v4) (node (node (node (node v3 (node v4 v4)) (node (node v3 (node v4 v4)) (node v3 (node v4 v4)))) v4) v4))) v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.2
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  have e7 := Tr.node.inj e5.2
  exact absurd (congrArg sz e7.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _))))))))))

theorem ref161 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 (node (node v0 v1) (node v2 v2)) (node (node (node (node v3 (node v4 v4)) (node v5 v5)) (node v1 v1)) v4) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := e4.1
  subst e5
  have e6 := e4.2
  subst e6
  have e7 := Tr.node.inj e3.2
  have e8 := e7.1
  subst e8
  exact absurd (congrArg sz e2.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _))))))))))

theorem ref162 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 (node (node v0 v1) (node v2 v2)) (node (node (node (node v3 (node v4 v4)) (node v5 v5)) (node v1 v1)) v4) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := e4.1
  subst e5
  have e6 := e4.2
  subst e6
  have e7 := Tr.node.inj e3.2
  have e8 := e7.1
  subst e8
  exact absurd (congrArg sz e2.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _)))))))

theorem ref163 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c4 (node (node v0 v1) (node v2 v2)) (node (node (node (node v3 (node v4 v4)) (node v5 v5)) (node v1 v1)) v4) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := (e2.2).symm
  subst e4
  have e5 := Tr.node.inj e1.2
  have e6 := (e5.1).symm
  subst e6
  have e7 := Tr.node.inj e5.2
  have e8 := (e7.1).symm
  subst e8
  have e9 := Tr.node.inj e7.2
  have e10 := (e9.1).symm
  subst e10
  have e11 := Tr.node.inj eb
  have e12 := Tr.node.inj e11.1
  have e13 := Tr.node.inj e12.1
  have e14 := e13.1
  subst e14
  have e15 := Tr.node.inj e13.2
  have e16 := e15.1
  subst e16
  have e17 := Tr.node.inj e12.2
  have e18 := Tr.node.inj e17.1
  have e19 := (e18.1).symm
  subst e19
  have e20 := Tr.node.inj e18.2
  exact absurd (congrArg sz e20.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref164 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c5 (node (node v0 v1) (node v2 v2)) (node (node (node (node v3 (node v4 v4)) (node v5 v5)) (node v1 v1)) v4) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := (e2.1).symm
  subst e3
  have e4 := (e2.2).symm
  subst e4
  have e5 := e1.2
  subst e5
  have e6 := Tr.node.inj eb
  have e7 := Tr.node.inj e6.1
  have e8 := Tr.node.inj e7.1
  have e9 := Tr.node.inj e8.1
  have e10 := e9.1
  subst e10
  have e11 := Tr.node.inj e9.2
  have e12 := (e11.1).symm
  subst e12
  have e13 := Tr.node.inj e8.2
  have e14 := (e13.1).symm
  subst e14
  have e15 := Tr.node.inj e7.2
  exact absurd (congrArg sz e15.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref165 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 (node (node (node (node v0 (node v1 v1)) (node v2 v2)) (node v3 v3)) v1) (node (node (node v4 v3) (node v5 v5)) (node (node (node (node v0 (node v1 v1)) (node v2 v2)) (node v3 v3)) v1)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := (e4.1).symm
  subst e5
  exact absurd (congrArg sz e4.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref166 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 (node (node (node (node v0 (node v1 v1)) (node v2 v2)) (node v3 v3)) v1) (node (node (node v4 v3) (node v5 v5)) (node (node (node (node v0 (node v1 v1)) (node v2 v2)) (node v3 v3)) v1)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := (e4.1).symm
  subst e5
  exact absurd (congrArg sz e4.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref167 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c3 (node (node (node (node v0 (node v1 v1)) (node v2 v2)) (node v3 v3)) v1) (node (node (node v4 v3) (node v5 v5)) (node (node (node (node v0 (node v1 v1)) (node v2 v2)) (node v3 v3)) v1)) := by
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
  have e13 := Tr.node.inj e12.1
  have e14 := Tr.node.inj e13.1
  have e15 := (e14.1).symm
  subst e15
  exact absurd (congrArg sz e14.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref168 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c4 (node (node (node (node v0 (node v1 v1)) (node v2 v2)) (node v3 v3)) v1) (node (node (node v4 v3) (node v5 v5)) (node (node (node (node v0 (node v1 v1)) (node v2 v2)) (node v3 v3)) v1)) := by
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

theorem ref169 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c5 (node (node (node (node v0 (node v1 v1)) (node v2 v2)) (node v3 v3)) v1) (node (node (node v4 v3) (node v5 v5)) (node (node (node (node v0 (node v1 v1)) (node v2 v2)) (node v3 v3)) v1)) := by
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
  have e9 := e1.2
  subst e9
  have e10 := Tr.node.inj eb
  have e11 := Tr.node.inj e10.1
  have e12 := Tr.node.inj e11.1
  have e13 := (e12.1).symm
  subst e13
  have e14 := Tr.node.inj e12.2
  have e15 := Tr.node.inj e14.1
  exact absurd (congrArg sz e15.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref170 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 (node (node (node (node v0 (node v1 v1)) (node v2 v2)) (node v3 v3)) v1) (node (node (node (node (node v0 (node v1 v1)) (node v2 v2)) (node v3 v3)) v1) (node (node (node v4 v3) (node v5 v5)) (node (node (node (node v0 (node v1 v1)) (node v2 v2)) (node v3 v3)) v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.2
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  exact absurd (congrArg sz e5.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _))))))

theorem ref171 (v0 v1 v2 v3 v4 v5 v6 v7 : Tr) : ¬ c3 (node v0 (node v1 v1)) (node (node v2 (node (node v3 (node (node (node v4 (node v3 v5)) (node v0 v0)) v3)) (node v3 (node (node (node v4 (node v3 v5)) (node v0 v0)) v3)))) (node (node v6 (node v7 v7)) (node v2 (node (node v3 (node (node (node v4 (node v3 v5)) (node v0 v0)) v3)) (node v3 (node (node (node v4 (node v3 v5)) (node v0 v0)) v3)))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := e1.2
  subst e3
  have e4 := Tr.node.inj eb
  have e5 := Tr.node.inj e4.1
  have e6 := (e5.1).symm
  subst e6
  have e7 := Tr.node.inj e5.2
  exact absurd (congrArg sz e7.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _)))))))))))

theorem ref172 (v0 v1 v2 v3 v4 v5 v6 v7 : Tr) : ¬ c4 (node v0 (node v1 v1)) (node (node v2 (node (node v3 (node (node (node v4 (node v3 v5)) (node v0 v0)) v3)) (node v3 (node (node (node v4 (node v3 v5)) (node v0 v0)) v3)))) (node (node v6 (node v7 v7)) (node v2 (node (node v3 (node (node (node v4 (node v3 v5)) (node v0 v0)) v3)) (node v3 (node (node (node v4 (node v3 v5)) (node v0 v0)) v3)))))) := by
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
  have e10 := Tr.node.inj e9.1
  have e11 := (e10.1).symm
  subst e11
  have e12 := Tr.node.inj e10.2
  have e13 := Tr.node.inj e12.1
  have e14 := e13.1
  subst e14
  have e15 := Tr.node.inj e13.2
  exact absurd (congrArg sz e15.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tr (Psub.l _ _))))))

theorem ref173 (v0 v1 v2 v3 v4 v5 v6 v7 : Tr) : ¬ c5 (node v0 (node v1 v1)) (node (node v2 (node (node v3 (node (node (node v4 (node v3 v5)) (node v0 v0)) v3)) (node v3 (node (node (node v4 (node v3 v5)) (node v0 v0)) v3)))) (node (node v6 (node v7 v7)) (node v2 (node (node v3 (node (node (node v4 (node v3 v5)) (node v0 v0)) v3)) (node v3 (node (node (node v4 (node v3 v5)) (node v0 v0)) v3)))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := e1.2
  subst e3
  have e4 := Tr.node.inj eb
  have e5 := Tr.node.inj e4.1
  have e6 := (e5.1).symm
  subst e6
  have e7 := Tr.node.inj e5.2
  exact absurd (congrArg sz e7.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _))))))))))

theorem ref174 (v0 v1 v2 v3 v4 v5 v6 v7 : Tr) : ¬ c1 (node (node v0 (node (node v1 (node (node (node v2 (node v1 v3)) (node v4 v4)) v1)) (node v1 (node (node (node v2 (node v1 v3)) (node v4 v4)) v1)))) (node (node v5 (node v6 v6)) (node v0 (node (node v1 (node (node (node v2 (node v1 v3)) (node v4 v4)) v1)) (node v1 (node (node (node v2 (node v1 v3)) (node v4 v4)) v1)))))) (node (node v4 (node v7 v7)) (node (node v0 (node (node v1 (node (node (node v2 (node v1 v3)) (node v4 v4)) v1)) (node v1 (node (node (node v2 (node v1 v3)) (node v4 v4)) v1)))) (node (node v5 (node v6 v6)) (node v0 (node (node v1 (node (node (node v2 (node v1 v3)) (node v4 v4)) v1)) (node v1 (node (node (node v2 (node v1 v3)) (node v4 v4)) v1))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tr (Psub.tl (Psub.tr (Psub.l _ _))))))))

theorem ref175 (v0 v1 v2 v3 v4 v5 v6 v7 : Tr) : ¬ c2 (node (node v0 (node (node v1 (node (node (node v2 (node v1 v3)) (node v4 v4)) v1)) (node v1 (node (node (node v2 (node v1 v3)) (node v4 v4)) v1)))) (node (node v5 (node v6 v6)) (node v0 (node (node v1 (node (node (node v2 (node v1 v3)) (node v4 v4)) v1)) (node v1 (node (node (node v2 (node v1 v3)) (node v4 v4)) v1)))))) (node (node v4 (node v7 v7)) (node (node v0 (node (node v1 (node (node (node v2 (node v1 v3)) (node v4 v4)) v1)) (node v1 (node (node (node v2 (node v1 v3)) (node v4 v4)) v1)))) (node (node v5 (node v6 v6)) (node v0 (node (node v1 (node (node (node v2 (node v1 v3)) (node v4 v4)) v1)) (node v1 (node (node (node v2 (node v1 v3)) (node v4 v4)) v1))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tr (Psub.tl (Psub.tr (Psub.l _ _))))))))

theorem ref176 (v0 v1 v2 v3 v4 v5 v6 v7 : Tr) : ¬ c3 (node (node v0 (node (node v1 (node (node (node v2 (node v1 v3)) (node v4 v4)) v1)) (node v1 (node (node (node v2 (node v1 v3)) (node v4 v4)) v1)))) (node (node v5 (node v6 v6)) (node v0 (node (node v1 (node (node (node v2 (node v1 v3)) (node v4 v4)) v1)) (node v1 (node (node (node v2 (node v1 v3)) (node v4 v4)) v1)))))) (node (node v4 (node v7 v7)) (node (node v0 (node (node v1 (node (node (node v2 (node v1 v3)) (node v4 v4)) v1)) (node v1 (node (node (node v2 (node v1 v3)) (node v4 v4)) v1)))) (node (node v5 (node v6 v6)) (node v0 (node (node v1 (node (node (node v2 (node v1 v3)) (node v4 v4)) v1)) (node v1 (node (node (node v2 (node v1 v3)) (node v4 v4)) v1))))))) := by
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

theorem ref177 (v0 v1 v2 v3 v4 v5 v6 v7 : Tr) : ¬ c4 (node (node v0 (node (node v1 (node (node (node v2 (node v1 v3)) (node v4 v4)) v1)) (node v1 (node (node (node v2 (node v1 v3)) (node v4 v4)) v1)))) (node (node v5 (node v6 v6)) (node v0 (node (node v1 (node (node (node v2 (node v1 v3)) (node v4 v4)) v1)) (node v1 (node (node (node v2 (node v1 v3)) (node v4 v4)) v1)))))) (node (node v4 (node v7 v7)) (node (node v0 (node (node v1 (node (node (node v2 (node v1 v3)) (node v4 v4)) v1)) (node v1 (node (node (node v2 (node v1 v3)) (node v4 v4)) v1)))) (node (node v5 (node v6 v6)) (node v0 (node (node v1 (node (node (node v2 (node v1 v3)) (node v4 v4)) v1)) (node v1 (node (node (node v2 (node v1 v3)) (node v4 v4)) v1))))))) := by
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
  have e11 := Tr.node.inj eb
  have e12 := Tr.node.inj e11.1
  exact absurd (congrArg sz e12.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tr (Psub.tl (Psub.tr (Psub.l _ _))))))))

theorem ref178 (v0 v1 v2 v3 v4 v5 v6 v7 : Tr) : ¬ c5 (node (node v0 (node (node v1 (node (node (node v2 (node v1 v3)) (node v4 v4)) v1)) (node v1 (node (node (node v2 (node v1 v3)) (node v4 v4)) v1)))) (node (node v5 (node v6 v6)) (node v0 (node (node v1 (node (node (node v2 (node v1 v3)) (node v4 v4)) v1)) (node v1 (node (node (node v2 (node v1 v3)) (node v4 v4)) v1)))))) (node (node v4 (node v7 v7)) (node (node v0 (node (node v1 (node (node (node v2 (node v1 v3)) (node v4 v4)) v1)) (node v1 (node (node (node v2 (node v1 v3)) (node v4 v4)) v1)))) (node (node v5 (node v6 v6)) (node v0 (node (node v1 (node (node (node v2 (node v1 v3)) (node v4 v4)) v1)) (node v1 (node (node (node v2 (node v1 v3)) (node v4 v4)) v1))))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  have e7 := Tr.node.inj e5.2
  have e8 := e7.1
  subst e8
  exact absurd (congrArg sz e7.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.l _ _)))))

theorem ref179 (v0 v1 v2 v3 v4 v5 v6 v7 : Tr) : ¬ c1 (node (node v0 (node (node v1 (node (node (node v2 (node v1 v3)) (node v4 v4)) v1)) (node v1 (node (node (node v2 (node v1 v3)) (node v4 v4)) v1)))) (node (node v5 (node v6 v6)) (node v0 (node (node v1 (node (node (node v2 (node v1 v3)) (node v4 v4)) v1)) (node v1 (node (node (node v2 (node v1 v3)) (node v4 v4)) v1)))))) (node (node (node v0 (node (node v1 (node (node (node v2 (node v1 v3)) (node v4 v4)) v1)) (node v1 (node (node (node v2 (node v1 v3)) (node v4 v4)) v1)))) (node (node v5 (node v6 v6)) (node v0 (node (node v1 (node (node (node v2 (node v1 v3)) (node v4 v4)) v1)) (node v1 (node (node (node v2 (node v1 v3)) (node v4 v4)) v1)))))) (node (node v4 (node v7 v7)) (node (node v0 (node (node v1 (node (node (node v2 (node v1 v3)) (node v4 v4)) v1)) (node v1 (node (node (node v2 (node v1 v3)) (node v4 v4)) v1)))) (node (node v5 (node v6 v6)) (node v0 (node (node v1 (node (node (node v2 (node v1 v3)) (node v4 v4)) v1)) (node v1 (node (node (node v2 (node v1 v3)) (node v4 v4)) v1)))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.2
  have e4 := Tr.node.inj e3.1
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.tr (Psub.tl (Psub.tr (Psub.l _ _)))))))))))

theorem ref180 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c3 (node v0 (node v1 v1)) (node (node v2 (node (node v3 (node (node v4 (node v0 v0)) v3)) (node v3 (node (node v4 (node v0 v0)) v3)))) (node (node v5 (node v6 v6)) (node v2 (node (node v3 (node (node v4 (node v0 v0)) v3)) (node v3 (node (node v4 (node v0 v0)) v3)))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := e1.2
  subst e3
  have e4 := Tr.node.inj eb
  have e5 := Tr.node.inj e4.1
  have e6 := (e5.1).symm
  subst e6
  have e7 := Tr.node.inj e5.2
  exact absurd (congrArg sz e7.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _)))))))))))

theorem ref181 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c4 (node v0 (node v1 v1)) (node (node v2 (node (node v3 (node (node v4 (node v0 v0)) v3)) (node v3 (node (node v4 (node v0 v0)) v3)))) (node (node v5 (node v6 v6)) (node v2 (node (node v3 (node (node v4 (node v0 v0)) v3)) (node v3 (node (node v4 (node v0 v0)) v3)))))) := by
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
  have e10 := Tr.node.inj e9.1
  have e11 := (e10.1).symm
  subst e11
  have e12 := Tr.node.inj e10.2
  have e13 := Tr.node.inj e12.1
  have e14 := e13.1
  subst e14
  have e15 := Tr.node.inj e13.2
  exact absurd (congrArg sz e15.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tr (Psub.l _ _))))))

theorem ref182 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c5 (node v0 (node v1 v1)) (node (node v2 (node (node v3 (node (node v4 (node v0 v0)) v3)) (node v3 (node (node v4 (node v0 v0)) v3)))) (node (node v5 (node v6 v6)) (node v2 (node (node v3 (node (node v4 (node v0 v0)) v3)) (node v3 (node (node v4 (node v0 v0)) v3)))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := e1.2
  subst e3
  have e4 := Tr.node.inj eb
  have e5 := Tr.node.inj e4.1
  have e6 := (e5.1).symm
  subst e6
  have e7 := Tr.node.inj e5.2
  exact absurd (congrArg sz e7.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _))))))))))

theorem ref183 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c1 (node (node v0 (node (node v1 (node (node v2 (node v3 v3)) v1)) (node v1 (node (node v2 (node v3 v3)) v1)))) (node (node v4 (node v5 v5)) (node v0 (node (node v1 (node (node v2 (node v3 v3)) v1)) (node v1 (node (node v2 (node v3 v3)) v1)))))) (node (node v3 (node v6 v6)) (node (node v0 (node (node v1 (node (node v2 (node v3 v3)) v1)) (node v1 (node (node v2 (node v3 v3)) v1)))) (node (node v4 (node v5 v5)) (node v0 (node (node v1 (node (node v2 (node v3 v3)) v1)) (node v1 (node (node v2 (node v3 v3)) v1))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tr (Psub.tl (Psub.tr (Psub.l _ _))))))))

theorem ref184 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c2 (node (node v0 (node (node v1 (node (node v2 (node v3 v3)) v1)) (node v1 (node (node v2 (node v3 v3)) v1)))) (node (node v4 (node v5 v5)) (node v0 (node (node v1 (node (node v2 (node v3 v3)) v1)) (node v1 (node (node v2 (node v3 v3)) v1)))))) (node (node v3 (node v6 v6)) (node (node v0 (node (node v1 (node (node v2 (node v3 v3)) v1)) (node v1 (node (node v2 (node v3 v3)) v1)))) (node (node v4 (node v5 v5)) (node v0 (node (node v1 (node (node v2 (node v3 v3)) v1)) (node v1 (node (node v2 (node v3 v3)) v1))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tr (Psub.tl (Psub.tr (Psub.l _ _))))))))

theorem ref185 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c3 (node (node v0 (node (node v1 (node (node v2 (node v3 v3)) v1)) (node v1 (node (node v2 (node v3 v3)) v1)))) (node (node v4 (node v5 v5)) (node v0 (node (node v1 (node (node v2 (node v3 v3)) v1)) (node v1 (node (node v2 (node v3 v3)) v1)))))) (node (node v3 (node v6 v6)) (node (node v0 (node (node v1 (node (node v2 (node v3 v3)) v1)) (node v1 (node (node v2 (node v3 v3)) v1)))) (node (node v4 (node v5 v5)) (node v0 (node (node v1 (node (node v2 (node v3 v3)) v1)) (node v1 (node (node v2 (node v3 v3)) v1))))))) := by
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

theorem ref186 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c4 (node (node v0 (node (node v1 (node (node v2 (node v3 v3)) v1)) (node v1 (node (node v2 (node v3 v3)) v1)))) (node (node v4 (node v5 v5)) (node v0 (node (node v1 (node (node v2 (node v3 v3)) v1)) (node v1 (node (node v2 (node v3 v3)) v1)))))) (node (node v3 (node v6 v6)) (node (node v0 (node (node v1 (node (node v2 (node v3 v3)) v1)) (node v1 (node (node v2 (node v3 v3)) v1)))) (node (node v4 (node v5 v5)) (node v0 (node (node v1 (node (node v2 (node v3 v3)) v1)) (node v1 (node (node v2 (node v3 v3)) v1))))))) := by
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
  have e11 := Tr.node.inj eb
  have e12 := Tr.node.inj e11.1
  exact absurd (congrArg sz e12.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tr (Psub.tl (Psub.tr (Psub.l _ _))))))))

theorem ref187 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c5 (node (node v0 (node (node v1 (node (node v2 (node v3 v3)) v1)) (node v1 (node (node v2 (node v3 v3)) v1)))) (node (node v4 (node v5 v5)) (node v0 (node (node v1 (node (node v2 (node v3 v3)) v1)) (node v1 (node (node v2 (node v3 v3)) v1)))))) (node (node v3 (node v6 v6)) (node (node v0 (node (node v1 (node (node v2 (node v3 v3)) v1)) (node v1 (node (node v2 (node v3 v3)) v1)))) (node (node v4 (node v5 v5)) (node v0 (node (node v1 (node (node v2 (node v3 v3)) v1)) (node v1 (node (node v2 (node v3 v3)) v1))))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  have e7 := Tr.node.inj e5.2
  have e8 := e7.1
  subst e8
  have e9 := (e7.2).symm
  subst e9
  have e10 := Tr.node.inj e1.2
  have e11 := e10.1
  subst e11
  have e12 := Tr.node.inj e10.2
  exact absurd (congrArg sz e12.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.l _ _)))))

theorem ref188 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c1 (node (node v0 (node (node v1 (node (node v2 (node v3 v3)) v1)) (node v1 (node (node v2 (node v3 v3)) v1)))) (node (node v4 (node v5 v5)) (node v0 (node (node v1 (node (node v2 (node v3 v3)) v1)) (node v1 (node (node v2 (node v3 v3)) v1)))))) (node (node (node v0 (node (node v1 (node (node v2 (node v3 v3)) v1)) (node v1 (node (node v2 (node v3 v3)) v1)))) (node (node v4 (node v5 v5)) (node v0 (node (node v1 (node (node v2 (node v3 v3)) v1)) (node v1 (node (node v2 (node v3 v3)) v1)))))) (node (node v3 (node v6 v6)) (node (node v0 (node (node v1 (node (node v2 (node v3 v3)) v1)) (node v1 (node (node v2 (node v3 v3)) v1)))) (node (node v4 (node v5 v5)) (node v0 (node (node v1 (node (node v2 (node v3 v3)) v1)) (node v1 (node (node v2 (node v3 v3)) v1)))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.2
  have e4 := Tr.node.inj e3.1
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.tr (Psub.tl (Psub.tr (Psub.l _ _)))))))))))

theorem ref189 (v0 v1 v2 v3 v4 v5 v6 v7 : Tr) : ¬ c3 (node v0 (node v1 v1)) (node (node v2 (node (node (node (node (node (node v3 (node v4 v4)) (node v5 v5)) (node v0 v0)) v4) v5) (node (node (node (node (node v3 (node v4 v4)) (node v5 v5)) (node v0 v0)) v4) v5))) (node (node v6 (node v7 v7)) (node v2 (node (node (node (node (node (node v3 (node v4 v4)) (node v5 v5)) (node v0 v0)) v4) v5) (node (node (node (node (node v3 (node v4 v4)) (node v5 v5)) (node v0 v0)) v4) v5))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := e1.2
  subst e3
  have e4 := Tr.node.inj eb
  have e5 := Tr.node.inj e4.1
  have e6 := (e5.1).symm
  subst e6
  have e7 := Tr.node.inj e5.2
  exact absurd (congrArg sz e7.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _)))))))))))

theorem ref190 (v0 v1 v2 v3 v4 v5 v6 v7 : Tr) : ¬ c4 (node v0 (node v1 v1)) (node (node v2 (node (node (node (node (node (node v3 (node v4 v4)) (node v5 v5)) (node v0 v0)) v4) v5) (node (node (node (node (node v3 (node v4 v4)) (node v5 v5)) (node v0 v0)) v4) v5))) (node (node v6 (node v7 v7)) (node v2 (node (node (node (node (node (node v3 (node v4 v4)) (node v5 v5)) (node v0 v0)) v4) v5) (node (node (node (node (node v3 (node v4 v4)) (node v5 v5)) (node v0 v0)) v4) v5))))) := by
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
  have e10 := Tr.node.inj e9.1
  have e11 := (e10.1).symm
  subst e11
  have e12 := Tr.node.inj e10.2
  have e13 := Tr.node.inj e12.1
  exact absurd (congrArg sz e13.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref191 (v0 v1 v2 v3 v4 v5 v6 v7 : Tr) : ¬ c5 (node v0 (node v1 v1)) (node (node v2 (node (node (node (node (node (node v3 (node v4 v4)) (node v5 v5)) (node v0 v0)) v4) v5) (node (node (node (node (node v3 (node v4 v4)) (node v5 v5)) (node v0 v0)) v4) v5))) (node (node v6 (node v7 v7)) (node v2 (node (node (node (node (node (node v3 (node v4 v4)) (node v5 v5)) (node v0 v0)) v4) v5) (node (node (node (node (node v3 (node v4 v4)) (node v5 v5)) (node v0 v0)) v4) v5))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := e1.2
  subst e3
  have e4 := Tr.node.inj eb
  have e5 := Tr.node.inj e4.1
  have e6 := (e5.1).symm
  subst e6
  have e7 := Tr.node.inj e5.2
  exact absurd (congrArg sz e7.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _))))))))))

theorem ref192 (v0 v1 v2 v3 v4 v5 v6 v7 : Tr) : ¬ c1 (node (node v0 (node (node (node (node (node (node v1 (node v2 v2)) (node v3 v3)) (node v4 v4)) v2) v3) (node (node (node (node (node v1 (node v2 v2)) (node v3 v3)) (node v4 v4)) v2) v3))) (node (node v5 (node v6 v6)) (node v0 (node (node (node (node (node (node v1 (node v2 v2)) (node v3 v3)) (node v4 v4)) v2) v3) (node (node (node (node (node v1 (node v2 v2)) (node v3 v3)) (node v4 v4)) v2) v3))))) (node (node v4 (node v7 v7)) (node (node v0 (node (node (node (node (node (node v1 (node v2 v2)) (node v3 v3)) (node v4 v4)) v2) v3) (node (node (node (node (node v1 (node v2 v2)) (node v3 v3)) (node v4 v4)) v2) v3))) (node (node v5 (node v6 v6)) (node v0 (node (node (node (node (node (node v1 (node v2 v2)) (node v3 v3)) (node v4 v4)) v2) v3) (node (node (node (node (node v1 (node v2 v2)) (node v3 v3)) (node v4 v4)) v2) v3)))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _))))))))

theorem ref193 (v0 v1 v2 v3 v4 v5 v6 v7 : Tr) : ¬ c2 (node (node v0 (node (node (node (node (node (node v1 (node v2 v2)) (node v3 v3)) (node v4 v4)) v2) v3) (node (node (node (node (node v1 (node v2 v2)) (node v3 v3)) (node v4 v4)) v2) v3))) (node (node v5 (node v6 v6)) (node v0 (node (node (node (node (node (node v1 (node v2 v2)) (node v3 v3)) (node v4 v4)) v2) v3) (node (node (node (node (node v1 (node v2 v2)) (node v3 v3)) (node v4 v4)) v2) v3))))) (node (node v4 (node v7 v7)) (node (node v0 (node (node (node (node (node (node v1 (node v2 v2)) (node v3 v3)) (node v4 v4)) v2) v3) (node (node (node (node (node v1 (node v2 v2)) (node v3 v3)) (node v4 v4)) v2) v3))) (node (node v5 (node v6 v6)) (node v0 (node (node (node (node (node (node v1 (node v2 v2)) (node v3 v3)) (node v4 v4)) v2) v3) (node (node (node (node (node v1 (node v2 v2)) (node v3 v3)) (node v4 v4)) v2) v3)))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _))))))))

theorem ref194 (v0 v1 v2 v3 v4 v5 v6 v7 : Tr) : ¬ c3 (node (node v0 (node (node (node (node (node (node v1 (node v2 v2)) (node v3 v3)) (node v4 v4)) v2) v3) (node (node (node (node (node v1 (node v2 v2)) (node v3 v3)) (node v4 v4)) v2) v3))) (node (node v5 (node v6 v6)) (node v0 (node (node (node (node (node (node v1 (node v2 v2)) (node v3 v3)) (node v4 v4)) v2) v3) (node (node (node (node (node v1 (node v2 v2)) (node v3 v3)) (node v4 v4)) v2) v3))))) (node (node v4 (node v7 v7)) (node (node v0 (node (node (node (node (node (node v1 (node v2 v2)) (node v3 v3)) (node v4 v4)) v2) v3) (node (node (node (node (node v1 (node v2 v2)) (node v3 v3)) (node v4 v4)) v2) v3))) (node (node v5 (node v6 v6)) (node v0 (node (node (node (node (node (node v1 (node v2 v2)) (node v3 v3)) (node v4 v4)) v2) v3) (node (node (node (node (node v1 (node v2 v2)) (node v3 v3)) (node v4 v4)) v2) v3)))))) := by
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

theorem ref195 (v0 v1 v2 v3 v4 v5 v6 v7 : Tr) : ¬ c4 (node (node v0 (node (node (node (node (node (node v1 (node v2 v2)) (node v3 v3)) (node v4 v4)) v2) v3) (node (node (node (node (node v1 (node v2 v2)) (node v3 v3)) (node v4 v4)) v2) v3))) (node (node v5 (node v6 v6)) (node v0 (node (node (node (node (node (node v1 (node v2 v2)) (node v3 v3)) (node v4 v4)) v2) v3) (node (node (node (node (node v1 (node v2 v2)) (node v3 v3)) (node v4 v4)) v2) v3))))) (node (node v4 (node v7 v7)) (node (node v0 (node (node (node (node (node (node v1 (node v2 v2)) (node v3 v3)) (node v4 v4)) v2) v3) (node (node (node (node (node v1 (node v2 v2)) (node v3 v3)) (node v4 v4)) v2) v3))) (node (node v5 (node v6 v6)) (node v0 (node (node (node (node (node (node v1 (node v2 v2)) (node v3 v3)) (node v4 v4)) v2) v3) (node (node (node (node (node v1 (node v2 v2)) (node v3 v3)) (node v4 v4)) v2) v3)))))) := by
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
  have e11 := Tr.node.inj eb
  have e12 := Tr.node.inj e11.1
  exact absurd (congrArg sz e12.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _))))))))

theorem ref196 (v0 v1 v2 v3 v4 v5 v6 v7 : Tr) : ¬ c5 (node (node v0 (node (node (node (node (node (node v1 (node v2 v2)) (node v3 v3)) (node v4 v4)) v2) v3) (node (node (node (node (node v1 (node v2 v2)) (node v3 v3)) (node v4 v4)) v2) v3))) (node (node v5 (node v6 v6)) (node v0 (node (node (node (node (node (node v1 (node v2 v2)) (node v3 v3)) (node v4 v4)) v2) v3) (node (node (node (node (node v1 (node v2 v2)) (node v3 v3)) (node v4 v4)) v2) v3))))) (node (node v4 (node v7 v7)) (node (node v0 (node (node (node (node (node (node v1 (node v2 v2)) (node v3 v3)) (node v4 v4)) v2) v3) (node (node (node (node (node v1 (node v2 v2)) (node v3 v3)) (node v4 v4)) v2) v3))) (node (node v5 (node v6 v6)) (node v0 (node (node (node (node (node (node v1 (node v2 v2)) (node v3 v3)) (node v4 v4)) v2) v3) (node (node (node (node (node v1 (node v2 v2)) (node v3 v3)) (node v4 v4)) v2) v3)))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  have e7 := (e5.2).symm
  subst e7
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _))))))))))

theorem ref197 (v0 v1 v2 v3 v4 v5 v6 v7 : Tr) : ¬ c1 (node (node v0 (node (node (node (node (node (node v1 (node v2 v2)) (node v3 v3)) (node v4 v4)) v2) v3) (node (node (node (node (node v1 (node v2 v2)) (node v3 v3)) (node v4 v4)) v2) v3))) (node (node v5 (node v6 v6)) (node v0 (node (node (node (node (node (node v1 (node v2 v2)) (node v3 v3)) (node v4 v4)) v2) v3) (node (node (node (node (node v1 (node v2 v2)) (node v3 v3)) (node v4 v4)) v2) v3))))) (node (node (node v0 (node (node (node (node (node (node v1 (node v2 v2)) (node v3 v3)) (node v4 v4)) v2) v3) (node (node (node (node (node v1 (node v2 v2)) (node v3 v3)) (node v4 v4)) v2) v3))) (node (node v5 (node v6 v6)) (node v0 (node (node (node (node (node (node v1 (node v2 v2)) (node v3 v3)) (node v4 v4)) v2) v3) (node (node (node (node (node v1 (node v2 v2)) (node v3 v3)) (node v4 v4)) v2) v3))))) (node (node v4 (node v7 v7)) (node (node v0 (node (node (node (node (node (node v1 (node v2 v2)) (node v3 v3)) (node v4 v4)) v2) v3) (node (node (node (node (node v1 (node v2 v2)) (node v3 v3)) (node v4 v4)) v2) v3))) (node (node v5 (node v6 v6)) (node v0 (node (node (node (node (node (node v1 (node v2 v2)) (node v3 v3)) (node v4 v4)) v2) v3) (node (node (node (node (node v1 (node v2 v2)) (node v3 v3)) (node v4 v4)) v2) v3))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.2
  have e4 := Tr.node.inj e3.1
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _)))))))))))

theorem ref198 (v0 v1 v2 v3 v4 v5 v6 v7 : Tr) : ¬ c3 (node v0 (node v1 v1)) (node (node v2 (node (node (node (node v3 (node v0 v0)) (node (node v4 (node v5 v5)) (node v3 (node v0 v0)))) v5) (node (node (node v3 (node v0 v0)) (node (node v4 (node v5 v5)) (node v3 (node v0 v0)))) v5))) (node (node v6 (node v7 v7)) (node v2 (node (node (node (node v3 (node v0 v0)) (node (node v4 (node v5 v5)) (node v3 (node v0 v0)))) v5) (node (node (node v3 (node v0 v0)) (node (node v4 (node v5 v5)) (node v3 (node v0 v0)))) v5))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := e1.2
  subst e3
  have e4 := Tr.node.inj eb
  have e5 := Tr.node.inj e4.1
  have e6 := (e5.1).symm
  subst e6
  have e7 := Tr.node.inj e5.2
  exact absurd (congrArg sz e7.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _)))))))))))

theorem ref199 (v0 v1 v2 v3 v4 v5 v6 v7 : Tr) : ¬ c4 (node v0 (node v1 v1)) (node (node v2 (node (node (node (node v3 (node v0 v0)) (node (node v4 (node v5 v5)) (node v3 (node v0 v0)))) v5) (node (node (node v3 (node v0 v0)) (node (node v4 (node v5 v5)) (node v3 (node v0 v0)))) v5))) (node (node v6 (node v7 v7)) (node v2 (node (node (node (node v3 (node v0 v0)) (node (node v4 (node v5 v5)) (node v3 (node v0 v0)))) v5) (node (node (node v3 (node v0 v0)) (node (node v4 (node v5 v5)) (node v3 (node v0 v0)))) v5))))) := by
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
  have e10 := Tr.node.inj e9.1
  have e11 := (e10.1).symm
  subst e11
  have e12 := Tr.node.inj e10.2
  have e13 := Tr.node.inj e12.1
  exact absurd (congrArg sz e13.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref200 (v0 v1 v2 v3 v4 v5 v6 v7 : Tr) : ¬ c5 (node v0 (node v1 v1)) (node (node v2 (node (node (node (node v3 (node v0 v0)) (node (node v4 (node v5 v5)) (node v3 (node v0 v0)))) v5) (node (node (node v3 (node v0 v0)) (node (node v4 (node v5 v5)) (node v3 (node v0 v0)))) v5))) (node (node v6 (node v7 v7)) (node v2 (node (node (node (node v3 (node v0 v0)) (node (node v4 (node v5 v5)) (node v3 (node v0 v0)))) v5) (node (node (node v3 (node v0 v0)) (node (node v4 (node v5 v5)) (node v3 (node v0 v0)))) v5))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := e1.2
  subst e3
  have e4 := Tr.node.inj eb
  have e5 := Tr.node.inj e4.1
  have e6 := (e5.1).symm
  subst e6
  have e7 := Tr.node.inj e5.2
  exact absurd (congrArg sz e7.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _))))))))))

theorem ref201 (v0 v1 v2 v3 v4 v5 v6 v7 : Tr) : ¬ c1 (node (node v0 (node (node (node (node v1 (node v2 v2)) (node (node v3 (node v4 v4)) (node v1 (node v2 v2)))) v4) (node (node (node v1 (node v2 v2)) (node (node v3 (node v4 v4)) (node v1 (node v2 v2)))) v4))) (node (node v5 (node v6 v6)) (node v0 (node (node (node (node v1 (node v2 v2)) (node (node v3 (node v4 v4)) (node v1 (node v2 v2)))) v4) (node (node (node v1 (node v2 v2)) (node (node v3 (node v4 v4)) (node v1 (node v2 v2)))) v4))))) (node (node v2 (node v7 v7)) (node (node v0 (node (node (node (node v1 (node v2 v2)) (node (node v3 (node v4 v4)) (node v1 (node v2 v2)))) v4) (node (node (node v1 (node v2 v2)) (node (node v3 (node v4 v4)) (node v1 (node v2 v2)))) v4))) (node (node v5 (node v6 v6)) (node v0 (node (node (node (node v1 (node v2 v2)) (node (node v3 (node v4 v4)) (node v1 (node v2 v2)))) v4) (node (node (node v1 (node v2 v2)) (node (node v3 (node v4 v4)) (node v1 (node v2 v2)))) v4)))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _))))))))

theorem ref202 (v0 v1 v2 v3 v4 v5 v6 v7 : Tr) : ¬ c2 (node (node v0 (node (node (node (node v1 (node v2 v2)) (node (node v3 (node v4 v4)) (node v1 (node v2 v2)))) v4) (node (node (node v1 (node v2 v2)) (node (node v3 (node v4 v4)) (node v1 (node v2 v2)))) v4))) (node (node v5 (node v6 v6)) (node v0 (node (node (node (node v1 (node v2 v2)) (node (node v3 (node v4 v4)) (node v1 (node v2 v2)))) v4) (node (node (node v1 (node v2 v2)) (node (node v3 (node v4 v4)) (node v1 (node v2 v2)))) v4))))) (node (node v2 (node v7 v7)) (node (node v0 (node (node (node (node v1 (node v2 v2)) (node (node v3 (node v4 v4)) (node v1 (node v2 v2)))) v4) (node (node (node v1 (node v2 v2)) (node (node v3 (node v4 v4)) (node v1 (node v2 v2)))) v4))) (node (node v5 (node v6 v6)) (node v0 (node (node (node (node v1 (node v2 v2)) (node (node v3 (node v4 v4)) (node v1 (node v2 v2)))) v4) (node (node (node v1 (node v2 v2)) (node (node v3 (node v4 v4)) (node v1 (node v2 v2)))) v4)))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _))))))))

theorem ref203 (v0 v1 v2 v3 v4 v5 v6 v7 : Tr) : ¬ c3 (node (node v0 (node (node (node (node v1 (node v2 v2)) (node (node v3 (node v4 v4)) (node v1 (node v2 v2)))) v4) (node (node (node v1 (node v2 v2)) (node (node v3 (node v4 v4)) (node v1 (node v2 v2)))) v4))) (node (node v5 (node v6 v6)) (node v0 (node (node (node (node v1 (node v2 v2)) (node (node v3 (node v4 v4)) (node v1 (node v2 v2)))) v4) (node (node (node v1 (node v2 v2)) (node (node v3 (node v4 v4)) (node v1 (node v2 v2)))) v4))))) (node (node v2 (node v7 v7)) (node (node v0 (node (node (node (node v1 (node v2 v2)) (node (node v3 (node v4 v4)) (node v1 (node v2 v2)))) v4) (node (node (node v1 (node v2 v2)) (node (node v3 (node v4 v4)) (node v1 (node v2 v2)))) v4))) (node (node v5 (node v6 v6)) (node v0 (node (node (node (node v1 (node v2 v2)) (node (node v3 (node v4 v4)) (node v1 (node v2 v2)))) v4) (node (node (node v1 (node v2 v2)) (node (node v3 (node v4 v4)) (node v1 (node v2 v2)))) v4)))))) := by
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

theorem ref204 (v0 v1 v2 v3 v4 v5 v6 v7 : Tr) : ¬ c4 (node (node v0 (node (node (node (node v1 (node v2 v2)) (node (node v3 (node v4 v4)) (node v1 (node v2 v2)))) v4) (node (node (node v1 (node v2 v2)) (node (node v3 (node v4 v4)) (node v1 (node v2 v2)))) v4))) (node (node v5 (node v6 v6)) (node v0 (node (node (node (node v1 (node v2 v2)) (node (node v3 (node v4 v4)) (node v1 (node v2 v2)))) v4) (node (node (node v1 (node v2 v2)) (node (node v3 (node v4 v4)) (node v1 (node v2 v2)))) v4))))) (node (node v2 (node v7 v7)) (node (node v0 (node (node (node (node v1 (node v2 v2)) (node (node v3 (node v4 v4)) (node v1 (node v2 v2)))) v4) (node (node (node v1 (node v2 v2)) (node (node v3 (node v4 v4)) (node v1 (node v2 v2)))) v4))) (node (node v5 (node v6 v6)) (node v0 (node (node (node (node v1 (node v2 v2)) (node (node v3 (node v4 v4)) (node v1 (node v2 v2)))) v4) (node (node (node v1 (node v2 v2)) (node (node v3 (node v4 v4)) (node v1 (node v2 v2)))) v4)))))) := by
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
  have e11 := Tr.node.inj eb
  have e12 := Tr.node.inj e11.1
  exact absurd (congrArg sz e12.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _))))))))

theorem ref205 (v0 v1 v2 v3 v4 v5 v6 v7 : Tr) : ¬ c5 (node (node v0 (node (node (node (node v1 (node v2 v2)) (node (node v3 (node v4 v4)) (node v1 (node v2 v2)))) v4) (node (node (node v1 (node v2 v2)) (node (node v3 (node v4 v4)) (node v1 (node v2 v2)))) v4))) (node (node v5 (node v6 v6)) (node v0 (node (node (node (node v1 (node v2 v2)) (node (node v3 (node v4 v4)) (node v1 (node v2 v2)))) v4) (node (node (node v1 (node v2 v2)) (node (node v3 (node v4 v4)) (node v1 (node v2 v2)))) v4))))) (node (node v2 (node v7 v7)) (node (node v0 (node (node (node (node v1 (node v2 v2)) (node (node v3 (node v4 v4)) (node v1 (node v2 v2)))) v4) (node (node (node v1 (node v2 v2)) (node (node v3 (node v4 v4)) (node v1 (node v2 v2)))) v4))) (node (node v5 (node v6 v6)) (node v0 (node (node (node (node v1 (node v2 v2)) (node (node v3 (node v4 v4)) (node v1 (node v2 v2)))) v4) (node (node (node v1 (node v2 v2)) (node (node v3 (node v4 v4)) (node v1 (node v2 v2)))) v4)))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  have e7 := (e5.2).symm
  subst e7
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _))))))))))

theorem ref206 (v0 v1 v2 v3 v4 v5 v6 v7 : Tr) : ¬ c1 (node (node v0 (node (node (node (node v1 (node v2 v2)) (node (node v3 (node v4 v4)) (node v1 (node v2 v2)))) v4) (node (node (node v1 (node v2 v2)) (node (node v3 (node v4 v4)) (node v1 (node v2 v2)))) v4))) (node (node v5 (node v6 v6)) (node v0 (node (node (node (node v1 (node v2 v2)) (node (node v3 (node v4 v4)) (node v1 (node v2 v2)))) v4) (node (node (node v1 (node v2 v2)) (node (node v3 (node v4 v4)) (node v1 (node v2 v2)))) v4))))) (node (node (node v0 (node (node (node (node v1 (node v2 v2)) (node (node v3 (node v4 v4)) (node v1 (node v2 v2)))) v4) (node (node (node v1 (node v2 v2)) (node (node v3 (node v4 v4)) (node v1 (node v2 v2)))) v4))) (node (node v5 (node v6 v6)) (node v0 (node (node (node (node v1 (node v2 v2)) (node (node v3 (node v4 v4)) (node v1 (node v2 v2)))) v4) (node (node (node v1 (node v2 v2)) (node (node v3 (node v4 v4)) (node v1 (node v2 v2)))) v4))))) (node (node v2 (node v7 v7)) (node (node v0 (node (node (node (node v1 (node v2 v2)) (node (node v3 (node v4 v4)) (node v1 (node v2 v2)))) v4) (node (node (node v1 (node v2 v2)) (node (node v3 (node v4 v4)) (node v1 (node v2 v2)))) v4))) (node (node v5 (node v6 v6)) (node v0 (node (node (node (node v1 (node v2 v2)) (node (node v3 (node v4 v4)) (node v1 (node v2 v2)))) v4) (node (node (node v1 (node v2 v2)) (node (node v3 (node v4 v4)) (node v1 (node v2 v2)))) v4))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.2
  have e4 := Tr.node.inj e3.1
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _)))))))))))

theorem ref207 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c3 (node (node v0 (node v1 v1)) (node v2 v2)) (node (node v3 (node (node (node (node (node v0 (node v1 v1)) (node (node v0 (node v1 v1)) (node v0 (node v1 v1)))) v1) v1) (node (node (node (node v0 (node v1 v1)) (node (node v0 (node v1 v1)) (node v0 (node v1 v1)))) v1) v1))) (node (node v4 (node v5 v5)) (node v3 (node (node (node (node (node v0 (node v1 v1)) (node (node v0 (node v1 v1)) (node v0 (node v1 v1)))) v1) v1) (node (node (node (node v0 (node v1 v1)) (node (node v0 (node v1 v1)) (node v0 (node v1 v1)))) v1) v1))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := e4.1
  subst e5
  have e6 := e1.2
  subst e6
  have e7 := Tr.node.inj eb
  have e8 := Tr.node.inj e7.1
  have e9 := (e8.1).symm
  subst e9
  have e10 := Tr.node.inj e8.2
  exact absurd (congrArg sz e10.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _))))))))))

theorem ref208 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c4 (node (node v0 (node v1 v1)) (node v2 v2)) (node (node v3 (node (node (node (node (node v0 (node v1 v1)) (node (node v0 (node v1 v1)) (node v0 (node v1 v1)))) v1) v1) (node (node (node (node v0 (node v1 v1)) (node (node v0 (node v1 v1)) (node v0 (node v1 v1)))) v1) v1))) (node (node v4 (node v5 v5)) (node v3 (node (node (node (node (node v0 (node v1 v1)) (node (node v0 (node v1 v1)) (node v0 (node v1 v1)))) v1) v1) (node (node (node (node v0 (node v1 v1)) (node (node v0 (node v1 v1)) (node v0 (node v1 v1)))) v1) v1))))) := by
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
  have e9 := (e8.1).symm
  subst e9
  have e10 := Tr.node.inj e8.2
  have e11 := (e10.1).symm
  subst e11
  have e12 := Tr.node.inj eb
  have e13 := Tr.node.inj e12.1
  have e14 := (e13.1).symm
  subst e14
  have e15 := Tr.node.inj e13.2
  have e16 := Tr.node.inj e15.1
  exact absurd (congrArg sz e16.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref209 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c5 (node (node v0 (node v1 v1)) (node v2 v2)) (node (node v3 (node (node (node (node (node v0 (node v1 v1)) (node (node v0 (node v1 v1)) (node v0 (node v1 v1)))) v1) v1) (node (node (node (node v0 (node v1 v1)) (node (node v0 (node v1 v1)) (node v0 (node v1 v1)))) v1) v1))) (node (node v4 (node v5 v5)) (node v3 (node (node (node (node (node v0 (node v1 v1)) (node (node v0 (node v1 v1)) (node v0 (node v1 v1)))) v1) v1) (node (node (node (node v0 (node v1 v1)) (node (node v0 (node v1 v1)) (node v0 (node v1 v1)))) v1) v1))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := (e4.1).symm
  subst e5
  have e6 := e1.2
  subst e6
  have e7 := Tr.node.inj eb
  have e8 := Tr.node.inj e7.1
  have e9 := (e8.1).symm
  subst e9
  have e10 := Tr.node.inj e8.2
  exact absurd (congrArg sz e10.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _)))))))))

theorem ref210 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 (node (node v0 (node (node (node (node (node v1 (node v2 v2)) (node (node v1 (node v2 v2)) (node v1 (node v2 v2)))) v2) v2) (node (node (node (node v1 (node v2 v2)) (node (node v1 (node v2 v2)) (node v1 (node v2 v2)))) v2) v2))) (node (node v3 (node v4 v4)) (node v0 (node (node (node (node (node v1 (node v2 v2)) (node (node v1 (node v2 v2)) (node v1 (node v2 v2)))) v2) v2) (node (node (node (node v1 (node v2 v2)) (node (node v1 (node v2 v2)) (node v1 (node v2 v2)))) v2) v2))))) (node (node (node v1 (node v2 v2)) (node v5 v5)) (node (node v0 (node (node (node (node (node v1 (node v2 v2)) (node (node v1 (node v2 v2)) (node v1 (node v2 v2)))) v2) v2) (node (node (node (node v1 (node v2 v2)) (node (node v1 (node v2 v2)) (node v1 (node v2 v2)))) v2) v2))) (node (node v3 (node v4 v4)) (node v0 (node (node (node (node (node v1 (node v2 v2)) (node (node v1 (node v2 v2)) (node v1 (node v2 v2)))) v2) v2) (node (node (node (node v1 (node v2 v2)) (node (node v1 (node v2 v2)) (node v1 (node v2 v2)))) v2) v2)))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := (e4.1).symm
  subst e5
  have e6 := Tr.node.inj e4.2
  exact absurd (congrArg sz e6.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _)))))))

theorem ref211 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 (node (node v0 (node (node (node (node (node v1 (node v2 v2)) (node (node v1 (node v2 v2)) (node v1 (node v2 v2)))) v2) v2) (node (node (node (node v1 (node v2 v2)) (node (node v1 (node v2 v2)) (node v1 (node v2 v2)))) v2) v2))) (node (node v3 (node v4 v4)) (node v0 (node (node (node (node (node v1 (node v2 v2)) (node (node v1 (node v2 v2)) (node v1 (node v2 v2)))) v2) v2) (node (node (node (node v1 (node v2 v2)) (node (node v1 (node v2 v2)) (node v1 (node v2 v2)))) v2) v2))))) (node (node (node v1 (node v2 v2)) (node v5 v5)) (node (node v0 (node (node (node (node (node v1 (node v2 v2)) (node (node v1 (node v2 v2)) (node v1 (node v2 v2)))) v2) v2) (node (node (node (node v1 (node v2 v2)) (node (node v1 (node v2 v2)) (node v1 (node v2 v2)))) v2) v2))) (node (node v3 (node v4 v4)) (node v0 (node (node (node (node (node v1 (node v2 v2)) (node (node v1 (node v2 v2)) (node v1 (node v2 v2)))) v2) v2) (node (node (node (node v1 (node v2 v2)) (node (node v1 (node v2 v2)) (node v1 (node v2 v2)))) v2) v2)))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := (e4.1).symm
  subst e5
  have e6 := Tr.node.inj e4.2
  exact absurd (congrArg sz e6.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _)))))))

theorem ref212 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c3 (node (node v0 (node (node (node (node (node v1 (node v2 v2)) (node (node v1 (node v2 v2)) (node v1 (node v2 v2)))) v2) v2) (node (node (node (node v1 (node v2 v2)) (node (node v1 (node v2 v2)) (node v1 (node v2 v2)))) v2) v2))) (node (node v3 (node v4 v4)) (node v0 (node (node (node (node (node v1 (node v2 v2)) (node (node v1 (node v2 v2)) (node v1 (node v2 v2)))) v2) v2) (node (node (node (node v1 (node v2 v2)) (node (node v1 (node v2 v2)) (node v1 (node v2 v2)))) v2) v2))))) (node (node (node v1 (node v2 v2)) (node v5 v5)) (node (node v0 (node (node (node (node (node v1 (node v2 v2)) (node (node v1 (node v2 v2)) (node v1 (node v2 v2)))) v2) v2) (node (node (node (node v1 (node v2 v2)) (node (node v1 (node v2 v2)) (node v1 (node v2 v2)))) v2) v2))) (node (node v3 (node v4 v4)) (node v0 (node (node (node (node (node v1 (node v2 v2)) (node (node v1 (node v2 v2)) (node v1 (node v2 v2)))) v2) v2) (node (node (node (node v1 (node v2 v2)) (node (node v1 (node v2 v2)) (node v1 (node v2 v2)))) v2) v2)))))) := by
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

theorem ref213 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c4 (node (node v0 (node (node (node (node (node v1 (node v2 v2)) (node (node v1 (node v2 v2)) (node v1 (node v2 v2)))) v2) v2) (node (node (node (node v1 (node v2 v2)) (node (node v1 (node v2 v2)) (node v1 (node v2 v2)))) v2) v2))) (node (node v3 (node v4 v4)) (node v0 (node (node (node (node (node v1 (node v2 v2)) (node (node v1 (node v2 v2)) (node v1 (node v2 v2)))) v2) v2) (node (node (node (node v1 (node v2 v2)) (node (node v1 (node v2 v2)) (node v1 (node v2 v2)))) v2) v2))))) (node (node (node v1 (node v2 v2)) (node v5 v5)) (node (node v0 (node (node (node (node (node v1 (node v2 v2)) (node (node v1 (node v2 v2)) (node v1 (node v2 v2)))) v2) v2) (node (node (node (node v1 (node v2 v2)) (node (node v1 (node v2 v2)) (node v1 (node v2 v2)))) v2) v2))) (node (node v3 (node v4 v4)) (node v0 (node (node (node (node (node v1 (node v2 v2)) (node (node v1 (node v2 v2)) (node v1 (node v2 v2)))) v2) v2) (node (node (node (node v1 (node v2 v2)) (node (node v1 (node v2 v2)) (node v1 (node v2 v2)))) v2) v2)))))) := by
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
  have e11 := Tr.node.inj eb
  have e12 := Tr.node.inj e11.1
  have e13 := Tr.node.inj e12.1
  have e14 := (e13.1).symm
  subst e14
  have e15 := Tr.node.inj e13.2
  exact absurd (congrArg sz e15.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _)))))))

theorem ref214 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c5 (node (node v0 (node (node (node (node (node v1 (node v2 v2)) (node (node v1 (node v2 v2)) (node v1 (node v2 v2)))) v2) v2) (node (node (node (node v1 (node v2 v2)) (node (node v1 (node v2 v2)) (node v1 (node v2 v2)))) v2) v2))) (node (node v3 (node v4 v4)) (node v0 (node (node (node (node (node v1 (node v2 v2)) (node (node v1 (node v2 v2)) (node v1 (node v2 v2)))) v2) v2) (node (node (node (node v1 (node v2 v2)) (node (node v1 (node v2 v2)) (node v1 (node v2 v2)))) v2) v2))))) (node (node (node v1 (node v2 v2)) (node v5 v5)) (node (node v0 (node (node (node (node (node v1 (node v2 v2)) (node (node v1 (node v2 v2)) (node v1 (node v2 v2)))) v2) v2) (node (node (node (node v1 (node v2 v2)) (node (node v1 (node v2 v2)) (node v1 (node v2 v2)))) v2) v2))) (node (node v3 (node v4 v4)) (node v0 (node (node (node (node (node v1 (node v2 v2)) (node (node v1 (node v2 v2)) (node v1 (node v2 v2)))) v2) v2) (node (node (node (node v1 (node v2 v2)) (node (node v1 (node v2 v2)) (node v1 (node v2 v2)))) v2) v2)))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  have e7 := (e5.2).symm
  subst e7
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _))))))))))

theorem ref215 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 (node (node v0 (node (node (node (node (node v1 (node v2 v2)) (node (node v1 (node v2 v2)) (node v1 (node v2 v2)))) v2) v2) (node (node (node (node v1 (node v2 v2)) (node (node v1 (node v2 v2)) (node v1 (node v2 v2)))) v2) v2))) (node (node v3 (node v4 v4)) (node v0 (node (node (node (node (node v1 (node v2 v2)) (node (node v1 (node v2 v2)) (node v1 (node v2 v2)))) v2) v2) (node (node (node (node v1 (node v2 v2)) (node (node v1 (node v2 v2)) (node v1 (node v2 v2)))) v2) v2))))) (node (node (node v0 (node (node (node (node (node v1 (node v2 v2)) (node (node v1 (node v2 v2)) (node v1 (node v2 v2)))) v2) v2) (node (node (node (node v1 (node v2 v2)) (node (node v1 (node v2 v2)) (node v1 (node v2 v2)))) v2) v2))) (node (node v3 (node v4 v4)) (node v0 (node (node (node (node (node v1 (node v2 v2)) (node (node v1 (node v2 v2)) (node v1 (node v2 v2)))) v2) v2) (node (node (node (node v1 (node v2 v2)) (node (node v1 (node v2 v2)) (node v1 (node v2 v2)))) v2) v2))))) (node (node (node v1 (node v2 v2)) (node v5 v5)) (node (node v0 (node (node (node (node (node v1 (node v2 v2)) (node (node v1 (node v2 v2)) (node v1 (node v2 v2)))) v2) v2) (node (node (node (node v1 (node v2 v2)) (node (node v1 (node v2 v2)) (node v1 (node v2 v2)))) v2) v2))) (node (node v3 (node v4 v4)) (node v0 (node (node (node (node (node v1 (node v2 v2)) (node (node v1 (node v2 v2)) (node v1 (node v2 v2)))) v2) v2) (node (node (node (node v1 (node v2 v2)) (node (node v1 (node v2 v2)) (node v1 (node v2 v2)))) v2) v2))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.2
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  have e7 := Tr.node.inj e5.2
  exact absurd (congrArg sz e7.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _))))))))))

theorem ref216 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c3 (node (node v0 v1) (node v2 v2)) (node (node v3 (node v1 v1)) (node (node v4 (node v5 v5)) (node v3 (node v1 v1)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := (e2.1).symm
  subst e3
  have e4 := (e2.2).symm
  subst e4
  have e5 := e1.2
  subst e5
  have e6 := Tr.node.inj eb
  have e7 := Tr.node.inj e6.1
  have e8 := (e7.1).symm
  subst e8
  have e9 := Tr.node.inj e7.2
  have e10 := e9.1
  subst e10
  exact absurd (congrArg sz e6.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _)))))))

theorem ref217 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c4 (node (node v0 v1) (node v2 v2)) (node (node v3 (node v1 v1)) (node (node v4 (node v5 v5)) (node v3 (node v1 v1)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := (e2.2).symm
  subst e4
  have e5 := Tr.node.inj e1.2
  have e6 := (e5.1).symm
  subst e6
  have e7 := Tr.node.inj e5.2
  have e8 := (e7.1).symm
  subst e8
  have e9 := Tr.node.inj e7.2
  have e10 := (e9.1).symm
  subst e10
  have e11 := Tr.node.inj eb
  have e12 := Tr.node.inj e11.1
  have e13 := (e12.1).symm
  subst e13
  have e14 := Tr.node.inj e12.2
  have e15 := Tr.node.inj e14.1
  have e16 := (e15.1).symm
  subst e16
  exact absurd (congrArg sz e15.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref218 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c5 (node (node v0 v1) (node v2 v2)) (node (node v3 (node v1 v1)) (node (node v4 (node v5 v5)) (node v3 (node v1 v1)))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := (e2.1).symm
  subst e3
  have e4 := (e2.2).symm
  subst e4
  have e5 := e1.2
  subst e5
  have e6 := Tr.node.inj eb
  have e7 := Tr.node.inj e6.1
  have e8 := (e7.1).symm
  subst e8
  have e9 := Tr.node.inj e7.2
  exact absurd (congrArg sz e9.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref219 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 (node (node v0 (node v1 v1)) (node (node v2 (node v3 v3)) (node v0 (node v1 v1)))) (node (node (node v4 v1) (node v5 v5)) (node (node v0 (node v1 v1)) (node (node v2 (node v3 v3)) (node v0 (node v1 v1))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := (e4.1).symm
  subst e5
  exact absurd (congrArg sz e4.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref220 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 (node (node v0 (node v1 v1)) (node (node v2 (node v3 v3)) (node v0 (node v1 v1)))) (node (node (node v4 v1) (node v5 v5)) (node (node v0 (node v1 v1)) (node (node v2 (node v3 v3)) (node v0 (node v1 v1))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := (e4.1).symm
  subst e5
  exact absurd (congrArg sz e4.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref221 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c3 (node (node v0 (node v1 v1)) (node (node v2 (node v3 v3)) (node v0 (node v1 v1)))) (node (node (node v4 v1) (node v5 v5)) (node (node v0 (node v1 v1)) (node (node v2 (node v3 v3)) (node v0 (node v1 v1))))) := by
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

theorem ref222 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c4 (node (node v0 (node v1 v1)) (node (node v2 (node v3 v3)) (node v0 (node v1 v1)))) (node (node (node v4 v1) (node v5 v5)) (node (node v0 (node v1 v1)) (node (node v2 (node v3 v3)) (node v0 (node v1 v1))))) := by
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
  have e11 := Tr.node.inj eb
  have e12 := Tr.node.inj e11.1
  have e13 := Tr.node.inj e12.1
  have e14 := (e13.1).symm
  subst e14
  exact absurd (congrArg sz e13.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref223 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c5 (node (node v0 (node v1 v1)) (node (node v2 (node v3 v3)) (node v0 (node v1 v1)))) (node (node (node v4 v1) (node v5 v5)) (node (node v0 (node v1 v1)) (node (node v2 (node v3 v3)) (node v0 (node v1 v1))))) := by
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

theorem ref224 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 (node (node v0 (node v1 v1)) (node (node v2 (node v3 v3)) (node v0 (node v1 v1)))) (node (node (node v0 (node v1 v1)) (node (node v2 (node v3 v3)) (node v0 (node v1 v1)))) (node (node (node v4 v1) (node v5 v5)) (node (node v0 (node v1 v1)) (node (node v2 (node v3 v3)) (node v0 (node v1 v1)))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.2
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  exact absurd (congrArg sz e5.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _))))))

theorem ref225 (v0 v1 v2 : Tr) : ¬ c1 v0 (node v1 (node v2 v2)) := by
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
  exact absurd (congrArg sz e4.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.l _ _)))))

theorem ref226 (v0 v1 v2 : Tr) : ¬ c1 (node v0 (node v1 v1)) (node (node (node (node v2 (node v0 v0)) (node (node v2 (node v0 v0)) (node v2 (node v0 v0)))) (node (node (node v2 (node v0 v0)) (node (node v2 (node v0 v0)) (node v2 (node v0 v0)))) (node (node v2 (node v0 v0)) (node (node v2 (node v0 v0)) (node v2 (node v0 v0)))))) (node v2 (node v0 v0))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  exact absurd (congrArg sz e3.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.l _ _)))))

theorem ref227 (v0 v1 v2 : Tr) : ¬ c2 (node v0 (node v1 v1)) (node (node (node (node v2 (node v0 v0)) (node (node v2 (node v0 v0)) (node v2 (node v0 v0)))) (node (node (node v2 (node v0 v0)) (node (node v2 (node v0 v0)) (node v2 (node v0 v0)))) (node (node v2 (node v0 v0)) (node (node v2 (node v0 v0)) (node v2 (node v0 v0)))))) (node v2 (node v0 v0))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  exact absurd (congrArg sz e3.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.l _ _)))))

theorem ref228 (v0 v1 v2 : Tr) : ¬ c3 (node v0 (node v1 v1)) (node (node (node (node v2 (node v0 v0)) (node (node v2 (node v0 v0)) (node v2 (node v0 v0)))) (node (node (node v2 (node v0 v0)) (node (node v2 (node v0 v0)) (node v2 (node v0 v0)))) (node (node v2 (node v0 v0)) (node (node v2 (node v0 v0)) (node v2 (node v0 v0)))))) (node v2 (node v0 v0))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := e1.2
  subst e3
  have e4 := Tr.node.inj eb
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := Tr.node.inj e6.1
  have e8 := (e7.1).symm
  subst e8
  have e9 := Tr.node.inj e7.2
  exact absurd (congrArg sz e9.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.l _ _)))))

theorem ref229 (v0 v1 v2 : Tr) : ¬ c4 (node v0 (node v1 v1)) (node (node (node (node v2 (node v0 v0)) (node (node v2 (node v0 v0)) (node v2 (node v0 v0)))) (node (node (node v2 (node v0 v0)) (node (node v2 (node v0 v0)) (node v2 (node v0 v0)))) (node (node v2 (node v0 v0)) (node (node v2 (node v0 v0)) (node v2 (node v0 v0)))))) (node v2 (node v0 v0))) := by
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
  have e10 := Tr.node.inj e9.1
  have e11 := Tr.node.inj e10.1
  exact absurd (congrArg sz e11.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.l _ _)))))

theorem ref230 (v0 v1 v2 : Tr) : ¬ c5 (node v0 (node v1 v1)) (node (node (node (node v2 (node v0 v0)) (node (node v2 (node v0 v0)) (node v2 (node v0 v0)))) (node (node (node v2 (node v0 v0)) (node (node v2 (node v0 v0)) (node v2 (node v0 v0)))) (node (node v2 (node v0 v0)) (node (node v2 (node v0 v0)) (node v2 (node v0 v0)))))) (node v2 (node v0 v0))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := e1.2
  subst e3
  have e4 := Tr.node.inj eb
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := Tr.node.inj e6.1
  have e8 := e7.1
  subst e8
  have e9 := Tr.node.inj e7.2
  have e10 := Tr.node.inj e9.1
  exact absurd (congrArg sz e10.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.l _ _)))))

theorem ref231 (v0 v1 v2 : Tr) : ¬ c1 (node (node (node (node v0 (node v1 v1)) (node (node v0 (node v1 v1)) (node v0 (node v1 v1)))) (node (node (node v0 (node v1 v1)) (node (node v0 (node v1 v1)) (node v0 (node v1 v1)))) (node (node v0 (node v1 v1)) (node (node v0 (node v1 v1)) (node v0 (node v1 v1)))))) (node v0 (node v1 v1))) (node (node v1 (node v2 v2)) (node (node (node (node v0 (node v1 v1)) (node (node v0 (node v1 v1)) (node v0 (node v1 v1)))) (node (node (node v0 (node v1 v1)) (node (node v0 (node v1 v1)) (node v0 (node v1 v1)))) (node (node v0 (node v1 v1)) (node (node v0 (node v1 v1)) (node v0 (node v1 v1)))))) (node v0 (node v1 v1)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _))))))

theorem ref232 (v0 v1 v2 : Tr) : ¬ c2 (node (node (node (node v0 (node v1 v1)) (node (node v0 (node v1 v1)) (node v0 (node v1 v1)))) (node (node (node v0 (node v1 v1)) (node (node v0 (node v1 v1)) (node v0 (node v1 v1)))) (node (node v0 (node v1 v1)) (node (node v0 (node v1 v1)) (node v0 (node v1 v1)))))) (node v0 (node v1 v1))) (node (node v1 (node v2 v2)) (node (node (node (node v0 (node v1 v1)) (node (node v0 (node v1 v1)) (node v0 (node v1 v1)))) (node (node (node v0 (node v1 v1)) (node (node v0 (node v1 v1)) (node v0 (node v1 v1)))) (node (node v0 (node v1 v1)) (node (node v0 (node v1 v1)) (node v0 (node v1 v1)))))) (node v0 (node v1 v1)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _))))))

theorem ref233 (v0 v1 v2 : Tr) : ¬ c3 (node (node (node (node v0 (node v1 v1)) (node (node v0 (node v1 v1)) (node v0 (node v1 v1)))) (node (node (node v0 (node v1 v1)) (node (node v0 (node v1 v1)) (node v0 (node v1 v1)))) (node (node v0 (node v1 v1)) (node (node v0 (node v1 v1)) (node v0 (node v1 v1)))))) (node v0 (node v1 v1))) (node (node v1 (node v2 v2)) (node (node (node (node v0 (node v1 v1)) (node (node v0 (node v1 v1)) (node v0 (node v1 v1)))) (node (node (node v0 (node v1 v1)) (node (node v0 (node v1 v1)) (node v0 (node v1 v1)))) (node (node v0 (node v1 v1)) (node (node v0 (node v1 v1)) (node v0 (node v1 v1)))))) (node v0 (node v1 v1)))) := by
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
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref234 (v0 v1 v2 : Tr) : ¬ c4 (node (node (node (node v0 (node v1 v1)) (node (node v0 (node v1 v1)) (node v0 (node v1 v1)))) (node (node (node v0 (node v1 v1)) (node (node v0 (node v1 v1)) (node v0 (node v1 v1)))) (node (node v0 (node v1 v1)) (node (node v0 (node v1 v1)) (node v0 (node v1 v1)))))) (node v0 (node v1 v1))) (node (node v1 (node v2 v2)) (node (node (node (node v0 (node v1 v1)) (node (node v0 (node v1 v1)) (node v0 (node v1 v1)))) (node (node (node v0 (node v1 v1)) (node (node v0 (node v1 v1)) (node v0 (node v1 v1)))) (node (node v0 (node v1 v1)) (node (node v0 (node v1 v1)) (node v0 (node v1 v1)))))) (node v0 (node v1 v1)))) := by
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
  exact absurd (congrArg sz e8.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.l _ _)))))

theorem ref235 (v0 v1 v2 : Tr) : ¬ c5 (node (node (node (node v0 (node v1 v1)) (node (node v0 (node v1 v1)) (node v0 (node v1 v1)))) (node (node (node v0 (node v1 v1)) (node (node v0 (node v1 v1)) (node v0 (node v1 v1)))) (node (node v0 (node v1 v1)) (node (node v0 (node v1 v1)) (node v0 (node v1 v1)))))) (node v0 (node v1 v1))) (node (node v1 (node v2 v2)) (node (node (node (node v0 (node v1 v1)) (node (node v0 (node v1 v1)) (node v0 (node v1 v1)))) (node (node (node v0 (node v1 v1)) (node (node v0 (node v1 v1)) (node v0 (node v1 v1)))) (node (node v0 (node v1 v1)) (node (node v0 (node v1 v1)) (node v0 (node v1 v1)))))) (node v0 (node v1 v1)))) := by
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
  have e7 := Tr.node.inj eb
  have e8 := Tr.node.inj e7.1
  exact absurd (congrArg sz e8.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _))))))

theorem ref236 (v0 v1 v2 : Tr) : ¬ c1 (node (node (node (node v0 (node v1 v1)) (node (node v0 (node v1 v1)) (node v0 (node v1 v1)))) (node (node (node v0 (node v1 v1)) (node (node v0 (node v1 v1)) (node v0 (node v1 v1)))) (node (node v0 (node v1 v1)) (node (node v0 (node v1 v1)) (node v0 (node v1 v1)))))) (node v0 (node v1 v1))) (node (node (node (node (node v0 (node v1 v1)) (node (node v0 (node v1 v1)) (node v0 (node v1 v1)))) (node (node (node v0 (node v1 v1)) (node (node v0 (node v1 v1)) (node v0 (node v1 v1)))) (node (node v0 (node v1 v1)) (node (node v0 (node v1 v1)) (node v0 (node v1 v1)))))) (node v0 (node v1 v1))) (node (node v1 (node v2 v2)) (node (node (node (node v0 (node v1 v1)) (node (node v0 (node v1 v1)) (node v0 (node v1 v1)))) (node (node (node v0 (node v1 v1)) (node (node v0 (node v1 v1)) (node v0 (node v1 v1)))) (node (node v0 (node v1 v1)) (node (node v0 (node v1 v1)) (node v0 (node v1 v1)))))) (node v0 (node v1 v1))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.2
  have e4 := Tr.node.inj e3.1
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _)))))))))

theorem ref237 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node v0 (node v1 v1)) (node (node (node (node (node (node (node v2 (node v3 v3)) (node (node v4 v4) (node v4 v4))) (node v0 v0)) v3) (node v4 v4)) (node (node (node (node (node (node v2 (node v3 v3)) (node (node v4 v4) (node v4 v4))) (node v0 v0)) v3) (node v4 v4)) (node (node (node (node (node v2 (node v3 v3)) (node (node v4 v4) (node v4 v4))) (node v0 v0)) v3) (node v4 v4)))) v4) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  exact absurd (congrArg sz e3.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _))))))

theorem ref238 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node v0 (node v1 v1)) (node (node (node (node (node (node (node v2 (node v3 v3)) (node (node v4 v4) (node v4 v4))) (node v0 v0)) v3) (node v4 v4)) (node (node (node (node (node (node v2 (node v3 v3)) (node (node v4 v4) (node v4 v4))) (node v0 v0)) v3) (node v4 v4)) (node (node (node (node (node v2 (node v3 v3)) (node (node v4 v4) (node v4 v4))) (node v0 v0)) v3) (node v4 v4)))) v4) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  exact absurd (congrArg sz e3.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _))))))

theorem ref239 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node v0 (node v1 v1)) (node (node (node (node (node (node (node v2 (node v3 v3)) (node (node v4 v4) (node v4 v4))) (node v0 v0)) v3) (node v4 v4)) (node (node (node (node (node (node v2 (node v3 v3)) (node (node v4 v4) (node v4 v4))) (node v0 v0)) v3) (node v4 v4)) (node (node (node (node (node v2 (node v3 v3)) (node (node v4 v4) (node v4 v4))) (node v0 v0)) v3) (node v4 v4)))) v4) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := e1.2
  subst e3
  have e4 := Tr.node.inj eb
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := Tr.node.inj e6.1
  have e8 := Tr.node.inj e7.1
  have e9 := e8.1
  subst e9
  have e10 := Tr.node.inj e8.2
  have e11 := Tr.node.inj e10.1
  exact absurd (congrArg sz e11.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref240 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node v0 (node v1 v1)) (node (node (node (node (node (node (node v2 (node v3 v3)) (node (node v4 v4) (node v4 v4))) (node v0 v0)) v3) (node v4 v4)) (node (node (node (node (node (node v2 (node v3 v3)) (node (node v4 v4) (node v4 v4))) (node v0 v0)) v3) (node v4 v4)) (node (node (node (node (node v2 (node v3 v3)) (node (node v4 v4) (node v4 v4))) (node v0 v0)) v3) (node v4 v4)))) v4) := by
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
  have e10 := Tr.node.inj e9.1
  have e11 := Tr.node.inj e10.1
  exact absurd (congrArg sz e11.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref241 (v0 v1 v2 v3 v4 : Tr) : ¬ c5 (node v0 (node v1 v1)) (node (node (node (node (node (node (node v2 (node v3 v3)) (node (node v4 v4) (node v4 v4))) (node v0 v0)) v3) (node v4 v4)) (node (node (node (node (node (node v2 (node v3 v3)) (node (node v4 v4) (node v4 v4))) (node v0 v0)) v3) (node v4 v4)) (node (node (node (node (node v2 (node v3 v3)) (node (node v4 v4) (node v4 v4))) (node v0 v0)) v3) (node v4 v4)))) v4) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := e1.2
  subst e3
  have e4 := Tr.node.inj eb
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := Tr.node.inj e6.1
  exact absurd (congrArg sz e7.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref242 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node (node (node (node (node (node (node v0 (node v1 v1)) (node (node v2 v2) (node v2 v2))) (node v3 v3)) v1) (node v2 v2)) (node (node (node (node (node (node v0 (node v1 v1)) (node (node v2 v2) (node v2 v2))) (node v3 v3)) v1) (node v2 v2)) (node (node (node (node (node v0 (node v1 v1)) (node (node v2 v2) (node v2 v2))) (node v3 v3)) v1) (node v2 v2)))) v2) (node (node v3 (node v4 v4)) (node (node (node (node (node (node (node v0 (node v1 v1)) (node (node v2 v2) (node v2 v2))) (node v3 v3)) v1) (node v2 v2)) (node (node (node (node (node (node v0 (node v1 v1)) (node (node v2 v2) (node v2 v2))) (node v3 v3)) v1) (node v2 v2)) (node (node (node (node (node v0 (node v1 v1)) (node (node v2 v2) (node v2 v2))) (node v3 v3)) v1) (node v2 v2)))) v2)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _)))))))

theorem ref243 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node (node (node (node (node (node (node v0 (node v1 v1)) (node (node v2 v2) (node v2 v2))) (node v3 v3)) v1) (node v2 v2)) (node (node (node (node (node (node v0 (node v1 v1)) (node (node v2 v2) (node v2 v2))) (node v3 v3)) v1) (node v2 v2)) (node (node (node (node (node v0 (node v1 v1)) (node (node v2 v2) (node v2 v2))) (node v3 v3)) v1) (node v2 v2)))) v2) (node (node v3 (node v4 v4)) (node (node (node (node (node (node (node v0 (node v1 v1)) (node (node v2 v2) (node v2 v2))) (node v3 v3)) v1) (node v2 v2)) (node (node (node (node (node (node v0 (node v1 v1)) (node (node v2 v2) (node v2 v2))) (node v3 v3)) v1) (node v2 v2)) (node (node (node (node (node v0 (node v1 v1)) (node (node v2 v2) (node v2 v2))) (node v3 v3)) v1) (node v2 v2)))) v2)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _)))))))

theorem ref244 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node (node (node (node (node (node (node v0 (node v1 v1)) (node (node v2 v2) (node v2 v2))) (node v3 v3)) v1) (node v2 v2)) (node (node (node (node (node (node v0 (node v1 v1)) (node (node v2 v2) (node v2 v2))) (node v3 v3)) v1) (node v2 v2)) (node (node (node (node (node v0 (node v1 v1)) (node (node v2 v2) (node v2 v2))) (node v3 v3)) v1) (node v2 v2)))) v2) (node (node v3 (node v4 v4)) (node (node (node (node (node (node (node v0 (node v1 v1)) (node (node v2 v2) (node v2 v2))) (node v3 v3)) v1) (node v2 v2)) (node (node (node (node (node (node v0 (node v1 v1)) (node (node v2 v2) (node v2 v2))) (node v3 v3)) v1) (node v2 v2)) (node (node (node (node (node v0 (node v1 v1)) (node (node v2 v2) (node v2 v2))) (node v3 v3)) v1) (node v2 v2)))) v2)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := e4.1
  subst e5
  have e6 := (e4.2).symm
  subst e6
  have e7 := Tr.node.inj e3.2
  have e8 := e7.1
  subst e8
  have e9 := Tr.node.inj e2.2
  have e10 := e9.1
  subst e10
  have e11 := e1.2
  subst e11
  have e12 := Tr.node.inj eb
  have e13 := Tr.node.inj e12.1
  exact absurd (congrArg sz e13.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _)))))))

theorem ref245 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node (node (node (node (node (node (node v0 (node v1 v1)) (node (node v2 v2) (node v2 v2))) (node v3 v3)) v1) (node v2 v2)) (node (node (node (node (node (node v0 (node v1 v1)) (node (node v2 v2) (node v2 v2))) (node v3 v3)) v1) (node v2 v2)) (node (node (node (node (node v0 (node v1 v1)) (node (node v2 v2) (node v2 v2))) (node v3 v3)) v1) (node v2 v2)))) v2) (node (node v3 (node v4 v4)) (node (node (node (node (node (node (node v0 (node v1 v1)) (node (node v2 v2) (node v2 v2))) (node v3 v3)) v1) (node v2 v2)) (node (node (node (node (node (node v0 (node v1 v1)) (node (node v2 v2) (node v2 v2))) (node v3 v3)) v1) (node v2 v2)) (node (node (node (node (node v0 (node v1 v1)) (node (node v2 v2) (node v2 v2))) (node v3 v3)) v1) (node v2 v2)))) v2)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := e4.1
  subst e5
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _))))))))))

theorem ref246 (v0 v1 v2 v3 v4 : Tr) : ¬ c5 (node (node (node (node (node (node (node v0 (node v1 v1)) (node (node v2 v2) (node v2 v2))) (node v3 v3)) v1) (node v2 v2)) (node (node (node (node (node (node v0 (node v1 v1)) (node (node v2 v2) (node v2 v2))) (node v3 v3)) v1) (node v2 v2)) (node (node (node (node (node v0 (node v1 v1)) (node (node v2 v2) (node v2 v2))) (node v3 v3)) v1) (node v2 v2)))) v2) (node (node v3 (node v4 v4)) (node (node (node (node (node (node (node v0 (node v1 v1)) (node (node v2 v2) (node v2 v2))) (node v3 v3)) v1) (node v2 v2)) (node (node (node (node (node (node v0 (node v1 v1)) (node (node v2 v2) (node v2 v2))) (node v3 v3)) v1) (node v2 v2)) (node (node (node (node (node v0 (node v1 v1)) (node (node v2 v2) (node v2 v2))) (node v3 v3)) v1) (node v2 v2)))) v2)) := by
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
  have e7 := Tr.node.inj eb
  have e8 := Tr.node.inj e7.1
  exact absurd (congrArg sz e8.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _)))))))

theorem ref247 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node (node (node (node (node (node (node v0 (node v1 v1)) (node (node v2 v2) (node v2 v2))) (node v3 v3)) v1) (node v2 v2)) (node (node (node (node (node (node v0 (node v1 v1)) (node (node v2 v2) (node v2 v2))) (node v3 v3)) v1) (node v2 v2)) (node (node (node (node (node v0 (node v1 v1)) (node (node v2 v2) (node v2 v2))) (node v3 v3)) v1) (node v2 v2)))) v2) (node (node (node (node (node (node (node (node v0 (node v1 v1)) (node (node v2 v2) (node v2 v2))) (node v3 v3)) v1) (node v2 v2)) (node (node (node (node (node (node v0 (node v1 v1)) (node (node v2 v2) (node v2 v2))) (node v3 v3)) v1) (node v2 v2)) (node (node (node (node (node v0 (node v1 v1)) (node (node v2 v2) (node v2 v2))) (node v3 v3)) v1) (node v2 v2)))) v2) (node (node v3 (node v4 v4)) (node (node (node (node (node (node (node v0 (node v1 v1)) (node (node v2 v2) (node v2 v2))) (node v3 v3)) v1) (node v2 v2)) (node (node (node (node (node (node v0 (node v1 v1)) (node (node v2 v2) (node v2 v2))) (node v3 v3)) v1) (node v2 v2)) (node (node (node (node (node v0 (node v1 v1)) (node (node v2 v2) (node v2 v2))) (node v3 v3)) v1) (node v2 v2)))) v2))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.2
  have e4 := Tr.node.inj e3.1
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _))))))))))

theorem ref248 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node v0 (node v1 v1)) (node (node (node (node (node v2 (node v0 v0)) (node (node v3 (node (node v4 v4) (node v4 v4))) (node v2 (node v0 v0)))) (node v4 v4)) (node (node (node (node v2 (node v0 v0)) (node (node v3 (node (node v4 v4) (node v4 v4))) (node v2 (node v0 v0)))) (node v4 v4)) (node (node (node v2 (node v0 v0)) (node (node v3 (node (node v4 v4) (node v4 v4))) (node v2 (node v0 v0)))) (node v4 v4)))) v4) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  exact absurd (congrArg sz e3.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _))))))

theorem ref249 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node v0 (node v1 v1)) (node (node (node (node (node v2 (node v0 v0)) (node (node v3 (node (node v4 v4) (node v4 v4))) (node v2 (node v0 v0)))) (node v4 v4)) (node (node (node (node v2 (node v0 v0)) (node (node v3 (node (node v4 v4) (node v4 v4))) (node v2 (node v0 v0)))) (node v4 v4)) (node (node (node v2 (node v0 v0)) (node (node v3 (node (node v4 v4) (node v4 v4))) (node v2 (node v0 v0)))) (node v4 v4)))) v4) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  exact absurd (congrArg sz e3.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _))))))

theorem ref250 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node v0 (node v1 v1)) (node (node (node (node (node v2 (node v0 v0)) (node (node v3 (node (node v4 v4) (node v4 v4))) (node v2 (node v0 v0)))) (node v4 v4)) (node (node (node (node v2 (node v0 v0)) (node (node v3 (node (node v4 v4) (node v4 v4))) (node v2 (node v0 v0)))) (node v4 v4)) (node (node (node v2 (node v0 v0)) (node (node v3 (node (node v4 v4) (node v4 v4))) (node v2 (node v0 v0)))) (node v4 v4)))) v4) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := e1.2
  subst e3
  have e4 := Tr.node.inj eb
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := Tr.node.inj e6.1
  have e8 := Tr.node.inj e7.1
  have e9 := e8.1
  subst e9
  have e10 := Tr.node.inj e8.2
  have e11 := Tr.node.inj e10.1
  exact absurd (congrArg sz e11.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref251 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node v0 (node v1 v1)) (node (node (node (node (node v2 (node v0 v0)) (node (node v3 (node (node v4 v4) (node v4 v4))) (node v2 (node v0 v0)))) (node v4 v4)) (node (node (node (node v2 (node v0 v0)) (node (node v3 (node (node v4 v4) (node v4 v4))) (node v2 (node v0 v0)))) (node v4 v4)) (node (node (node v2 (node v0 v0)) (node (node v3 (node (node v4 v4) (node v4 v4))) (node v2 (node v0 v0)))) (node v4 v4)))) v4) := by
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
  have e10 := Tr.node.inj e9.1
  have e11 := Tr.node.inj e10.1
  exact absurd (congrArg sz e11.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref252 (v0 v1 v2 v3 v4 : Tr) : ¬ c5 (node v0 (node v1 v1)) (node (node (node (node (node v2 (node v0 v0)) (node (node v3 (node (node v4 v4) (node v4 v4))) (node v2 (node v0 v0)))) (node v4 v4)) (node (node (node (node v2 (node v0 v0)) (node (node v3 (node (node v4 v4) (node v4 v4))) (node v2 (node v0 v0)))) (node v4 v4)) (node (node (node v2 (node v0 v0)) (node (node v3 (node (node v4 v4) (node v4 v4))) (node v2 (node v0 v0)))) (node v4 v4)))) v4) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := e1.2
  subst e3
  have e4 := Tr.node.inj eb
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := Tr.node.inj e6.1
  exact absurd (congrArg sz e7.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref253 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node (node (node (node (node v0 (node v1 v1)) (node (node v2 (node (node v3 v3) (node v3 v3))) (node v0 (node v1 v1)))) (node v3 v3)) (node (node (node (node v0 (node v1 v1)) (node (node v2 (node (node v3 v3) (node v3 v3))) (node v0 (node v1 v1)))) (node v3 v3)) (node (node (node v0 (node v1 v1)) (node (node v2 (node (node v3 v3) (node v3 v3))) (node v0 (node v1 v1)))) (node v3 v3)))) v3) (node (node v1 (node v4 v4)) (node (node (node (node (node v0 (node v1 v1)) (node (node v2 (node (node v3 v3) (node v3 v3))) (node v0 (node v1 v1)))) (node v3 v3)) (node (node (node (node v0 (node v1 v1)) (node (node v2 (node (node v3 v3) (node v3 v3))) (node v0 (node v1 v1)))) (node v3 v3)) (node (node (node v0 (node v1 v1)) (node (node v2 (node (node v3 v3) (node v3 v3))) (node v0 (node v1 v1)))) (node v3 v3)))) v3)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _)))))))

theorem ref254 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node (node (node (node (node v0 (node v1 v1)) (node (node v2 (node (node v3 v3) (node v3 v3))) (node v0 (node v1 v1)))) (node v3 v3)) (node (node (node (node v0 (node v1 v1)) (node (node v2 (node (node v3 v3) (node v3 v3))) (node v0 (node v1 v1)))) (node v3 v3)) (node (node (node v0 (node v1 v1)) (node (node v2 (node (node v3 v3) (node v3 v3))) (node v0 (node v1 v1)))) (node v3 v3)))) v3) (node (node v1 (node v4 v4)) (node (node (node (node (node v0 (node v1 v1)) (node (node v2 (node (node v3 v3) (node v3 v3))) (node v0 (node v1 v1)))) (node v3 v3)) (node (node (node (node v0 (node v1 v1)) (node (node v2 (node (node v3 v3) (node v3 v3))) (node v0 (node v1 v1)))) (node v3 v3)) (node (node (node v0 (node v1 v1)) (node (node v2 (node (node v3 v3) (node v3 v3))) (node v0 (node v1 v1)))) (node v3 v3)))) v3)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _)))))))

theorem ref255 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node (node (node (node (node v0 (node v1 v1)) (node (node v2 (node (node v3 v3) (node v3 v3))) (node v0 (node v1 v1)))) (node v3 v3)) (node (node (node (node v0 (node v1 v1)) (node (node v2 (node (node v3 v3) (node v3 v3))) (node v0 (node v1 v1)))) (node v3 v3)) (node (node (node v0 (node v1 v1)) (node (node v2 (node (node v3 v3) (node v3 v3))) (node v0 (node v1 v1)))) (node v3 v3)))) v3) (node (node v1 (node v4 v4)) (node (node (node (node (node v0 (node v1 v1)) (node (node v2 (node (node v3 v3) (node v3 v3))) (node v0 (node v1 v1)))) (node v3 v3)) (node (node (node (node v0 (node v1 v1)) (node (node v2 (node (node v3 v3) (node v3 v3))) (node v0 (node v1 v1)))) (node v3 v3)) (node (node (node v0 (node v1 v1)) (node (node v2 (node (node v3 v3) (node v3 v3))) (node v0 (node v1 v1)))) (node v3 v3)))) v3)) := by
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
  have e8 := Tr.node.inj e6.2
  have e9 := e8.1
  subst e9
  have e10 := Tr.node.inj e8.2
  have e11 := (e10.1).symm
  subst e11
  have e12 := Tr.node.inj e3.2
  have e13 := e12.1
  subst e13
  have e14 := Tr.node.inj e2.2
  have e15 := e14.1
  subst e15
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.l _ _)))))

theorem ref256 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node (node (node (node (node v0 (node v1 v1)) (node (node v2 (node (node v3 v3) (node v3 v3))) (node v0 (node v1 v1)))) (node v3 v3)) (node (node (node (node v0 (node v1 v1)) (node (node v2 (node (node v3 v3) (node v3 v3))) (node v0 (node v1 v1)))) (node v3 v3)) (node (node (node v0 (node v1 v1)) (node (node v2 (node (node v3 v3) (node v3 v3))) (node v0 (node v1 v1)))) (node v3 v3)))) v3) (node (node v1 (node v4 v4)) (node (node (node (node (node v0 (node v1 v1)) (node (node v2 (node (node v3 v3) (node v3 v3))) (node v0 (node v1 v1)))) (node v3 v3)) (node (node (node (node v0 (node v1 v1)) (node (node v2 (node (node v3 v3) (node v3 v3))) (node v0 (node v1 v1)))) (node v3 v3)) (node (node (node v0 (node v1 v1)) (node (node v2 (node (node v3 v3) (node v3 v3))) (node v0 (node v1 v1)))) (node v3 v3)))) v3)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := e4.1
  subst e5
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _))))))))))

theorem ref257 (v0 v1 v2 v3 v4 : Tr) : ¬ c5 (node (node (node (node (node v0 (node v1 v1)) (node (node v2 (node (node v3 v3) (node v3 v3))) (node v0 (node v1 v1)))) (node v3 v3)) (node (node (node (node v0 (node v1 v1)) (node (node v2 (node (node v3 v3) (node v3 v3))) (node v0 (node v1 v1)))) (node v3 v3)) (node (node (node v0 (node v1 v1)) (node (node v2 (node (node v3 v3) (node v3 v3))) (node v0 (node v1 v1)))) (node v3 v3)))) v3) (node (node v1 (node v4 v4)) (node (node (node (node (node v0 (node v1 v1)) (node (node v2 (node (node v3 v3) (node v3 v3))) (node v0 (node v1 v1)))) (node v3 v3)) (node (node (node (node v0 (node v1 v1)) (node (node v2 (node (node v3 v3) (node v3 v3))) (node v0 (node v1 v1)))) (node v3 v3)) (node (node (node v0 (node v1 v1)) (node (node v2 (node (node v3 v3) (node v3 v3))) (node v0 (node v1 v1)))) (node v3 v3)))) v3)) := by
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
  have e7 := Tr.node.inj eb
  have e8 := Tr.node.inj e7.1
  exact absurd (congrArg sz e8.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _)))))))

theorem ref258 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node (node (node (node (node v0 (node v1 v1)) (node (node v2 (node (node v3 v3) (node v3 v3))) (node v0 (node v1 v1)))) (node v3 v3)) (node (node (node (node v0 (node v1 v1)) (node (node v2 (node (node v3 v3) (node v3 v3))) (node v0 (node v1 v1)))) (node v3 v3)) (node (node (node v0 (node v1 v1)) (node (node v2 (node (node v3 v3) (node v3 v3))) (node v0 (node v1 v1)))) (node v3 v3)))) v3) (node (node (node (node (node (node v0 (node v1 v1)) (node (node v2 (node (node v3 v3) (node v3 v3))) (node v0 (node v1 v1)))) (node v3 v3)) (node (node (node (node v0 (node v1 v1)) (node (node v2 (node (node v3 v3) (node v3 v3))) (node v0 (node v1 v1)))) (node v3 v3)) (node (node (node v0 (node v1 v1)) (node (node v2 (node (node v3 v3) (node v3 v3))) (node v0 (node v1 v1)))) (node v3 v3)))) v3) (node (node v1 (node v4 v4)) (node (node (node (node (node v0 (node v1 v1)) (node (node v2 (node (node v3 v3) (node v3 v3))) (node v0 (node v1 v1)))) (node v3 v3)) (node (node (node (node v0 (node v1 v1)) (node (node v2 (node (node v3 v3) (node v3 v3))) (node v0 (node v1 v1)))) (node v3 v3)) (node (node (node v0 (node v1 v1)) (node (node v2 (node (node v3 v3) (node v3 v3))) (node v0 (node v1 v1)))) (node v3 v3)))) v3))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.2
  have e4 := Tr.node.inj e3.1
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _))))))))))

theorem ref259 (v0 v1 v2 : Tr) (hn : ¬ c3 (node (node (node v1 (node v2 v2)) (node (node v1 (node v2 v2)) (node v1 (node v2 v2)))) v2) (node (node (node (node v1 (node v2 v2)) (node (node v1 (node v2 v2)) (node v1 (node v2 v2)))) v2) v2)) : ¬ c5 v0 (node v1 (node v2 v2)) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c5_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := e2.2
  subst e4
  exact hn (c3_intro (node (node p1501 (node (node v2 v2) (node v2 v2))) (node (node p1501 (node (node v2 v2) (node v2 v2))) (node p1501 (node (node v2 v2) (node v2 v2))))) v2 v2 (node (node (node (node p1501 (node (node v2 v2) (node v2 v2))) (node (node p1501 (node (node v2 v2) (node v2 v2))) (node p1501 (node (node v2 v2) (node v2 v2))))) (node v2 v2)) (node v2 v2)))

theorem ref260 (v0 v1 v2 v3 : Tr) : ¬ c1 (node v0 (node v1 (node v2 v2))) (node v3 v3) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref261 (v0 v1 v2 v3 : Tr) : ¬ c2 (node v0 (node v1 (node v2 v2))) (node v3 v3) := by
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
  have e9 := (e8.1).symm
  subst e9
  have e10 := Tr.node.inj e8.2
  exact absurd (congrArg sz e10.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref262 (v0 v1 v2 v3 : Tr) : ¬ c3 (node v0 (node v1 (node v2 v2))) (node v3 v3) := by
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

theorem ref263 (v0 v1 v2 v3 : Tr) : ¬ c4 (node v0 (node v1 (node v2 v2))) (node v3 v3) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := (e3.1).symm
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := e5.1
  subst e6
  have e7 := (e5.2).symm
  subst e7
  have e8 := Tr.node.inj eb
  have e9 := (e8.1).symm
  subst e9
  exact absurd (congrArg sz e8.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tr (Psub.l _ _))))))

theorem ref264 (v0 v1 v2 v3 : Tr) : ¬ c5 (node v0 (node v1 (node v2 v2))) (node v3 v3) := by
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

theorem ref265 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node v0 (node v1 (node v2 v2))) (node v3 v3)) (node (node (node v1 (node v2 v2)) (node (node v1 (node v2 v2)) (node v1 (node v2 v2)))) v2) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := (e4.1).symm
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := (e6.1).symm
  subst e7
  exact absurd (congrArg sz e6.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref266 (v0 v1 v2 v3 : Tr) : ¬ c2 (node (node v0 (node v1 (node v2 v2))) (node v3 v3)) (node (node (node v1 (node v2 v2)) (node (node v1 (node v2 v2)) (node v1 (node v2 v2)))) v2) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := (e4.1).symm
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := (e6.1).symm
  subst e7
  exact absurd (congrArg sz e6.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref267 (v0 v1 v2 v3 : Tr) : ¬ c3 (node (node v0 (node v1 (node v2 v2))) (node v3 v3)) (node (node (node v1 (node v2 v2)) (node (node v1 (node v2 v2)) (node v1 (node v2 v2)))) v2) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := e4.1
  subst e5
  have e6 := e4.2
  subst e6
  have e7 := e1.2
  subst e7
  have e8 := Tr.node.inj eb
  have e9 := Tr.node.inj e8.1
  have e10 := Tr.node.inj e9.1
  have e11 := Tr.node.inj e10.1
  have e12 := (e11.1).symm
  subst e12
  have e13 := Tr.node.inj e11.2
  have e14 := e13.1
  subst e14
  have e15 := e13.2
  subst e15
  have e16 := Tr.node.inj e10.2
  have e17 := Tr.node.inj e16.1
  have e18 := Tr.node.inj e17.1
  have e19 := Tr.node.inj e18.1
  exact absurd (congrArg sz e19.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref268 (v0 v1 v2 v3 : Tr) : ¬ c4 (node (node v0 (node v1 (node v2 v2))) (node v3 v3)) (node (node (node v1 (node v2 v2)) (node (node v1 (node v2 v2)) (node v1 (node v2 v2)))) v2) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := e4.1
  subst e5
  have e6 := e4.2
  subst e6
  have e7 := Tr.node.inj e1.2
  have e8 := (e7.1).symm
  subst e8
  have e9 := Tr.node.inj e7.2
  have e10 := (e9.1).symm
  subst e10
  have e11 := Tr.node.inj e9.2
  have e12 := (e11.1).symm
  subst e12
  have e13 := Tr.node.inj eb
  have e14 := Tr.node.inj e13.1
  have e15 := Tr.node.inj e14.1
  have e16 := e15.1
  subst e16
  have e17 := Tr.node.inj e15.2
  exact absurd (congrArg sz e17.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref269 (v0 v1 v2 v3 : Tr) : ¬ c5 (node (node v0 (node v1 (node v2 v2))) (node v3 v3)) (node (node (node v1 (node v2 v2)) (node (node v1 (node v2 v2)) (node v1 (node v2 v2)))) v2) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := (e4.1).symm
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := e6.1
  subst e7
  have e8 := (e6.2).symm
  subst e8
  have e9 := e1.2
  subst e9
  have e10 := Tr.node.inj eb
  have e11 := Tr.node.inj e10.1
  have e12 := Tr.node.inj e11.1
  have e13 := Tr.node.inj e12.2
  have e14 := Tr.node.inj e13.1
  have e15 := Tr.node.inj e14.1
  exact absurd (congrArg sz e15.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref270 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node (node v0 (node v1 v1)) (node (node v0 (node v1 v1)) (node v0 (node v1 v1)))) v1) (node (node (node v2 (node v0 (node v1 v1))) (node v3 v3)) (node (node (node v0 (node v1 v1)) (node (node v0 (node v1 v1)) (node v0 (node v1 v1)))) v1)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := (e4.1).symm
  subst e5
  have e6 := Tr.node.inj e4.2
  exact absurd (congrArg sz e6.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref271 (v0 v1 v2 v3 : Tr) : ¬ c2 (node (node (node v0 (node v1 v1)) (node (node v0 (node v1 v1)) (node v0 (node v1 v1)))) v1) (node (node (node v2 (node v0 (node v1 v1))) (node v3 v3)) (node (node (node v0 (node v1 v1)) (node (node v0 (node v1 v1)) (node v0 (node v1 v1)))) v1)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := (e4.1).symm
  subst e5
  have e6 := Tr.node.inj e4.2
  exact absurd (congrArg sz e6.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref272 (v0 v1 v2 v3 : Tr) : ¬ c3 (node (node (node v0 (node v1 v1)) (node (node v0 (node v1 v1)) (node v0 (node v1 v1)))) v1) (node (node (node v2 (node v0 (node v1 v1))) (node v3 v3)) (node (node (node v0 (node v1 v1)) (node (node v0 (node v1 v1)) (node v0 (node v1 v1)))) v1)) := by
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
  have e10 := Tr.node.inj eb
  have e11 := Tr.node.inj e10.1
  have e12 := Tr.node.inj e11.1
  have e13 := (e12.1).symm
  subst e13
  have e14 := Tr.node.inj e12.2
  have e15 := Tr.node.inj e14.1
  exact absurd (congrArg sz e15.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref273 (v0 v1 v2 v3 : Tr) : ¬ c4 (node (node (node v0 (node v1 v1)) (node (node v0 (node v1 v1)) (node v0 (node v1 v1)))) v1) (node (node (node v2 (node v0 (node v1 v1))) (node v3 v3)) (node (node (node v0 (node v1 v1)) (node (node v0 (node v1 v1)) (node v0 (node v1 v1)))) v1)) := by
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

theorem ref274 (v0 v1 v2 v3 : Tr) : ¬ c5 (node (node (node v0 (node v1 v1)) (node (node v0 (node v1 v1)) (node v0 (node v1 v1)))) v1) (node (node (node v2 (node v0 (node v1 v1))) (node v3 v3)) (node (node (node v0 (node v1 v1)) (node (node v0 (node v1 v1)) (node v0 (node v1 v1)))) v1)) := by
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
  have e7 := Tr.node.inj eb
  have e8 := Tr.node.inj e7.1
  have e9 := Tr.node.inj e8.1
  have e10 := (e9.1).symm
  subst e10
  have e11 := Tr.node.inj e9.2
  exact absurd (congrArg sz e11.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref275 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node (node v0 (node v1 v1)) (node (node v0 (node v1 v1)) (node v0 (node v1 v1)))) v1) (node (node (node (node v0 (node v1 v1)) (node (node v0 (node v1 v1)) (node v0 (node v1 v1)))) v1) (node (node (node v2 (node v0 (node v1 v1))) (node v3 v3)) (node (node (node v0 (node v1 v1)) (node (node v0 (node v1 v1)) (node v0 (node v1 v1)))) v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.2
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  have e7 := Tr.node.inj e5.2
  exact absurd (congrArg sz e7.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref276 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node v0 (node v1 v1)) (node (node (node (node v2 (node v3 v3)) (node v4 v4)) (node v0 v0)) v3) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := e3.1
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := e5.1
  subst e6
  exact absurd (congrArg sz e2.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _))))))))))

theorem ref277 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node v0 (node v1 v1)) (node (node (node (node v2 (node v3 v3)) (node v4 v4)) (node v0 v0)) v3) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := e3.1
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := e5.1
  subst e6
  exact absurd (congrArg sz e2.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _)))))))

theorem ref278 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node v0 (node v1 v1)) (node (node (node (node v2 (node v3 v3)) (node v4 v4)) (node v0 v0)) v3) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := e1.2
  subst e3
  have e4 := Tr.node.inj eb
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := Tr.node.inj e6.1
  have e8 := (e7.1).symm
  subst e8
  have e9 := Tr.node.inj e7.2
  have e10 := e9.1
  subst e10
  have e11 := Tr.node.inj e6.2
  have e12 := e11.1
  subst e12
  have e13 := Tr.node.inj e5.2
  exact absurd (congrArg sz e13.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _)))))))

theorem ref279 (v0 v1 v2 v3 v4 : Tr) : ¬ c5 (node v0 (node v1 v1)) (node (node (node (node v2 (node v3 v3)) (node v4 v4)) (node v0 v0)) v3) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := e1.2
  subst e3
  have e4 := Tr.node.inj eb
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := Tr.node.inj e6.1
  have e8 := e7.1
  subst e8
  have e9 := Tr.node.inj e7.2
  have e10 := (e9.1).symm
  subst e10
  have e11 := Tr.node.inj e6.2
  have e12 := (e11.1).symm
  subst e12
  have e13 := Tr.node.inj e5.2
  exact absurd (congrArg sz e13.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref280 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node (node (node (node v0 (node v1 v1)) (node v2 v2)) (node v3 v3)) v1) (node (node v3 (node v4 v4)) (node (node (node (node v0 (node v1 v1)) (node v2 v2)) (node v3 v3)) v1)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref281 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node (node (node (node v0 (node v1 v1)) (node v2 v2)) (node v3 v3)) v1) (node (node v3 (node v4 v4)) (node (node (node (node v0 (node v1 v1)) (node v2 v2)) (node v3 v3)) v1)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref282 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node (node (node (node v0 (node v1 v1)) (node v2 v2)) (node v3 v3)) v1) (node (node v3 (node v4 v4)) (node (node (node (node v0 (node v1 v1)) (node v2 v2)) (node v3 v3)) v1)) := by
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
  have e13 := Tr.node.inj e12.1
  exact absurd (congrArg sz e13.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref283 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node (node (node (node v0 (node v1 v1)) (node v2 v2)) (node v3 v3)) v1) (node (node v3 (node v4 v4)) (node (node (node (node v0 (node v1 v1)) (node v2 v2)) (node v3 v3)) v1)) := by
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

theorem ref284 (v0 v1 v2 v3 v4 : Tr) : ¬ c5 (node (node (node (node v0 (node v1 v1)) (node v2 v2)) (node v3 v3)) v1) (node (node v3 (node v4 v4)) (node (node (node (node v0 (node v1 v1)) (node v2 v2)) (node v3 v3)) v1)) := by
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
  have e9 := e1.2
  subst e9
  have e10 := Tr.node.inj eb
  have e11 := Tr.node.inj e10.1
  have e12 := Tr.node.inj e11.1
  have e13 := Tr.node.inj e12.1
  exact absurd (congrArg sz e13.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref285 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node (node (node (node v0 (node v1 v1)) (node v2 v2)) (node v3 v3)) v1) (node (node (node (node (node v0 (node v1 v1)) (node v2 v2)) (node v3 v3)) v1) (node (node v3 (node v4 v4)) (node (node (node (node v0 (node v1 v1)) (node v2 v2)) (node v3 v3)) v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.2
  have e4 := Tr.node.inj e3.1
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _)))))))

theorem ref286 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node v0 (node v1 v1)) (node (node v2 (node v0 v0)) (node (node v3 (node v4 v4)) (node v2 (node v0 v0)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := e1.2
  subst e3
  have e4 := Tr.node.inj eb
  have e5 := Tr.node.inj e4.1
  have e6 := (e5.1).symm
  subst e6
  have e7 := Tr.node.inj e5.2
  exact absurd (congrArg sz e7.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _)))))))

theorem ref287 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node v0 (node v1 v1)) (node (node v2 (node v0 v0)) (node (node v3 (node v4 v4)) (node v2 (node v0 v0)))) := by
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
  have e10 := Tr.node.inj e9.1
  have e11 := (e10.1).symm
  subst e11
  exact absurd (congrArg sz e9.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tr (Psub.l _ _))))))

theorem ref288 (v0 v1 v2 v3 v4 : Tr) : ¬ c5 (node v0 (node v1 v1)) (node (node v2 (node v0 v0)) (node (node v3 (node v4 v4)) (node v2 (node v0 v0)))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := e1.2
  subst e3
  have e4 := Tr.node.inj eb
  have e5 := Tr.node.inj e4.1
  have e6 := (e5.1).symm
  subst e6
  have e7 := Tr.node.inj e5.2
  exact absurd (congrArg sz e7.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref289 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node (node v0 (node v1 v1)) (node (node v2 (node v3 v3)) (node v0 (node v1 v1)))) (node (node v1 (node v4 v4)) (node (node v0 (node v1 v1)) (node (node v2 (node v3 v3)) (node v0 (node v1 v1))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref290 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node (node v0 (node v1 v1)) (node (node v2 (node v3 v3)) (node v0 (node v1 v1)))) (node (node v1 (node v4 v4)) (node (node v0 (node v1 v1)) (node (node v2 (node v3 v3)) (node v0 (node v1 v1))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref291 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node (node v0 (node v1 v1)) (node (node v2 (node v3 v3)) (node v0 (node v1 v1)))) (node (node v1 (node v4 v4)) (node (node v0 (node v1 v1)) (node (node v2 (node v3 v3)) (node v0 (node v1 v1))))) := by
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

theorem ref292 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node (node v0 (node v1 v1)) (node (node v2 (node v3 v3)) (node v0 (node v1 v1)))) (node (node v1 (node v4 v4)) (node (node v0 (node v1 v1)) (node (node v2 (node v3 v3)) (node v0 (node v1 v1))))) := by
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
  have e11 := Tr.node.inj eb
  have e12 := Tr.node.inj e11.1
  exact absurd (congrArg sz e12.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref293 (v0 v1 v2 v3 v4 : Tr) : ¬ c5 (node (node v0 (node v1 v1)) (node (node v2 (node v3 v3)) (node v0 (node v1 v1)))) (node (node v1 (node v4 v4)) (node (node v0 (node v1 v1)) (node (node v2 (node v3 v3)) (node v0 (node v1 v1))))) := by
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

theorem ref294 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node (node v0 (node v1 v1)) (node (node v2 (node v3 v3)) (node v0 (node v1 v1)))) (node (node (node v0 (node v1 v1)) (node (node v2 (node v3 v3)) (node v0 (node v1 v1)))) (node (node v1 (node v4 v4)) (node (node v0 (node v1 v1)) (node (node v2 (node v3 v3)) (node v0 (node v1 v1)))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.2
  have e4 := Tr.node.inj e3.1
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _)))))))

theorem ref295 (v0 v1 v2 : Tr) : ¬ c1 (node (node v0 (node v1 v1)) (node v2 v2)) (node (node (node v0 (node v1 v1)) (node (node v0 (node v1 v1)) (node v0 (node v1 v1)))) v1) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.2
  have e5 := e4.1
  subst e5
  exact absurd (congrArg sz e2.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _)))))))))

theorem ref296 (v0 v1 v2 : Tr) : ¬ c2 (node (node v0 (node v1 v1)) (node v2 v2)) (node (node (node v0 (node v1 v1)) (node (node v0 (node v1 v1)) (node v0 (node v1 v1)))) v1) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.2
  have e5 := e4.1
  subst e5
  exact absurd (congrArg sz e2.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tr (Psub.l _ _))))))

theorem ref297 (v0 v1 v2 : Tr) : ¬ c3 (node (node v0 (node v1 v1)) (node v2 v2)) (node (node (node v0 (node v1 v1)) (node (node v0 (node v1 v1)) (node v0 (node v1 v1)))) v1) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := e4.1
  subst e5
  have e6 := e1.2
  subst e6
  have e7 := Tr.node.inj eb
  have e8 := Tr.node.inj e7.1
  have e9 := Tr.node.inj e8.2
  exact absurd (congrArg sz e9.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _)))))))

theorem ref298 (v0 v1 v2 : Tr) : ¬ c5 (node (node v0 (node v1 v1)) (node v2 v2)) (node (node (node v0 (node v1 v1)) (node (node v0 (node v1 v1)) (node v0 (node v1 v1)))) v1) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := (e4.1).symm
  subst e5
  have e6 := e1.2
  subst e6
  have e7 := Tr.node.inj eb
  have e8 := Tr.node.inj e7.1
  have e9 := Tr.node.inj e8.2
  exact absurd (congrArg sz e9.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref299 (v0 v1 v2 : Tr) : ¬ c1 (node (node (node v0 (node v1 v1)) (node (node v0 (node v1 v1)) (node v0 (node v1 v1)))) v1) (node (node (node v0 (node v1 v1)) (node v2 v2)) (node (node (node v0 (node v1 v1)) (node (node v0 (node v1 v1)) (node v0 (node v1 v1)))) v1)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref300 (v0 v1 v2 : Tr) : ¬ c2 (node (node (node v0 (node v1 v1)) (node (node v0 (node v1 v1)) (node v0 (node v1 v1)))) v1) (node (node (node v0 (node v1 v1)) (node v2 v2)) (node (node (node v0 (node v1 v1)) (node (node v0 (node v1 v1)) (node v0 (node v1 v1)))) v1)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref301 (v0 v1 v2 : Tr) : ¬ c3 (node (node (node v0 (node v1 v1)) (node (node v0 (node v1 v1)) (node v0 (node v1 v1)))) v1) (node (node (node v0 (node v1 v1)) (node v2 v2)) (node (node (node v0 (node v1 v1)) (node (node v0 (node v1 v1)) (node v0 (node v1 v1)))) v1)) := by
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
  have e10 := Tr.node.inj eb
  have e11 := Tr.node.inj e10.1
  have e12 := Tr.node.inj e11.1
  have e13 := Tr.node.inj e12.1
  exact absurd (congrArg sz e13.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref302 (v0 v1 v2 : Tr) : ¬ c4 (node (node (node v0 (node v1 v1)) (node (node v0 (node v1 v1)) (node v0 (node v1 v1)))) v1) (node (node (node v0 (node v1 v1)) (node v2 v2)) (node (node (node v0 (node v1 v1)) (node (node v0 (node v1 v1)) (node v0 (node v1 v1)))) v1)) := by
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

theorem ref303 (v0 v1 v2 : Tr) : ¬ c5 (node (node (node v0 (node v1 v1)) (node (node v0 (node v1 v1)) (node v0 (node v1 v1)))) v1) (node (node (node v0 (node v1 v1)) (node v2 v2)) (node (node (node v0 (node v1 v1)) (node (node v0 (node v1 v1)) (node v0 (node v1 v1)))) v1)) := by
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
  have e7 := Tr.node.inj eb
  have e8 := Tr.node.inj e7.1
  have e9 := Tr.node.inj e8.1
  exact absurd (congrArg sz e9.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref304 (v0 v1 v2 : Tr) : ¬ c1 (node (node (node v0 (node v1 v1)) (node (node v0 (node v1 v1)) (node v0 (node v1 v1)))) v1) (node (node (node (node v0 (node v1 v1)) (node (node v0 (node v1 v1)) (node v0 (node v1 v1)))) v1) (node (node (node v0 (node v1 v1)) (node v2 v2)) (node (node (node v0 (node v1 v1)) (node (node v0 (node v1 v1)) (node v0 (node v1 v1)))) v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.2
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  have e7 := Tr.node.inj e5.2
  exact absurd (congrArg sz e7.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _))))))

theorem ref305 (v0 v1 v2 v3 : Tr) : ¬ c1 (node v0 (node v1 v2)) (node v3 v3) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref306 (v0 v1 v2 v3 : Tr) : ¬ c2 (node v0 (node v1 v2)) (node v3 v3) := by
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
  exact absurd (congrArg sz e6.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.r _ _)))

theorem ref307 (v0 v1 v2 v3 : Tr) : ¬ c3 (node v0 (node v1 v2)) (node v3 v3) := by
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

theorem ref308 (v0 v1 v2 v3 : Tr) : ¬ c4 (node v0 (node v1 v2)) (node v3 v3) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := (e3.1).symm
  subst e4
  have e5 := (e3.2).symm
  subst e5
  have e6 := Tr.node.inj eb
  have e7 := (e6.1).symm
  subst e7
  exact absurd (congrArg sz e6.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tr (Psub.l _ _))))))

theorem ref309 (v0 v1 v2 v3 : Tr) : ¬ c5 (node v0 (node v1 v2)) (node v3 v3) := by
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

theorem ref310 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node v0 (node v1 v2)) (node v3 v3)) v1 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  exact absurd (congrArg sz eb) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _))))))

theorem ref311 (v0 v1 v2 v3 : Tr) : ¬ c2 (node (node v0 (node v1 v2)) (node v3 v3)) v1 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  exact absurd (congrArg sz eb) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _))))))

theorem ref312 (v0 v1 v2 v3 : Tr) : ¬ c3 (node (node v0 (node v1 v2)) (node v3 v3)) v1 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := e4.1
  subst e5
  have e6 := (e4.2).symm
  subst e6
  have e7 := e1.2
  subst e7
  exact absurd (congrArg sz eb) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _))))))

theorem ref313 (v0 v1 v2 v3 : Tr) : ¬ c4 (node (node v0 (node v1 v2)) (node v3 v3)) v1 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := e4.1
  subst e5
  have e6 := (e4.2).symm
  subst e6
  have e7 := Tr.node.inj e1.2
  have e8 := (e7.1).symm
  subst e8
  have e9 := Tr.node.inj e7.2
  have e10 := (e9.1).symm
  subst e10
  have e11 := Tr.node.inj e9.2
  have e12 := (e11.1).symm
  subst e12
  exact absurd (congrArg sz eb) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _))))))

theorem ref314 (v0 v1 v2 v3 : Tr) : ¬ c5 (node (node v0 (node v1 v2)) (node v3 v3)) v1 := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := (e4.1).symm
  subst e5
  have e6 := (e4.2).symm
  subst e6
  have e7 := e1.2
  subst e7
  have e8 := Tr.node.inj eb
  exact absurd (congrArg sz e8.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref315 (v0 v1 v2 v3 : Tr) : ¬ c1 v0 (node (node (node v1 (node v0 v2)) (node v3 v3)) v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.l _ _)))))

theorem ref316 (v0 v1 v2 v3 : Tr) : ¬ c2 v0 (node (node (node v1 (node v0 v2)) (node v3 v3)) v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.l _ _)))))

theorem ref317 (v0 v1 v2 v3 : Tr) : ¬ c3 v0 (node (node (node v1 (node v0 v2)) (node v3 v3)) v0) := by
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
  exact absurd (congrArg sz e6.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.l _ _)))))

theorem ref318 (v0 v1 v2 v3 : Tr) : ¬ c4 v0 (node (node (node v1 (node v0 v2)) (node v3 v3)) v0) := by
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
  exact absurd (congrArg sz e6.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.l _ _)))))

theorem ref319 (v0 v1 v2 v3 : Tr) : ¬ c5 v0 (node (node (node v1 (node v0 v2)) (node v3 v3)) v0) := by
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
  have e7 := Tr.node.inj e6.1
  exact absurd (congrArg sz e7.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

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

theorem law (v0 v1 v2 v3 : Tr) (hv0 : NF v0) (hv1 : NF v1) (hv2 : NF v2) (hv3 : NF v3) : v0 = (op v1 (op v1 (op (op (op v2 (op v1 v3)) (op v0 v0)) v1))) := by
  by_cases hm11 : c1 v1 v3
  · obtain ⟨p1018, p1019, p1020, p1021, ea12, eb13⟩ := c1_elim hm11
    have e14 := ea12
    subst e14
    have e15 := (eb13).symm
    subst e15
    rw [op_c1 v1 p1019 p1020 p1021]
    by_cases hm16 : c1 v2 p1021
    · obtain ⟨p1022, p1023, p1024, p1025, ea17, eb18⟩ := c1_elim hm16
      have e19 := ea17
      subst e19
      have e20 := (eb18).symm
      subst e20
      rw [op_c1 v2 p1023 p1024 p1025]
      have hn21 := ref1 v0
      have hn22 := ref2 v0
      have hn23 := ref3 v0
      have hn24 := ref4 v0
      have hn25 := ref5 v0
      rw [op_free hn21 hn22 hn23 hn24 hn25]
      have hn26 := ref6 p1025 v0
      have hn27 := ref7 p1025 v0
      have hn28 := ref8 p1025 v0
      have hn29 := ref9 p1025 v0
      have hn30 := ref10 p1025 v0
      rw [op_free hn26 hn27 hn28 hn29 hn30]
      by_cases hm31 : c1 (node p1025 (node v0 v0)) v1
      · obtain ⟨p1026, p1027, p1028, p1029, ea32, eb33⟩ := c1_elim hm31
        have e34 := ea32
        subst e34
        have e35 := (eb33).symm
        subst e35
        rw [op_c1 (node p1025 (node v0 v0)) p1027 p1028 p1029]
        have hn36 := ref11 p1025 v0 p1027 p1028 p1029
        have hn37 := ref12 p1025 v0 p1027 p1028 p1029
        have hn38 := ref13 p1025 v0 p1027 p1028 p1029
        have hn39 := ref14 p1025 v0 p1027 p1028 p1029
        have hn40 := ref15 p1025 v0 p1027 p1028 p1029
        rw [op_free hn36 hn37 hn38 hn39 hn40]
        have hn41 := ref16 p1025 v0 p1027 p1028 p1029
        have hn42 := ref17 p1025 v0 p1027 p1028 p1029
        have hn43 := ref18 p1025 v0 p1027 p1028 p1029
        rw [op_c4 p1025 v0 (node p1027 (node (node p1025 (node v0 v0)) p1028)) p1029 hn41 hn42 hn43]
      by_cases hm44 : c2 (node p1025 (node v0 v0)) v1
      · obtain ⟨p1030, p1031, p1032, ea45, eb46⟩ := c2_elim hm44
        have e47 := ea45
        subst e47
        have e48 := (eb46).symm
        subst e48
        rw [op_c2 (node p1025 (node v0 v0)) p1031 p1032 hm31]
        have hn49 := ref19 p1025 v0 p1031 p1032
        have hn50 := ref20 p1025 v0 p1031 p1032
        have hn51 := ref21 p1025 v0 p1031 p1032
        have hn52 := ref22 p1025 v0 p1031 p1032
        have hn53 := ref23 p1025 v0 p1031 p1032
        rw [op_free hn49 hn50 hn51 hn52 hn53]
        have hn54 := ref24 p1025 v0 p1031 p1032
        have hn55 := ref25 p1025 v0 p1031 p1032
        have hn56 := ref26 p1025 v0 p1031 p1032
        rw [op_c4 p1025 v0 p1031 p1032 hn54 hn55 hn56]
      by_cases hm57 : c3 (node p1025 (node v0 v0)) v1
      · obtain ⟨p1033, p1034, p1035, p1036, ea58, eb59⟩ := c3_elim hm57
        have e60 := Tr.node.inj ea58
        have e61 := (e60.1).symm
        subst e61
        have e62 := e60.2
        subst e62
        have e63 := (eb59).symm
        subst e63
        rw [op_c3 p1033 (node v0 v0) p1035 p1036 hm31 hm44]
        have hn64 := ref27 p1033 v0 p1035 p1036
        have hn65 := ref28 p1033 v0 p1035 p1036
        have hn66 := ref29 p1033 v0 p1035 p1036
        have hn67 := ref30 p1033 v0 p1035 p1036
        have hn68 := ref31 p1033 v0 p1035 p1036
        rw [op_free hn64 hn65 hn66 hn67 hn68]
        have hn69 := ref32 p1033 v0 p1035 p1036
        have hn70 := ref33 p1033 v0 p1035 p1036
        rw [op_c3 (node p1033 (node (node v0 v0) (node v0 v0))) p1035 p1036 v0 hn69 hn70]
      by_cases hm71 : c4 (node p1025 (node v0 v0)) v1
      · obtain ⟨p1037, p1038, p1039, p1040, ea72, eb73⟩ := c4_elim hm71
        have e74 := Tr.node.inj ea72
        have e75 := (e74.1).symm
        subst e75
        have e76 := Tr.node.inj e74.2
        have e77 := (e76.1).symm
        subst e77
        have e78 := Tr.node.inj e76.2
        have e79 := (e78.1).symm
        subst e79
        have e80 := Tr.node.inj e78.2
        have e81 := (e80.1).symm
        subst e81
        have e82 := (eb73).symm
        subst e82
        rw [op_c4 p1037 p1038 p1037 p1038 hm31 hm44 hm57]
        have hn83 := ref34 p1037 p1038
        have hn84 := ref35 p1037 p1038
        have hn85 := ref36 p1037 p1038
        have hn86 := ref37 p1037 p1038
        have hn87 := ref38 p1037 p1038
        rw [op_free hn83 hn84 hn85 hn86 hn87]
        have hn88 := ref39 p1037 p1038
        have hn89 := ref40 p1037 p1038
        by_cases hm90 : c3 (node (node (node p1037 (node p1038 p1038)) (node (node p1037 (node p1038 p1038)) (node p1037 (node p1038 p1038)))) p1038) (node (node (node (node p1037 (node p1038 p1038)) (node (node p1037 (node p1038 p1038)) (node p1037 (node p1038 p1038)))) p1038) p1038)
        · obtain ⟨p1041, p1042, p1043, p1044, ea91, eb92⟩ := c3_elim hm90
          have e93 := Tr.node.inj ea91
          have e94 := Tr.node.inj e93.1
          have e95 := Tr.node.inj e94.1
          have e96 := (e95.1).symm
          subst e96
          have e97 := Tr.node.inj e95.2
          have e98 := e97.1
          subst e98
          have e99 := Tr.node.inj e94.2
          have e100 := e99.1
          subst e100
          have e101 := e93.2
          subst e101
          rw [op_c3 p1041 p1038 p1038 (node (node p1041 (node p1038 p1038)) (node p1038 p1038)) hn88 hn89]
        have hn102 := ref41 p1037 p1038
        rw [op_c5 p1037 p1038 hn88 hn89 hm90 hn102]
      by_cases hm103 : c5 (node p1025 (node v0 v0)) v1
      · obtain ⟨p1045, p1046, ea104, eb105⟩ := c5_elim hm103
        have e106 := Tr.node.inj ea104
        have e107 := (e106.1).symm
        subst e107
        have e108 := e106.2
        subst e108
        have e109 := (eb105).symm
        subst e109
        rw [op_c5 p1045 (node v0 v0) hm31 hm44 hm57 hm71]
        have hn110 := ref42 p1045 v0
        have hn111 := ref43 p1045 v0
        have hn112 := ref44 p1045 v0
        have hn113 := ref45 p1045 v0
        have hn114 := ref46 p1045 v0
        rw [op_free hn110 hn111 hn112 hn113 hn114]
        have hn115 := ref47 p1045 v0
        have hn116 := ref48 p1045 v0
        rw [op_c3 p1045 (node v0 v0) (node p1045 (node (node v0 v0) (node v0 v0))) v0 hn115 hn116]
      rw [op_free hm31 hm44 hm57 hm71 hm103]
      have hn117 := ref49 v1 p1025 v0
      have hn118 := ref50 v1 p1025 v0
      have hn119 := ref51 v1 p1025 v0
      have hn120 := ref52 v1 p1025 v0
      have hn121 := ref53 v1 p1025 v0
      rw [op_free hn117 hn118 hn119 hn120 hn121]
      by_cases hm122 : c1 v1 (node v1 (node (node p1025 (node v0 v0)) v1))
      · obtain ⟨p1047, p1048, p1049, p1050, ea123, eb124⟩ := c1_elim hm122
        have e125 := ea123
        subst e125
        have e126 := Tr.node.inj eb124
        have e127 := Tr.node.inj e126.2
        have e128 := Tr.node.inj e127.1
        have e129 := (e128.1).symm
        subst e129
        have e130 := Tr.node.inj e128.2
        have e131 := e130.1
        subst e131
        rw [op_c1 v1 p1048 p1049 v0]
      rw [op_c2 v1 p1025 v0 hm122]
    by_cases hm132 : c2 v2 p1021
    · obtain ⟨p1051, p1052, p1053, ea133, eb134⟩ := c2_elim hm132
      have e135 := ea133
      subst e135
      have e136 := (eb134).symm
      subst e136
      rw [op_c2 v2 p1052 p1053 hm16]
      have hn137 := ref1 v0
      have hn138 := ref2 v0
      have hn139 := ref3 v0
      have hn140 := ref4 v0
      have hn141 := ref5 v0
      rw [op_free hn137 hn138 hn139 hn140 hn141]
      have hn142 := ref6 p1053 v0
      have hn143 := ref7 p1053 v0
      have hn144 := ref8 p1053 v0
      have hn145 := ref9 p1053 v0
      have hn146 := ref10 p1053 v0
      rw [op_free hn142 hn143 hn144 hn145 hn146]
      by_cases hm147 : c1 (node p1053 (node v0 v0)) v1
      · obtain ⟨p1054, p1055, p1056, p1057, ea148, eb149⟩ := c1_elim hm147
        have e150 := ea148
        subst e150
        have e151 := (eb149).symm
        subst e151
        rw [op_c1 (node p1053 (node v0 v0)) p1055 p1056 p1057]
        have hn152 := ref11 p1053 v0 p1055 p1056 p1057
        have hn153 := ref12 p1053 v0 p1055 p1056 p1057
        have hn154 := ref13 p1053 v0 p1055 p1056 p1057
        have hn155 := ref14 p1053 v0 p1055 p1056 p1057
        have hn156 := ref15 p1053 v0 p1055 p1056 p1057
        rw [op_free hn152 hn153 hn154 hn155 hn156]
        have hn157 := ref16 p1053 v0 p1055 p1056 p1057
        have hn158 := ref17 p1053 v0 p1055 p1056 p1057
        have hn159 := ref18 p1053 v0 p1055 p1056 p1057
        rw [op_c4 p1053 v0 (node p1055 (node (node p1053 (node v0 v0)) p1056)) p1057 hn157 hn158 hn159]
      by_cases hm160 : c2 (node p1053 (node v0 v0)) v1
      · obtain ⟨p1058, p1059, p1060, ea161, eb162⟩ := c2_elim hm160
        have e163 := ea161
        subst e163
        have e164 := (eb162).symm
        subst e164
        rw [op_c2 (node p1053 (node v0 v0)) p1059 p1060 hm147]
        have hn165 := ref19 p1053 v0 p1059 p1060
        have hn166 := ref20 p1053 v0 p1059 p1060
        have hn167 := ref21 p1053 v0 p1059 p1060
        have hn168 := ref22 p1053 v0 p1059 p1060
        have hn169 := ref23 p1053 v0 p1059 p1060
        rw [op_free hn165 hn166 hn167 hn168 hn169]
        have hn170 := ref24 p1053 v0 p1059 p1060
        have hn171 := ref25 p1053 v0 p1059 p1060
        have hn172 := ref26 p1053 v0 p1059 p1060
        rw [op_c4 p1053 v0 p1059 p1060 hn170 hn171 hn172]
      by_cases hm173 : c3 (node p1053 (node v0 v0)) v1
      · obtain ⟨p1061, p1062, p1063, p1064, ea174, eb175⟩ := c3_elim hm173
        have e176 := Tr.node.inj ea174
        have e177 := (e176.1).symm
        subst e177
        have e178 := e176.2
        subst e178
        have e179 := (eb175).symm
        subst e179
        rw [op_c3 p1061 (node v0 v0) p1063 p1064 hm147 hm160]
        have hn180 := ref27 p1061 v0 p1063 p1064
        have hn181 := ref28 p1061 v0 p1063 p1064
        have hn182 := ref29 p1061 v0 p1063 p1064
        have hn183 := ref30 p1061 v0 p1063 p1064
        have hn184 := ref31 p1061 v0 p1063 p1064
        rw [op_free hn180 hn181 hn182 hn183 hn184]
        have hn185 := ref32 p1061 v0 p1063 p1064
        have hn186 := ref33 p1061 v0 p1063 p1064
        rw [op_c3 (node p1061 (node (node v0 v0) (node v0 v0))) p1063 p1064 v0 hn185 hn186]
      by_cases hm187 : c4 (node p1053 (node v0 v0)) v1
      · obtain ⟨p1065, p1066, p1067, p1068, ea188, eb189⟩ := c4_elim hm187
        have e190 := Tr.node.inj ea188
        have e191 := (e190.1).symm
        subst e191
        have e192 := Tr.node.inj e190.2
        have e193 := (e192.1).symm
        subst e193
        have e194 := Tr.node.inj e192.2
        have e195 := (e194.1).symm
        subst e195
        have e196 := Tr.node.inj e194.2
        have e197 := (e196.1).symm
        subst e197
        have e198 := (eb189).symm
        subst e198
        rw [op_c4 p1065 p1066 p1065 p1066 hm147 hm160 hm173]
        have hn199 := ref34 p1065 p1066
        have hn200 := ref35 p1065 p1066
        have hn201 := ref36 p1065 p1066
        have hn202 := ref37 p1065 p1066
        have hn203 := ref38 p1065 p1066
        rw [op_free hn199 hn200 hn201 hn202 hn203]
        have hn204 := ref39 p1065 p1066
        have hn205 := ref40 p1065 p1066
        by_cases hm206 : c3 (node (node (node p1065 (node p1066 p1066)) (node (node p1065 (node p1066 p1066)) (node p1065 (node p1066 p1066)))) p1066) (node (node (node (node p1065 (node p1066 p1066)) (node (node p1065 (node p1066 p1066)) (node p1065 (node p1066 p1066)))) p1066) p1066)
        · obtain ⟨p1069, p1070, p1071, p1072, ea207, eb208⟩ := c3_elim hm206
          have e209 := Tr.node.inj ea207
          have e210 := Tr.node.inj e209.1
          have e211 := Tr.node.inj e210.1
          have e212 := (e211.1).symm
          subst e212
          have e213 := Tr.node.inj e211.2
          have e214 := e213.1
          subst e214
          have e215 := Tr.node.inj e210.2
          have e216 := e215.1
          subst e216
          have e217 := e209.2
          subst e217
          rw [op_c3 p1069 p1066 p1066 (node (node p1069 (node p1066 p1066)) (node p1066 p1066)) hn204 hn205]
        have hn218 := ref41 p1065 p1066
        rw [op_c5 p1065 p1066 hn204 hn205 hm206 hn218]
      by_cases hm219 : c5 (node p1053 (node v0 v0)) v1
      · obtain ⟨p1073, p1074, ea220, eb221⟩ := c5_elim hm219
        have e222 := Tr.node.inj ea220
        have e223 := (e222.1).symm
        subst e223
        have e224 := e222.2
        subst e224
        have e225 := (eb221).symm
        subst e225
        rw [op_c5 p1073 (node v0 v0) hm147 hm160 hm173 hm187]
        have hn226 := ref42 p1073 v0
        have hn227 := ref43 p1073 v0
        have hn228 := ref44 p1073 v0
        have hn229 := ref45 p1073 v0
        have hn230 := ref46 p1073 v0
        rw [op_free hn226 hn227 hn228 hn229 hn230]
        have hn231 := ref47 p1073 v0
        have hn232 := ref48 p1073 v0
        rw [op_c3 p1073 (node v0 v0) (node p1073 (node (node v0 v0) (node v0 v0))) v0 hn231 hn232]
      rw [op_free hm147 hm160 hm173 hm187 hm219]
      have hn233 := ref49 v1 p1053 v0
      have hn234 := ref50 v1 p1053 v0
      have hn235 := ref51 v1 p1053 v0
      have hn236 := ref52 v1 p1053 v0
      have hn237 := ref53 v1 p1053 v0
      rw [op_free hn233 hn234 hn235 hn236 hn237]
      by_cases hm238 : c1 v1 (node v1 (node (node p1053 (node v0 v0)) v1))
      · obtain ⟨p1075, p1076, p1077, p1078, ea239, eb240⟩ := c1_elim hm238
        have e241 := ea239
        subst e241
        have e242 := Tr.node.inj eb240
        have e243 := Tr.node.inj e242.2
        have e244 := Tr.node.inj e243.1
        have e245 := (e244.1).symm
        subst e245
        have e246 := Tr.node.inj e244.2
        have e247 := e246.1
        subst e247
        rw [op_c1 v1 p1076 p1077 v0]
      rw [op_c2 v1 p1053 v0 hm238]
    by_cases hm248 : c3 v2 p1021
    · obtain ⟨p1079, p1080, p1081, p1082, ea249, eb250⟩ := c3_elim hm248
      have e251 := (ea249).symm
      subst e251
      have e252 := (eb250).symm
      subst e252
      rw [op_c3 p1079 p1080 p1081 p1082 hm16 hm132]
      have hn253 := ref1 v0
      have hn254 := ref2 v0
      have hn255 := ref3 v0
      have hn256 := ref4 v0
      have hn257 := ref5 v0
      rw [op_free hn253 hn254 hn255 hn256 hn257]
      have hn258 := ref6 p1082 v0
      have hn259 := ref7 p1082 v0
      have hn260 := ref8 p1082 v0
      have hn261 := ref9 p1082 v0
      have hn262 := ref10 p1082 v0
      rw [op_free hn258 hn259 hn260 hn261 hn262]
      by_cases hm263 : c1 (node p1082 (node v0 v0)) v1
      · obtain ⟨p1083, p1084, p1085, p1086, ea264, eb265⟩ := c1_elim hm263
        have e266 := ea264
        subst e266
        have e267 := (eb265).symm
        subst e267
        rw [op_c1 (node p1082 (node v0 v0)) p1084 p1085 p1086]
        have hn268 := ref11 p1082 v0 p1084 p1085 p1086
        have hn269 := ref12 p1082 v0 p1084 p1085 p1086
        have hn270 := ref13 p1082 v0 p1084 p1085 p1086
        have hn271 := ref14 p1082 v0 p1084 p1085 p1086
        have hn272 := ref15 p1082 v0 p1084 p1085 p1086
        rw [op_free hn268 hn269 hn270 hn271 hn272]
        have hn273 := ref16 p1082 v0 p1084 p1085 p1086
        have hn274 := ref17 p1082 v0 p1084 p1085 p1086
        have hn275 := ref18 p1082 v0 p1084 p1085 p1086
        rw [op_c4 p1082 v0 (node p1084 (node (node p1082 (node v0 v0)) p1085)) p1086 hn273 hn274 hn275]
      by_cases hm276 : c2 (node p1082 (node v0 v0)) v1
      · obtain ⟨p1087, p1088, p1089, ea277, eb278⟩ := c2_elim hm276
        have e279 := ea277
        subst e279
        have e280 := (eb278).symm
        subst e280
        rw [op_c2 (node p1082 (node v0 v0)) p1088 p1089 hm263]
        have hn281 := ref19 p1082 v0 p1088 p1089
        have hn282 := ref20 p1082 v0 p1088 p1089
        have hn283 := ref21 p1082 v0 p1088 p1089
        have hn284 := ref22 p1082 v0 p1088 p1089
        have hn285 := ref23 p1082 v0 p1088 p1089
        rw [op_free hn281 hn282 hn283 hn284 hn285]
        have hn286 := ref24 p1082 v0 p1088 p1089
        have hn287 := ref25 p1082 v0 p1088 p1089
        have hn288 := ref26 p1082 v0 p1088 p1089
        rw [op_c4 p1082 v0 p1088 p1089 hn286 hn287 hn288]
      by_cases hm289 : c3 (node p1082 (node v0 v0)) v1
      · obtain ⟨p1090, p1091, p1092, p1093, ea290, eb291⟩ := c3_elim hm289
        have e292 := Tr.node.inj ea290
        have e293 := (e292.1).symm
        subst e293
        have e294 := e292.2
        subst e294
        have e295 := (eb291).symm
        subst e295
        rw [op_c3 p1090 (node v0 v0) p1092 p1093 hm263 hm276]
        have hn296 := ref27 p1090 v0 p1092 p1093
        have hn297 := ref28 p1090 v0 p1092 p1093
        have hn298 := ref29 p1090 v0 p1092 p1093
        have hn299 := ref30 p1090 v0 p1092 p1093
        have hn300 := ref31 p1090 v0 p1092 p1093
        rw [op_free hn296 hn297 hn298 hn299 hn300]
        have hn301 := ref32 p1090 v0 p1092 p1093
        have hn302 := ref33 p1090 v0 p1092 p1093
        rw [op_c3 (node p1090 (node (node v0 v0) (node v0 v0))) p1092 p1093 v0 hn301 hn302]
      by_cases hm303 : c4 (node p1082 (node v0 v0)) v1
      · obtain ⟨p1094, p1095, p1096, p1097, ea304, eb305⟩ := c4_elim hm303
        have e306 := Tr.node.inj ea304
        have e307 := (e306.1).symm
        subst e307
        have e308 := Tr.node.inj e306.2
        have e309 := (e308.1).symm
        subst e309
        have e310 := Tr.node.inj e308.2
        have e311 := (e310.1).symm
        subst e311
        have e312 := Tr.node.inj e310.2
        have e313 := (e312.1).symm
        subst e313
        have e314 := (eb305).symm
        subst e314
        rw [op_c4 p1094 p1095 p1094 p1095 hm263 hm276 hm289]
        have hn315 := ref34 p1094 p1095
        have hn316 := ref35 p1094 p1095
        have hn317 := ref36 p1094 p1095
        have hn318 := ref37 p1094 p1095
        have hn319 := ref38 p1094 p1095
        rw [op_free hn315 hn316 hn317 hn318 hn319]
        have hn320 := ref39 p1094 p1095
        have hn321 := ref40 p1094 p1095
        by_cases hm322 : c3 (node (node (node p1094 (node p1095 p1095)) (node (node p1094 (node p1095 p1095)) (node p1094 (node p1095 p1095)))) p1095) (node (node (node (node p1094 (node p1095 p1095)) (node (node p1094 (node p1095 p1095)) (node p1094 (node p1095 p1095)))) p1095) p1095)
        · obtain ⟨p1098, p1099, p1100, p1101, ea323, eb324⟩ := c3_elim hm322
          have e325 := Tr.node.inj ea323
          have e326 := Tr.node.inj e325.1
          have e327 := Tr.node.inj e326.1
          have e328 := (e327.1).symm
          subst e328
          have e329 := Tr.node.inj e327.2
          have e330 := e329.1
          subst e330
          have e331 := Tr.node.inj e326.2
          have e332 := e331.1
          subst e332
          have e333 := e325.2
          subst e333
          rw [op_c3 p1098 p1095 p1095 (node (node p1098 (node p1095 p1095)) (node p1095 p1095)) hn320 hn321]
        have hn334 := ref41 p1094 p1095
        rw [op_c5 p1094 p1095 hn320 hn321 hm322 hn334]
      by_cases hm335 : c5 (node p1082 (node v0 v0)) v1
      · obtain ⟨p1102, p1103, ea336, eb337⟩ := c5_elim hm335
        have e338 := Tr.node.inj ea336
        have e339 := (e338.1).symm
        subst e339
        have e340 := e338.2
        subst e340
        have e341 := (eb337).symm
        subst e341
        rw [op_c5 p1102 (node v0 v0) hm263 hm276 hm289 hm303]
        have hn342 := ref42 p1102 v0
        have hn343 := ref43 p1102 v0
        have hn344 := ref44 p1102 v0
        have hn345 := ref45 p1102 v0
        have hn346 := ref46 p1102 v0
        rw [op_free hn342 hn343 hn344 hn345 hn346]
        have hn347 := ref47 p1102 v0
        have hn348 := ref48 p1102 v0
        rw [op_c3 p1102 (node v0 v0) (node p1102 (node (node v0 v0) (node v0 v0))) v0 hn347 hn348]
      rw [op_free hm263 hm276 hm289 hm303 hm335]
      have hn349 := ref49 v1 p1082 v0
      have hn350 := ref50 v1 p1082 v0
      have hn351 := ref51 v1 p1082 v0
      have hn352 := ref52 v1 p1082 v0
      have hn353 := ref53 v1 p1082 v0
      rw [op_free hn349 hn350 hn351 hn352 hn353]
      by_cases hm354 : c1 v1 (node v1 (node (node p1082 (node v0 v0)) v1))
      · obtain ⟨p1104, p1105, p1106, p1107, ea355, eb356⟩ := c1_elim hm354
        have e357 := ea355
        subst e357
        have e358 := Tr.node.inj eb356
        have e359 := Tr.node.inj e358.2
        have e360 := Tr.node.inj e359.1
        have e361 := (e360.1).symm
        subst e361
        have e362 := Tr.node.inj e360.2
        have e363 := e362.1
        subst e363
        rw [op_c1 v1 p1105 p1106 v0]
      rw [op_c2 v1 p1082 v0 hm354]
    by_cases hm364 : c4 v2 p1021
    · obtain ⟨p1108, p1109, p1110, p1111, ea365, eb366⟩ := c4_elim hm364
      have e367 := (ea365).symm
      subst e367
      have e368 := (eb366).symm
      subst e368
      rw [op_c4 p1108 p1109 p1110 p1111 hm16 hm132 hm248]
      have hn369 := ref1 v0
      have hn370 := ref2 v0
      have hn371 := ref3 v0
      have hn372 := ref4 v0
      have hn373 := ref5 v0
      rw [op_free hn369 hn370 hn371 hn372 hn373]
      have hn374 := ref6 p1109 v0
      have hn375 := ref7 p1109 v0
      have hn376 := ref8 p1109 v0
      have hn377 := ref9 p1109 v0
      have hn378 := ref10 p1109 v0
      rw [op_free hn374 hn375 hn376 hn377 hn378]
      by_cases hm379 : c1 (node p1109 (node v0 v0)) v1
      · obtain ⟨p1112, p1113, p1114, p1115, ea380, eb381⟩ := c1_elim hm379
        have e382 := ea380
        subst e382
        have e383 := (eb381).symm
        subst e383
        rw [op_c1 (node p1109 (node v0 v0)) p1113 p1114 p1115]
        have hn384 := ref11 p1109 v0 p1113 p1114 p1115
        have hn385 := ref12 p1109 v0 p1113 p1114 p1115
        have hn386 := ref13 p1109 v0 p1113 p1114 p1115
        have hn387 := ref14 p1109 v0 p1113 p1114 p1115
        have hn388 := ref15 p1109 v0 p1113 p1114 p1115
        rw [op_free hn384 hn385 hn386 hn387 hn388]
        have hn389 := ref16 p1109 v0 p1113 p1114 p1115
        have hn390 := ref17 p1109 v0 p1113 p1114 p1115
        have hn391 := ref18 p1109 v0 p1113 p1114 p1115
        rw [op_c4 p1109 v0 (node p1113 (node (node p1109 (node v0 v0)) p1114)) p1115 hn389 hn390 hn391]
      by_cases hm392 : c2 (node p1109 (node v0 v0)) v1
      · obtain ⟨p1116, p1117, p1118, ea393, eb394⟩ := c2_elim hm392
        have e395 := ea393
        subst e395
        have e396 := (eb394).symm
        subst e396
        rw [op_c2 (node p1109 (node v0 v0)) p1117 p1118 hm379]
        have hn397 := ref19 p1109 v0 p1117 p1118
        have hn398 := ref20 p1109 v0 p1117 p1118
        have hn399 := ref21 p1109 v0 p1117 p1118
        have hn400 := ref22 p1109 v0 p1117 p1118
        have hn401 := ref23 p1109 v0 p1117 p1118
        rw [op_free hn397 hn398 hn399 hn400 hn401]
        have hn402 := ref24 p1109 v0 p1117 p1118
        have hn403 := ref25 p1109 v0 p1117 p1118
        have hn404 := ref26 p1109 v0 p1117 p1118
        rw [op_c4 p1109 v0 p1117 p1118 hn402 hn403 hn404]
      by_cases hm405 : c3 (node p1109 (node v0 v0)) v1
      · obtain ⟨p1119, p1120, p1121, p1122, ea406, eb407⟩ := c3_elim hm405
        have e408 := Tr.node.inj ea406
        have e409 := (e408.1).symm
        subst e409
        have e410 := e408.2
        subst e410
        have e411 := (eb407).symm
        subst e411
        rw [op_c3 p1119 (node v0 v0) p1121 p1122 hm379 hm392]
        have hn412 := ref27 p1119 v0 p1121 p1122
        have hn413 := ref28 p1119 v0 p1121 p1122
        have hn414 := ref29 p1119 v0 p1121 p1122
        have hn415 := ref30 p1119 v0 p1121 p1122
        have hn416 := ref31 p1119 v0 p1121 p1122
        rw [op_free hn412 hn413 hn414 hn415 hn416]
        have hn417 := ref32 p1119 v0 p1121 p1122
        have hn418 := ref33 p1119 v0 p1121 p1122
        rw [op_c3 (node p1119 (node (node v0 v0) (node v0 v0))) p1121 p1122 v0 hn417 hn418]
      by_cases hm419 : c4 (node p1109 (node v0 v0)) v1
      · obtain ⟨p1123, p1124, p1125, p1126, ea420, eb421⟩ := c4_elim hm419
        have e422 := Tr.node.inj ea420
        have e423 := (e422.1).symm
        subst e423
        have e424 := Tr.node.inj e422.2
        have e425 := (e424.1).symm
        subst e425
        have e426 := Tr.node.inj e424.2
        have e427 := (e426.1).symm
        subst e427
        have e428 := Tr.node.inj e426.2
        have e429 := (e428.1).symm
        subst e429
        have e430 := (eb421).symm
        subst e430
        rw [op_c4 p1123 p1124 p1123 p1124 hm379 hm392 hm405]
        have hn431 := ref34 p1123 p1124
        have hn432 := ref35 p1123 p1124
        have hn433 := ref36 p1123 p1124
        have hn434 := ref37 p1123 p1124
        have hn435 := ref38 p1123 p1124
        rw [op_free hn431 hn432 hn433 hn434 hn435]
        have hn436 := ref39 p1123 p1124
        have hn437 := ref40 p1123 p1124
        by_cases hm438 : c3 (node (node (node p1123 (node p1124 p1124)) (node (node p1123 (node p1124 p1124)) (node p1123 (node p1124 p1124)))) p1124) (node (node (node (node p1123 (node p1124 p1124)) (node (node p1123 (node p1124 p1124)) (node p1123 (node p1124 p1124)))) p1124) p1124)
        · obtain ⟨p1127, p1128, p1129, p1130, ea439, eb440⟩ := c3_elim hm438
          have e441 := Tr.node.inj ea439
          have e442 := Tr.node.inj e441.1
          have e443 := Tr.node.inj e442.1
          have e444 := (e443.1).symm
          subst e444
          have e445 := Tr.node.inj e443.2
          have e446 := e445.1
          subst e446
          have e447 := Tr.node.inj e442.2
          have e448 := e447.1
          subst e448
          have e449 := e441.2
          subst e449
          rw [op_c3 p1127 p1124 p1124 (node (node p1127 (node p1124 p1124)) (node p1124 p1124)) hn436 hn437]
        have hn450 := ref41 p1123 p1124
        rw [op_c5 p1123 p1124 hn436 hn437 hm438 hn450]
      by_cases hm451 : c5 (node p1109 (node v0 v0)) v1
      · obtain ⟨p1131, p1132, ea452, eb453⟩ := c5_elim hm451
        have e454 := Tr.node.inj ea452
        have e455 := (e454.1).symm
        subst e455
        have e456 := e454.2
        subst e456
        have e457 := (eb453).symm
        subst e457
        rw [op_c5 p1131 (node v0 v0) hm379 hm392 hm405 hm419]
        have hn458 := ref42 p1131 v0
        have hn459 := ref43 p1131 v0
        have hn460 := ref44 p1131 v0
        have hn461 := ref45 p1131 v0
        have hn462 := ref46 p1131 v0
        rw [op_free hn458 hn459 hn460 hn461 hn462]
        have hn463 := ref47 p1131 v0
        have hn464 := ref48 p1131 v0
        rw [op_c3 p1131 (node v0 v0) (node p1131 (node (node v0 v0) (node v0 v0))) v0 hn463 hn464]
      rw [op_free hm379 hm392 hm405 hm419 hm451]
      have hn465 := ref49 v1 p1109 v0
      have hn466 := ref50 v1 p1109 v0
      have hn467 := ref51 v1 p1109 v0
      have hn468 := ref52 v1 p1109 v0
      have hn469 := ref53 v1 p1109 v0
      rw [op_free hn465 hn466 hn467 hn468 hn469]
      by_cases hm470 : c1 v1 (node v1 (node (node p1109 (node v0 v0)) v1))
      · obtain ⟨p1133, p1134, p1135, p1136, ea471, eb472⟩ := c1_elim hm470
        have e473 := ea471
        subst e473
        have e474 := Tr.node.inj eb472
        have e475 := Tr.node.inj e474.2
        have e476 := Tr.node.inj e475.1
        have e477 := (e476.1).symm
        subst e477
        have e478 := Tr.node.inj e476.2
        have e479 := e478.1
        subst e479
        rw [op_c1 v1 p1134 p1135 v0]
      rw [op_c2 v1 p1109 v0 hm470]
    by_cases hm480 : c5 v2 p1021
    · obtain ⟨p1137, p1138, ea481, eb482⟩ := c5_elim hm480
      have e483 := (ea481).symm
      subst e483
      have e484 := (eb482).symm
      subst e484
      rw [op_c5 p1137 p1138 hm16 hm132 hm248 hm364]
      have hn485 := ref1 v0
      have hn486 := ref2 v0
      have hn487 := ref3 v0
      have hn488 := ref4 v0
      have hn489 := ref5 v0
      rw [op_free hn485 hn486 hn487 hn488 hn489]
      have hn490 := ref54 p1137 p1138 v0
      have hn491 := ref55 p1137 p1138 v0
      have hn492 := ref56 p1137 p1138 v0
      have hn493 := ref57 p1137 p1138 v0
      have hn494 := ref58 p1137 p1138 v0
      rw [op_free hn490 hn491 hn492 hn493 hn494]
      by_cases hm495 : c1 (node (node p1137 (node p1138 p1138)) (node v0 v0)) v1
      · obtain ⟨p1139, p1140, p1141, p1142, ea496, eb497⟩ := c1_elim hm495
        have e498 := ea496
        subst e498
        have e499 := (eb497).symm
        subst e499
        rw [op_c1 (node (node p1137 (node p1138 p1138)) (node v0 v0)) p1140 p1141 p1142]
        have hn500 := ref59 p1137 p1138 v0 p1140 p1141 p1142
        have hn501 := ref60 p1137 p1138 v0 p1140 p1141 p1142
        have hn502 := ref61 p1137 p1138 v0 p1140 p1141 p1142
        have hn503 := ref62 p1137 p1138 v0 p1140 p1141 p1142
        have hn504 := ref63 p1137 p1138 v0 p1140 p1141 p1142
        rw [op_free hn500 hn501 hn502 hn503 hn504]
        have hn505 := ref64 p1137 p1138 v0 p1140 p1141 p1142
        have hn506 := ref65 p1137 p1138 v0 p1140 p1141 p1142
        have hn507 := ref66 p1137 p1138 v0 p1140 p1141 p1142
        rw [op_c4 (node p1137 (node p1138 p1138)) v0 (node p1140 (node (node (node p1137 (node p1138 p1138)) (node v0 v0)) p1141)) p1142 hn505 hn506 hn507]
      by_cases hm508 : c2 (node (node p1137 (node p1138 p1138)) (node v0 v0)) v1
      · obtain ⟨p1143, p1144, p1145, ea509, eb510⟩ := c2_elim hm508
        have e511 := ea509
        subst e511
        have e512 := (eb510).symm
        subst e512
        rw [op_c2 (node (node p1137 (node p1138 p1138)) (node v0 v0)) p1144 p1145 hm495]
        have hn513 := ref67 p1137 p1138 v0 p1144 p1145
        have hn514 := ref68 p1137 p1138 v0 p1144 p1145
        have hn515 := ref69 p1137 p1138 v0 p1144 p1145
        have hn516 := ref70 p1137 p1138 v0 p1144 p1145
        have hn517 := ref71 p1137 p1138 v0 p1144 p1145
        rw [op_free hn513 hn514 hn515 hn516 hn517]
        have hn518 := ref72 p1137 p1138 v0 p1144 p1145
        have hn519 := ref73 p1137 p1138 v0 p1144 p1145
        have hn520 := ref74 p1137 p1138 v0 p1144 p1145
        rw [op_c4 (node p1137 (node p1138 p1138)) v0 p1144 p1145 hn518 hn519 hn520]
      by_cases hm521 : c3 (node (node p1137 (node p1138 p1138)) (node v0 v0)) v1
      · obtain ⟨p1146, p1147, p1148, p1149, ea522, eb523⟩ := c3_elim hm521
        have e524 := Tr.node.inj ea522
        have e525 := Tr.node.inj e524.1
        have e526 := (e525.1).symm
        subst e526
        have e527 := Tr.node.inj e525.2
        have e528 := e527.1
        subst e528
        have e529 := e524.2
        subst e529
        have e530 := (eb523).symm
        subst e530
        rw [op_c3 p1146 (node v0 v0) p1148 p1138 hm495 hm508]
        have hn531 := ref27 p1146 v0 p1148 p1138
        have hn532 := ref28 p1146 v0 p1148 p1138
        have hn533 := ref29 p1146 v0 p1148 p1138
        have hn534 := ref30 p1146 v0 p1148 p1138
        have hn535 := ref31 p1146 v0 p1148 p1138
        rw [op_free hn531 hn532 hn533 hn534 hn535]
        have hn536 := ref32 p1146 v0 p1148 p1138
        have hn537 := ref33 p1146 v0 p1148 p1138
        rw [op_c3 (node p1146 (node (node v0 v0) (node v0 v0))) p1148 p1138 v0 hn536 hn537]
      by_cases hm538 : c4 (node (node p1137 (node p1138 p1138)) (node v0 v0)) v1
      · obtain ⟨p1150, p1151, p1152, p1153, ea539, eb540⟩ := c4_elim hm538
        have e541 := Tr.node.inj ea539
        have e542 := Tr.node.inj e541.1
        have e543 := e542.1
        subst e543
        have e544 := Tr.node.inj e542.2
        have e545 := e544.1
        subst e545
        have e546 := Tr.node.inj e541.2
        have e547 := (e546.1).symm
        subst e547
        have e548 := Tr.node.inj e546.2
        have e549 := (e548.1).symm
        subst e549
        have e550 := Tr.node.inj e548.2
        have e551 := (e550.1).symm
        subst e551
        have e552 := (eb540).symm
        subst e552
        rw [op_c4 p1137 p1138 p1137 p1138 hm495 hm508 hm521]
        rw [op_free (nf_c1 (nf_l (nf_r (nf_l (nf_r hv3))))) (nf_c2 (nf_l (nf_r (nf_l (nf_r hv3))))) (nf_c3 (nf_l (nf_r (nf_l (nf_r hv3))))) (nf_c4 (nf_l (nf_r (nf_l (nf_r hv3))))) (nf_c5 (nf_l (nf_r (nf_l (nf_r hv3)))))]
        rw [op_c5 p1137 p1138 hm16 hm132 hm248 hm364]
      by_cases hm553 : c5 (node (node p1137 (node p1138 p1138)) (node v0 v0)) v1
      · obtain ⟨p1154, p1155, ea554, eb555⟩ := c5_elim hm553
        have e556 := Tr.node.inj ea554
        have e557 := Tr.node.inj e556.1
        have e558 := (e557.1).symm
        subst e558
        have e559 := Tr.node.inj e557.2
        have e560 := (e559.1).symm
        subst e560
        have e561 := e556.2
        subst e561
        have e562 := (eb555).symm
        subst e562
        rw [op_c5 p1154 (node v0 v0) hm495 hm508 hm521 hm538]
        have hn563 := ref42 p1154 v0
        have hn564 := ref43 p1154 v0
        have hn565 := ref44 p1154 v0
        have hn566 := ref45 p1154 v0
        have hn567 := ref46 p1154 v0
        rw [op_free hn563 hn564 hn565 hn566 hn567]
        have hn568 := ref47 p1154 v0
        have hn569 := ref48 p1154 v0
        rw [op_c3 p1154 (node v0 v0) (node p1154 (node (node v0 v0) (node v0 v0))) v0 hn568 hn569]
      rw [op_free hm495 hm508 hm521 hm538 hm553]
      have hn570 := ref75 v1 p1137 p1138 v0
      have hn571 := ref76 v1 p1137 p1138 v0
      have hn572 := ref77 v1 p1137 p1138 v0
      have hn573 := ref78 v1 p1137 p1138 v0
      have hn574 := ref79 v1 p1137 p1138 v0
      rw [op_free hn570 hn571 hn572 hn573 hn574]
      by_cases hm575 : c1 v1 (node v1 (node (node (node p1137 (node p1138 p1138)) (node v0 v0)) v1))
      · obtain ⟨p1156, p1157, p1158, p1159, ea576, eb577⟩ := c1_elim hm575
        have e578 := ea576
        subst e578
        have e579 := Tr.node.inj eb577
        have e580 := Tr.node.inj e579.2
        have e581 := Tr.node.inj e580.1
        have e582 := Tr.node.inj e581.1
        have e583 := e582.1
        subst e583
        have e584 := Tr.node.inj e582.2
        have e585 := (e584.1).symm
        subst e585
        have e586 := e584.2
        subst e586
        have e587 := Tr.node.inj e581.2
        have e588 := e587.1
        subst e588
        rw [op_c1 v1 p1137 v1 v0]
      rw [op_c2 v1 (node p1137 (node p1138 p1138)) v0 hm575]
    rw [op_free hm16 hm132 hm248 hm364 hm480]
    have hn589 := ref1 v0
    have hn590 := ref2 v0
    have hn591 := ref3 v0
    have hn592 := ref4 v0
    have hn593 := ref5 v0
    rw [op_free hn589 hn590 hn591 hn592 hn593]
    have hn594 := ref80 v2 p1021 v0
    have hn595 := ref81 v2 p1021 v0
    have hn596 := ref82 v2 p1021 v0
    have hn597 := ref83 v2 p1021 v0
    have hn598 := ref84 v2 p1021 v0
    rw [op_free hn594 hn595 hn596 hn597 hn598]
    by_cases hm599 : c1 (node (node v2 p1021) (node v0 v0)) v1
    · obtain ⟨p1160, p1161, p1162, p1163, ea600, eb601⟩ := c1_elim hm599
      have e602 := ea600
      subst e602
      have e603 := (eb601).symm
      subst e603
      rw [op_c1 (node (node v2 p1021) (node v0 v0)) p1161 p1162 p1163]
      have hn604 := ref85 v2 p1021 v0 p1161 p1162 p1163
      have hn605 := ref86 v2 p1021 v0 p1161 p1162 p1163
      have hn606 := ref87 v2 p1021 v0 p1161 p1162 p1163
      have hn607 := ref88 v2 p1021 v0 p1161 p1162 p1163
      have hn608 := ref89 v2 p1021 v0 p1161 p1162 p1163
      rw [op_free hn604 hn605 hn606 hn607 hn608]
      have hn609 := ref90 v2 p1021 v0 p1161 p1162 p1163
      have hn610 := ref91 v2 p1021 v0 p1161 p1162 p1163
      have hn611 := ref92 v2 p1021 v0 p1161 p1162 p1163
      rw [op_c4 (node v2 p1021) v0 (node p1161 (node (node (node v2 p1021) (node v0 v0)) p1162)) p1163 hn609 hn610 hn611]
    by_cases hm612 : c2 (node (node v2 p1021) (node v0 v0)) v1
    · obtain ⟨p1164, p1165, p1166, ea613, eb614⟩ := c2_elim hm612
      have e615 := ea613
      subst e615
      have e616 := (eb614).symm
      subst e616
      rw [op_c2 (node (node v2 p1021) (node v0 v0)) p1165 p1166 hm599]
      have hn617 := ref93 v2 p1021 v0 p1165 p1166
      have hn618 := ref94 v2 p1021 v0 p1165 p1166
      have hn619 := ref95 v2 p1021 v0 p1165 p1166
      have hn620 := ref96 v2 p1021 v0 p1165 p1166
      have hn621 := ref97 v2 p1021 v0 p1165 p1166
      rw [op_free hn617 hn618 hn619 hn620 hn621]
      have hn622 := ref98 v2 p1021 v0 p1165 p1166
      have hn623 := ref99 v2 p1021 v0 p1165 p1166
      have hn624 := ref100 v2 p1021 v0 p1165 p1166
      rw [op_c4 (node v2 p1021) v0 p1165 p1166 hn622 hn623 hn624]
    by_cases hm625 : c3 (node (node v2 p1021) (node v0 v0)) v1
    · obtain ⟨p1167, p1168, p1169, p1170, ea626, eb627⟩ := c3_elim hm625
      have e628 := Tr.node.inj ea626
      have e629 := Tr.node.inj e628.1
      have e630 := (e629.1).symm
      subst e630
      have e631 := (e629.2).symm
      subst e631
      have e632 := e628.2
      subst e632
      have e633 := (eb627).symm
      subst e633
      rw [op_c3 p1167 (node v0 v0) p1169 p1170 hm599 hm612]
      have hn634 := ref27 p1167 v0 p1169 p1170
      have hn635 := ref28 p1167 v0 p1169 p1170
      have hn636 := ref29 p1167 v0 p1169 p1170
      have hn637 := ref30 p1167 v0 p1169 p1170
      have hn638 := ref31 p1167 v0 p1169 p1170
      rw [op_free hn634 hn635 hn636 hn637 hn638]
      have hn639 := ref32 p1167 v0 p1169 p1170
      have hn640 := ref33 p1167 v0 p1169 p1170
      rw [op_c3 (node p1167 (node (node v0 v0) (node v0 v0))) p1169 p1170 v0 hn639 hn640]
    by_cases hm641 : c4 (node (node v2 p1021) (node v0 v0)) v1
    · obtain ⟨p1171, p1172, p1173, p1174, ea642, eb643⟩ := c4_elim hm641
      have e644 := Tr.node.inj ea642
      have e645 := Tr.node.inj e644.1
      have e646 := e645.1
      subst e646
      have e647 := (e645.2).symm
      subst e647
      have e648 := Tr.node.inj e644.2
      have e649 := (e648.1).symm
      subst e649
      have e650 := Tr.node.inj e648.2
      have e651 := (e650.1).symm
      subst e651
      have e652 := Tr.node.inj e650.2
      have e653 := (e652.1).symm
      subst e653
      have e654 := (eb643).symm
      subst e654
      rw [op_c4 v2 p1172 v2 p1172 hm599 hm612 hm625]
      have hn655 := ref34 v2 p1172
      have hn656 := ref35 v2 p1172
      have hn657 := ref36 v2 p1172
      have hn658 := ref37 v2 p1172
      have hn659 := ref38 v2 p1172
      rw [op_free hn655 hn656 hn657 hn658 hn659]
      have hn660 := ref39 v2 p1172
      have hn661 := ref40 v2 p1172
      by_cases hm662 : c3 (node (node (node v2 (node p1172 p1172)) (node (node v2 (node p1172 p1172)) (node v2 (node p1172 p1172)))) p1172) (node (node (node (node v2 (node p1172 p1172)) (node (node v2 (node p1172 p1172)) (node v2 (node p1172 p1172)))) p1172) p1172)
      · obtain ⟨p1175, p1176, p1177, p1178, ea663, eb664⟩ := c3_elim hm662
        have e665 := Tr.node.inj ea663
        have e666 := Tr.node.inj e665.1
        have e667 := Tr.node.inj e666.1
        have e668 := (e667.1).symm
        subst e668
        have e669 := Tr.node.inj e667.2
        have e670 := e669.1
        subst e670
        have e671 := Tr.node.inj e666.2
        have e672 := e671.1
        subst e672
        have e673 := e665.2
        subst e673
        rw [op_c3 p1175 p1172 p1172 (node (node p1175 (node p1172 p1172)) (node p1172 p1172)) hn660 hn661]
      have hn674 := ref41 v2 p1172
      rw [op_c5 v2 p1172 hn660 hn661 hm662 hn674]
    by_cases hm675 : c5 (node (node v2 p1021) (node v0 v0)) v1
    · obtain ⟨p1179, p1180, ea676, eb677⟩ := c5_elim hm675
      have e678 := Tr.node.inj ea676
      have e679 := Tr.node.inj e678.1
      have e680 := (e679.1).symm
      subst e680
      have e681 := (e679.2).symm
      subst e681
      have e682 := e678.2
      subst e682
      have e683 := (eb677).symm
      subst e683
      rw [op_c5 p1179 (node v0 v0) hm599 hm612 hm625 hm641]
      have hn684 := ref42 p1179 v0
      have hn685 := ref43 p1179 v0
      have hn686 := ref44 p1179 v0
      have hn687 := ref45 p1179 v0
      have hn688 := ref46 p1179 v0
      rw [op_free hn684 hn685 hn686 hn687 hn688]
      have hn689 := ref47 p1179 v0
      have hn690 := ref48 p1179 v0
      rw [op_c3 p1179 (node v0 v0) (node p1179 (node (node v0 v0) (node v0 v0))) v0 hn689 hn690]
    rw [op_free hm599 hm612 hm625 hm641 hm675]
    have hn691 := ref101 v1 v2 p1021 v0
    have hn692 := ref102 v1 v2 p1021 v0
    have hn693 := ref103 v1 v2 p1021 v0
    have hn694 := ref104 v1 v2 p1021 v0
    have hn695 := ref105 v1 v2 p1021 v0
    rw [op_free hn691 hn692 hn693 hn694 hn695]
    by_cases hm696 : c1 v1 (node v1 (node (node (node v2 p1021) (node v0 v0)) v1))
    · obtain ⟨p1181, p1182, p1183, p1184, ea697, eb698⟩ := c1_elim hm696
      have e699 := ea697
      subst e699
      have e700 := Tr.node.inj eb698
      have e701 := Tr.node.inj e700.2
      have e702 := Tr.node.inj e701.1
      have e703 := Tr.node.inj e702.1
      have e704 := e703.1
      subst e704
      have e705 := (e703.2).symm
      subst e705
      have e706 := Tr.node.inj e702.2
      have e707 := e706.1
      subst e707
      rw [op_c1 v1 v2 p1183 v0]
    rw [op_c2 v1 (node v2 p1021) v0 hm696]
  by_cases hm708 : c2 v1 v3
  · obtain ⟨p1185, p1186, p1187, ea709, eb710⟩ := c2_elim hm708
    have e711 := ea709
    subst e711
    have e712 := (eb710).symm
    subst e712
    rw [op_c2 v1 p1186 p1187 hm11]
    by_cases hm713 : c1 v2 p1187
    · obtain ⟨p1188, p1189, p1190, p1191, ea714, eb715⟩ := c1_elim hm713
      have e716 := ea714
      subst e716
      have e717 := (eb715).symm
      subst e717
      rw [op_c1 v2 p1189 p1190 p1191]
      have hn718 := ref1 v0
      have hn719 := ref2 v0
      have hn720 := ref3 v0
      have hn721 := ref4 v0
      have hn722 := ref5 v0
      rw [op_free hn718 hn719 hn720 hn721 hn722]
      have hn723 := ref6 p1191 v0
      have hn724 := ref7 p1191 v0
      have hn725 := ref8 p1191 v0
      have hn726 := ref9 p1191 v0
      have hn727 := ref10 p1191 v0
      rw [op_free hn723 hn724 hn725 hn726 hn727]
      by_cases hm728 : c1 (node p1191 (node v0 v0)) v1
      · obtain ⟨p1192, p1193, p1194, p1195, ea729, eb730⟩ := c1_elim hm728
        have e731 := ea729
        subst e731
        have e732 := (eb730).symm
        subst e732
        rw [op_c1 (node p1191 (node v0 v0)) p1193 p1194 p1195]
        have hn733 := ref11 p1191 v0 p1193 p1194 p1195
        have hn734 := ref12 p1191 v0 p1193 p1194 p1195
        have hn735 := ref13 p1191 v0 p1193 p1194 p1195
        have hn736 := ref14 p1191 v0 p1193 p1194 p1195
        have hn737 := ref15 p1191 v0 p1193 p1194 p1195
        rw [op_free hn733 hn734 hn735 hn736 hn737]
        have hn738 := ref16 p1191 v0 p1193 p1194 p1195
        have hn739 := ref17 p1191 v0 p1193 p1194 p1195
        have hn740 := ref18 p1191 v0 p1193 p1194 p1195
        rw [op_c4 p1191 v0 (node p1193 (node (node p1191 (node v0 v0)) p1194)) p1195 hn738 hn739 hn740]
      by_cases hm741 : c2 (node p1191 (node v0 v0)) v1
      · obtain ⟨p1196, p1197, p1198, ea742, eb743⟩ := c2_elim hm741
        have e744 := ea742
        subst e744
        have e745 := (eb743).symm
        subst e745
        rw [op_c2 (node p1191 (node v0 v0)) p1197 p1198 hm728]
        have hn746 := ref19 p1191 v0 p1197 p1198
        have hn747 := ref20 p1191 v0 p1197 p1198
        have hn748 := ref21 p1191 v0 p1197 p1198
        have hn749 := ref22 p1191 v0 p1197 p1198
        have hn750 := ref23 p1191 v0 p1197 p1198
        rw [op_free hn746 hn747 hn748 hn749 hn750]
        have hn751 := ref24 p1191 v0 p1197 p1198
        have hn752 := ref25 p1191 v0 p1197 p1198
        have hn753 := ref26 p1191 v0 p1197 p1198
        rw [op_c4 p1191 v0 p1197 p1198 hn751 hn752 hn753]
      by_cases hm754 : c3 (node p1191 (node v0 v0)) v1
      · obtain ⟨p1199, p1200, p1201, p1202, ea755, eb756⟩ := c3_elim hm754
        have e757 := Tr.node.inj ea755
        have e758 := (e757.1).symm
        subst e758
        have e759 := e757.2
        subst e759
        have e760 := (eb756).symm
        subst e760
        rw [op_c3 p1199 (node v0 v0) p1201 p1202 hm728 hm741]
        have hn761 := ref27 p1199 v0 p1201 p1202
        have hn762 := ref28 p1199 v0 p1201 p1202
        have hn763 := ref29 p1199 v0 p1201 p1202
        have hn764 := ref30 p1199 v0 p1201 p1202
        have hn765 := ref31 p1199 v0 p1201 p1202
        rw [op_free hn761 hn762 hn763 hn764 hn765]
        have hn766 := ref32 p1199 v0 p1201 p1202
        have hn767 := ref33 p1199 v0 p1201 p1202
        rw [op_c3 (node p1199 (node (node v0 v0) (node v0 v0))) p1201 p1202 v0 hn766 hn767]
      by_cases hm768 : c4 (node p1191 (node v0 v0)) v1
      · obtain ⟨p1203, p1204, p1205, p1206, ea769, eb770⟩ := c4_elim hm768
        have e771 := Tr.node.inj ea769
        have e772 := (e771.1).symm
        subst e772
        have e773 := Tr.node.inj e771.2
        have e774 := (e773.1).symm
        subst e774
        have e775 := Tr.node.inj e773.2
        have e776 := (e775.1).symm
        subst e776
        have e777 := Tr.node.inj e775.2
        have e778 := (e777.1).symm
        subst e778
        have e779 := (eb770).symm
        subst e779
        rw [op_c4 p1203 p1204 p1203 p1204 hm728 hm741 hm754]
        have hn780 := ref34 p1203 p1204
        have hn781 := ref35 p1203 p1204
        have hn782 := ref36 p1203 p1204
        have hn783 := ref37 p1203 p1204
        have hn784 := ref38 p1203 p1204
        rw [op_free hn780 hn781 hn782 hn783 hn784]
        have hn785 := ref39 p1203 p1204
        have hn786 := ref40 p1203 p1204
        by_cases hm787 : c3 (node (node (node p1203 (node p1204 p1204)) (node (node p1203 (node p1204 p1204)) (node p1203 (node p1204 p1204)))) p1204) (node (node (node (node p1203 (node p1204 p1204)) (node (node p1203 (node p1204 p1204)) (node p1203 (node p1204 p1204)))) p1204) p1204)
        · obtain ⟨p1207, p1208, p1209, p1210, ea788, eb789⟩ := c3_elim hm787
          have e790 := Tr.node.inj ea788
          have e791 := Tr.node.inj e790.1
          have e792 := Tr.node.inj e791.1
          have e793 := (e792.1).symm
          subst e793
          have e794 := Tr.node.inj e792.2
          have e795 := e794.1
          subst e795
          have e796 := Tr.node.inj e791.2
          have e797 := e796.1
          subst e797
          have e798 := e790.2
          subst e798
          rw [op_c3 p1207 p1204 p1204 (node (node p1207 (node p1204 p1204)) (node p1204 p1204)) hn785 hn786]
        have hn799 := ref41 p1203 p1204
        rw [op_c5 p1203 p1204 hn785 hn786 hm787 hn799]
      by_cases hm800 : c5 (node p1191 (node v0 v0)) v1
      · obtain ⟨p1211, p1212, ea801, eb802⟩ := c5_elim hm800
        have e803 := Tr.node.inj ea801
        have e804 := (e803.1).symm
        subst e804
        have e805 := e803.2
        subst e805
        have e806 := (eb802).symm
        subst e806
        rw [op_c5 p1211 (node v0 v0) hm728 hm741 hm754 hm768]
        have hn807 := ref42 p1211 v0
        have hn808 := ref43 p1211 v0
        have hn809 := ref44 p1211 v0
        have hn810 := ref45 p1211 v0
        have hn811 := ref46 p1211 v0
        rw [op_free hn807 hn808 hn809 hn810 hn811]
        have hn812 := ref47 p1211 v0
        have hn813 := ref48 p1211 v0
        rw [op_c3 p1211 (node v0 v0) (node p1211 (node (node v0 v0) (node v0 v0))) v0 hn812 hn813]
      rw [op_free hm728 hm741 hm754 hm768 hm800]
      have hn814 := ref49 v1 p1191 v0
      have hn815 := ref50 v1 p1191 v0
      have hn816 := ref51 v1 p1191 v0
      have hn817 := ref52 v1 p1191 v0
      have hn818 := ref53 v1 p1191 v0
      rw [op_free hn814 hn815 hn816 hn817 hn818]
      by_cases hm819 : c1 v1 (node v1 (node (node p1191 (node v0 v0)) v1))
      · obtain ⟨p1213, p1214, p1215, p1216, ea820, eb821⟩ := c1_elim hm819
        have e822 := ea820
        subst e822
        have e823 := Tr.node.inj eb821
        have e824 := Tr.node.inj e823.2
        have e825 := Tr.node.inj e824.1
        have e826 := (e825.1).symm
        subst e826
        have e827 := Tr.node.inj e825.2
        have e828 := e827.1
        subst e828
        rw [op_c1 v1 p1214 p1215 v0]
      rw [op_c2 v1 p1191 v0 hm819]
    by_cases hm829 : c2 v2 p1187
    · obtain ⟨p1217, p1218, p1219, ea830, eb831⟩ := c2_elim hm829
      have e832 := ea830
      subst e832
      have e833 := (eb831).symm
      subst e833
      rw [op_c2 v2 p1218 p1219 hm713]
      have hn834 := ref1 v0
      have hn835 := ref2 v0
      have hn836 := ref3 v0
      have hn837 := ref4 v0
      have hn838 := ref5 v0
      rw [op_free hn834 hn835 hn836 hn837 hn838]
      have hn839 := ref6 p1219 v0
      have hn840 := ref7 p1219 v0
      have hn841 := ref8 p1219 v0
      have hn842 := ref9 p1219 v0
      have hn843 := ref10 p1219 v0
      rw [op_free hn839 hn840 hn841 hn842 hn843]
      by_cases hm844 : c1 (node p1219 (node v0 v0)) v1
      · obtain ⟨p1220, p1221, p1222, p1223, ea845, eb846⟩ := c1_elim hm844
        have e847 := ea845
        subst e847
        have e848 := (eb846).symm
        subst e848
        rw [op_c1 (node p1219 (node v0 v0)) p1221 p1222 p1223]
        have hn849 := ref11 p1219 v0 p1221 p1222 p1223
        have hn850 := ref12 p1219 v0 p1221 p1222 p1223
        have hn851 := ref13 p1219 v0 p1221 p1222 p1223
        have hn852 := ref14 p1219 v0 p1221 p1222 p1223
        have hn853 := ref15 p1219 v0 p1221 p1222 p1223
        rw [op_free hn849 hn850 hn851 hn852 hn853]
        have hn854 := ref16 p1219 v0 p1221 p1222 p1223
        have hn855 := ref17 p1219 v0 p1221 p1222 p1223
        have hn856 := ref18 p1219 v0 p1221 p1222 p1223
        rw [op_c4 p1219 v0 (node p1221 (node (node p1219 (node v0 v0)) p1222)) p1223 hn854 hn855 hn856]
      by_cases hm857 : c2 (node p1219 (node v0 v0)) v1
      · obtain ⟨p1224, p1225, p1226, ea858, eb859⟩ := c2_elim hm857
        have e860 := ea858
        subst e860
        have e861 := (eb859).symm
        subst e861
        rw [op_c2 (node p1219 (node v0 v0)) p1225 p1226 hm844]
        have hn862 := ref19 p1219 v0 p1225 p1226
        have hn863 := ref20 p1219 v0 p1225 p1226
        have hn864 := ref21 p1219 v0 p1225 p1226
        have hn865 := ref22 p1219 v0 p1225 p1226
        have hn866 := ref23 p1219 v0 p1225 p1226
        rw [op_free hn862 hn863 hn864 hn865 hn866]
        have hn867 := ref24 p1219 v0 p1225 p1226
        have hn868 := ref25 p1219 v0 p1225 p1226
        have hn869 := ref26 p1219 v0 p1225 p1226
        rw [op_c4 p1219 v0 p1225 p1226 hn867 hn868 hn869]
      by_cases hm870 : c3 (node p1219 (node v0 v0)) v1
      · obtain ⟨p1227, p1228, p1229, p1230, ea871, eb872⟩ := c3_elim hm870
        have e873 := Tr.node.inj ea871
        have e874 := (e873.1).symm
        subst e874
        have e875 := e873.2
        subst e875
        have e876 := (eb872).symm
        subst e876
        rw [op_c3 p1227 (node v0 v0) p1229 p1230 hm844 hm857]
        have hn877 := ref27 p1227 v0 p1229 p1230
        have hn878 := ref28 p1227 v0 p1229 p1230
        have hn879 := ref29 p1227 v0 p1229 p1230
        have hn880 := ref30 p1227 v0 p1229 p1230
        have hn881 := ref31 p1227 v0 p1229 p1230
        rw [op_free hn877 hn878 hn879 hn880 hn881]
        have hn882 := ref32 p1227 v0 p1229 p1230
        have hn883 := ref33 p1227 v0 p1229 p1230
        rw [op_c3 (node p1227 (node (node v0 v0) (node v0 v0))) p1229 p1230 v0 hn882 hn883]
      by_cases hm884 : c4 (node p1219 (node v0 v0)) v1
      · obtain ⟨p1231, p1232, p1233, p1234, ea885, eb886⟩ := c4_elim hm884
        have e887 := Tr.node.inj ea885
        have e888 := (e887.1).symm
        subst e888
        have e889 := Tr.node.inj e887.2
        have e890 := (e889.1).symm
        subst e890
        have e891 := Tr.node.inj e889.2
        have e892 := (e891.1).symm
        subst e892
        have e893 := Tr.node.inj e891.2
        have e894 := (e893.1).symm
        subst e894
        have e895 := (eb886).symm
        subst e895
        rw [op_c4 p1231 p1232 p1231 p1232 hm844 hm857 hm870]
        have hn896 := ref34 p1231 p1232
        have hn897 := ref35 p1231 p1232
        have hn898 := ref36 p1231 p1232
        have hn899 := ref37 p1231 p1232
        have hn900 := ref38 p1231 p1232
        rw [op_free hn896 hn897 hn898 hn899 hn900]
        have hn901 := ref39 p1231 p1232
        have hn902 := ref40 p1231 p1232
        by_cases hm903 : c3 (node (node (node p1231 (node p1232 p1232)) (node (node p1231 (node p1232 p1232)) (node p1231 (node p1232 p1232)))) p1232) (node (node (node (node p1231 (node p1232 p1232)) (node (node p1231 (node p1232 p1232)) (node p1231 (node p1232 p1232)))) p1232) p1232)
        · obtain ⟨p1235, p1236, p1237, p1238, ea904, eb905⟩ := c3_elim hm903
          have e906 := Tr.node.inj ea904
          have e907 := Tr.node.inj e906.1
          have e908 := Tr.node.inj e907.1
          have e909 := (e908.1).symm
          subst e909
          have e910 := Tr.node.inj e908.2
          have e911 := e910.1
          subst e911
          have e912 := Tr.node.inj e907.2
          have e913 := e912.1
          subst e913
          have e914 := e906.2
          subst e914
          rw [op_c3 p1235 p1232 p1232 (node (node p1235 (node p1232 p1232)) (node p1232 p1232)) hn901 hn902]
        have hn915 := ref41 p1231 p1232
        rw [op_c5 p1231 p1232 hn901 hn902 hm903 hn915]
      by_cases hm916 : c5 (node p1219 (node v0 v0)) v1
      · obtain ⟨p1239, p1240, ea917, eb918⟩ := c5_elim hm916
        have e919 := Tr.node.inj ea917
        have e920 := (e919.1).symm
        subst e920
        have e921 := e919.2
        subst e921
        have e922 := (eb918).symm
        subst e922
        rw [op_c5 p1239 (node v0 v0) hm844 hm857 hm870 hm884]
        have hn923 := ref42 p1239 v0
        have hn924 := ref43 p1239 v0
        have hn925 := ref44 p1239 v0
        have hn926 := ref45 p1239 v0
        have hn927 := ref46 p1239 v0
        rw [op_free hn923 hn924 hn925 hn926 hn927]
        have hn928 := ref47 p1239 v0
        have hn929 := ref48 p1239 v0
        rw [op_c3 p1239 (node v0 v0) (node p1239 (node (node v0 v0) (node v0 v0))) v0 hn928 hn929]
      rw [op_free hm844 hm857 hm870 hm884 hm916]
      have hn930 := ref49 v1 p1219 v0
      have hn931 := ref50 v1 p1219 v0
      have hn932 := ref51 v1 p1219 v0
      have hn933 := ref52 v1 p1219 v0
      have hn934 := ref53 v1 p1219 v0
      rw [op_free hn930 hn931 hn932 hn933 hn934]
      by_cases hm935 : c1 v1 (node v1 (node (node p1219 (node v0 v0)) v1))
      · obtain ⟨p1241, p1242, p1243, p1244, ea936, eb937⟩ := c1_elim hm935
        have e938 := ea936
        subst e938
        have e939 := Tr.node.inj eb937
        have e940 := Tr.node.inj e939.2
        have e941 := Tr.node.inj e940.1
        have e942 := (e941.1).symm
        subst e942
        have e943 := Tr.node.inj e941.2
        have e944 := e943.1
        subst e944
        rw [op_c1 v1 p1242 p1243 v0]
      rw [op_c2 v1 p1219 v0 hm935]
    by_cases hm945 : c3 v2 p1187
    · obtain ⟨p1245, p1246, p1247, p1248, ea946, eb947⟩ := c3_elim hm945
      have e948 := (ea946).symm
      subst e948
      have e949 := (eb947).symm
      subst e949
      rw [op_c3 p1245 p1246 p1247 p1248 hm713 hm829]
      have hn950 := ref1 v0
      have hn951 := ref2 v0
      have hn952 := ref3 v0
      have hn953 := ref4 v0
      have hn954 := ref5 v0
      rw [op_free hn950 hn951 hn952 hn953 hn954]
      have hn955 := ref6 p1248 v0
      have hn956 := ref7 p1248 v0
      have hn957 := ref8 p1248 v0
      have hn958 := ref9 p1248 v0
      have hn959 := ref10 p1248 v0
      rw [op_free hn955 hn956 hn957 hn958 hn959]
      by_cases hm960 : c1 (node p1248 (node v0 v0)) v1
      · obtain ⟨p1249, p1250, p1251, p1252, ea961, eb962⟩ := c1_elim hm960
        have e963 := ea961
        subst e963
        have e964 := (eb962).symm
        subst e964
        rw [op_c1 (node p1248 (node v0 v0)) p1250 p1251 p1252]
        have hn965 := ref11 p1248 v0 p1250 p1251 p1252
        have hn966 := ref12 p1248 v0 p1250 p1251 p1252
        have hn967 := ref13 p1248 v0 p1250 p1251 p1252
        have hn968 := ref14 p1248 v0 p1250 p1251 p1252
        have hn969 := ref15 p1248 v0 p1250 p1251 p1252
        rw [op_free hn965 hn966 hn967 hn968 hn969]
        have hn970 := ref16 p1248 v0 p1250 p1251 p1252
        have hn971 := ref17 p1248 v0 p1250 p1251 p1252
        have hn972 := ref18 p1248 v0 p1250 p1251 p1252
        rw [op_c4 p1248 v0 (node p1250 (node (node p1248 (node v0 v0)) p1251)) p1252 hn970 hn971 hn972]
      by_cases hm973 : c2 (node p1248 (node v0 v0)) v1
      · obtain ⟨p1253, p1254, p1255, ea974, eb975⟩ := c2_elim hm973
        have e976 := ea974
        subst e976
        have e977 := (eb975).symm
        subst e977
        rw [op_c2 (node p1248 (node v0 v0)) p1254 p1255 hm960]
        have hn978 := ref19 p1248 v0 p1254 p1255
        have hn979 := ref20 p1248 v0 p1254 p1255
        have hn980 := ref21 p1248 v0 p1254 p1255
        have hn981 := ref22 p1248 v0 p1254 p1255
        have hn982 := ref23 p1248 v0 p1254 p1255
        rw [op_free hn978 hn979 hn980 hn981 hn982]
        have hn983 := ref24 p1248 v0 p1254 p1255
        have hn984 := ref25 p1248 v0 p1254 p1255
        have hn985 := ref26 p1248 v0 p1254 p1255
        rw [op_c4 p1248 v0 p1254 p1255 hn983 hn984 hn985]
      by_cases hm986 : c3 (node p1248 (node v0 v0)) v1
      · obtain ⟨p1256, p1257, p1258, p1259, ea987, eb988⟩ := c3_elim hm986
        have e989 := Tr.node.inj ea987
        have e990 := (e989.1).symm
        subst e990
        have e991 := e989.2
        subst e991
        have e992 := (eb988).symm
        subst e992
        rw [op_c3 p1256 (node v0 v0) p1258 p1259 hm960 hm973]
        have hn993 := ref27 p1256 v0 p1258 p1259
        have hn994 := ref28 p1256 v0 p1258 p1259
        have hn995 := ref29 p1256 v0 p1258 p1259
        have hn996 := ref30 p1256 v0 p1258 p1259
        have hn997 := ref31 p1256 v0 p1258 p1259
        rw [op_free hn993 hn994 hn995 hn996 hn997]
        have hn998 := ref32 p1256 v0 p1258 p1259
        have hn999 := ref33 p1256 v0 p1258 p1259
        rw [op_c3 (node p1256 (node (node v0 v0) (node v0 v0))) p1258 p1259 v0 hn998 hn999]
      by_cases hm1000 : c4 (node p1248 (node v0 v0)) v1
      · obtain ⟨p1260, p1261, p1262, p1263, ea1001, eb1002⟩ := c4_elim hm1000
        have e1003 := Tr.node.inj ea1001
        have e1004 := (e1003.1).symm
        subst e1004
        have e1005 := Tr.node.inj e1003.2
        have e1006 := (e1005.1).symm
        subst e1006
        have e1007 := Tr.node.inj e1005.2
        have e1008 := (e1007.1).symm
        subst e1008
        have e1009 := Tr.node.inj e1007.2
        have e1010 := (e1009.1).symm
        subst e1010
        have e1011 := (eb1002).symm
        subst e1011
        rw [op_c4 p1260 p1261 p1260 p1261 hm960 hm973 hm986]
        have hn1012 := ref34 p1260 p1261
        have hn1013 := ref35 p1260 p1261
        have hn1014 := ref36 p1260 p1261
        have hn1015 := ref37 p1260 p1261
        have hn1016 := ref38 p1260 p1261
        rw [op_free hn1012 hn1013 hn1014 hn1015 hn1016]
        have hn1017 := ref39 p1260 p1261
        have hn1018 := ref40 p1260 p1261
        by_cases hm1019 : c3 (node (node (node p1260 (node p1261 p1261)) (node (node p1260 (node p1261 p1261)) (node p1260 (node p1261 p1261)))) p1261) (node (node (node (node p1260 (node p1261 p1261)) (node (node p1260 (node p1261 p1261)) (node p1260 (node p1261 p1261)))) p1261) p1261)
        · obtain ⟨p1264, p1265, p1266, p1267, ea1020, eb1021⟩ := c3_elim hm1019
          have e1022 := Tr.node.inj ea1020
          have e1023 := Tr.node.inj e1022.1
          have e1024 := Tr.node.inj e1023.1
          have e1025 := (e1024.1).symm
          subst e1025
          have e1026 := Tr.node.inj e1024.2
          have e1027 := e1026.1
          subst e1027
          have e1028 := Tr.node.inj e1023.2
          have e1029 := e1028.1
          subst e1029
          have e1030 := e1022.2
          subst e1030
          rw [op_c3 p1264 p1261 p1261 (node (node p1264 (node p1261 p1261)) (node p1261 p1261)) hn1017 hn1018]
        have hn1031 := ref41 p1260 p1261
        rw [op_c5 p1260 p1261 hn1017 hn1018 hm1019 hn1031]
      by_cases hm1032 : c5 (node p1248 (node v0 v0)) v1
      · obtain ⟨p1268, p1269, ea1033, eb1034⟩ := c5_elim hm1032
        have e1035 := Tr.node.inj ea1033
        have e1036 := (e1035.1).symm
        subst e1036
        have e1037 := e1035.2
        subst e1037
        have e1038 := (eb1034).symm
        subst e1038
        rw [op_c5 p1268 (node v0 v0) hm960 hm973 hm986 hm1000]
        have hn1039 := ref42 p1268 v0
        have hn1040 := ref43 p1268 v0
        have hn1041 := ref44 p1268 v0
        have hn1042 := ref45 p1268 v0
        have hn1043 := ref46 p1268 v0
        rw [op_free hn1039 hn1040 hn1041 hn1042 hn1043]
        have hn1044 := ref47 p1268 v0
        have hn1045 := ref48 p1268 v0
        rw [op_c3 p1268 (node v0 v0) (node p1268 (node (node v0 v0) (node v0 v0))) v0 hn1044 hn1045]
      rw [op_free hm960 hm973 hm986 hm1000 hm1032]
      have hn1046 := ref49 v1 p1248 v0
      have hn1047 := ref50 v1 p1248 v0
      have hn1048 := ref51 v1 p1248 v0
      have hn1049 := ref52 v1 p1248 v0
      have hn1050 := ref53 v1 p1248 v0
      rw [op_free hn1046 hn1047 hn1048 hn1049 hn1050]
      by_cases hm1051 : c1 v1 (node v1 (node (node p1248 (node v0 v0)) v1))
      · obtain ⟨p1270, p1271, p1272, p1273, ea1052, eb1053⟩ := c1_elim hm1051
        have e1054 := ea1052
        subst e1054
        have e1055 := Tr.node.inj eb1053
        have e1056 := Tr.node.inj e1055.2
        have e1057 := Tr.node.inj e1056.1
        have e1058 := (e1057.1).symm
        subst e1058
        have e1059 := Tr.node.inj e1057.2
        have e1060 := e1059.1
        subst e1060
        rw [op_c1 v1 p1271 p1272 v0]
      rw [op_c2 v1 p1248 v0 hm1051]
    by_cases hm1061 : c4 v2 p1187
    · obtain ⟨p1274, p1275, p1276, p1277, ea1062, eb1063⟩ := c4_elim hm1061
      have e1064 := (ea1062).symm
      subst e1064
      have e1065 := (eb1063).symm
      subst e1065
      rw [op_c4 p1274 p1275 p1276 p1277 hm713 hm829 hm945]
      have hn1066 := ref1 v0
      have hn1067 := ref2 v0
      have hn1068 := ref3 v0
      have hn1069 := ref4 v0
      have hn1070 := ref5 v0
      rw [op_free hn1066 hn1067 hn1068 hn1069 hn1070]
      have hn1071 := ref6 p1275 v0
      have hn1072 := ref7 p1275 v0
      have hn1073 := ref8 p1275 v0
      have hn1074 := ref9 p1275 v0
      have hn1075 := ref10 p1275 v0
      rw [op_free hn1071 hn1072 hn1073 hn1074 hn1075]
      by_cases hm1076 : c1 (node p1275 (node v0 v0)) v1
      · obtain ⟨p1278, p1279, p1280, p1281, ea1077, eb1078⟩ := c1_elim hm1076
        have e1079 := ea1077
        subst e1079
        have e1080 := (eb1078).symm
        subst e1080
        rw [op_c1 (node p1275 (node v0 v0)) p1279 p1280 p1281]
        have hn1081 := ref11 p1275 v0 p1279 p1280 p1281
        have hn1082 := ref12 p1275 v0 p1279 p1280 p1281
        have hn1083 := ref13 p1275 v0 p1279 p1280 p1281
        have hn1084 := ref14 p1275 v0 p1279 p1280 p1281
        have hn1085 := ref15 p1275 v0 p1279 p1280 p1281
        rw [op_free hn1081 hn1082 hn1083 hn1084 hn1085]
        have hn1086 := ref16 p1275 v0 p1279 p1280 p1281
        have hn1087 := ref17 p1275 v0 p1279 p1280 p1281
        have hn1088 := ref18 p1275 v0 p1279 p1280 p1281
        rw [op_c4 p1275 v0 (node p1279 (node (node p1275 (node v0 v0)) p1280)) p1281 hn1086 hn1087 hn1088]
      by_cases hm1089 : c2 (node p1275 (node v0 v0)) v1
      · obtain ⟨p1282, p1283, p1284, ea1090, eb1091⟩ := c2_elim hm1089
        have e1092 := ea1090
        subst e1092
        have e1093 := (eb1091).symm
        subst e1093
        rw [op_c2 (node p1275 (node v0 v0)) p1283 p1284 hm1076]
        have hn1094 := ref19 p1275 v0 p1283 p1284
        have hn1095 := ref20 p1275 v0 p1283 p1284
        have hn1096 := ref21 p1275 v0 p1283 p1284
        have hn1097 := ref22 p1275 v0 p1283 p1284
        have hn1098 := ref23 p1275 v0 p1283 p1284
        rw [op_free hn1094 hn1095 hn1096 hn1097 hn1098]
        have hn1099 := ref24 p1275 v0 p1283 p1284
        have hn1100 := ref25 p1275 v0 p1283 p1284
        have hn1101 := ref26 p1275 v0 p1283 p1284
        rw [op_c4 p1275 v0 p1283 p1284 hn1099 hn1100 hn1101]
      by_cases hm1102 : c3 (node p1275 (node v0 v0)) v1
      · obtain ⟨p1285, p1286, p1287, p1288, ea1103, eb1104⟩ := c3_elim hm1102
        have e1105 := Tr.node.inj ea1103
        have e1106 := (e1105.1).symm
        subst e1106
        have e1107 := e1105.2
        subst e1107
        have e1108 := (eb1104).symm
        subst e1108
        rw [op_c3 p1285 (node v0 v0) p1287 p1288 hm1076 hm1089]
        have hn1109 := ref27 p1285 v0 p1287 p1288
        have hn1110 := ref28 p1285 v0 p1287 p1288
        have hn1111 := ref29 p1285 v0 p1287 p1288
        have hn1112 := ref30 p1285 v0 p1287 p1288
        have hn1113 := ref31 p1285 v0 p1287 p1288
        rw [op_free hn1109 hn1110 hn1111 hn1112 hn1113]
        have hn1114 := ref32 p1285 v0 p1287 p1288
        have hn1115 := ref33 p1285 v0 p1287 p1288
        rw [op_c3 (node p1285 (node (node v0 v0) (node v0 v0))) p1287 p1288 v0 hn1114 hn1115]
      by_cases hm1116 : c4 (node p1275 (node v0 v0)) v1
      · obtain ⟨p1289, p1290, p1291, p1292, ea1117, eb1118⟩ := c4_elim hm1116
        have e1119 := Tr.node.inj ea1117
        have e1120 := (e1119.1).symm
        subst e1120
        have e1121 := Tr.node.inj e1119.2
        have e1122 := (e1121.1).symm
        subst e1122
        have e1123 := Tr.node.inj e1121.2
        have e1124 := (e1123.1).symm
        subst e1124
        have e1125 := Tr.node.inj e1123.2
        have e1126 := (e1125.1).symm
        subst e1126
        have e1127 := (eb1118).symm
        subst e1127
        rw [op_c4 p1289 p1290 p1289 p1290 hm1076 hm1089 hm1102]
        have hn1128 := ref34 p1289 p1290
        have hn1129 := ref35 p1289 p1290
        have hn1130 := ref36 p1289 p1290
        have hn1131 := ref37 p1289 p1290
        have hn1132 := ref38 p1289 p1290
        rw [op_free hn1128 hn1129 hn1130 hn1131 hn1132]
        have hn1133 := ref39 p1289 p1290
        have hn1134 := ref40 p1289 p1290
        by_cases hm1135 : c3 (node (node (node p1289 (node p1290 p1290)) (node (node p1289 (node p1290 p1290)) (node p1289 (node p1290 p1290)))) p1290) (node (node (node (node p1289 (node p1290 p1290)) (node (node p1289 (node p1290 p1290)) (node p1289 (node p1290 p1290)))) p1290) p1290)
        · obtain ⟨p1293, p1294, p1295, p1296, ea1136, eb1137⟩ := c3_elim hm1135
          have e1138 := Tr.node.inj ea1136
          have e1139 := Tr.node.inj e1138.1
          have e1140 := Tr.node.inj e1139.1
          have e1141 := (e1140.1).symm
          subst e1141
          have e1142 := Tr.node.inj e1140.2
          have e1143 := e1142.1
          subst e1143
          have e1144 := Tr.node.inj e1139.2
          have e1145 := e1144.1
          subst e1145
          have e1146 := e1138.2
          subst e1146
          rw [op_c3 p1293 p1290 p1290 (node (node p1293 (node p1290 p1290)) (node p1290 p1290)) hn1133 hn1134]
        have hn1147 := ref41 p1289 p1290
        rw [op_c5 p1289 p1290 hn1133 hn1134 hm1135 hn1147]
      by_cases hm1148 : c5 (node p1275 (node v0 v0)) v1
      · obtain ⟨p1297, p1298, ea1149, eb1150⟩ := c5_elim hm1148
        have e1151 := Tr.node.inj ea1149
        have e1152 := (e1151.1).symm
        subst e1152
        have e1153 := e1151.2
        subst e1153
        have e1154 := (eb1150).symm
        subst e1154
        rw [op_c5 p1297 (node v0 v0) hm1076 hm1089 hm1102 hm1116]
        have hn1155 := ref42 p1297 v0
        have hn1156 := ref43 p1297 v0
        have hn1157 := ref44 p1297 v0
        have hn1158 := ref45 p1297 v0
        have hn1159 := ref46 p1297 v0
        rw [op_free hn1155 hn1156 hn1157 hn1158 hn1159]
        have hn1160 := ref47 p1297 v0
        have hn1161 := ref48 p1297 v0
        rw [op_c3 p1297 (node v0 v0) (node p1297 (node (node v0 v0) (node v0 v0))) v0 hn1160 hn1161]
      rw [op_free hm1076 hm1089 hm1102 hm1116 hm1148]
      have hn1162 := ref49 v1 p1275 v0
      have hn1163 := ref50 v1 p1275 v0
      have hn1164 := ref51 v1 p1275 v0
      have hn1165 := ref52 v1 p1275 v0
      have hn1166 := ref53 v1 p1275 v0
      rw [op_free hn1162 hn1163 hn1164 hn1165 hn1166]
      by_cases hm1167 : c1 v1 (node v1 (node (node p1275 (node v0 v0)) v1))
      · obtain ⟨p1299, p1300, p1301, p1302, ea1168, eb1169⟩ := c1_elim hm1167
        have e1170 := ea1168
        subst e1170
        have e1171 := Tr.node.inj eb1169
        have e1172 := Tr.node.inj e1171.2
        have e1173 := Tr.node.inj e1172.1
        have e1174 := (e1173.1).symm
        subst e1174
        have e1175 := Tr.node.inj e1173.2
        have e1176 := e1175.1
        subst e1176
        rw [op_c1 v1 p1300 p1301 v0]
      rw [op_c2 v1 p1275 v0 hm1167]
    by_cases hm1177 : c5 v2 p1187
    · obtain ⟨p1303, p1304, ea1178, eb1179⟩ := c5_elim hm1177
      have e1180 := (ea1178).symm
      subst e1180
      have e1181 := (eb1179).symm
      subst e1181
      rw [op_c5 p1303 p1304 hm713 hm829 hm945 hm1061]
      have hn1182 := ref1 v0
      have hn1183 := ref2 v0
      have hn1184 := ref3 v0
      have hn1185 := ref4 v0
      have hn1186 := ref5 v0
      rw [op_free hn1182 hn1183 hn1184 hn1185 hn1186]
      have hn1187 := ref54 p1303 p1304 v0
      have hn1188 := ref55 p1303 p1304 v0
      have hn1189 := ref56 p1303 p1304 v0
      have hn1190 := ref57 p1303 p1304 v0
      have hn1191 := ref58 p1303 p1304 v0
      rw [op_free hn1187 hn1188 hn1189 hn1190 hn1191]
      by_cases hm1192 : c1 (node (node p1303 (node p1304 p1304)) (node v0 v0)) v1
      · obtain ⟨p1305, p1306, p1307, p1308, ea1193, eb1194⟩ := c1_elim hm1192
        have e1195 := ea1193
        subst e1195
        have e1196 := (eb1194).symm
        subst e1196
        rw [op_c1 (node (node p1303 (node p1304 p1304)) (node v0 v0)) p1306 p1307 p1308]
        have hn1197 := ref59 p1303 p1304 v0 p1306 p1307 p1308
        have hn1198 := ref60 p1303 p1304 v0 p1306 p1307 p1308
        have hn1199 := ref61 p1303 p1304 v0 p1306 p1307 p1308
        have hn1200 := ref62 p1303 p1304 v0 p1306 p1307 p1308
        have hn1201 := ref63 p1303 p1304 v0 p1306 p1307 p1308
        rw [op_free hn1197 hn1198 hn1199 hn1200 hn1201]
        have hn1202 := ref64 p1303 p1304 v0 p1306 p1307 p1308
        have hn1203 := ref65 p1303 p1304 v0 p1306 p1307 p1308
        have hn1204 := ref66 p1303 p1304 v0 p1306 p1307 p1308
        rw [op_c4 (node p1303 (node p1304 p1304)) v0 (node p1306 (node (node (node p1303 (node p1304 p1304)) (node v0 v0)) p1307)) p1308 hn1202 hn1203 hn1204]
      by_cases hm1205 : c2 (node (node p1303 (node p1304 p1304)) (node v0 v0)) v1
      · obtain ⟨p1309, p1310, p1311, ea1206, eb1207⟩ := c2_elim hm1205
        have e1208 := ea1206
        subst e1208
        have e1209 := (eb1207).symm
        subst e1209
        rw [op_c2 (node (node p1303 (node p1304 p1304)) (node v0 v0)) p1310 p1311 hm1192]
        have hn1210 := ref67 p1303 p1304 v0 p1310 p1311
        have hn1211 := ref68 p1303 p1304 v0 p1310 p1311
        have hn1212 := ref69 p1303 p1304 v0 p1310 p1311
        have hn1213 := ref70 p1303 p1304 v0 p1310 p1311
        have hn1214 := ref71 p1303 p1304 v0 p1310 p1311
        rw [op_free hn1210 hn1211 hn1212 hn1213 hn1214]
        have hn1215 := ref72 p1303 p1304 v0 p1310 p1311
        have hn1216 := ref73 p1303 p1304 v0 p1310 p1311
        have hn1217 := ref74 p1303 p1304 v0 p1310 p1311
        rw [op_c4 (node p1303 (node p1304 p1304)) v0 p1310 p1311 hn1215 hn1216 hn1217]
      by_cases hm1218 : c3 (node (node p1303 (node p1304 p1304)) (node v0 v0)) v1
      · obtain ⟨p1312, p1313, p1314, p1315, ea1219, eb1220⟩ := c3_elim hm1218
        have e1221 := Tr.node.inj ea1219
        have e1222 := Tr.node.inj e1221.1
        have e1223 := (e1222.1).symm
        subst e1223
        have e1224 := Tr.node.inj e1222.2
        have e1225 := e1224.1
        subst e1225
        have e1226 := e1221.2
        subst e1226
        have e1227 := (eb1220).symm
        subst e1227
        rw [op_c3 p1312 (node v0 v0) p1314 p1304 hm1192 hm1205]
        have hn1228 := ref27 p1312 v0 p1314 p1304
        have hn1229 := ref28 p1312 v0 p1314 p1304
        have hn1230 := ref29 p1312 v0 p1314 p1304
        have hn1231 := ref30 p1312 v0 p1314 p1304
        have hn1232 := ref31 p1312 v0 p1314 p1304
        rw [op_free hn1228 hn1229 hn1230 hn1231 hn1232]
        have hn1233 := ref32 p1312 v0 p1314 p1304
        have hn1234 := ref33 p1312 v0 p1314 p1304
        rw [op_c3 (node p1312 (node (node v0 v0) (node v0 v0))) p1314 p1304 v0 hn1233 hn1234]
      by_cases hm1235 : c4 (node (node p1303 (node p1304 p1304)) (node v0 v0)) v1
      · obtain ⟨p1316, p1317, p1318, p1319, ea1236, eb1237⟩ := c4_elim hm1235
        have e1238 := Tr.node.inj ea1236
        have e1239 := Tr.node.inj e1238.1
        have e1240 := e1239.1
        subst e1240
        have e1241 := Tr.node.inj e1239.2
        have e1242 := e1241.1
        subst e1242
        have e1243 := Tr.node.inj e1238.2
        have e1244 := (e1243.1).symm
        subst e1244
        have e1245 := Tr.node.inj e1243.2
        have e1246 := (e1245.1).symm
        subst e1246
        have e1247 := Tr.node.inj e1245.2
        have e1248 := (e1247.1).symm
        subst e1248
        have e1249 := (eb1237).symm
        subst e1249
        rw [op_c4 p1303 p1304 p1303 p1304 hm1192 hm1205 hm1218]
        rw [op_free (nf_c1 (nf_l (nf_r (nf_l (nf_r hv3))))) (nf_c2 (nf_l (nf_r (nf_l (nf_r hv3))))) (nf_c3 (nf_l (nf_r (nf_l (nf_r hv3))))) (nf_c4 (nf_l (nf_r (nf_l (nf_r hv3))))) (nf_c5 (nf_l (nf_r (nf_l (nf_r hv3)))))]
        rw [op_c5 p1303 p1304 hm713 hm829 hm945 hm1061]
      by_cases hm1250 : c5 (node (node p1303 (node p1304 p1304)) (node v0 v0)) v1
      · obtain ⟨p1320, p1321, ea1251, eb1252⟩ := c5_elim hm1250
        have e1253 := Tr.node.inj ea1251
        have e1254 := Tr.node.inj e1253.1
        have e1255 := (e1254.1).symm
        subst e1255
        have e1256 := Tr.node.inj e1254.2
        have e1257 := (e1256.1).symm
        subst e1257
        have e1258 := e1253.2
        subst e1258
        have e1259 := (eb1252).symm
        subst e1259
        rw [op_c5 p1320 (node v0 v0) hm1192 hm1205 hm1218 hm1235]
        have hn1260 := ref42 p1320 v0
        have hn1261 := ref43 p1320 v0
        have hn1262 := ref44 p1320 v0
        have hn1263 := ref45 p1320 v0
        have hn1264 := ref46 p1320 v0
        rw [op_free hn1260 hn1261 hn1262 hn1263 hn1264]
        have hn1265 := ref47 p1320 v0
        have hn1266 := ref48 p1320 v0
        rw [op_c3 p1320 (node v0 v0) (node p1320 (node (node v0 v0) (node v0 v0))) v0 hn1265 hn1266]
      rw [op_free hm1192 hm1205 hm1218 hm1235 hm1250]
      have hn1267 := ref75 v1 p1303 p1304 v0
      have hn1268 := ref76 v1 p1303 p1304 v0
      have hn1269 := ref77 v1 p1303 p1304 v0
      have hn1270 := ref78 v1 p1303 p1304 v0
      have hn1271 := ref79 v1 p1303 p1304 v0
      rw [op_free hn1267 hn1268 hn1269 hn1270 hn1271]
      by_cases hm1272 : c1 v1 (node v1 (node (node (node p1303 (node p1304 p1304)) (node v0 v0)) v1))
      · obtain ⟨p1322, p1323, p1324, p1325, ea1273, eb1274⟩ := c1_elim hm1272
        have e1275 := ea1273
        subst e1275
        have e1276 := Tr.node.inj eb1274
        have e1277 := Tr.node.inj e1276.2
        have e1278 := Tr.node.inj e1277.1
        have e1279 := Tr.node.inj e1278.1
        have e1280 := e1279.1
        subst e1280
        have e1281 := Tr.node.inj e1279.2
        have e1282 := (e1281.1).symm
        subst e1282
        have e1283 := e1281.2
        subst e1283
        have e1284 := Tr.node.inj e1278.2
        have e1285 := e1284.1
        subst e1285
        rw [op_c1 v1 p1303 v1 v0]
      rw [op_c2 v1 (node p1303 (node p1304 p1304)) v0 hm1272]
    rw [op_free hm713 hm829 hm945 hm1061 hm1177]
    have hn1286 := ref1 v0
    have hn1287 := ref2 v0
    have hn1288 := ref3 v0
    have hn1289 := ref4 v0
    have hn1290 := ref5 v0
    rw [op_free hn1286 hn1287 hn1288 hn1289 hn1290]
    have hn1291 := ref80 v2 p1187 v0
    have hn1292 := ref81 v2 p1187 v0
    have hn1293 := ref82 v2 p1187 v0
    have hn1294 := ref83 v2 p1187 v0
    have hn1295 := ref84 v2 p1187 v0
    rw [op_free hn1291 hn1292 hn1293 hn1294 hn1295]
    by_cases hm1296 : c1 (node (node v2 p1187) (node v0 v0)) v1
    · obtain ⟨p1326, p1327, p1328, p1329, ea1297, eb1298⟩ := c1_elim hm1296
      have e1299 := ea1297
      subst e1299
      have e1300 := (eb1298).symm
      subst e1300
      rw [op_c1 (node (node v2 p1187) (node v0 v0)) p1327 p1328 p1329]
      have hn1301 := ref85 v2 p1187 v0 p1327 p1328 p1329
      have hn1302 := ref86 v2 p1187 v0 p1327 p1328 p1329
      have hn1303 := ref87 v2 p1187 v0 p1327 p1328 p1329
      have hn1304 := ref88 v2 p1187 v0 p1327 p1328 p1329
      have hn1305 := ref89 v2 p1187 v0 p1327 p1328 p1329
      rw [op_free hn1301 hn1302 hn1303 hn1304 hn1305]
      have hn1306 := ref90 v2 p1187 v0 p1327 p1328 p1329
      have hn1307 := ref91 v2 p1187 v0 p1327 p1328 p1329
      have hn1308 := ref92 v2 p1187 v0 p1327 p1328 p1329
      rw [op_c4 (node v2 p1187) v0 (node p1327 (node (node (node v2 p1187) (node v0 v0)) p1328)) p1329 hn1306 hn1307 hn1308]
    by_cases hm1309 : c2 (node (node v2 p1187) (node v0 v0)) v1
    · obtain ⟨p1330, p1331, p1332, ea1310, eb1311⟩ := c2_elim hm1309
      have e1312 := ea1310
      subst e1312
      have e1313 := (eb1311).symm
      subst e1313
      rw [op_c2 (node (node v2 p1187) (node v0 v0)) p1331 p1332 hm1296]
      have hn1314 := ref93 v2 p1187 v0 p1331 p1332
      have hn1315 := ref94 v2 p1187 v0 p1331 p1332
      have hn1316 := ref95 v2 p1187 v0 p1331 p1332
      have hn1317 := ref96 v2 p1187 v0 p1331 p1332
      have hn1318 := ref97 v2 p1187 v0 p1331 p1332
      rw [op_free hn1314 hn1315 hn1316 hn1317 hn1318]
      have hn1319 := ref98 v2 p1187 v0 p1331 p1332
      have hn1320 := ref99 v2 p1187 v0 p1331 p1332
      have hn1321 := ref100 v2 p1187 v0 p1331 p1332
      rw [op_c4 (node v2 p1187) v0 p1331 p1332 hn1319 hn1320 hn1321]
    by_cases hm1322 : c3 (node (node v2 p1187) (node v0 v0)) v1
    · obtain ⟨p1333, p1334, p1335, p1336, ea1323, eb1324⟩ := c3_elim hm1322
      have e1325 := Tr.node.inj ea1323
      have e1326 := Tr.node.inj e1325.1
      have e1327 := (e1326.1).symm
      subst e1327
      have e1328 := (e1326.2).symm
      subst e1328
      have e1329 := e1325.2
      subst e1329
      have e1330 := (eb1324).symm
      subst e1330
      rw [op_c3 p1333 (node v0 v0) p1335 p1336 hm1296 hm1309]
      have hn1331 := ref27 p1333 v0 p1335 p1336
      have hn1332 := ref28 p1333 v0 p1335 p1336
      have hn1333 := ref29 p1333 v0 p1335 p1336
      have hn1334 := ref30 p1333 v0 p1335 p1336
      have hn1335 := ref31 p1333 v0 p1335 p1336
      rw [op_free hn1331 hn1332 hn1333 hn1334 hn1335]
      have hn1336 := ref32 p1333 v0 p1335 p1336
      have hn1337 := ref33 p1333 v0 p1335 p1336
      rw [op_c3 (node p1333 (node (node v0 v0) (node v0 v0))) p1335 p1336 v0 hn1336 hn1337]
    by_cases hm1338 : c4 (node (node v2 p1187) (node v0 v0)) v1
    · obtain ⟨p1337, p1338, p1339, p1340, ea1339, eb1340⟩ := c4_elim hm1338
      have e1341 := Tr.node.inj ea1339
      have e1342 := Tr.node.inj e1341.1
      have e1343 := e1342.1
      subst e1343
      have e1344 := (e1342.2).symm
      subst e1344
      have e1345 := Tr.node.inj e1341.2
      have e1346 := (e1345.1).symm
      subst e1346
      have e1347 := Tr.node.inj e1345.2
      have e1348 := (e1347.1).symm
      subst e1348
      have e1349 := Tr.node.inj e1347.2
      have e1350 := (e1349.1).symm
      subst e1350
      have e1351 := (eb1340).symm
      subst e1351
      rw [op_c4 v2 p1338 v2 p1338 hm1296 hm1309 hm1322]
      have hn1352 := ref34 v2 p1338
      have hn1353 := ref35 v2 p1338
      have hn1354 := ref36 v2 p1338
      have hn1355 := ref37 v2 p1338
      have hn1356 := ref38 v2 p1338
      rw [op_free hn1352 hn1353 hn1354 hn1355 hn1356]
      have hn1357 := ref39 v2 p1338
      have hn1358 := ref40 v2 p1338
      by_cases hm1359 : c3 (node (node (node v2 (node p1338 p1338)) (node (node v2 (node p1338 p1338)) (node v2 (node p1338 p1338)))) p1338) (node (node (node (node v2 (node p1338 p1338)) (node (node v2 (node p1338 p1338)) (node v2 (node p1338 p1338)))) p1338) p1338)
      · obtain ⟨p1341, p1342, p1343, p1344, ea1360, eb1361⟩ := c3_elim hm1359
        have e1362 := Tr.node.inj ea1360
        have e1363 := Tr.node.inj e1362.1
        have e1364 := Tr.node.inj e1363.1
        have e1365 := (e1364.1).symm
        subst e1365
        have e1366 := Tr.node.inj e1364.2
        have e1367 := e1366.1
        subst e1367
        have e1368 := Tr.node.inj e1363.2
        have e1369 := e1368.1
        subst e1369
        have e1370 := e1362.2
        subst e1370
        rw [op_c3 p1341 p1338 p1338 (node (node p1341 (node p1338 p1338)) (node p1338 p1338)) hn1357 hn1358]
      have hn1371 := ref41 v2 p1338
      rw [op_c5 v2 p1338 hn1357 hn1358 hm1359 hn1371]
    by_cases hm1372 : c5 (node (node v2 p1187) (node v0 v0)) v1
    · obtain ⟨p1345, p1346, ea1373, eb1374⟩ := c5_elim hm1372
      have e1375 := Tr.node.inj ea1373
      have e1376 := Tr.node.inj e1375.1
      have e1377 := (e1376.1).symm
      subst e1377
      have e1378 := (e1376.2).symm
      subst e1378
      have e1379 := e1375.2
      subst e1379
      have e1380 := (eb1374).symm
      subst e1380
      rw [op_c5 p1345 (node v0 v0) hm1296 hm1309 hm1322 hm1338]
      have hn1381 := ref42 p1345 v0
      have hn1382 := ref43 p1345 v0
      have hn1383 := ref44 p1345 v0
      have hn1384 := ref45 p1345 v0
      have hn1385 := ref46 p1345 v0
      rw [op_free hn1381 hn1382 hn1383 hn1384 hn1385]
      have hn1386 := ref47 p1345 v0
      have hn1387 := ref48 p1345 v0
      rw [op_c3 p1345 (node v0 v0) (node p1345 (node (node v0 v0) (node v0 v0))) v0 hn1386 hn1387]
    rw [op_free hm1296 hm1309 hm1322 hm1338 hm1372]
    have hn1388 := ref101 v1 v2 p1187 v0
    have hn1389 := ref102 v1 v2 p1187 v0
    have hn1390 := ref103 v1 v2 p1187 v0
    have hn1391 := ref104 v1 v2 p1187 v0
    have hn1392 := ref105 v1 v2 p1187 v0
    rw [op_free hn1388 hn1389 hn1390 hn1391 hn1392]
    by_cases hm1393 : c1 v1 (node v1 (node (node (node v2 p1187) (node v0 v0)) v1))
    · obtain ⟨p1347, p1348, p1349, p1350, ea1394, eb1395⟩ := c1_elim hm1393
      have e1396 := ea1394
      subst e1396
      have e1397 := Tr.node.inj eb1395
      have e1398 := Tr.node.inj e1397.2
      have e1399 := Tr.node.inj e1398.1
      have e1400 := Tr.node.inj e1399.1
      have e1401 := e1400.1
      subst e1401
      have e1402 := (e1400.2).symm
      subst e1402
      have e1403 := Tr.node.inj e1399.2
      have e1404 := e1403.1
      subst e1404
      rw [op_c1 v1 v2 p1349 v0]
    rw [op_c2 v1 (node v2 p1187) v0 hm1393]
  by_cases hm1405 : c3 v1 v3
  · obtain ⟨p1351, p1352, p1353, p1354, ea1406, eb1407⟩ := c3_elim hm1405
    have e1408 := (ea1406).symm
    subst e1408
    have e1409 := (eb1407).symm
    subst e1409
    rw [op_c3 p1351 p1352 p1353 p1354 hm11 hm708]
    by_cases hm1410 : c1 v2 p1354
    · obtain ⟨p1355, p1356, p1357, p1358, ea1411, eb1412⟩ := c1_elim hm1410
      have e1413 := ea1411
      subst e1413
      have e1414 := (eb1412).symm
      subst e1414
      rw [op_c1 v2 p1356 p1357 p1358]
      have hn1415 := ref1 v0
      have hn1416 := ref2 v0
      have hn1417 := ref3 v0
      have hn1418 := ref4 v0
      have hn1419 := ref5 v0
      rw [op_free hn1415 hn1416 hn1417 hn1418 hn1419]
      have hn1420 := ref6 p1358 v0
      have hn1421 := ref7 p1358 v0
      have hn1422 := ref8 p1358 v0
      have hn1423 := ref9 p1358 v0
      have hn1424 := ref10 p1358 v0
      rw [op_free hn1420 hn1421 hn1422 hn1423 hn1424]
      have hn1425 := ref106 p1358 v0 p1351 p1352 p1353 v2 p1356 p1357
      have hn1426 := ref107 p1358 v0 p1351 p1352 p1353 v2 p1356 p1357
      have hn1427 := ref108 p1358 v0 p1351 p1352 p1353 v2 p1356 p1357
      have hn1428 := ref109 p1358 v0 p1351 p1352 p1353 v2 p1356 p1357
      have hn1429 := ref110 p1358 v0 p1351 p1352 p1353 v2 p1356 p1357
      rw [op_free hn1425 hn1426 hn1427 hn1428 hn1429]
      have hn1430 := ref111 p1351 p1352 p1353 v2 p1356 p1357 p1358 v0
      have hn1431 := ref112 p1351 p1352 p1353 v2 p1356 p1357 p1358 v0
      have hn1432 := ref113 p1351 p1352 p1353 v2 p1356 p1357 p1358 v0
      have hn1433 := ref114 p1351 p1352 p1353 v2 p1356 p1357 p1358 v0
      have hn1434 := ref115 p1351 p1352 p1353 v2 p1356 p1357 p1358 v0
      rw [op_free hn1430 hn1431 hn1432 hn1433 hn1434]
      have hn1435 := ref116 p1351 p1352 p1353 v2 p1356 p1357 p1358 v0
      rw [op_c2 (node (node (node (node p1351 (node p1352 p1352)) (node p1353 p1353)) (node (node v2 (node (node (node p1356 (node v2 p1357)) (node p1358 p1358)) v2)) (node v2 (node (node (node p1356 (node v2 p1357)) (node p1358 p1358)) v2)))) p1352) p1358 v0 hn1435]
    by_cases hm1436 : c2 v2 p1354
    · obtain ⟨p1359, p1360, p1361, ea1437, eb1438⟩ := c2_elim hm1436
      have e1439 := ea1437
      subst e1439
      have e1440 := (eb1438).symm
      subst e1440
      rw [op_c2 v2 p1360 p1361 hm1410]
      have hn1441 := ref1 v0
      have hn1442 := ref2 v0
      have hn1443 := ref3 v0
      have hn1444 := ref4 v0
      have hn1445 := ref5 v0
      rw [op_free hn1441 hn1442 hn1443 hn1444 hn1445]
      have hn1446 := ref6 p1361 v0
      have hn1447 := ref7 p1361 v0
      have hn1448 := ref8 p1361 v0
      have hn1449 := ref9 p1361 v0
      have hn1450 := ref10 p1361 v0
      rw [op_free hn1446 hn1447 hn1448 hn1449 hn1450]
      have hn1451 := ref117 p1361 v0 p1351 p1352 p1353 v2 p1360
      have hn1452 := ref118 p1361 v0 p1351 p1352 p1353 v2 p1360
      have hn1453 := ref119 p1361 v0 p1351 p1352 p1353 v2 p1360
      have hn1454 := ref120 p1361 v0 p1351 p1352 p1353 v2 p1360
      have hn1455 := ref121 p1361 v0 p1351 p1352 p1353 v2 p1360
      rw [op_free hn1451 hn1452 hn1453 hn1454 hn1455]
      have hn1456 := ref122 p1351 p1352 p1353 v2 p1360 p1361 v0
      have hn1457 := ref123 p1351 p1352 p1353 v2 p1360 p1361 v0
      have hn1458 := ref124 p1351 p1352 p1353 v2 p1360 p1361 v0
      have hn1459 := ref125 p1351 p1352 p1353 v2 p1360 p1361 v0
      have hn1460 := ref126 p1351 p1352 p1353 v2 p1360 p1361 v0
      rw [op_free hn1456 hn1457 hn1458 hn1459 hn1460]
      have hn1461 := ref127 p1351 p1352 p1353 v2 p1360 p1361 v0
      rw [op_c2 (node (node (node (node p1351 (node p1352 p1352)) (node p1353 p1353)) (node (node v2 (node (node p1360 (node p1361 p1361)) v2)) (node v2 (node (node p1360 (node p1361 p1361)) v2)))) p1352) p1361 v0 hn1461]
    by_cases hm1462 : c3 v2 p1354
    · obtain ⟨p1362, p1363, p1364, p1365, ea1463, eb1464⟩ := c3_elim hm1462
      have e1465 := (ea1463).symm
      subst e1465
      have e1466 := (eb1464).symm
      subst e1466
      rw [op_c3 p1362 p1363 p1364 p1365 hm1410 hm1436]
      have hn1467 := ref1 v0
      have hn1468 := ref2 v0
      have hn1469 := ref3 v0
      have hn1470 := ref4 v0
      have hn1471 := ref5 v0
      rw [op_free hn1467 hn1468 hn1469 hn1470 hn1471]
      have hn1472 := ref6 p1365 v0
      have hn1473 := ref7 p1365 v0
      have hn1474 := ref8 p1365 v0
      have hn1475 := ref9 p1365 v0
      have hn1476 := ref10 p1365 v0
      rw [op_free hn1472 hn1473 hn1474 hn1475 hn1476]
      have hn1477 := ref128 p1365 v0 p1351 p1352 p1353 p1362 p1363 p1364
      have hn1478 := ref129 p1365 v0 p1351 p1352 p1353 p1362 p1363 p1364
      have hn1479 := ref130 p1365 v0 p1351 p1352 p1353 p1362 p1363 p1364
      have hn1480 := ref131 p1365 v0 p1351 p1352 p1353 p1362 p1363 p1364
      have hn1481 := ref132 p1365 v0 p1351 p1352 p1353 p1362 p1363 p1364
      rw [op_free hn1477 hn1478 hn1479 hn1480 hn1481]
      have hn1482 := ref133 p1351 p1352 p1353 p1362 p1363 p1364 p1365 v0
      have hn1483 := ref134 p1351 p1352 p1353 p1362 p1363 p1364 p1365 v0
      have hn1484 := ref135 p1351 p1352 p1353 p1362 p1363 p1364 p1365 v0
      have hn1485 := ref136 p1351 p1352 p1353 p1362 p1363 p1364 p1365 v0
      have hn1486 := ref137 p1351 p1352 p1353 p1362 p1363 p1364 p1365 v0
      rw [op_free hn1482 hn1483 hn1484 hn1485 hn1486]
      have hn1487 := ref138 p1351 p1352 p1353 p1362 p1363 p1364 p1365 v0
      rw [op_c2 (node (node (node (node p1351 (node p1352 p1352)) (node p1353 p1353)) (node (node (node (node (node (node p1362 (node p1363 p1363)) (node p1364 p1364)) (node p1365 p1365)) p1363) p1364) (node (node (node (node (node p1362 (node p1363 p1363)) (node p1364 p1364)) (node p1365 p1365)) p1363) p1364))) p1352) p1365 v0 hn1487]
    by_cases hm1488 : c4 v2 p1354
    · obtain ⟨p1366, p1367, p1368, p1369, ea1489, eb1490⟩ := c4_elim hm1488
      have e1491 := (ea1489).symm
      subst e1491
      have e1492 := (eb1490).symm
      subst e1492
      rw [op_c4 p1366 p1367 p1368 p1369 hm1410 hm1436 hm1462]
      have hn1493 := ref1 v0
      have hn1494 := ref2 v0
      have hn1495 := ref3 v0
      have hn1496 := ref4 v0
      have hn1497 := ref5 v0
      rw [op_free hn1493 hn1494 hn1495 hn1496 hn1497]
      have hn1498 := ref6 p1367 v0
      have hn1499 := ref7 p1367 v0
      have hn1500 := ref8 p1367 v0
      have hn1501 := ref9 p1367 v0
      have hn1502 := ref10 p1367 v0
      rw [op_free hn1498 hn1499 hn1500 hn1501 hn1502]
      have hn1503 := ref139 p1367 v0 p1351 p1352 p1353 p1366 p1368 p1369
      have hn1504 := ref140 p1367 v0 p1351 p1352 p1353 p1366 p1368 p1369
      have hn1505 := ref141 p1367 v0 p1351 p1352 p1353 p1366 p1368 p1369
      have hn1506 := ref142 p1367 v0 p1351 p1352 p1353 p1366 p1368 p1369
      have hn1507 := ref143 p1367 v0 p1351 p1352 p1353 p1366 p1368 p1369
      rw [op_free hn1503 hn1504 hn1505 hn1506 hn1507]
      have hn1508 := ref144 p1351 p1352 p1353 p1366 p1367 p1368 p1369 v0
      have hn1509 := ref145 p1351 p1352 p1353 p1366 p1367 p1368 p1369 v0
      have hn1510 := ref146 p1351 p1352 p1353 p1366 p1367 p1368 p1369 v0
      have hn1511 := ref147 p1351 p1352 p1353 p1366 p1367 p1368 p1369 v0
      have hn1512 := ref148 p1351 p1352 p1353 p1366 p1367 p1368 p1369 v0
      rw [op_free hn1508 hn1509 hn1510 hn1511 hn1512]
      have hn1513 := ref149 p1351 p1352 p1353 p1366 p1367 p1368 p1369 v0
      rw [op_c2 (node (node (node (node p1351 (node p1352 p1352)) (node p1353 p1353)) (node (node (node (node p1366 (node p1367 p1367)) (node (node p1368 (node p1369 p1369)) (node p1366 (node p1367 p1367)))) p1369) (node (node (node p1366 (node p1367 p1367)) (node (node p1368 (node p1369 p1369)) (node p1366 (node p1367 p1367)))) p1369))) p1352) p1367 v0 hn1513]
    by_cases hm1514 : c5 v2 p1354
    · obtain ⟨p1370, p1371, ea1515, eb1516⟩ := c5_elim hm1514
      have e1517 := (ea1515).symm
      subst e1517
      have e1518 := (eb1516).symm
      subst e1518
      rw [op_c5 p1370 p1371 hm1410 hm1436 hm1462 hm1488]
      have hn1519 := ref1 v0
      have hn1520 := ref2 v0
      have hn1521 := ref3 v0
      have hn1522 := ref4 v0
      have hn1523 := ref5 v0
      rw [op_free hn1519 hn1520 hn1521 hn1522 hn1523]
      have hn1524 := ref54 p1370 p1371 v0
      have hn1525 := ref55 p1370 p1371 v0
      have hn1526 := ref56 p1370 p1371 v0
      have hn1527 := ref57 p1370 p1371 v0
      have hn1528 := ref58 p1370 p1371 v0
      rw [op_free hn1524 hn1525 hn1526 hn1527 hn1528]
      have hn1529 := ref150 p1370 p1371 v0 p1351 p1352 p1353
      have hn1530 := ref151 p1370 p1371 v0 p1351 p1352 p1353
      have hn1531 := ref152 p1370 p1371 v0 p1351 p1352 p1353
      have hn1532 := ref153 p1370 p1371 v0 p1351 p1352 p1353
      have hn1533 := ref154 p1370 p1371 v0 p1351 p1352 p1353
      rw [op_free hn1529 hn1530 hn1531 hn1532 hn1533]
      have hn1534 := ref155 p1351 p1352 p1353 p1370 p1371 v0
      have hn1535 := ref156 p1351 p1352 p1353 p1370 p1371 v0
      have hn1536 := ref157 p1351 p1352 p1353 p1370 p1371 v0
      have hn1537 := ref158 p1351 p1352 p1353 p1370 p1371 v0
      have hn1538 := ref159 p1351 p1352 p1353 p1370 p1371 v0
      rw [op_free hn1534 hn1535 hn1536 hn1537 hn1538]
      have hn1539 := ref160 p1351 p1352 p1353 p1370 p1371 v0
      rw [op_c2 (node (node (node (node p1351 (node p1352 p1352)) (node p1353 p1353)) (node (node (node (node (node p1370 (node p1371 p1371)) (node (node p1370 (node p1371 p1371)) (node p1370 (node p1371 p1371)))) p1371) p1371) (node (node (node (node p1370 (node p1371 p1371)) (node (node p1370 (node p1371 p1371)) (node p1370 (node p1371 p1371)))) p1371) p1371))) p1352) (node p1370 (node p1371 p1371)) v0 hn1539]
    rw [op_free hm1410 hm1436 hm1462 hm1488 hm1514]
    have hn1540 := ref1 v0
    have hn1541 := ref2 v0
    have hn1542 := ref3 v0
    have hn1543 := ref4 v0
    have hn1544 := ref5 v0
    rw [op_free hn1540 hn1541 hn1542 hn1543 hn1544]
    have hn1545 := ref80 v2 p1354 v0
    have hn1546 := ref81 v2 p1354 v0
    have hn1547 := ref82 v2 p1354 v0
    have hn1548 := ref83 v2 p1354 v0
    have hn1549 := ref84 v2 p1354 v0
    rw [op_free hn1545 hn1546 hn1547 hn1548 hn1549]
    have hn1550 := ref161 v2 p1354 v0 p1351 p1352 p1353
    have hn1551 := ref162 v2 p1354 v0 p1351 p1352 p1353
    by_cases hm1552 : c3 (node (node v2 p1354) (node v0 v0)) (node (node (node (node p1351 (node p1352 p1352)) (node p1353 p1353)) (node p1354 p1354)) p1352)
    · obtain ⟨p1372, p1373, p1374, p1375, ea1553, eb1554⟩ := c3_elim hm1552
      have e1555 := Tr.node.inj ea1553
      have e1556 := Tr.node.inj e1555.1
      have e1557 := (e1556.1).symm
      subst e1557
      have e1558 := (e1556.2).symm
      subst e1558
      have e1559 := e1555.2
      subst e1559
      have e1560 := Tr.node.inj eb1554
      have e1561 := Tr.node.inj e1560.1
      have e1562 := Tr.node.inj e1561.1
      have e1563 := Tr.node.inj e1562.1
      have e1564 := (e1563.1).symm
      subst e1564
      have e1565 := Tr.node.inj e1563.2
      have e1566 := e1565.1
      subst e1566
      have e1567 := Tr.node.inj e1562.2
      have e1568 := e1567.1
      subst e1568
      have e1569 := Tr.node.inj e1561.2
      have e1570 := e1569.1
      subst e1570
      rw [op_c3 p1372 (node (node p1353 p1353) (node p1353 p1353)) p1352 p1353 hn1550 hn1551]
      rw [op_free (nf_c1 hv3) (nf_c2 hv3) (nf_c3 hv3) (nf_c4 hv3) (nf_c5 hv3)]
      rw [op_c3 (node p1372 (node (node (node p1353 p1353) (node p1353 p1353)) (node (node p1353 p1353) (node p1353 p1353)))) p1352 p1353 (node p1353 p1353) hm11 hm708]
    have hn1571 := ref163 v2 p1354 v0 p1351 p1352 p1353
    have hn1572 := ref164 v2 p1354 v0 p1351 p1352 p1353
    rw [op_free hn1550 hn1551 hm1552 hn1571 hn1572]
    have hn1573 := ref165 p1351 p1352 p1353 p1354 v2 v0
    have hn1574 := ref166 p1351 p1352 p1353 p1354 v2 v0
    have hn1575 := ref167 p1351 p1352 p1353 p1354 v2 v0
    have hn1576 := ref168 p1351 p1352 p1353 p1354 v2 v0
    have hn1577 := ref169 p1351 p1352 p1353 p1354 v2 v0
    rw [op_free hn1573 hn1574 hn1575 hn1576 hn1577]
    have hn1578 := ref170 p1351 p1352 p1353 p1354 v2 v0
    rw [op_c2 (node (node (node (node p1351 (node p1352 p1352)) (node p1353 p1353)) (node p1354 p1354)) p1352) (node v2 p1354) v0 hn1578]
  by_cases hm1579 : c4 v1 v3
  · obtain ⟨p1376, p1377, p1378, p1379, ea1580, eb1581⟩ := c4_elim hm1579
    have e1582 := (ea1580).symm
    subst e1582
    have e1583 := (eb1581).symm
    subst e1583
    rw [op_c4 p1376 p1377 p1378 p1379 hm11 hm708 hm1405]
    by_cases hm1584 : c1 v2 p1377
    · obtain ⟨p1380, p1381, p1382, p1383, ea1585, eb1586⟩ := c1_elim hm1584
      have e1587 := ea1585
      subst e1587
      have e1588 := (eb1586).symm
      subst e1588
      rw [op_c1 v2 p1381 p1382 p1383]
      have hn1589 := ref1 v0
      have hn1590 := ref2 v0
      have hn1591 := ref3 v0
      have hn1592 := ref4 v0
      have hn1593 := ref5 v0
      rw [op_free hn1589 hn1590 hn1591 hn1592 hn1593]
      have hn1594 := ref6 p1383 v0
      have hn1595 := ref7 p1383 v0
      have hn1596 := ref8 p1383 v0
      have hn1597 := ref9 p1383 v0
      have hn1598 := ref10 p1383 v0
      rw [op_free hn1594 hn1595 hn1596 hn1597 hn1598]
      by_cases hm1599 : c1 (node p1383 (node v0 v0)) (node (node p1376 (node (node v2 (node (node (node p1381 (node v2 p1382)) (node p1383 p1383)) v2)) (node v2 (node (node (node p1381 (node v2 p1382)) (node p1383 p1383)) v2)))) (node (node p1378 (node p1379 p1379)) (node p1376 (node (node v2 (node (node (node p1381 (node v2 p1382)) (node p1383 p1383)) v2)) (node v2 (node (node (node p1381 (node v2 p1382)) (node p1383 p1383)) v2))))))
      · obtain ⟨p1384, p1385, p1386, p1387, ea1600, eb1601⟩ := c1_elim hm1599
        have e1602 := ea1600
        subst e1602
        have e1603 := Tr.node.inj eb1601
        have e1604 := Tr.node.inj e1603.1
        have e1605 := e1604.1
        subst e1605
        have e1606 := Tr.node.inj e1604.2
        have e1607 := e1606.1
        subst e1607
        have e1608 := Tr.node.inj e1603.2
        have e1609 := Tr.node.inj e1608.1
        have e1610 := (e1609.1).symm
        subst e1610
        have e1611 := Tr.node.inj e1609.2
        have e1612 := e1611.1
        subst e1612
        rw [op_c1 (node p1376 (node (node v2 (node (node (node p1381 (node v2 p1382)) (node p1376 p1376)) v2)) (node v2 (node (node (node p1381 (node v2 p1382)) (node p1376 p1376)) v2)))) p1385 p1386 p1379]
        rw [op_free (nf_c1 hv3) (nf_c2 hv3) (nf_c3 hv3) (nf_c4 hv3) (nf_c5 hv3)]
        rw [op_c4 p1376 (node v2 (node (node (node p1381 (node v2 p1382)) (node p1376 p1376)) v2)) (node p1385 (node (node p1376 (node (node v2 (node (node (node p1381 (node v2 p1382)) (node p1376 p1376)) v2)) (node v2 (node (node (node p1381 (node v2 p1382)) (node p1376 p1376)) v2)))) p1386)) p1379 hm11 hm708 hm1405]
      by_cases hm1613 : c2 (node p1383 (node v0 v0)) (node (node p1376 (node (node v2 (node (node (node p1381 (node v2 p1382)) (node p1383 p1383)) v2)) (node v2 (node (node (node p1381 (node v2 p1382)) (node p1383 p1383)) v2)))) (node (node p1378 (node p1379 p1379)) (node p1376 (node (node v2 (node (node (node p1381 (node v2 p1382)) (node p1383 p1383)) v2)) (node v2 (node (node (node p1381 (node v2 p1382)) (node p1383 p1383)) v2))))))
      · obtain ⟨p1388, p1389, p1390, ea1614, eb1615⟩ := c2_elim hm1613
        have e1616 := ea1614
        subst e1616
        have e1617 := Tr.node.inj eb1615
        have e1618 := Tr.node.inj e1617.1
        have e1619 := e1618.1
        subst e1619
        have e1620 := Tr.node.inj e1618.2
        have e1621 := e1620.1
        subst e1621
        have e1622 := Tr.node.inj e1617.2
        have e1623 := Tr.node.inj e1622.1
        have e1624 := e1623.1
        subst e1624
        have e1625 := Tr.node.inj e1623.2
        have e1626 := e1625.1
        subst e1626
        rw [op_c2 (node p1376 (node (node v2 (node (node (node p1381 (node v2 p1382)) (node p1376 p1376)) v2)) (node v2 (node (node (node p1381 (node v2 p1382)) (node p1376 p1376)) v2)))) p1378 p1379 hm1599]
        rw [op_free (nf_c1 hv3) (nf_c2 hv3) (nf_c3 hv3) (nf_c4 hv3) (nf_c5 hv3)]
        rw [op_c4 p1376 (node v2 (node (node (node p1381 (node v2 p1382)) (node p1376 p1376)) v2)) p1378 p1379 hm11 hm708 hm1405]
      have hn1627 := ref171 p1383 v0 p1376 v2 p1381 p1382 p1378 p1379
      have hn1628 := ref172 p1383 v0 p1376 v2 p1381 p1382 p1378 p1379
      have hn1629 := ref173 p1383 v0 p1376 v2 p1381 p1382 p1378 p1379
      rw [op_free hm1599 hm1613 hn1627 hn1628 hn1629]
      have hn1630 := ref174 p1376 v2 p1381 p1382 p1383 p1378 p1379 v0
      have hn1631 := ref175 p1376 v2 p1381 p1382 p1383 p1378 p1379 v0
      have hn1632 := ref176 p1376 v2 p1381 p1382 p1383 p1378 p1379 v0
      have hn1633 := ref177 p1376 v2 p1381 p1382 p1383 p1378 p1379 v0
      have hn1634 := ref178 p1376 v2 p1381 p1382 p1383 p1378 p1379 v0
      rw [op_free hn1630 hn1631 hn1632 hn1633 hn1634]
      have hn1635 := ref179 p1376 v2 p1381 p1382 p1383 p1378 p1379 v0
      rw [op_c2 (node (node p1376 (node (node v2 (node (node (node p1381 (node v2 p1382)) (node p1383 p1383)) v2)) (node v2 (node (node (node p1381 (node v2 p1382)) (node p1383 p1383)) v2)))) (node (node p1378 (node p1379 p1379)) (node p1376 (node (node v2 (node (node (node p1381 (node v2 p1382)) (node p1383 p1383)) v2)) (node v2 (node (node (node p1381 (node v2 p1382)) (node p1383 p1383)) v2)))))) p1383 v0 hn1635]
    by_cases hm1636 : c2 v2 p1377
    · obtain ⟨p1391, p1392, p1393, ea1637, eb1638⟩ := c2_elim hm1636
      have e1639 := ea1637
      subst e1639
      have e1640 := (eb1638).symm
      subst e1640
      rw [op_c2 v2 p1392 p1393 hm1584]
      have hn1641 := ref1 v0
      have hn1642 := ref2 v0
      have hn1643 := ref3 v0
      have hn1644 := ref4 v0
      have hn1645 := ref5 v0
      rw [op_free hn1641 hn1642 hn1643 hn1644 hn1645]
      have hn1646 := ref6 p1393 v0
      have hn1647 := ref7 p1393 v0
      have hn1648 := ref8 p1393 v0
      have hn1649 := ref9 p1393 v0
      have hn1650 := ref10 p1393 v0
      rw [op_free hn1646 hn1647 hn1648 hn1649 hn1650]
      by_cases hm1651 : c1 (node p1393 (node v0 v0)) (node (node p1376 (node (node v2 (node (node p1392 (node p1393 p1393)) v2)) (node v2 (node (node p1392 (node p1393 p1393)) v2)))) (node (node p1378 (node p1379 p1379)) (node p1376 (node (node v2 (node (node p1392 (node p1393 p1393)) v2)) (node v2 (node (node p1392 (node p1393 p1393)) v2))))))
      · obtain ⟨p1394, p1395, p1396, p1397, ea1652, eb1653⟩ := c1_elim hm1651
        have e1654 := ea1652
        subst e1654
        have e1655 := Tr.node.inj eb1653
        have e1656 := Tr.node.inj e1655.1
        have e1657 := e1656.1
        subst e1657
        have e1658 := Tr.node.inj e1656.2
        have e1659 := e1658.1
        subst e1659
        have e1660 := Tr.node.inj e1655.2
        have e1661 := Tr.node.inj e1660.1
        have e1662 := (e1661.1).symm
        subst e1662
        have e1663 := Tr.node.inj e1661.2
        have e1664 := e1663.1
        subst e1664
        rw [op_c1 (node p1376 (node (node v2 (node (node p1392 (node p1376 p1376)) v2)) (node v2 (node (node p1392 (node p1376 p1376)) v2)))) p1395 p1396 p1379]
        rw [op_free (nf_c1 hv3) (nf_c2 hv3) (nf_c3 hv3) (nf_c4 hv3) (nf_c5 hv3)]
        rw [op_c4 p1376 (node v2 (node (node p1392 (node p1376 p1376)) v2)) (node p1395 (node (node p1376 (node (node v2 (node (node p1392 (node p1376 p1376)) v2)) (node v2 (node (node p1392 (node p1376 p1376)) v2)))) p1396)) p1379 hm11 hm708 hm1405]
      by_cases hm1665 : c2 (node p1393 (node v0 v0)) (node (node p1376 (node (node v2 (node (node p1392 (node p1393 p1393)) v2)) (node v2 (node (node p1392 (node p1393 p1393)) v2)))) (node (node p1378 (node p1379 p1379)) (node p1376 (node (node v2 (node (node p1392 (node p1393 p1393)) v2)) (node v2 (node (node p1392 (node p1393 p1393)) v2))))))
      · obtain ⟨p1398, p1399, p1400, ea1666, eb1667⟩ := c2_elim hm1665
        have e1668 := ea1666
        subst e1668
        have e1669 := Tr.node.inj eb1667
        have e1670 := Tr.node.inj e1669.1
        have e1671 := e1670.1
        subst e1671
        have e1672 := Tr.node.inj e1670.2
        have e1673 := e1672.1
        subst e1673
        have e1674 := Tr.node.inj e1669.2
        have e1675 := Tr.node.inj e1674.1
        have e1676 := e1675.1
        subst e1676
        have e1677 := Tr.node.inj e1675.2
        have e1678 := e1677.1
        subst e1678
        rw [op_c2 (node p1376 (node (node v2 (node (node p1392 (node p1376 p1376)) v2)) (node v2 (node (node p1392 (node p1376 p1376)) v2)))) p1378 p1379 hm1651]
        rw [op_free (nf_c1 hv3) (nf_c2 hv3) (nf_c3 hv3) (nf_c4 hv3) (nf_c5 hv3)]
        rw [op_c4 p1376 (node v2 (node (node p1392 (node p1376 p1376)) v2)) p1378 p1379 hm11 hm708 hm1405]
      have hn1679 := ref180 p1393 v0 p1376 v2 p1392 p1378 p1379
      have hn1680 := ref181 p1393 v0 p1376 v2 p1392 p1378 p1379
      have hn1681 := ref182 p1393 v0 p1376 v2 p1392 p1378 p1379
      rw [op_free hm1651 hm1665 hn1679 hn1680 hn1681]
      have hn1682 := ref183 p1376 v2 p1392 p1393 p1378 p1379 v0
      have hn1683 := ref184 p1376 v2 p1392 p1393 p1378 p1379 v0
      have hn1684 := ref185 p1376 v2 p1392 p1393 p1378 p1379 v0
      have hn1685 := ref186 p1376 v2 p1392 p1393 p1378 p1379 v0
      have hn1686 := ref187 p1376 v2 p1392 p1393 p1378 p1379 v0
      rw [op_free hn1682 hn1683 hn1684 hn1685 hn1686]
      have hn1687 := ref188 p1376 v2 p1392 p1393 p1378 p1379 v0
      rw [op_c2 (node (node p1376 (node (node v2 (node (node p1392 (node p1393 p1393)) v2)) (node v2 (node (node p1392 (node p1393 p1393)) v2)))) (node (node p1378 (node p1379 p1379)) (node p1376 (node (node v2 (node (node p1392 (node p1393 p1393)) v2)) (node v2 (node (node p1392 (node p1393 p1393)) v2)))))) p1393 v0 hn1687]
    by_cases hm1688 : c3 v2 p1377
    · obtain ⟨p1401, p1402, p1403, p1404, ea1689, eb1690⟩ := c3_elim hm1688
      have e1691 := (ea1689).symm
      subst e1691
      have e1692 := (eb1690).symm
      subst e1692
      rw [op_c3 p1401 p1402 p1403 p1404 hm1584 hm1636]
      have hn1693 := ref1 v0
      have hn1694 := ref2 v0
      have hn1695 := ref3 v0
      have hn1696 := ref4 v0
      have hn1697 := ref5 v0
      rw [op_free hn1693 hn1694 hn1695 hn1696 hn1697]
      have hn1698 := ref6 p1404 v0
      have hn1699 := ref7 p1404 v0
      have hn1700 := ref8 p1404 v0
      have hn1701 := ref9 p1404 v0
      have hn1702 := ref10 p1404 v0
      rw [op_free hn1698 hn1699 hn1700 hn1701 hn1702]
      by_cases hm1703 : c1 (node p1404 (node v0 v0)) (node (node p1376 (node (node (node (node (node (node p1401 (node p1402 p1402)) (node p1403 p1403)) (node p1404 p1404)) p1402) p1403) (node (node (node (node (node p1401 (node p1402 p1402)) (node p1403 p1403)) (node p1404 p1404)) p1402) p1403))) (node (node p1378 (node p1379 p1379)) (node p1376 (node (node (node (node (node (node p1401 (node p1402 p1402)) (node p1403 p1403)) (node p1404 p1404)) p1402) p1403) (node (node (node (node (node p1401 (node p1402 p1402)) (node p1403 p1403)) (node p1404 p1404)) p1402) p1403)))))
      · obtain ⟨p1405, p1406, p1407, p1408, ea1704, eb1705⟩ := c1_elim hm1703
        have e1706 := ea1704
        subst e1706
        have e1707 := Tr.node.inj eb1705
        have e1708 := Tr.node.inj e1707.1
        have e1709 := e1708.1
        subst e1709
        have e1710 := Tr.node.inj e1708.2
        have e1711 := e1710.1
        subst e1711
        have e1712 := Tr.node.inj e1707.2
        have e1713 := Tr.node.inj e1712.1
        have e1714 := (e1713.1).symm
        subst e1714
        have e1715 := Tr.node.inj e1713.2
        have e1716 := e1715.1
        subst e1716
        rw [op_c1 (node p1376 (node (node (node (node (node (node p1401 (node p1402 p1402)) (node p1403 p1403)) (node p1376 p1376)) p1402) p1403) (node (node (node (node (node p1401 (node p1402 p1402)) (node p1403 p1403)) (node p1376 p1376)) p1402) p1403))) p1406 p1407 p1379]
        rw [op_free (nf_c1 hv3) (nf_c2 hv3) (nf_c3 hv3) (nf_c4 hv3) (nf_c5 hv3)]
        rw [op_c4 p1376 (node (node (node (node (node p1401 (node p1402 p1402)) (node p1403 p1403)) (node p1376 p1376)) p1402) p1403) (node p1406 (node (node p1376 (node (node (node (node (node (node p1401 (node p1402 p1402)) (node p1403 p1403)) (node p1376 p1376)) p1402) p1403) (node (node (node (node (node p1401 (node p1402 p1402)) (node p1403 p1403)) (node p1376 p1376)) p1402) p1403))) p1407)) p1379 hm11 hm708 hm1405]
      by_cases hm1717 : c2 (node p1404 (node v0 v0)) (node (node p1376 (node (node (node (node (node (node p1401 (node p1402 p1402)) (node p1403 p1403)) (node p1404 p1404)) p1402) p1403) (node (node (node (node (node p1401 (node p1402 p1402)) (node p1403 p1403)) (node p1404 p1404)) p1402) p1403))) (node (node p1378 (node p1379 p1379)) (node p1376 (node (node (node (node (node (node p1401 (node p1402 p1402)) (node p1403 p1403)) (node p1404 p1404)) p1402) p1403) (node (node (node (node (node p1401 (node p1402 p1402)) (node p1403 p1403)) (node p1404 p1404)) p1402) p1403)))))
      · obtain ⟨p1409, p1410, p1411, ea1718, eb1719⟩ := c2_elim hm1717
        have e1720 := ea1718
        subst e1720
        have e1721 := Tr.node.inj eb1719
        have e1722 := Tr.node.inj e1721.1
        have e1723 := e1722.1
        subst e1723
        have e1724 := Tr.node.inj e1722.2
        have e1725 := e1724.1
        subst e1725
        have e1726 := Tr.node.inj e1721.2
        have e1727 := Tr.node.inj e1726.1
        have e1728 := e1727.1
        subst e1728
        have e1729 := Tr.node.inj e1727.2
        have e1730 := e1729.1
        subst e1730
        rw [op_c2 (node p1376 (node (node (node (node (node (node p1401 (node p1402 p1402)) (node p1403 p1403)) (node p1376 p1376)) p1402) p1403) (node (node (node (node (node p1401 (node p1402 p1402)) (node p1403 p1403)) (node p1376 p1376)) p1402) p1403))) p1378 p1379 hm1703]
        rw [op_free (nf_c1 hv3) (nf_c2 hv3) (nf_c3 hv3) (nf_c4 hv3) (nf_c5 hv3)]
        rw [op_c4 p1376 (node (node (node (node (node p1401 (node p1402 p1402)) (node p1403 p1403)) (node p1376 p1376)) p1402) p1403) p1378 p1379 hm11 hm708 hm1405]
      have hn1731 := ref189 p1404 v0 p1376 p1401 p1402 p1403 p1378 p1379
      have hn1732 := ref190 p1404 v0 p1376 p1401 p1402 p1403 p1378 p1379
      have hn1733 := ref191 p1404 v0 p1376 p1401 p1402 p1403 p1378 p1379
      rw [op_free hm1703 hm1717 hn1731 hn1732 hn1733]
      have hn1734 := ref192 p1376 p1401 p1402 p1403 p1404 p1378 p1379 v0
      have hn1735 := ref193 p1376 p1401 p1402 p1403 p1404 p1378 p1379 v0
      have hn1736 := ref194 p1376 p1401 p1402 p1403 p1404 p1378 p1379 v0
      have hn1737 := ref195 p1376 p1401 p1402 p1403 p1404 p1378 p1379 v0
      have hn1738 := ref196 p1376 p1401 p1402 p1403 p1404 p1378 p1379 v0
      rw [op_free hn1734 hn1735 hn1736 hn1737 hn1738]
      have hn1739 := ref197 p1376 p1401 p1402 p1403 p1404 p1378 p1379 v0
      rw [op_c2 (node (node p1376 (node (node (node (node (node (node p1401 (node p1402 p1402)) (node p1403 p1403)) (node p1404 p1404)) p1402) p1403) (node (node (node (node (node p1401 (node p1402 p1402)) (node p1403 p1403)) (node p1404 p1404)) p1402) p1403))) (node (node p1378 (node p1379 p1379)) (node p1376 (node (node (node (node (node (node p1401 (node p1402 p1402)) (node p1403 p1403)) (node p1404 p1404)) p1402) p1403) (node (node (node (node (node p1401 (node p1402 p1402)) (node p1403 p1403)) (node p1404 p1404)) p1402) p1403))))) p1404 v0 hn1739]
    by_cases hm1740 : c4 v2 p1377
    · obtain ⟨p1412, p1413, p1414, p1415, ea1741, eb1742⟩ := c4_elim hm1740
      have e1743 := (ea1741).symm
      subst e1743
      have e1744 := (eb1742).symm
      subst e1744
      rw [op_c4 p1412 p1413 p1414 p1415 hm1584 hm1636 hm1688]
      have hn1745 := ref1 v0
      have hn1746 := ref2 v0
      have hn1747 := ref3 v0
      have hn1748 := ref4 v0
      have hn1749 := ref5 v0
      rw [op_free hn1745 hn1746 hn1747 hn1748 hn1749]
      have hn1750 := ref6 p1413 v0
      have hn1751 := ref7 p1413 v0
      have hn1752 := ref8 p1413 v0
      have hn1753 := ref9 p1413 v0
      have hn1754 := ref10 p1413 v0
      rw [op_free hn1750 hn1751 hn1752 hn1753 hn1754]
      by_cases hm1755 : c1 (node p1413 (node v0 v0)) (node (node p1376 (node (node (node (node p1412 (node p1413 p1413)) (node (node p1414 (node p1415 p1415)) (node p1412 (node p1413 p1413)))) p1415) (node (node (node p1412 (node p1413 p1413)) (node (node p1414 (node p1415 p1415)) (node p1412 (node p1413 p1413)))) p1415))) (node (node p1378 (node p1379 p1379)) (node p1376 (node (node (node (node p1412 (node p1413 p1413)) (node (node p1414 (node p1415 p1415)) (node p1412 (node p1413 p1413)))) p1415) (node (node (node p1412 (node p1413 p1413)) (node (node p1414 (node p1415 p1415)) (node p1412 (node p1413 p1413)))) p1415)))))
      · obtain ⟨p1416, p1417, p1418, p1419, ea1756, eb1757⟩ := c1_elim hm1755
        have e1758 := ea1756
        subst e1758
        have e1759 := Tr.node.inj eb1757
        have e1760 := Tr.node.inj e1759.1
        have e1761 := e1760.1
        subst e1761
        have e1762 := Tr.node.inj e1760.2
        have e1763 := e1762.1
        subst e1763
        have e1764 := Tr.node.inj e1759.2
        have e1765 := Tr.node.inj e1764.1
        have e1766 := (e1765.1).symm
        subst e1766
        have e1767 := Tr.node.inj e1765.2
        have e1768 := e1767.1
        subst e1768
        rw [op_c1 (node p1376 (node (node (node (node p1412 (node p1376 p1376)) (node (node p1414 (node p1415 p1415)) (node p1412 (node p1376 p1376)))) p1415) (node (node (node p1412 (node p1376 p1376)) (node (node p1414 (node p1415 p1415)) (node p1412 (node p1376 p1376)))) p1415))) p1417 p1418 p1379]
        rw [op_free (nf_c1 hv3) (nf_c2 hv3) (nf_c3 hv3) (nf_c4 hv3) (nf_c5 hv3)]
        rw [op_c4 p1376 (node (node (node p1412 (node p1376 p1376)) (node (node p1414 (node p1415 p1415)) (node p1412 (node p1376 p1376)))) p1415) (node p1417 (node (node p1376 (node (node (node (node p1412 (node p1376 p1376)) (node (node p1414 (node p1415 p1415)) (node p1412 (node p1376 p1376)))) p1415) (node (node (node p1412 (node p1376 p1376)) (node (node p1414 (node p1415 p1415)) (node p1412 (node p1376 p1376)))) p1415))) p1418)) p1379 hm11 hm708 hm1405]
      by_cases hm1769 : c2 (node p1413 (node v0 v0)) (node (node p1376 (node (node (node (node p1412 (node p1413 p1413)) (node (node p1414 (node p1415 p1415)) (node p1412 (node p1413 p1413)))) p1415) (node (node (node p1412 (node p1413 p1413)) (node (node p1414 (node p1415 p1415)) (node p1412 (node p1413 p1413)))) p1415))) (node (node p1378 (node p1379 p1379)) (node p1376 (node (node (node (node p1412 (node p1413 p1413)) (node (node p1414 (node p1415 p1415)) (node p1412 (node p1413 p1413)))) p1415) (node (node (node p1412 (node p1413 p1413)) (node (node p1414 (node p1415 p1415)) (node p1412 (node p1413 p1413)))) p1415)))))
      · obtain ⟨p1420, p1421, p1422, ea1770, eb1771⟩ := c2_elim hm1769
        have e1772 := ea1770
        subst e1772
        have e1773 := Tr.node.inj eb1771
        have e1774 := Tr.node.inj e1773.1
        have e1775 := e1774.1
        subst e1775
        have e1776 := Tr.node.inj e1774.2
        have e1777 := e1776.1
        subst e1777
        have e1778 := Tr.node.inj e1773.2
        have e1779 := Tr.node.inj e1778.1
        have e1780 := e1779.1
        subst e1780
        have e1781 := Tr.node.inj e1779.2
        have e1782 := e1781.1
        subst e1782
        rw [op_c2 (node p1376 (node (node (node (node p1412 (node p1376 p1376)) (node (node p1414 (node p1415 p1415)) (node p1412 (node p1376 p1376)))) p1415) (node (node (node p1412 (node p1376 p1376)) (node (node p1414 (node p1415 p1415)) (node p1412 (node p1376 p1376)))) p1415))) p1378 p1379 hm1755]
        rw [op_free (nf_c1 hv3) (nf_c2 hv3) (nf_c3 hv3) (nf_c4 hv3) (nf_c5 hv3)]
        rw [op_c4 p1376 (node (node (node p1412 (node p1376 p1376)) (node (node p1414 (node p1415 p1415)) (node p1412 (node p1376 p1376)))) p1415) p1378 p1379 hm11 hm708 hm1405]
      have hn1783 := ref198 p1413 v0 p1376 p1412 p1414 p1415 p1378 p1379
      have hn1784 := ref199 p1413 v0 p1376 p1412 p1414 p1415 p1378 p1379
      have hn1785 := ref200 p1413 v0 p1376 p1412 p1414 p1415 p1378 p1379
      rw [op_free hm1755 hm1769 hn1783 hn1784 hn1785]
      have hn1786 := ref201 p1376 p1412 p1413 p1414 p1415 p1378 p1379 v0
      have hn1787 := ref202 p1376 p1412 p1413 p1414 p1415 p1378 p1379 v0
      have hn1788 := ref203 p1376 p1412 p1413 p1414 p1415 p1378 p1379 v0
      have hn1789 := ref204 p1376 p1412 p1413 p1414 p1415 p1378 p1379 v0
      have hn1790 := ref205 p1376 p1412 p1413 p1414 p1415 p1378 p1379 v0
      rw [op_free hn1786 hn1787 hn1788 hn1789 hn1790]
      have hn1791 := ref206 p1376 p1412 p1413 p1414 p1415 p1378 p1379 v0
      rw [op_c2 (node (node p1376 (node (node (node (node p1412 (node p1413 p1413)) (node (node p1414 (node p1415 p1415)) (node p1412 (node p1413 p1413)))) p1415) (node (node (node p1412 (node p1413 p1413)) (node (node p1414 (node p1415 p1415)) (node p1412 (node p1413 p1413)))) p1415))) (node (node p1378 (node p1379 p1379)) (node p1376 (node (node (node (node p1412 (node p1413 p1413)) (node (node p1414 (node p1415 p1415)) (node p1412 (node p1413 p1413)))) p1415) (node (node (node p1412 (node p1413 p1413)) (node (node p1414 (node p1415 p1415)) (node p1412 (node p1413 p1413)))) p1415))))) p1413 v0 hn1791]
    by_cases hm1792 : c5 v2 p1377
    · obtain ⟨p1423, p1424, ea1793, eb1794⟩ := c5_elim hm1792
      have e1795 := (ea1793).symm
      subst e1795
      have e1796 := (eb1794).symm
      subst e1796
      rw [op_c5 p1423 p1424 hm1584 hm1636 hm1688 hm1740]
      have hn1797 := ref1 v0
      have hn1798 := ref2 v0
      have hn1799 := ref3 v0
      have hn1800 := ref4 v0
      have hn1801 := ref5 v0
      rw [op_free hn1797 hn1798 hn1799 hn1800 hn1801]
      have hn1802 := ref54 p1423 p1424 v0
      have hn1803 := ref55 p1423 p1424 v0
      have hn1804 := ref56 p1423 p1424 v0
      have hn1805 := ref57 p1423 p1424 v0
      have hn1806 := ref58 p1423 p1424 v0
      rw [op_free hn1802 hn1803 hn1804 hn1805 hn1806]
      by_cases hm1807 : c1 (node (node p1423 (node p1424 p1424)) (node v0 v0)) (node (node p1376 (node (node (node (node (node p1423 (node p1424 p1424)) (node (node p1423 (node p1424 p1424)) (node p1423 (node p1424 p1424)))) p1424) p1424) (node (node (node (node p1423 (node p1424 p1424)) (node (node p1423 (node p1424 p1424)) (node p1423 (node p1424 p1424)))) p1424) p1424))) (node (node p1378 (node p1379 p1379)) (node p1376 (node (node (node (node (node p1423 (node p1424 p1424)) (node (node p1423 (node p1424 p1424)) (node p1423 (node p1424 p1424)))) p1424) p1424) (node (node (node (node p1423 (node p1424 p1424)) (node (node p1423 (node p1424 p1424)) (node p1423 (node p1424 p1424)))) p1424) p1424)))))
      · obtain ⟨p1425, p1426, p1427, p1428, ea1808, eb1809⟩ := c1_elim hm1807
        have e1810 := ea1808
        subst e1810
        have e1811 := Tr.node.inj eb1809
        have e1812 := Tr.node.inj e1811.1
        have e1813 := (e1812.1).symm
        subst e1813
        have e1814 := Tr.node.inj e1812.2
        have e1815 := e1814.1
        subst e1815
        have e1816 := Tr.node.inj e1811.2
        have e1817 := Tr.node.inj e1816.1
        have e1818 := (e1817.1).symm
        subst e1818
        have e1819 := Tr.node.inj e1817.2
        have e1820 := e1819.1
        subst e1820
        rw [op_c1 (node (node p1423 (node p1424 p1424)) (node (node (node (node (node p1423 (node p1424 p1424)) (node (node p1423 (node p1424 p1424)) (node p1423 (node p1424 p1424)))) p1424) p1424) (node (node (node (node p1423 (node p1424 p1424)) (node (node p1423 (node p1424 p1424)) (node p1423 (node p1424 p1424)))) p1424) p1424))) p1426 p1427 p1379]
        rw [op_free (nf_c1 hv3) (nf_c2 hv3) (nf_c3 hv3) (nf_c4 hv3) (nf_c5 hv3)]
        rw [op_c4 (node p1423 (node p1424 p1424)) (node (node (node (node p1423 (node p1424 p1424)) (node (node p1423 (node p1424 p1424)) (node p1423 (node p1424 p1424)))) p1424) p1424) (node p1426 (node (node (node p1423 (node p1424 p1424)) (node (node (node (node (node p1423 (node p1424 p1424)) (node (node p1423 (node p1424 p1424)) (node p1423 (node p1424 p1424)))) p1424) p1424) (node (node (node (node p1423 (node p1424 p1424)) (node (node p1423 (node p1424 p1424)) (node p1423 (node p1424 p1424)))) p1424) p1424))) p1427)) p1379 hm11 hm708 hm1405]
      by_cases hm1821 : c2 (node (node p1423 (node p1424 p1424)) (node v0 v0)) (node (node p1376 (node (node (node (node (node p1423 (node p1424 p1424)) (node (node p1423 (node p1424 p1424)) (node p1423 (node p1424 p1424)))) p1424) p1424) (node (node (node (node p1423 (node p1424 p1424)) (node (node p1423 (node p1424 p1424)) (node p1423 (node p1424 p1424)))) p1424) p1424))) (node (node p1378 (node p1379 p1379)) (node p1376 (node (node (node (node (node p1423 (node p1424 p1424)) (node (node p1423 (node p1424 p1424)) (node p1423 (node p1424 p1424)))) p1424) p1424) (node (node (node (node p1423 (node p1424 p1424)) (node (node p1423 (node p1424 p1424)) (node p1423 (node p1424 p1424)))) p1424) p1424)))))
      · obtain ⟨p1429, p1430, p1431, ea1822, eb1823⟩ := c2_elim hm1821
        have e1824 := ea1822
        subst e1824
        have e1825 := Tr.node.inj eb1823
        have e1826 := Tr.node.inj e1825.1
        have e1827 := (e1826.1).symm
        subst e1827
        have e1828 := Tr.node.inj e1826.2
        have e1829 := e1828.1
        subst e1829
        have e1830 := Tr.node.inj e1825.2
        have e1831 := Tr.node.inj e1830.1
        have e1832 := e1831.1
        subst e1832
        have e1833 := Tr.node.inj e1831.2
        have e1834 := e1833.1
        subst e1834
        rw [op_c2 (node (node p1423 (node p1424 p1424)) (node (node (node (node (node p1423 (node p1424 p1424)) (node (node p1423 (node p1424 p1424)) (node p1423 (node p1424 p1424)))) p1424) p1424) (node (node (node (node p1423 (node p1424 p1424)) (node (node p1423 (node p1424 p1424)) (node p1423 (node p1424 p1424)))) p1424) p1424))) p1378 p1379 hm1807]
        rw [op_free (nf_c1 hv3) (nf_c2 hv3) (nf_c3 hv3) (nf_c4 hv3) (nf_c5 hv3)]
        rw [op_c4 (node p1423 (node p1424 p1424)) (node (node (node (node p1423 (node p1424 p1424)) (node (node p1423 (node p1424 p1424)) (node p1423 (node p1424 p1424)))) p1424) p1424) p1378 p1379 hm11 hm708 hm1405]
      have hn1835 := ref207 p1423 p1424 v0 p1376 p1378 p1379
      have hn1836 := ref208 p1423 p1424 v0 p1376 p1378 p1379
      have hn1837 := ref209 p1423 p1424 v0 p1376 p1378 p1379
      rw [op_free hm1807 hm1821 hn1835 hn1836 hn1837]
      have hn1838 := ref210 p1376 p1423 p1424 p1378 p1379 v0
      have hn1839 := ref211 p1376 p1423 p1424 p1378 p1379 v0
      have hn1840 := ref212 p1376 p1423 p1424 p1378 p1379 v0
      have hn1841 := ref213 p1376 p1423 p1424 p1378 p1379 v0
      have hn1842 := ref214 p1376 p1423 p1424 p1378 p1379 v0
      rw [op_free hn1838 hn1839 hn1840 hn1841 hn1842]
      have hn1843 := ref215 p1376 p1423 p1424 p1378 p1379 v0
      rw [op_c2 (node (node p1376 (node (node (node (node (node p1423 (node p1424 p1424)) (node (node p1423 (node p1424 p1424)) (node p1423 (node p1424 p1424)))) p1424) p1424) (node (node (node (node p1423 (node p1424 p1424)) (node (node p1423 (node p1424 p1424)) (node p1423 (node p1424 p1424)))) p1424) p1424))) (node (node p1378 (node p1379 p1379)) (node p1376 (node (node (node (node (node p1423 (node p1424 p1424)) (node (node p1423 (node p1424 p1424)) (node p1423 (node p1424 p1424)))) p1424) p1424) (node (node (node (node p1423 (node p1424 p1424)) (node (node p1423 (node p1424 p1424)) (node p1423 (node p1424 p1424)))) p1424) p1424))))) (node p1423 (node p1424 p1424)) v0 hn1843]
    rw [op_free hm1584 hm1636 hm1688 hm1740 hm1792]
    have hn1844 := ref1 v0
    have hn1845 := ref2 v0
    have hn1846 := ref3 v0
    have hn1847 := ref4 v0
    have hn1848 := ref5 v0
    rw [op_free hn1844 hn1845 hn1846 hn1847 hn1848]
    have hn1849 := ref80 v2 p1377 v0
    have hn1850 := ref81 v2 p1377 v0
    have hn1851 := ref82 v2 p1377 v0
    have hn1852 := ref83 v2 p1377 v0
    have hn1853 := ref84 v2 p1377 v0
    rw [op_free hn1849 hn1850 hn1851 hn1852 hn1853]
    by_cases hm1854 : c1 (node (node v2 p1377) (node v0 v0)) (node (node p1376 (node p1377 p1377)) (node (node p1378 (node p1379 p1379)) (node p1376 (node p1377 p1377))))
    · obtain ⟨p1432, p1433, p1434, p1435, ea1855, eb1856⟩ := c1_elim hm1854
      have e1857 := ea1855
      subst e1857
      have e1858 := Tr.node.inj eb1856
      have e1859 := Tr.node.inj e1858.1
      have e1860 := (e1859.1).symm
      subst e1860
      have e1861 := Tr.node.inj e1859.2
      have e1862 := (e1861.1).symm
      subst e1862
      have e1863 := Tr.node.inj e1858.2
      have e1864 := Tr.node.inj e1863.1
      have e1865 := (e1864.1).symm
      subst e1865
      have e1866 := Tr.node.inj e1864.2
      have e1867 := e1866.1
      subst e1867
      rw [op_c1 (node (node v2 v0) (node v0 v0)) p1433 p1434 p1379]
      rw [op_free (nf_c1 hv3) (nf_c2 hv3) (nf_c3 hv3) (nf_c4 hv3) (nf_c5 hv3)]
      rw [op_c4 (node v2 v0) v0 (node p1433 (node (node (node v2 v0) (node v0 v0)) p1434)) p1379 hm11 hm708 hm1405]
    by_cases hm1868 : c2 (node (node v2 p1377) (node v0 v0)) (node (node p1376 (node p1377 p1377)) (node (node p1378 (node p1379 p1379)) (node p1376 (node p1377 p1377))))
    · obtain ⟨p1436, p1437, p1438, ea1869, eb1870⟩ := c2_elim hm1868
      have e1871 := ea1869
      subst e1871
      have e1872 := Tr.node.inj eb1870
      have e1873 := Tr.node.inj e1872.1
      have e1874 := (e1873.1).symm
      subst e1874
      have e1875 := Tr.node.inj e1873.2
      have e1876 := (e1875.1).symm
      subst e1876
      have e1877 := Tr.node.inj e1872.2
      have e1878 := Tr.node.inj e1877.1
      have e1879 := e1878.1
      subst e1879
      have e1880 := Tr.node.inj e1878.2
      have e1881 := e1880.1
      subst e1881
      rw [op_c2 (node (node v2 v0) (node v0 v0)) p1378 p1379 hm1854]
      rw [op_free (nf_c1 hv3) (nf_c2 hv3) (nf_c3 hv3) (nf_c4 hv3) (nf_c5 hv3)]
      rw [op_c4 (node v2 v0) v0 p1378 p1379 hm11 hm708 hm1405]
    have hn1882 := ref216 v2 p1377 v0 p1376 p1378 p1379
    have hn1883 := ref217 v2 p1377 v0 p1376 p1378 p1379
    have hn1884 := ref218 v2 p1377 v0 p1376 p1378 p1379
    rw [op_free hm1854 hm1868 hn1882 hn1883 hn1884]
    have hn1885 := ref219 p1376 p1377 p1378 p1379 v2 v0
    have hn1886 := ref220 p1376 p1377 p1378 p1379 v2 v0
    have hn1887 := ref221 p1376 p1377 p1378 p1379 v2 v0
    have hn1888 := ref222 p1376 p1377 p1378 p1379 v2 v0
    have hn1889 := ref223 p1376 p1377 p1378 p1379 v2 v0
    rw [op_free hn1885 hn1886 hn1887 hn1888 hn1889]
    have hn1890 := ref224 p1376 p1377 p1378 p1379 v2 v0
    rw [op_c2 (node (node p1376 (node p1377 p1377)) (node (node p1378 (node p1379 p1379)) (node p1376 (node p1377 p1377)))) (node v2 p1377) v0 hn1890]
  by_cases hm1891 : c5 v1 v3
  · obtain ⟨p1439, p1440, ea1892, eb1893⟩ := c5_elim hm1891
    have e1894 := (ea1892).symm
    subst e1894
    have e1895 := (eb1893).symm
    subst e1895
    rw [op_c5 p1439 p1440 hm11 hm708 hm1405 hm1579]
    have hn1896 := ref225 v2 p1439 p1440
    by_cases hm1897 : c2 v2 (node p1439 (node p1440 p1440))
    · obtain ⟨p1441, p1442, p1443, ea1898, eb1899⟩ := c2_elim hm1897
      have e1900 := ea1898
      subst e1900
      have e1901 := Tr.node.inj eb1899
      have e1902 := (e1901.1).symm
      subst e1902
      have e1903 := Tr.node.inj e1901.2
      have e1904 := (e1903.1).symm
      subst e1904
      have e1905 := e1903.2
      subst e1905
      rw [op_c2 (node p1442 (node p1443 p1443)) p1442 p1443 hn1896]
      have hn1906 := ref1 v0
      have hn1907 := ref2 v0
      have hn1908 := ref3 v0
      have hn1909 := ref4 v0
      have hn1910 := ref5 v0
      rw [op_free hn1906 hn1907 hn1908 hn1909 hn1910]
      have hn1911 := ref6 p1443 v0
      have hn1912 := ref7 p1443 v0
      have hn1913 := ref8 p1443 v0
      have hn1914 := ref9 p1443 v0
      have hn1915 := ref10 p1443 v0
      rw [op_free hn1911 hn1912 hn1913 hn1914 hn1915]
      have hn1916 := ref226 p1443 v0 p1442
      have hn1917 := ref227 p1443 v0 p1442
      have hn1918 := ref228 p1443 v0 p1442
      have hn1919 := ref229 p1443 v0 p1442
      have hn1920 := ref230 p1443 v0 p1442
      rw [op_free hn1916 hn1917 hn1918 hn1919 hn1920]
      have hn1921 := ref231 p1442 p1443 v0
      have hn1922 := ref232 p1442 p1443 v0
      have hn1923 := ref233 p1442 p1443 v0
      have hn1924 := ref234 p1442 p1443 v0
      have hn1925 := ref235 p1442 p1443 v0
      rw [op_free hn1921 hn1922 hn1923 hn1924 hn1925]
      have hn1926 := ref236 p1442 p1443 v0
      rw [op_c2 (node (node (node (node p1442 (node p1443 p1443)) (node (node p1442 (node p1443 p1443)) (node p1442 (node p1443 p1443)))) (node (node (node p1442 (node p1443 p1443)) (node (node p1442 (node p1443 p1443)) (node p1442 (node p1443 p1443)))) (node (node p1442 (node p1443 p1443)) (node (node p1442 (node p1443 p1443)) (node p1442 (node p1443 p1443)))))) (node p1442 (node p1443 p1443))) p1443 v0 hn1926]
    by_cases hm1927 : c3 v2 (node p1439 (node p1440 p1440))
    · obtain ⟨p1444, p1445, p1446, p1447, ea1928, eb1929⟩ := c3_elim hm1927
      have e1930 := (ea1928).symm
      subst e1930
      have e1931 := Tr.node.inj eb1929
      have e1932 := (e1931.1).symm
      subst e1932
      have e1933 := e1931.2
      subst e1933
      rw [op_c3 p1444 p1445 (node p1440 p1440) p1447 hn1896 hm1897]
      have hn1934 := ref1 v0
      have hn1935 := ref2 v0
      have hn1936 := ref3 v0
      have hn1937 := ref4 v0
      have hn1938 := ref5 v0
      rw [op_free hn1934 hn1935 hn1936 hn1937 hn1938]
      have hn1939 := ref6 p1447 v0
      have hn1940 := ref7 p1447 v0
      have hn1941 := ref8 p1447 v0
      have hn1942 := ref9 p1447 v0
      have hn1943 := ref10 p1447 v0
      rw [op_free hn1939 hn1940 hn1941 hn1942 hn1943]
      have hn1944 := ref237 p1447 v0 p1444 p1445 p1440
      have hn1945 := ref238 p1447 v0 p1444 p1445 p1440
      have hn1946 := ref239 p1447 v0 p1444 p1445 p1440
      have hn1947 := ref240 p1447 v0 p1444 p1445 p1440
      have hn1948 := ref241 p1447 v0 p1444 p1445 p1440
      rw [op_free hn1944 hn1945 hn1946 hn1947 hn1948]
      have hn1949 := ref242 p1444 p1445 p1440 p1447 v0
      have hn1950 := ref243 p1444 p1445 p1440 p1447 v0
      have hn1951 := ref244 p1444 p1445 p1440 p1447 v0
      have hn1952 := ref245 p1444 p1445 p1440 p1447 v0
      have hn1953 := ref246 p1444 p1445 p1440 p1447 v0
      rw [op_free hn1949 hn1950 hn1951 hn1952 hn1953]
      have hn1954 := ref247 p1444 p1445 p1440 p1447 v0
      rw [op_c2 (node (node (node (node (node (node (node p1444 (node p1445 p1445)) (node (node p1440 p1440) (node p1440 p1440))) (node p1447 p1447)) p1445) (node p1440 p1440)) (node (node (node (node (node (node p1444 (node p1445 p1445)) (node (node p1440 p1440) (node p1440 p1440))) (node p1447 p1447)) p1445) (node p1440 p1440)) (node (node (node (node (node p1444 (node p1445 p1445)) (node (node p1440 p1440) (node p1440 p1440))) (node p1447 p1447)) p1445) (node p1440 p1440)))) p1440) p1447 v0 hn1954]
    by_cases hm1955 : c4 v2 (node p1439 (node p1440 p1440))
    · obtain ⟨p1448, p1449, p1450, p1451, ea1956, eb1957⟩ := c4_elim hm1955
      have e1958 := (ea1956).symm
      subst e1958
      have e1959 := Tr.node.inj eb1957
      have e1960 := (e1959.1).symm
      subst e1960
      have e1961 := e1959.2
      subst e1961
      rw [op_c4 p1448 p1449 p1450 (node p1440 p1440) hn1896 hm1897 hm1927]
      have hn1962 := ref1 v0
      have hn1963 := ref2 v0
      have hn1964 := ref3 v0
      have hn1965 := ref4 v0
      have hn1966 := ref5 v0
      rw [op_free hn1962 hn1963 hn1964 hn1965 hn1966]
      have hn1967 := ref6 p1449 v0
      have hn1968 := ref7 p1449 v0
      have hn1969 := ref8 p1449 v0
      have hn1970 := ref9 p1449 v0
      have hn1971 := ref10 p1449 v0
      rw [op_free hn1967 hn1968 hn1969 hn1970 hn1971]
      have hn1972 := ref248 p1449 v0 p1448 p1450 p1440
      have hn1973 := ref249 p1449 v0 p1448 p1450 p1440
      have hn1974 := ref250 p1449 v0 p1448 p1450 p1440
      have hn1975 := ref251 p1449 v0 p1448 p1450 p1440
      have hn1976 := ref252 p1449 v0 p1448 p1450 p1440
      rw [op_free hn1972 hn1973 hn1974 hn1975 hn1976]
      have hn1977 := ref253 p1448 p1449 p1450 p1440 v0
      have hn1978 := ref254 p1448 p1449 p1450 p1440 v0
      have hn1979 := ref255 p1448 p1449 p1450 p1440 v0
      have hn1980 := ref256 p1448 p1449 p1450 p1440 v0
      have hn1981 := ref257 p1448 p1449 p1450 p1440 v0
      rw [op_free hn1977 hn1978 hn1979 hn1980 hn1981]
      have hn1982 := ref258 p1448 p1449 p1450 p1440 v0
      rw [op_c2 (node (node (node (node (node p1448 (node p1449 p1449)) (node (node p1450 (node (node p1440 p1440) (node p1440 p1440))) (node p1448 (node p1449 p1449)))) (node p1440 p1440)) (node (node (node (node p1448 (node p1449 p1449)) (node (node p1450 (node (node p1440 p1440) (node p1440 p1440))) (node p1448 (node p1449 p1449)))) (node p1440 p1440)) (node (node (node p1448 (node p1449 p1449)) (node (node p1450 (node (node p1440 p1440) (node p1440 p1440))) (node p1448 (node p1449 p1449)))) (node p1440 p1440)))) p1440) p1449 v0 hn1982]
    have hn1983 := ref259 v2 p1439 p1440 hm1405
    rw [op_free hn1896 hm1897 hm1927 hm1955 hn1983]
    have hn1984 := ref1 v0
    have hn1985 := ref2 v0
    have hn1986 := ref3 v0
    have hn1987 := ref4 v0
    have hn1988 := ref5 v0
    rw [op_free hn1984 hn1985 hn1986 hn1987 hn1988]
    have hn1989 := ref260 v2 p1439 p1440 v0
    have hn1990 := ref261 v2 p1439 p1440 v0
    have hn1991 := ref262 v2 p1439 p1440 v0
    have hn1992 := ref263 v2 p1439 p1440 v0
    have hn1993 := ref264 v2 p1439 p1440 v0
    rw [op_free hn1989 hn1990 hn1991 hn1992 hn1993]
    have hn1994 := ref265 v2 p1439 p1440 v0
    have hn1995 := ref266 v2 p1439 p1440 v0
    have hn1996 := ref267 v2 p1439 p1440 v0
    have hn1997 := ref268 v2 p1439 p1440 v0
    have hn1998 := ref269 v2 p1439 p1440 v0
    rw [op_free hn1994 hn1995 hn1996 hn1997 hn1998]
    have hn1999 := ref270 p1439 p1440 v2 v0
    have hn2000 := ref271 p1439 p1440 v2 v0
    have hn2001 := ref272 p1439 p1440 v2 v0
    have hn2002 := ref273 p1439 p1440 v2 v0
    have hn2003 := ref274 p1439 p1440 v2 v0
    rw [op_free hn1999 hn2000 hn2001 hn2002 hn2003]
    have hn2004 := ref275 p1439 p1440 v2 v0
    rw [op_c2 (node (node (node p1439 (node p1440 p1440)) (node (node p1439 (node p1440 p1440)) (node p1439 (node p1440 p1440)))) p1440) (node v2 (node p1439 (node p1440 p1440))) v0 hn2004]
  rw [op_free hm11 hm708 hm1405 hm1579 hm1891]
  by_cases hm2005 : c1 v2 (node v1 v3)
  · obtain ⟨p1452, p1453, p1454, p1455, ea2006, eb2007⟩ := c1_elim hm2005
    have e2008 := ea2006
    subst e2008
    have e2009 := Tr.node.inj eb2007
    have e2010 := e2009.1
    subst e2010
    have e2011 := (e2009.2).symm
    subst e2011
    rw [op_c1 v1 p1453 p1454 p1455]
    have hn2012 := ref1 v0
    have hn2013 := ref2 v0
    have hn2014 := ref3 v0
    have hn2015 := ref4 v0
    have hn2016 := ref5 v0
    rw [op_free hn2012 hn2013 hn2014 hn2015 hn2016]
    have hn2017 := ref6 p1455 v0
    have hn2018 := ref7 p1455 v0
    have hn2019 := ref8 p1455 v0
    have hn2020 := ref9 p1455 v0
    have hn2021 := ref10 p1455 v0
    rw [op_free hn2017 hn2018 hn2019 hn2020 hn2021]
    by_cases hm2022 : c1 (node p1455 (node v0 v0)) v1
    · obtain ⟨p1456, p1457, p1458, p1459, ea2023, eb2024⟩ := c1_elim hm2022
      have e2025 := ea2023
      subst e2025
      have e2026 := (eb2024).symm
      subst e2026
      rw [op_c1 (node p1455 (node v0 v0)) p1457 p1458 p1459]
      have hn2027 := ref11 p1455 v0 p1457 p1458 p1459
      have hn2028 := ref12 p1455 v0 p1457 p1458 p1459
      have hn2029 := ref13 p1455 v0 p1457 p1458 p1459
      have hn2030 := ref14 p1455 v0 p1457 p1458 p1459
      have hn2031 := ref15 p1455 v0 p1457 p1458 p1459
      rw [op_free hn2027 hn2028 hn2029 hn2030 hn2031]
      have hn2032 := ref16 p1455 v0 p1457 p1458 p1459
      have hn2033 := ref17 p1455 v0 p1457 p1458 p1459
      have hn2034 := ref18 p1455 v0 p1457 p1458 p1459
      rw [op_c4 p1455 v0 (node p1457 (node (node p1455 (node v0 v0)) p1458)) p1459 hn2032 hn2033 hn2034]
    by_cases hm2035 : c2 (node p1455 (node v0 v0)) v1
    · obtain ⟨p1460, p1461, p1462, ea2036, eb2037⟩ := c2_elim hm2035
      have e2038 := ea2036
      subst e2038
      have e2039 := (eb2037).symm
      subst e2039
      rw [op_c2 (node p1455 (node v0 v0)) p1461 p1462 hm2022]
      have hn2040 := ref19 p1455 v0 p1461 p1462
      have hn2041 := ref20 p1455 v0 p1461 p1462
      have hn2042 := ref21 p1455 v0 p1461 p1462
      have hn2043 := ref22 p1455 v0 p1461 p1462
      have hn2044 := ref23 p1455 v0 p1461 p1462
      rw [op_free hn2040 hn2041 hn2042 hn2043 hn2044]
      have hn2045 := ref24 p1455 v0 p1461 p1462
      have hn2046 := ref25 p1455 v0 p1461 p1462
      have hn2047 := ref26 p1455 v0 p1461 p1462
      rw [op_c4 p1455 v0 p1461 p1462 hn2045 hn2046 hn2047]
    by_cases hm2048 : c3 (node p1455 (node v0 v0)) v1
    · obtain ⟨p1463, p1464, p1465, p1466, ea2049, eb2050⟩ := c3_elim hm2048
      have e2051 := Tr.node.inj ea2049
      have e2052 := (e2051.1).symm
      subst e2052
      have e2053 := e2051.2
      subst e2053
      have e2054 := (eb2050).symm
      subst e2054
      rw [op_c3 p1463 (node v0 v0) p1465 p1466 hm2022 hm2035]
      have hn2055 := ref27 p1463 v0 p1465 p1466
      have hn2056 := ref28 p1463 v0 p1465 p1466
      have hn2057 := ref29 p1463 v0 p1465 p1466
      have hn2058 := ref30 p1463 v0 p1465 p1466
      have hn2059 := ref31 p1463 v0 p1465 p1466
      rw [op_free hn2055 hn2056 hn2057 hn2058 hn2059]
      have hn2060 := ref32 p1463 v0 p1465 p1466
      have hn2061 := ref33 p1463 v0 p1465 p1466
      rw [op_c3 (node p1463 (node (node v0 v0) (node v0 v0))) p1465 p1466 v0 hn2060 hn2061]
    by_cases hm2062 : c4 (node p1455 (node v0 v0)) v1
    · obtain ⟨p1467, p1468, p1469, p1470, ea2063, eb2064⟩ := c4_elim hm2062
      have e2065 := Tr.node.inj ea2063
      have e2066 := (e2065.1).symm
      subst e2066
      have e2067 := Tr.node.inj e2065.2
      have e2068 := (e2067.1).symm
      subst e2068
      have e2069 := Tr.node.inj e2067.2
      have e2070 := (e2069.1).symm
      subst e2070
      have e2071 := Tr.node.inj e2069.2
      have e2072 := (e2071.1).symm
      subst e2072
      have e2073 := (eb2064).symm
      subst e2073
      rw [op_c4 p1467 p1468 p1467 p1468 hm2022 hm2035 hm2048]
      have hn2074 := ref34 p1467 p1468
      have hn2075 := ref35 p1467 p1468
      have hn2076 := ref36 p1467 p1468
      have hn2077 := ref37 p1467 p1468
      have hn2078 := ref38 p1467 p1468
      rw [op_free hn2074 hn2075 hn2076 hn2077 hn2078]
      have hn2079 := ref39 p1467 p1468
      have hn2080 := ref40 p1467 p1468
      by_cases hm2081 : c3 (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) (node (node (node (node p1467 (node p1468 p1468)) (node (node p1467 (node p1468 p1468)) (node p1467 (node p1468 p1468)))) p1468) p1468)
      · obtain ⟨p1471, p1472, p1473, p1474, ea2082, eb2083⟩ := c3_elim hm2081
        have e2084 := Tr.node.inj ea2082
        have e2085 := Tr.node.inj e2084.1
        have e2086 := Tr.node.inj e2085.1
        have e2087 := (e2086.1).symm
        subst e2087
        have e2088 := Tr.node.inj e2086.2
        have e2089 := e2088.1
        subst e2089
        have e2090 := Tr.node.inj e2085.2
        have e2091 := e2090.1
        subst e2091
        have e2092 := e2084.2
        subst e2092
        rw [op_c3 p1471 p1468 p1468 (node (node p1471 (node p1468 p1468)) (node p1468 p1468)) hn2079 hn2080]
      have hn2093 := ref41 p1467 p1468
      rw [op_c5 p1467 p1468 hn2079 hn2080 hm2081 hn2093]
    by_cases hm2094 : c5 (node p1455 (node v0 v0)) v1
    · obtain ⟨p1475, p1476, ea2095, eb2096⟩ := c5_elim hm2094
      have e2097 := Tr.node.inj ea2095
      have e2098 := (e2097.1).symm
      subst e2098
      have e2099 := e2097.2
      subst e2099
      have e2100 := (eb2096).symm
      subst e2100
      rw [op_c5 p1475 (node v0 v0) hm2022 hm2035 hm2048 hm2062]
      have hn2101 := ref42 p1475 v0
      have hn2102 := ref43 p1475 v0
      have hn2103 := ref44 p1475 v0
      have hn2104 := ref45 p1475 v0
      have hn2105 := ref46 p1475 v0
      rw [op_free hn2101 hn2102 hn2103 hn2104 hn2105]
      have hn2106 := ref47 p1475 v0
      have hn2107 := ref48 p1475 v0
      rw [op_c3 p1475 (node v0 v0) (node p1475 (node (node v0 v0) (node v0 v0))) v0 hn2106 hn2107]
    rw [op_free hm2022 hm2035 hm2048 hm2062 hm2094]
    have hn2108 := ref49 v1 p1455 v0
    have hn2109 := ref50 v1 p1455 v0
    have hn2110 := ref51 v1 p1455 v0
    have hn2111 := ref52 v1 p1455 v0
    have hn2112 := ref53 v1 p1455 v0
    rw [op_free hn2108 hn2109 hn2110 hn2111 hn2112]
    by_cases hm2113 : c1 v1 (node v1 (node (node p1455 (node v0 v0)) v1))
    · obtain ⟨p1477, p1478, p1479, p1480, ea2114, eb2115⟩ := c1_elim hm2113
      have e2116 := ea2114
      subst e2116
      have e2117 := Tr.node.inj eb2115
      have e2118 := Tr.node.inj e2117.2
      have e2119 := Tr.node.inj e2118.1
      have e2120 := (e2119.1).symm
      subst e2120
      have e2121 := Tr.node.inj e2119.2
      have e2122 := e2121.1
      subst e2122
      rw [op_c1 v1 p1478 p1479 v0]
    rw [op_c2 v1 p1455 v0 hm2113]
  by_cases hm2123 : c2 v2 (node v1 v3)
  · obtain ⟨p1481, p1482, p1483, ea2124, eb2125⟩ := c2_elim hm2123
    have e2126 := ea2124
    subst e2126
    have e2127 := Tr.node.inj eb2125
    have e2128 := e2127.1
    subst e2128
    have e2129 := (e2127.2).symm
    subst e2129
    rw [op_c2 v1 p1482 p1483 hm2005]
    have hn2130 := ref1 v0
    have hn2131 := ref2 v0
    have hn2132 := ref3 v0
    have hn2133 := ref4 v0
    have hn2134 := ref5 v0
    rw [op_free hn2130 hn2131 hn2132 hn2133 hn2134]
    have hn2135 := ref6 p1483 v0
    have hn2136 := ref7 p1483 v0
    have hn2137 := ref8 p1483 v0
    have hn2138 := ref9 p1483 v0
    have hn2139 := ref10 p1483 v0
    rw [op_free hn2135 hn2136 hn2137 hn2138 hn2139]
    by_cases hm2140 : c1 (node p1483 (node v0 v0)) v1
    · obtain ⟨p1484, p1485, p1486, p1487, ea2141, eb2142⟩ := c1_elim hm2140
      have e2143 := ea2141
      subst e2143
      have e2144 := (eb2142).symm
      subst e2144
      rw [op_c1 (node p1483 (node v0 v0)) p1485 p1486 p1487]
      have hn2145 := ref11 p1483 v0 p1485 p1486 p1487
      have hn2146 := ref12 p1483 v0 p1485 p1486 p1487
      have hn2147 := ref13 p1483 v0 p1485 p1486 p1487
      have hn2148 := ref14 p1483 v0 p1485 p1486 p1487
      have hn2149 := ref15 p1483 v0 p1485 p1486 p1487
      rw [op_free hn2145 hn2146 hn2147 hn2148 hn2149]
      have hn2150 := ref16 p1483 v0 p1485 p1486 p1487
      have hn2151 := ref17 p1483 v0 p1485 p1486 p1487
      have hn2152 := ref18 p1483 v0 p1485 p1486 p1487
      rw [op_c4 p1483 v0 (node p1485 (node (node p1483 (node v0 v0)) p1486)) p1487 hn2150 hn2151 hn2152]
    by_cases hm2153 : c2 (node p1483 (node v0 v0)) v1
    · obtain ⟨p1488, p1489, p1490, ea2154, eb2155⟩ := c2_elim hm2153
      have e2156 := ea2154
      subst e2156
      have e2157 := (eb2155).symm
      subst e2157
      rw [op_c2 (node p1483 (node v0 v0)) p1489 p1490 hm2140]
      have hn2158 := ref19 p1483 v0 p1489 p1490
      have hn2159 := ref20 p1483 v0 p1489 p1490
      have hn2160 := ref21 p1483 v0 p1489 p1490
      have hn2161 := ref22 p1483 v0 p1489 p1490
      have hn2162 := ref23 p1483 v0 p1489 p1490
      rw [op_free hn2158 hn2159 hn2160 hn2161 hn2162]
      have hn2163 := ref24 p1483 v0 p1489 p1490
      have hn2164 := ref25 p1483 v0 p1489 p1490
      have hn2165 := ref26 p1483 v0 p1489 p1490
      rw [op_c4 p1483 v0 p1489 p1490 hn2163 hn2164 hn2165]
    by_cases hm2166 : c3 (node p1483 (node v0 v0)) v1
    · obtain ⟨p1491, p1492, p1493, p1494, ea2167, eb2168⟩ := c3_elim hm2166
      have e2169 := Tr.node.inj ea2167
      have e2170 := (e2169.1).symm
      subst e2170
      have e2171 := e2169.2
      subst e2171
      have e2172 := (eb2168).symm
      subst e2172
      rw [op_c3 p1491 (node v0 v0) p1493 p1494 hm2140 hm2153]
      have hn2173 := ref27 p1491 v0 p1493 p1494
      have hn2174 := ref28 p1491 v0 p1493 p1494
      have hn2175 := ref29 p1491 v0 p1493 p1494
      have hn2176 := ref30 p1491 v0 p1493 p1494
      have hn2177 := ref31 p1491 v0 p1493 p1494
      rw [op_free hn2173 hn2174 hn2175 hn2176 hn2177]
      have hn2178 := ref32 p1491 v0 p1493 p1494
      have hn2179 := ref33 p1491 v0 p1493 p1494
      rw [op_c3 (node p1491 (node (node v0 v0) (node v0 v0))) p1493 p1494 v0 hn2178 hn2179]
    by_cases hm2180 : c4 (node p1483 (node v0 v0)) v1
    · obtain ⟨p1495, p1496, p1497, p1498, ea2181, eb2182⟩ := c4_elim hm2180
      have e2183 := Tr.node.inj ea2181
      have e2184 := (e2183.1).symm
      subst e2184
      have e2185 := Tr.node.inj e2183.2
      have e2186 := (e2185.1).symm
      subst e2186
      have e2187 := Tr.node.inj e2185.2
      have e2188 := (e2187.1).symm
      subst e2188
      have e2189 := Tr.node.inj e2187.2
      have e2190 := (e2189.1).symm
      subst e2190
      have e2191 := (eb2182).symm
      subst e2191
      rw [op_c4 p1495 p1496 p1495 p1496 hm2140 hm2153 hm2166]
      have hn2192 := ref34 p1495 p1496
      have hn2193 := ref35 p1495 p1496
      have hn2194 := ref36 p1495 p1496
      have hn2195 := ref37 p1495 p1496
      have hn2196 := ref38 p1495 p1496
      rw [op_free hn2192 hn2193 hn2194 hn2195 hn2196]
      have hn2197 := ref39 p1495 p1496
      have hn2198 := ref40 p1495 p1496
      by_cases hm2199 : c3 (node (node (node p1495 (node p1496 p1496)) (node (node p1495 (node p1496 p1496)) (node p1495 (node p1496 p1496)))) p1496) (node (node (node (node p1495 (node p1496 p1496)) (node (node p1495 (node p1496 p1496)) (node p1495 (node p1496 p1496)))) p1496) p1496)
      · obtain ⟨p1499, p1500, p1501, p1502, ea2200, eb2201⟩ := c3_elim hm2199
        have e2202 := Tr.node.inj ea2200
        have e2203 := Tr.node.inj e2202.1
        have e2204 := Tr.node.inj e2203.1
        have e2205 := (e2204.1).symm
        subst e2205
        have e2206 := Tr.node.inj e2204.2
        have e2207 := e2206.1
        subst e2207
        have e2208 := Tr.node.inj e2203.2
        have e2209 := e2208.1
        subst e2209
        have e2210 := e2202.2
        subst e2210
        rw [op_c3 p1499 p1496 p1496 (node (node p1499 (node p1496 p1496)) (node p1496 p1496)) hn2197 hn2198]
      have hn2211 := ref41 p1495 p1496
      rw [op_c5 p1495 p1496 hn2197 hn2198 hm2199 hn2211]
    by_cases hm2212 : c5 (node p1483 (node v0 v0)) v1
    · obtain ⟨p1503, p1504, ea2213, eb2214⟩ := c5_elim hm2212
      have e2215 := Tr.node.inj ea2213
      have e2216 := (e2215.1).symm
      subst e2216
      have e2217 := e2215.2
      subst e2217
      have e2218 := (eb2214).symm
      subst e2218
      rw [op_c5 p1503 (node v0 v0) hm2140 hm2153 hm2166 hm2180]
      have hn2219 := ref42 p1503 v0
      have hn2220 := ref43 p1503 v0
      have hn2221 := ref44 p1503 v0
      have hn2222 := ref45 p1503 v0
      have hn2223 := ref46 p1503 v0
      rw [op_free hn2219 hn2220 hn2221 hn2222 hn2223]
      have hn2224 := ref47 p1503 v0
      have hn2225 := ref48 p1503 v0
      rw [op_c3 p1503 (node v0 v0) (node p1503 (node (node v0 v0) (node v0 v0))) v0 hn2224 hn2225]
    rw [op_free hm2140 hm2153 hm2166 hm2180 hm2212]
    have hn2226 := ref49 v1 p1483 v0
    have hn2227 := ref50 v1 p1483 v0
    have hn2228 := ref51 v1 p1483 v0
    have hn2229 := ref52 v1 p1483 v0
    have hn2230 := ref53 v1 p1483 v0
    rw [op_free hn2226 hn2227 hn2228 hn2229 hn2230]
    by_cases hm2231 : c1 v1 (node v1 (node (node p1483 (node v0 v0)) v1))
    · obtain ⟨p1505, p1506, p1507, p1508, ea2232, eb2233⟩ := c1_elim hm2231
      have e2234 := ea2232
      subst e2234
      have e2235 := Tr.node.inj eb2233
      have e2236 := Tr.node.inj e2235.2
      have e2237 := Tr.node.inj e2236.1
      have e2238 := (e2237.1).symm
      subst e2238
      have e2239 := Tr.node.inj e2237.2
      have e2240 := e2239.1
      subst e2240
      rw [op_c1 v1 p1506 p1507 v0]
    rw [op_c2 v1 p1483 v0 hm2231]
  by_cases hm2241 : c3 v2 (node v1 v3)
  · obtain ⟨p1509, p1510, p1511, p1512, ea2242, eb2243⟩ := c3_elim hm2241
    have e2244 := (ea2242).symm
    subst e2244
    have e2245 := Tr.node.inj eb2243
    have e2246 := (e2245.1).symm
    subst e2246
    have e2247 := e2245.2
    subst e2247
    rw [op_c3 p1509 p1510 v3 p1512 hm2005 hm2123]
    have hn2248 := ref1 v0
    have hn2249 := ref2 v0
    have hn2250 := ref3 v0
    have hn2251 := ref4 v0
    have hn2252 := ref5 v0
    rw [op_free hn2248 hn2249 hn2250 hn2251 hn2252]
    have hn2253 := ref6 p1512 v0
    have hn2254 := ref7 p1512 v0
    have hn2255 := ref8 p1512 v0
    have hn2256 := ref9 p1512 v0
    have hn2257 := ref10 p1512 v0
    rw [op_free hn2253 hn2254 hn2255 hn2256 hn2257]
    have hn2258 := ref276 p1512 v0 p1509 p1510 v3
    have hn2259 := ref277 p1512 v0 p1509 p1510 v3
    have hn2260 := ref278 p1512 v0 p1509 p1510 v3
    by_cases hm2261 : c4 (node p1512 (node v0 v0)) (node (node (node (node p1509 (node p1510 p1510)) (node v3 v3)) (node p1512 p1512)) p1510)
    · obtain ⟨p1513, p1514, p1515, p1516, ea2262, eb2263⟩ := c4_elim hm2261
      have e2264 := Tr.node.inj ea2262
      have e2265 := (e2264.1).symm
      subst e2265
      have e2266 := Tr.node.inj e2264.2
      have e2267 := (e2266.1).symm
      subst e2267
      have e2268 := Tr.node.inj e2266.2
      have e2269 := (e2268.1).symm
      subst e2269
      have e2270 := Tr.node.inj e2268.2
      have e2271 := (e2270.1).symm
      subst e2271
      have e2272 := Tr.node.inj eb2263
      have e2273 := Tr.node.inj e2272.1
      have e2274 := Tr.node.inj e2273.1
      have e2275 := e2274.1
      subst e2275
      have e2276 := Tr.node.inj e2274.2
      have e2277 := e2276.1
      subst e2277
      have e2278 := (e2272.2).symm
      subst e2278
      rw [op_c4 (node p1509 (node v3 v3)) v3 (node p1509 (node v3 v3)) v3 hn2258 hn2259 hn2260]
      rw [op_free hm11 hm708 hm1405 hm1579 hm1891]
      rw [op_c3 p1509 v3 v3 (node (node p1509 (node v3 v3)) (node v3 v3)) hm2005 hm2123]
    have hn2279 := ref279 p1512 v0 p1509 p1510 v3
    rw [op_free hn2258 hn2259 hn2260 hm2261 hn2279]
    have hn2280 := ref280 p1509 p1510 v3 p1512 v0
    have hn2281 := ref281 p1509 p1510 v3 p1512 v0
    have hn2282 := ref282 p1509 p1510 v3 p1512 v0
    have hn2283 := ref283 p1509 p1510 v3 p1512 v0
    have hn2284 := ref284 p1509 p1510 v3 p1512 v0
    rw [op_free hn2280 hn2281 hn2282 hn2283 hn2284]
    have hn2285 := ref285 p1509 p1510 v3 p1512 v0
    rw [op_c2 (node (node (node (node p1509 (node p1510 p1510)) (node v3 v3)) (node p1512 p1512)) p1510) p1512 v0 hn2285]
  by_cases hm2286 : c4 v2 (node v1 v3)
  · obtain ⟨p1517, p1518, p1519, p1520, ea2287, eb2288⟩ := c4_elim hm2286
    have e2289 := (ea2287).symm
    subst e2289
    have e2290 := Tr.node.inj eb2288
    have e2291 := (e2290.1).symm
    subst e2291
    have e2292 := e2290.2
    subst e2292
    rw [op_c4 p1517 p1518 p1519 v3 hm2005 hm2123 hm2241]
    have hn2293 := ref1 v0
    have hn2294 := ref2 v0
    have hn2295 := ref3 v0
    have hn2296 := ref4 v0
    have hn2297 := ref5 v0
    rw [op_free hn2293 hn2294 hn2295 hn2296 hn2297]
    have hn2298 := ref6 p1518 v0
    have hn2299 := ref7 p1518 v0
    have hn2300 := ref8 p1518 v0
    have hn2301 := ref9 p1518 v0
    have hn2302 := ref10 p1518 v0
    rw [op_free hn2298 hn2299 hn2300 hn2301 hn2302]
    by_cases hm2303 : c1 (node p1518 (node v0 v0)) (node (node p1517 (node p1518 p1518)) (node (node p1519 (node v3 v3)) (node p1517 (node p1518 p1518))))
    · obtain ⟨p1521, p1522, p1523, p1524, ea2304, eb2305⟩ := c1_elim hm2303
      have e2306 := ea2304
      subst e2306
      have e2307 := Tr.node.inj eb2305
      have e2308 := Tr.node.inj e2307.1
      have e2309 := e2308.1
      subst e2309
      have e2310 := Tr.node.inj e2308.2
      have e2311 := (e2310.1).symm
      subst e2311
      have e2312 := Tr.node.inj e2307.2
      have e2313 := Tr.node.inj e2312.1
      have e2314 := (e2313.1).symm
      subst e2314
      have e2315 := Tr.node.inj e2313.2
      have e2316 := e2315.1
      subst e2316
      rw [op_c1 (node v0 (node v0 v0)) p1522 p1523 v3]
      rw [op_free hm11 hm708 hm1405 hm1579 hm1891]
      rw [op_c4 v0 v0 (node p1522 (node (node v0 (node v0 v0)) p1523)) v3 hm2005 hm2123 hm2241]
    by_cases hm2317 : c2 (node p1518 (node v0 v0)) (node (node p1517 (node p1518 p1518)) (node (node p1519 (node v3 v3)) (node p1517 (node p1518 p1518))))
    · obtain ⟨p1525, p1526, p1527, ea2318, eb2319⟩ := c2_elim hm2317
      have e2320 := ea2318
      subst e2320
      have e2321 := Tr.node.inj eb2319
      have e2322 := Tr.node.inj e2321.1
      have e2323 := e2322.1
      subst e2323
      have e2324 := Tr.node.inj e2322.2
      have e2325 := (e2324.1).symm
      subst e2325
      have e2326 := Tr.node.inj e2321.2
      have e2327 := Tr.node.inj e2326.1
      have e2328 := e2327.1
      subst e2328
      have e2329 := Tr.node.inj e2327.2
      have e2330 := e2329.1
      subst e2330
      rw [op_c2 (node v0 (node v0 v0)) p1519 v3 hm2303]
      rw [op_free hm11 hm708 hm1405 hm1579 hm1891]
      rw [op_c4 v0 v0 p1519 v3 hm2005 hm2123 hm2241]
    have hn2331 := ref286 p1518 v0 p1517 p1519 v3
    have hn2332 := ref287 p1518 v0 p1517 p1519 v3
    have hn2333 := ref288 p1518 v0 p1517 p1519 v3
    rw [op_free hm2303 hm2317 hn2331 hn2332 hn2333]
    have hn2334 := ref289 p1517 p1518 p1519 v3 v0
    have hn2335 := ref290 p1517 p1518 p1519 v3 v0
    have hn2336 := ref291 p1517 p1518 p1519 v3 v0
    have hn2337 := ref292 p1517 p1518 p1519 v3 v0
    have hn2338 := ref293 p1517 p1518 p1519 v3 v0
    rw [op_free hn2334 hn2335 hn2336 hn2337 hn2338]
    have hn2339 := ref294 p1517 p1518 p1519 v3 v0
    rw [op_c2 (node (node p1517 (node p1518 p1518)) (node (node p1519 (node v3 v3)) (node p1517 (node p1518 p1518)))) p1518 v0 hn2339]
  by_cases hm2340 : c5 v2 (node v1 v3)
  · obtain ⟨p1528, p1529, ea2341, eb2342⟩ := c5_elim hm2340
    have e2343 := (ea2341).symm
    subst e2343
    have e2344 := Tr.node.inj eb2342
    have e2345 := (e2344.1).symm
    subst e2345
    have e2346 := e2344.2
    subst e2346
    rw [op_c5 p1528 v3 hm2005 hm2123 hm2241 hm2286]
    have hn2347 := ref1 v0
    have hn2348 := ref2 v0
    have hn2349 := ref3 v0
    have hn2350 := ref4 v0
    have hn2351 := ref5 v0
    rw [op_free hn2347 hn2348 hn2349 hn2350 hn2351]
    have hn2352 := ref54 p1528 v3 v0
    have hn2353 := ref55 p1528 v3 v0
    have hn2354 := ref56 p1528 v3 v0
    have hn2355 := ref57 p1528 v3 v0
    have hn2356 := ref58 p1528 v3 v0
    rw [op_free hn2352 hn2353 hn2354 hn2355 hn2356]
    have hn2357 := ref295 p1528 v3 v0
    have hn2358 := ref296 p1528 v3 v0
    have hn2359 := ref297 p1528 v3 v0
    by_cases hm2360 : c4 (node (node p1528 (node v3 v3)) (node v0 v0)) (node (node (node p1528 (node v3 v3)) (node (node p1528 (node v3 v3)) (node p1528 (node v3 v3)))) v3)
    · obtain ⟨p1530, p1531, p1532, p1533, ea2361, eb2362⟩ := c4_elim hm2360
      have e2363 := Tr.node.inj ea2361
      have e2364 := Tr.node.inj e2363.1
      have e2365 := e2364.1
      subst e2365
      have e2366 := Tr.node.inj e2364.2
      have e2367 := e2366.1
      subst e2367
      have e2368 := Tr.node.inj e2363.2
      have e2369 := (e2368.1).symm
      subst e2369
      have e2370 := Tr.node.inj e2368.2
      have e2371 := (e2370.1).symm
      subst e2371
      have e2372 := Tr.node.inj e2370.2
      have e2373 := (e2372.1).symm
      subst e2373
      rw [op_c4 p1528 v3 p1528 v3 hn2357 hn2358 hn2359]
      rw [op_free hm11 hm708 hm1405 hm1579 hm1891]
      rw [op_c5 p1528 v3 hm2005 hm2123 hm2241 hm2286]
    have hn2374 := ref298 p1528 v3 v0
    rw [op_free hn2357 hn2358 hn2359 hm2360 hn2374]
    have hn2375 := ref299 p1528 v3 v0
    have hn2376 := ref300 p1528 v3 v0
    have hn2377 := ref301 p1528 v3 v0
    have hn2378 := ref302 p1528 v3 v0
    have hn2379 := ref303 p1528 v3 v0
    rw [op_free hn2375 hn2376 hn2377 hn2378 hn2379]
    have hn2380 := ref304 p1528 v3 v0
    rw [op_c2 (node (node (node p1528 (node v3 v3)) (node (node p1528 (node v3 v3)) (node p1528 (node v3 v3)))) v3) (node p1528 (node v3 v3)) v0 hn2380]
  rw [op_free hm2005 hm2123 hm2241 hm2286 hm2340]
  have hn2381 := ref1 v0
  have hn2382 := ref2 v0
  have hn2383 := ref3 v0
  have hn2384 := ref4 v0
  have hn2385 := ref5 v0
  rw [op_free hn2381 hn2382 hn2383 hn2384 hn2385]
  have hn2386 := ref305 v2 v1 v3 v0
  have hn2387 := ref306 v2 v1 v3 v0
  have hn2388 := ref307 v2 v1 v3 v0
  have hn2389 := ref308 v2 v1 v3 v0
  have hn2390 := ref309 v2 v1 v3 v0
  rw [op_free hn2386 hn2387 hn2388 hn2389 hn2390]
  have hn2391 := ref310 v2 v1 v3 v0
  have hn2392 := ref311 v2 v1 v3 v0
  have hn2393 := ref312 v2 v1 v3 v0
  have hn2394 := ref313 v2 v1 v3 v0
  have hn2395 := ref314 v2 v1 v3 v0
  rw [op_free hn2391 hn2392 hn2393 hn2394 hn2395]
  have hn2396 := ref315 v1 v2 v3 v0
  have hn2397 := ref316 v1 v2 v3 v0
  have hn2398 := ref317 v1 v2 v3 v0
  have hn2399 := ref318 v1 v2 v3 v0
  have hn2400 := ref319 v1 v2 v3 v0
  rw [op_free hn2396 hn2397 hn2398 hn2399 hn2400]
  rw [op_c1 v1 v2 v3 v0]

abbrev M : Type := {t : Tr // NF t}
def mop (a b : M) : M := ⟨op a.1 b.1, op_nf a.2 b.2⟩
theorem law_M (v0 v1 v2 v3 : M) : v0 = (mop v1 (mop v1 (mop (mop (mop v2 (mop v1 v3)) (mop v0 v0)) v1))) :=
  Subtype.ext (law v0.1 v1.1 v2.1 v3.1 v0.2 v1.2 v2.2 v3.2)

/-- the model: an infinite magma (a copy of Nat inside) in which  x = y*(y*(((z*(y*w))*(x*x))*y))  holds -/
theorem model : ∃ (M : Type) (f : M → M → M) (e : Nat → M), (∀ i j : Nat, e i = e j → i = j) ∧
    ∀ (v0 v1 v2 v3 : M), v0 = (f v1 (f v1 (f (f (f v2 (f v1 v3)) (f v0 v0)) v1))) :=
  ⟨M, mop, fun i => ⟨leaf i, trivial⟩, fun i j h => Tr.leaf.inj (congrArg Subtype.val h), law_M⟩

end MDLab.TM10.A2898bfd583

#print axioms MDLab.TM10.A2898bfd583.model
