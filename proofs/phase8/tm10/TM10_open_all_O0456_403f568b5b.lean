/-!
# A term model for  x = (((y*y)*y)*x)*((y*x)*z)  (5 rules; mode nf; the law itself)

Written by p8/leanmodel10.py from an exact completion (p8/kb9.py).  Carrier: the binary trees in normal form (no subterm is an instance of a left side);
product: the first rule whose left side the pair matches, else the node.  Core Lean 4, no imports.
-/

set_option linter.unusedVariables false

namespace MDLab.TM10.A403f568b5b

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

/-- rule 1:  (node (node (node X0 X0) X0) X1) * (node (node X0 X1) X2)  ->  X1 -/
def c1 (a b : Tr) : Prop := a = (node (node (node (l (l (l a))) (l (l (l a)))) (l (l (l a)))) (r a)) ∧ b = (node (node (l (l (l a))) (r a)) (r b))

instance (a b : Tr) : Decidable (c1 a b) := by unfold c1; exact inferInstance

theorem c1_elim {a b : Tr} (h : c1 a b) : ∃ X0 X1 X2, a = (node (node (node X0 X0) X0) X1) ∧ b = (node (node X0 X1) X2) :=
  ⟨(l (l (l a))), (r a), (r b), h.1, h.2⟩

theorem c1_intro (X0 X1 X2 : Tr) : c1 (node (node (node X0 X0) X0) X1) (node (node X0 X1) X2) := by
  simp [c1, l, r]

/-- rule 2:  (node (node (node (node (node X0 X0) X0) (node (node X0 X0) X0)) (node (node X0 X0) X0)) X1) * X1  ->  X1 -/
def c2 (a b : Tr) : Prop := a = (node (node (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (l (l (l (l (l a)))))) (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (l (l (l (l (l a))))))) (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (l (l (l (l (l a))))))) (r a)) ∧ b = (r a)

instance (a b : Tr) : Decidable (c2 a b) := by unfold c2; exact inferInstance

theorem c2_elim {a b : Tr} (h : c2 a b) : ∃ X0 X1, a = (node (node (node (node (node X0 X0) X0) (node (node X0 X0) X0)) (node (node X0 X0) X0)) X1) ∧ b = X1 :=
  ⟨(l (l (l (l (l a))))), (r a), h.1, h.2⟩

theorem c2_intro (X0 X1 : Tr) : c2 (node (node (node (node (node X0 X0) X0) (node (node X0 X0) X0)) (node (node X0 X0) X0)) X1) X1 := by
  simp [c2, l, r]

/-- rule 3:  (node (node (node (node (node (node X0 X0) X0) X1) (node (node (node X0 X0) X0) X1)) (node (node (node X0 X0) X0) X1)) X2) * (node X1 X3)  ->  X2 -/
def c3 (a b : Tr) : Prop := a = (node (node (node (node (node (node (l (l (l (l (l (l a)))))) (l (l (l (l (l (l a))))))) (l (l (l (l (l (l a))))))) (r (l (l (l a))))) (node (node (node (l (l (l (l (l (l a)))))) (l (l (l (l (l (l a))))))) (l (l (l (l (l (l a))))))) (r (l (l (l a)))))) (node (node (node (l (l (l (l (l (l a)))))) (l (l (l (l (l (l a))))))) (l (l (l (l (l (l a))))))) (r (l (l (l a)))))) (r a)) ∧ b = (node (r (l (l (l a)))) (r b))

instance (a b : Tr) : Decidable (c3 a b) := by unfold c3; exact inferInstance

theorem c3_elim {a b : Tr} (h : c3 a b) : ∃ X0 X1 X2 X3, a = (node (node (node (node (node (node X0 X0) X0) X1) (node (node (node X0 X0) X0) X1)) (node (node (node X0 X0) X0) X1)) X2) ∧ b = (node X1 X3) :=
  ⟨(l (l (l (l (l (l a)))))), (r (l (l (l a)))), (r a), (r b), h.1, h.2⟩

theorem c3_intro (X0 X1 X2 X3 : Tr) : c3 (node (node (node (node (node (node X0 X0) X0) X1) (node (node (node X0 X0) X0) X1)) (node (node (node X0 X0) X0) X1)) X2) (node X1 X3) := by
  simp [c3, l, r]

/-- rule 4:  (node (node (node (node (node X0 X0) X0) (node (node X0 X0) X0)) (node (node X0 X0) X0)) X1) * (node (node (node (node (node (node X0 X0) X0) (node (node X0 X0) X0)) (node (node X0 X0) X0)) X1) X2)  ->  X1 -/
def c4 (a b : Tr) : Prop := a = (node (node (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (l (l (l (l (l a)))))) (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (l (l (l (l (l a))))))) (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (l (l (l (l (l a))))))) (r a)) ∧ b = (node (node (node (node (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (l (l (l (l (l a)))))) (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (l (l (l (l (l a))))))) (node (node (l (l (l (l (l a))))) (l (l (l (l (l a)))))) (l (l (l (l (l a))))))) (r a)) (r b))

instance (a b : Tr) : Decidable (c4 a b) := by unfold c4; exact inferInstance

theorem c4_elim {a b : Tr} (h : c4 a b) : ∃ X0 X1 X2, a = (node (node (node (node (node X0 X0) X0) (node (node X0 X0) X0)) (node (node X0 X0) X0)) X1) ∧ b = (node (node (node (node (node (node X0 X0) X0) (node (node X0 X0) X0)) (node (node X0 X0) X0)) X1) X2) :=
  ⟨(l (l (l (l (l a))))), (r a), (r b), h.1, h.2⟩

theorem c4_intro (X0 X1 X2 : Tr) : c4 (node (node (node (node (node X0 X0) X0) (node (node X0 X0) X0)) (node (node X0 X0) X0)) X1) (node (node (node (node (node (node X0 X0) X0) (node (node X0 X0) X0)) (node (node X0 X0) X0)) X1) X2) := by
  simp [c4, l, r]

/-- rule 5:  (node (node (node (node (node (node X0 X0) X0) (node (node (node X1 X1) X1) X2)) (node (node (node X0 X0) X0) (node (node (node X1 X1) X1) X2))) (node (node (node X0 X0) X0) (node (node (node X1 X1) X1) X2))) X3) * X2  ->  X3 -/
def c5 (a b : Tr) : Prop := a = (node (node (node (node (node (node (l (l (l (l (l (l a)))))) (l (l (l (l (l (l a))))))) (l (l (l (l (l (l a))))))) (node (node (node (l (l (l (r (l (l (l a))))))) (l (l (l (r (l (l (l a)))))))) (l (l (l (r (l (l (l a)))))))) (r (r (l (l (l a))))))) (node (node (node (l (l (l (l (l (l a)))))) (l (l (l (l (l (l a))))))) (l (l (l (l (l (l a))))))) (node (node (node (l (l (l (r (l (l (l a))))))) (l (l (l (r (l (l (l a)))))))) (l (l (l (r (l (l (l a)))))))) (r (r (l (l (l a)))))))) (node (node (node (l (l (l (l (l (l a)))))) (l (l (l (l (l (l a))))))) (l (l (l (l (l (l a))))))) (node (node (node (l (l (l (r (l (l (l a))))))) (l (l (l (r (l (l (l a)))))))) (l (l (l (r (l (l (l a)))))))) (r (r (l (l (l a)))))))) (r a)) ∧ b = (r (r (l (l (l a)))))

instance (a b : Tr) : Decidable (c5 a b) := by unfold c5; exact inferInstance

theorem c5_elim {a b : Tr} (h : c5 a b) : ∃ X0 X1 X2 X3, a = (node (node (node (node (node (node X0 X0) X0) (node (node (node X1 X1) X1) X2)) (node (node (node X0 X0) X0) (node (node (node X1 X1) X1) X2))) (node (node (node X0 X0) X0) (node (node (node X1 X1) X1) X2))) X3) ∧ b = X2 :=
  ⟨(l (l (l (l (l (l a)))))), (l (l (l (r (l (l (l a))))))), (r (r (l (l (l a))))), (r a), h.1, h.2⟩

theorem c5_intro (X0 X1 X2 X3 : Tr) : c5 (node (node (node (node (node (node X0 X0) X0) (node (node (node X1 X1) X1) X2)) (node (node (node X0 X0) X0) (node (node (node X1 X1) X1) X2))) (node (node (node X0 X0) X0) (node (node (node X1 X1) X1) X2))) X3) X2 := by
  simp [c5, l, r]

def op (a b : Tr) : Tr := if c1 a b then (r a) else if c2 a b then (r a) else if c3 a b then (r a) else if c4 a b then (r a) else if c5 a b then (r a) else node a b

theorem op_free {a b : Tr} (h1 : ¬ c1 a b) (h2 : ¬ c2 a b) (h3 : ¬ c3 a b) (h4 : ¬ c4 a b) (h5 : ¬ c5 a b) : op a b = node a b := by
  rw [op, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_right h5]

theorem op_c1 (X0 X1 X2 : Tr)  : op (node (node (node X0 X0) X0) X1) (node (node X0 X1) X2) = X1 := by
  rw [op, if_pos (c1_intro X0 X1 X2)] <;> rfl

theorem op_c2 (X0 X1 : Tr) (h1 : ¬ c1 (node (node (node (node (node X0 X0) X0) (node (node X0 X0) X0)) (node (node X0 X0) X0)) X1) X1) : op (node (node (node (node (node X0 X0) X0) (node (node X0 X0) X0)) (node (node X0 X0) X0)) X1) X1 = X1 := by
  rw [op, ite_eq_right h1, if_pos (c2_intro X0 X1)] <;> rfl

theorem op_c3 (X0 X1 X2 X3 : Tr) (h1 : ¬ c1 (node (node (node (node (node (node X0 X0) X0) X1) (node (node (node X0 X0) X0) X1)) (node (node (node X0 X0) X0) X1)) X2) (node X1 X3)) (h2 : ¬ c2 (node (node (node (node (node (node X0 X0) X0) X1) (node (node (node X0 X0) X0) X1)) (node (node (node X0 X0) X0) X1)) X2) (node X1 X3)) : op (node (node (node (node (node (node X0 X0) X0) X1) (node (node (node X0 X0) X0) X1)) (node (node (node X0 X0) X0) X1)) X2) (node X1 X3) = X2 := by
  rw [op, ite_eq_right h1, ite_eq_right h2, if_pos (c3_intro X0 X1 X2 X3)] <;> rfl

theorem op_c4 (X0 X1 X2 : Tr) (h1 : ¬ c1 (node (node (node (node (node X0 X0) X0) (node (node X0 X0) X0)) (node (node X0 X0) X0)) X1) (node (node (node (node (node (node X0 X0) X0) (node (node X0 X0) X0)) (node (node X0 X0) X0)) X1) X2)) (h2 : ¬ c2 (node (node (node (node (node X0 X0) X0) (node (node X0 X0) X0)) (node (node X0 X0) X0)) X1) (node (node (node (node (node (node X0 X0) X0) (node (node X0 X0) X0)) (node (node X0 X0) X0)) X1) X2)) (h3 : ¬ c3 (node (node (node (node (node X0 X0) X0) (node (node X0 X0) X0)) (node (node X0 X0) X0)) X1) (node (node (node (node (node (node X0 X0) X0) (node (node X0 X0) X0)) (node (node X0 X0) X0)) X1) X2)) : op (node (node (node (node (node X0 X0) X0) (node (node X0 X0) X0)) (node (node X0 X0) X0)) X1) (node (node (node (node (node (node X0 X0) X0) (node (node X0 X0) X0)) (node (node X0 X0) X0)) X1) X2) = X1 := by
  rw [op, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, if_pos (c4_intro X0 X1 X2)] <;> rfl

theorem op_c5 (X0 X1 X2 X3 : Tr) (h1 : ¬ c1 (node (node (node (node (node (node X0 X0) X0) (node (node (node X1 X1) X1) X2)) (node (node (node X0 X0) X0) (node (node (node X1 X1) X1) X2))) (node (node (node X0 X0) X0) (node (node (node X1 X1) X1) X2))) X3) X2) (h2 : ¬ c2 (node (node (node (node (node (node X0 X0) X0) (node (node (node X1 X1) X1) X2)) (node (node (node X0 X0) X0) (node (node (node X1 X1) X1) X2))) (node (node (node X0 X0) X0) (node (node (node X1 X1) X1) X2))) X3) X2) (h3 : ¬ c3 (node (node (node (node (node (node X0 X0) X0) (node (node (node X1 X1) X1) X2)) (node (node (node X0 X0) X0) (node (node (node X1 X1) X1) X2))) (node (node (node X0 X0) X0) (node (node (node X1 X1) X1) X2))) X3) X2) (h4 : ¬ c4 (node (node (node (node (node (node X0 X0) X0) (node (node (node X1 X1) X1) X2)) (node (node (node X0 X0) X0) (node (node (node X1 X1) X1) X2))) (node (node (node X0 X0) X0) (node (node (node X1 X1) X1) X2))) X3) X2) : op (node (node (node (node (node (node X0 X0) X0) (node (node (node X1 X1) X1) X2)) (node (node (node X0 X0) X0) (node (node (node X1 X1) X1) X2))) (node (node (node X0 X0) X0) (node (node (node X1 X1) X1) X2))) X3) X2 = X3 := by
  rw [op, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, if_pos (c5_intro X0 X1 X2 X3)] <;> rfl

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
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  exact absurd (congrArg sz e3.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref2 (v0 : Tr) : ¬ c2 v0 v0 := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c2_elim h
  have e1 := (ea).symm
  subst e1
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.r _ _)))

theorem ref3 (v0 : Tr) : ¬ c3 v0 v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.r _ _)))))

theorem ref4 (v0 : Tr) : ¬ c4 v0 v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c4_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  exact absurd (congrArg sz e6.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref5 (v0 : Tr) : ¬ c5 v0 v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c5_elim h
  have e1 := (ea).symm
  subst e1
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.r _ _)))))))

theorem ref6 (v0 : Tr) : ¬ c1 (node v0 v0) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := e1.2
  subst e3
  have e4 := Tr.node.inj eb
  have e5 := Tr.node.inj e4.1
  exact absurd (congrArg sz e5.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref7 (v0 v1 : Tr) : ¬ c1 (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) v1 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := e3.1
  subst e4
  exact absurd (congrArg sz e3.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref8 (v0 v1 : Tr) : ¬ c2 (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) v1 := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := (e4.1).symm
  subst e5
  exact absurd (congrArg sz e4.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref9 (v0 v1 : Tr) : ¬ c3 (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) v1 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := (e4.1).symm
  subst e5
  have e6 := e4.2
  subst e6
  have e7 := Tr.node.inj e3.2
  have e8 := Tr.node.inj e7.1
  exact absurd (congrArg sz e8.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref10 (v0 v1 : Tr) : ¬ c4 (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) v1 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := (e4.1).symm
  subst e5
  exact absurd (congrArg sz e4.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref11 (v0 v1 : Tr) : ¬ c5 (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) v1 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := (e4.1).symm
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := Tr.node.inj e6.1
  have e8 := (e7.1).symm
  subst e8
  exact absurd (congrArg sz e7.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref12 (v0 v1 : Tr) : ¬ c1 (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) v1) v1 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := e3.1
  subst e4
  have e5 := e1.2
  subst e5
  exact absurd (congrArg sz eb) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref13 (v0 v1 v2 : Tr) : ¬ c3 (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) v1) v2 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := (e5.1).symm
  subst e6
  exact absurd (congrArg sz e5.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref14 (v0 v1 v2 : Tr) : ¬ c5 (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) v1) v2 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := (e5.1).symm
  subst e6
  exact absurd (congrArg sz e5.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref15 (v0 v1 v2 : Tr) : ¬ c1 (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) v1) (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) v1) v2) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := e3.1
  subst e4
  have e5 := e1.2
  subst e5
  have e6 := Tr.node.inj eb
  have e7 := Tr.node.inj e6.1
  have e8 := Tr.node.inj e7.1
  have e9 := Tr.node.inj e8.1
  exact absurd (congrArg sz e9.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref16 (v0 v1 v2 : Tr) : ¬ c2 (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) v1) (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) v1) v2) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  have e7 := e1.2
  subst e7
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref17 (v0 v1 v2 : Tr) : ¬ c3 (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) v1) (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) v1) v2) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := (e5.1).symm
  subst e6
  exact absurd (congrArg sz e5.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref18 (v0 : Tr) : ¬ c3 (node v0 v0) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := e1.2
  subst e3
  have e4 := Tr.node.inj eb
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref19 (v0 : Tr) : ¬ c4 (node v0 v0) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := e1.2
  subst e3
  have e4 := Tr.node.inj eb
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := Tr.node.inj e6.1
  exact absurd (congrArg sz e7.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref20 (v0 : Tr) : ¬ c5 (node v0 v0) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := e1.2
  subst e3
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.r _ _))))))

theorem ref21 (v0 v1 : Tr) : ¬ c1 (node (node v0 v0) v0) v1 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := (e2.1).symm
  subst e3
  exact absurd (congrArg sz e2.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref22 (v0 v1 : Tr) : ¬ c2 (node (node v0 v0) v0) v1 := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  exact absurd (congrArg sz e5.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref23 (v0 v1 : Tr) : ¬ c3 (node (node v0 v0) v0) v1 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  exact absurd (congrArg sz e6.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref24 (v0 v1 : Tr) : ¬ c4 (node (node v0 v0) v0) v1 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  exact absurd (congrArg sz e5.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref25 (v0 v1 : Tr) : ¬ c5 (node (node v0 v0) v0) v1 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  exact absurd (congrArg sz e6.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref26 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node v0 (node (node (node v1 v1) v1) v2)) v3)) v2 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := e3.1
  subst e4
  have e5 := e1.2
  subst e5
  exact absurd (congrArg sz eb) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.r _ _))))))

theorem ref27 (v0 v1 v2 v3 : Tr) : ¬ c2 (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node v0 (node (node (node v1 v1) v1) v2)) v3)) v2 := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  exact absurd (congrArg sz e5.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref28 (v0 v1 v2 v3 : Tr) : ¬ c3 (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node v0 (node (node (node v1 v1) v1) v2)) v3)) v2 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := e6.1
  subst e7
  have e8 := e4.2
  subst e8
  have e9 := e1.2
  subst e9
  exact absurd (congrArg sz eb) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref29 (v0 v1 v2 v3 : Tr) : ¬ c4 (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node v0 (node (node (node v1 v1) v1) v2)) v3)) v2 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  exact absurd (congrArg sz e5.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref30 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node (node (node (node (node v0 v0) v0) (node (node (node (node (node v1 v1) v1) (node (node v1 v1) v1)) (node (node v1 v1) v1)) v2)) (node (node (node v0 v0) v0) (node (node (node (node (node v1 v1) v1) (node (node v1 v1) v1)) (node (node v1 v1) v1)) v2))) (node (node (node v0 v0) v0) (node (node (node (node (node v1 v1) v1) (node (node v1 v1) v1)) (node (node v1 v1) v1)) v2))) (node (node v0 (node (node (node (node (node v1 v1) v1) (node (node v1 v1) v1)) (node (node v1 v1) v1)) v2)) v3)) v2 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := e3.1
  subst e4
  have e5 := e1.2
  subst e5
  exact absurd (congrArg sz eb) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.r _ _))))))

theorem ref31 (v0 v1 v2 v3 : Tr) : ¬ c2 (node (node (node (node (node (node v0 v0) v0) (node (node (node (node (node v1 v1) v1) (node (node v1 v1) v1)) (node (node v1 v1) v1)) v2)) (node (node (node v0 v0) v0) (node (node (node (node (node v1 v1) v1) (node (node v1 v1) v1)) (node (node v1 v1) v1)) v2))) (node (node (node v0 v0) v0) (node (node (node (node (node v1 v1) v1) (node (node v1 v1) v1)) (node (node v1 v1) v1)) v2))) (node (node v0 (node (node (node (node (node v1 v1) v1) (node (node v1 v1) v1)) (node (node v1 v1) v1)) v2)) v3)) v2 := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  exact absurd (congrArg sz e5.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref32 (v0 v1 v2 v3 : Tr) : ¬ c3 (node (node (node (node (node (node v0 v0) v0) (node (node (node (node (node v1 v1) v1) (node (node v1 v1) v1)) (node (node v1 v1) v1)) v2)) (node (node (node v0 v0) v0) (node (node (node (node (node v1 v1) v1) (node (node v1 v1) v1)) (node (node v1 v1) v1)) v2))) (node (node (node v0 v0) v0) (node (node (node (node (node v1 v1) v1) (node (node v1 v1) v1)) (node (node v1 v1) v1)) v2))) (node (node v0 (node (node (node (node (node v1 v1) v1) (node (node v1 v1) v1)) (node (node v1 v1) v1)) v2)) v3)) v2 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := e6.1
  subst e7
  have e8 := e4.2
  subst e8
  have e9 := e1.2
  subst e9
  exact absurd (congrArg sz eb) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref33 (v0 v1 v2 v3 : Tr) : ¬ c4 (node (node (node (node (node (node v0 v0) v0) (node (node (node (node (node v1 v1) v1) (node (node v1 v1) v1)) (node (node v1 v1) v1)) v2)) (node (node (node v0 v0) v0) (node (node (node (node (node v1 v1) v1) (node (node v1 v1) v1)) (node (node v1 v1) v1)) v2))) (node (node (node v0 v0) v0) (node (node (node (node (node v1 v1) v1) (node (node v1 v1) v1)) (node (node v1 v1) v1)) v2))) (node (node v0 (node (node (node (node (node v1 v1) v1) (node (node v1 v1) v1)) (node (node v1 v1) v1)) v2)) v3)) v2 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  exact absurd (congrArg sz e5.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref34 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node (node (node (node (node (node v0 v0) v0) (node (node (node (node (node (node v1 v1) v1) v2) (node (node (node v1 v1) v1) v2)) (node (node (node v1 v1) v1) v2)) v3)) (node (node (node v0 v0) v0) (node (node (node (node (node (node v1 v1) v1) v2) (node (node (node v1 v1) v1) v2)) (node (node (node v1 v1) v1) v2)) v3))) (node (node (node v0 v0) v0) (node (node (node (node (node (node v1 v1) v1) v2) (node (node (node v1 v1) v1) v2)) (node (node (node v1 v1) v1) v2)) v3))) (node (node v0 (node (node (node (node (node (node v1 v1) v1) v2) (node (node (node v1 v1) v1) v2)) (node (node (node v1 v1) v1) v2)) v3)) v4)) v3 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := e3.1
  subst e4
  have e5 := e1.2
  subst e5
  exact absurd (congrArg sz eb) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.r _ _))))))

theorem ref35 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node (node (node (node (node (node v0 v0) v0) (node (node (node (node (node (node v1 v1) v1) v2) (node (node (node v1 v1) v1) v2)) (node (node (node v1 v1) v1) v2)) v3)) (node (node (node v0 v0) v0) (node (node (node (node (node (node v1 v1) v1) v2) (node (node (node v1 v1) v1) v2)) (node (node (node v1 v1) v1) v2)) v3))) (node (node (node v0 v0) v0) (node (node (node (node (node (node v1 v1) v1) v2) (node (node (node v1 v1) v1) v2)) (node (node (node v1 v1) v1) v2)) v3))) (node (node v0 (node (node (node (node (node (node v1 v1) v1) v2) (node (node (node v1 v1) v1) v2)) (node (node (node v1 v1) v1) v2)) v3)) v4)) v3 := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  exact absurd (congrArg sz e5.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref36 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node (node (node (node (node (node v0 v0) v0) (node (node (node (node (node (node v1 v1) v1) v2) (node (node (node v1 v1) v1) v2)) (node (node (node v1 v1) v1) v2)) v3)) (node (node (node v0 v0) v0) (node (node (node (node (node (node v1 v1) v1) v2) (node (node (node v1 v1) v1) v2)) (node (node (node v1 v1) v1) v2)) v3))) (node (node (node v0 v0) v0) (node (node (node (node (node (node v1 v1) v1) v2) (node (node (node v1 v1) v1) v2)) (node (node (node v1 v1) v1) v2)) v3))) (node (node v0 (node (node (node (node (node (node v1 v1) v1) v2) (node (node (node v1 v1) v1) v2)) (node (node (node v1 v1) v1) v2)) v3)) v4)) v3 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := e6.1
  subst e7
  have e8 := e4.2
  subst e8
  have e9 := e1.2
  subst e9
  exact absurd (congrArg sz eb) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref37 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node (node (node (node (node (node v0 v0) v0) (node (node (node (node (node (node v1 v1) v1) v2) (node (node (node v1 v1) v1) v2)) (node (node (node v1 v1) v1) v2)) v3)) (node (node (node v0 v0) v0) (node (node (node (node (node (node v1 v1) v1) v2) (node (node (node v1 v1) v1) v2)) (node (node (node v1 v1) v1) v2)) v3))) (node (node (node v0 v0) v0) (node (node (node (node (node (node v1 v1) v1) v2) (node (node (node v1 v1) v1) v2)) (node (node (node v1 v1) v1) v2)) v3))) (node (node v0 (node (node (node (node (node (node v1 v1) v1) v2) (node (node (node v1 v1) v1) v2)) (node (node (node v1 v1) v1) v2)) v3)) v4)) v3 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  exact absurd (congrArg sz e5.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref38 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 (node (node (node (node (node (node v0 v0) v0) (node (node (node (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3)) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3))) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3))) v4)) (node (node (node v0 v0) v0) (node (node (node (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3)) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3))) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3))) v4))) (node (node (node v0 v0) v0) (node (node (node (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3)) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3))) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3))) v4))) (node (node v0 (node (node (node (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3)) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3))) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3))) v4)) v5)) v4 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := e3.1
  subst e4
  have e5 := e1.2
  subst e5
  exact absurd (congrArg sz eb) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.r _ _))))))

theorem ref39 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 (node (node (node (node (node (node v0 v0) v0) (node (node (node (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3)) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3))) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3))) v4)) (node (node (node v0 v0) v0) (node (node (node (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3)) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3))) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3))) v4))) (node (node (node v0 v0) v0) (node (node (node (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3)) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3))) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3))) v4))) (node (node v0 (node (node (node (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3)) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3))) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3))) v4)) v5)) v4 := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  exact absurd (congrArg sz e5.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref40 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c3 (node (node (node (node (node (node v0 v0) v0) (node (node (node (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3)) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3))) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3))) v4)) (node (node (node v0 v0) v0) (node (node (node (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3)) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3))) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3))) v4))) (node (node (node v0 v0) v0) (node (node (node (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3)) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3))) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3))) v4))) (node (node v0 (node (node (node (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3)) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3))) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3))) v4)) v5)) v4 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := e6.1
  subst e7
  have e8 := e4.2
  subst e8
  have e9 := e1.2
  subst e9
  exact absurd (congrArg sz eb) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref41 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c4 (node (node (node (node (node (node v0 v0) v0) (node (node (node (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3)) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3))) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3))) v4)) (node (node (node v0 v0) v0) (node (node (node (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3)) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3))) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3))) v4))) (node (node (node v0 v0) v0) (node (node (node (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3)) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3))) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3))) v4))) (node (node v0 (node (node (node (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3)) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3))) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3))) v4)) v5)) v4 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  exact absurd (congrArg sz e5.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref42 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) (node (node v0 v1) v2)) (node v1 v3) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := e3.1
  subst e4
  have e5 := e1.2
  subst e5
  have e6 := Tr.node.inj eb
  exact absurd (congrArg sz e6.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref43 (v0 v1 v2 v3 : Tr) : ¬ c2 (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) (node (node v0 v1) v2)) (node v1 v3) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  exact absurd (congrArg sz e5.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref44 (v0 v1 v2 : Tr) : ¬ c1 (node (node (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node v1 v1) v1) v2)) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node v1 v1) v1) v2))) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node v1 v1) v1) v2))) (node (node (node v1 v1) v1) v2)) v2 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := e3.1
  subst e4
  have e5 := e1.2
  subst e5
  exact absurd (congrArg sz eb) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.r _ _))))))

theorem ref45 (v0 v1 v2 : Tr) : ¬ c2 (node (node (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node v1 v1) v1) v2)) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node v1 v1) v1) v2))) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node v1 v1) v1) v2))) (node (node (node v1 v1) v1) v2)) v2 := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  have e7 := Tr.node.inj e5.2
  have e8 := Tr.node.inj e7.1
  exact absurd (congrArg sz e8.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref46 (v0 v1 v2 : Tr) : ¬ c3 (node (node (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node v1 v1) v1) v2)) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node v1 v1) v1) v2))) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node v1 v1) v1) v2))) (node (node (node v1 v1) v1) v2)) v2 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := e6.1
  subst e7
  have e8 := e4.2
  subst e8
  have e9 := e1.2
  subst e9
  exact absurd (congrArg sz eb) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref47 (v0 v1 v2 : Tr) : ¬ c4 (node (node (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node v1 v1) v1) v2)) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node v1 v1) v1) v2))) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node v1 v1) v1) v2))) (node (node (node v1 v1) v1) v2)) v2 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  have e7 := Tr.node.inj e5.2
  have e8 := Tr.node.inj e7.1
  exact absurd (congrArg sz e8.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref48 (v0 v1 v2 : Tr) : ¬ c1 (node (node (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node v1 v1) v1) (node (node v1 v1) v1)) (node (node v1 v1) v1)) v2)) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node v1 v1) v1) (node (node v1 v1) v1)) (node (node v1 v1) v1)) v2))) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node v1 v1) v1) (node (node v1 v1) v1)) (node (node v1 v1) v1)) v2))) (node (node (node (node (node v1 v1) v1) (node (node v1 v1) v1)) (node (node v1 v1) v1)) v2)) v2 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := e3.1
  subst e4
  have e5 := e1.2
  subst e5
  exact absurd (congrArg sz eb) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.r _ _))))))

theorem ref49 (v0 v1 v2 : Tr) : ¬ c2 (node (node (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node v1 v1) v1) (node (node v1 v1) v1)) (node (node v1 v1) v1)) v2)) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node v1 v1) v1) (node (node v1 v1) v1)) (node (node v1 v1) v1)) v2))) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node v1 v1) v1) (node (node v1 v1) v1)) (node (node v1 v1) v1)) v2))) (node (node (node (node (node v1 v1) v1) (node (node v1 v1) v1)) (node (node v1 v1) v1)) v2)) v2 := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  have e7 := Tr.node.inj e5.2
  have e8 := Tr.node.inj e7.1
  exact absurd (congrArg sz e8.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref50 (v0 v1 v2 : Tr) : ¬ c3 (node (node (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node v1 v1) v1) (node (node v1 v1) v1)) (node (node v1 v1) v1)) v2)) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node v1 v1) v1) (node (node v1 v1) v1)) (node (node v1 v1) v1)) v2))) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node v1 v1) v1) (node (node v1 v1) v1)) (node (node v1 v1) v1)) v2))) (node (node (node (node (node v1 v1) v1) (node (node v1 v1) v1)) (node (node v1 v1) v1)) v2)) v2 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := e6.1
  subst e7
  have e8 := e4.2
  subst e8
  have e9 := e1.2
  subst e9
  exact absurd (congrArg sz eb) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref51 (v0 v1 v2 : Tr) : ¬ c4 (node (node (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node v1 v1) v1) (node (node v1 v1) v1)) (node (node v1 v1) v1)) v2)) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node v1 v1) v1) (node (node v1 v1) v1)) (node (node v1 v1) v1)) v2))) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node v1 v1) v1) (node (node v1 v1) v1)) (node (node v1 v1) v1)) v2))) (node (node (node (node (node v1 v1) v1) (node (node v1 v1) v1)) (node (node v1 v1) v1)) v2)) v2 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  have e7 := Tr.node.inj e5.2
  have e8 := Tr.node.inj e7.1
  exact absurd (congrArg sz e8.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref52 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v1 v1) v1) v2) (node (node (node v1 v1) v1) v2)) (node (node (node v1 v1) v1) v2)) v3)) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v1 v1) v1) v2) (node (node (node v1 v1) v1) v2)) (node (node (node v1 v1) v1) v2)) v3))) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v1 v1) v1) v2) (node (node (node v1 v1) v1) v2)) (node (node (node v1 v1) v1) v2)) v3))) (node (node (node (node (node (node v1 v1) v1) v2) (node (node (node v1 v1) v1) v2)) (node (node (node v1 v1) v1) v2)) v3)) v3 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := e3.1
  subst e4
  have e5 := e1.2
  subst e5
  exact absurd (congrArg sz eb) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.r _ _))))))

theorem ref53 (v0 v1 v2 v3 : Tr) : ¬ c2 (node (node (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v1 v1) v1) v2) (node (node (node v1 v1) v1) v2)) (node (node (node v1 v1) v1) v2)) v3)) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v1 v1) v1) v2) (node (node (node v1 v1) v1) v2)) (node (node (node v1 v1) v1) v2)) v3))) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v1 v1) v1) v2) (node (node (node v1 v1) v1) v2)) (node (node (node v1 v1) v1) v2)) v3))) (node (node (node (node (node (node v1 v1) v1) v2) (node (node (node v1 v1) v1) v2)) (node (node (node v1 v1) v1) v2)) v3)) v3 := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  have e7 := Tr.node.inj e5.2
  have e8 := Tr.node.inj e7.1
  exact absurd (congrArg sz e8.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref54 (v0 v1 v2 v3 : Tr) : ¬ c3 (node (node (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v1 v1) v1) v2) (node (node (node v1 v1) v1) v2)) (node (node (node v1 v1) v1) v2)) v3)) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v1 v1) v1) v2) (node (node (node v1 v1) v1) v2)) (node (node (node v1 v1) v1) v2)) v3))) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v1 v1) v1) v2) (node (node (node v1 v1) v1) v2)) (node (node (node v1 v1) v1) v2)) v3))) (node (node (node (node (node (node v1 v1) v1) v2) (node (node (node v1 v1) v1) v2)) (node (node (node v1 v1) v1) v2)) v3)) v3 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := e6.1
  subst e7
  have e8 := e4.2
  subst e8
  have e9 := e1.2
  subst e9
  exact absurd (congrArg sz eb) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref55 (v0 v1 v2 v3 : Tr) : ¬ c4 (node (node (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v1 v1) v1) v2) (node (node (node v1 v1) v1) v2)) (node (node (node v1 v1) v1) v2)) v3)) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v1 v1) v1) v2) (node (node (node v1 v1) v1) v2)) (node (node (node v1 v1) v1) v2)) v3))) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v1 v1) v1) v2) (node (node (node v1 v1) v1) v2)) (node (node (node v1 v1) v1) v2)) v3))) (node (node (node (node (node (node v1 v1) v1) v2) (node (node (node v1 v1) v1) v2)) (node (node (node v1 v1) v1) v2)) v3)) v3 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  have e7 := Tr.node.inj e5.2
  have e8 := Tr.node.inj e7.1
  exact absurd (congrArg sz e8.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref56 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node (node (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3)) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3))) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3))) v4)) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3)) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3))) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3))) v4))) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3)) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3))) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3))) v4))) (node (node (node (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3)) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3))) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3))) v4)) v4 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := e3.1
  subst e4
  have e5 := e1.2
  subst e5
  exact absurd (congrArg sz eb) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.r _ _))))))

theorem ref57 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node (node (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3)) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3))) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3))) v4)) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3)) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3))) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3))) v4))) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3)) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3))) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3))) v4))) (node (node (node (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3)) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3))) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3))) v4)) v4 := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  have e7 := Tr.node.inj e5.2
  have e8 := Tr.node.inj e7.1
  exact absurd (congrArg sz e8.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref58 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node (node (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3)) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3))) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3))) v4)) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3)) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3))) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3))) v4))) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3)) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3))) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3))) v4))) (node (node (node (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3)) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3))) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3))) v4)) v4 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := e6.1
  subst e7
  have e8 := e4.2
  subst e8
  have e9 := e1.2
  subst e9
  exact absurd (congrArg sz eb) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref59 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node (node (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3)) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3))) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3))) v4)) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3)) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3))) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3))) v4))) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3)) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3))) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3))) v4))) (node (node (node (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3)) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3))) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3))) v4)) v4 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  have e7 := Tr.node.inj e5.2
  have e8 := Tr.node.inj e7.1
  exact absurd (congrArg sz e8.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref60 (v0 v1 v2 : Tr) : ¬ c1 (node (node (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) v1) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) v1)) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) v1)) v1) (node v1 v2) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := e3.1
  subst e4
  have e5 := e1.2
  subst e5
  have e6 := Tr.node.inj eb
  exact absurd (congrArg sz e6.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref61 (v0 v1 v2 : Tr) : ¬ c2 (node (node (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) v1) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) v1)) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) v1)) v1) (node v1 v2) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  have e7 := Tr.node.inj e5.2
  have e8 := Tr.node.inj e7.1
  exact absurd (congrArg sz e8.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref62 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node (node (node (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) (node (node (node v2 v2) v2) v3)) (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) (node (node (node v2 v2) v2) v3))) (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) (node (node (node v2 v2) v2) v3))) (node v1 v4)) v3 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := e3.1
  subst e4
  have e5 := e1.2
  subst e5
  exact absurd (congrArg sz eb) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.r _ _))))))

theorem ref63 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node (node (node (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) (node (node (node v2 v2) v2) v3)) (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) (node (node (node v2 v2) v2) v3))) (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) (node (node (node v2 v2) v2) v3))) (node v1 v4)) v3 := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c2_elim h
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

theorem ref64 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node (node (node (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) (node (node (node v2 v2) v2) v3)) (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) (node (node (node v2 v2) v2) v3))) (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) (node (node (node v2 v2) v2) v3))) (node v1 v4)) v3 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := e6.1
  subst e7
  have e8 := e4.2
  subst e8
  have e9 := e1.2
  subst e9
  exact absurd (congrArg sz eb) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref65 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node (node (node (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) (node (node (node v2 v2) v2) v3)) (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) (node (node (node v2 v2) v2) v3))) (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) (node (node (node v2 v2) v2) v3))) (node v1 v4)) v3 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c4_elim h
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

theorem ref66 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node (node (node (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) (node (node (node (node (node v2 v2) v2) (node (node v2 v2) v2)) (node (node v2 v2) v2)) v3)) (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) (node (node (node (node (node v2 v2) v2) (node (node v2 v2) v2)) (node (node v2 v2) v2)) v3))) (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) (node (node (node (node (node v2 v2) v2) (node (node v2 v2) v2)) (node (node v2 v2) v2)) v3))) (node v1 v4)) v3 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := e3.1
  subst e4
  have e5 := e1.2
  subst e5
  exact absurd (congrArg sz eb) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.r _ _))))))

theorem ref67 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node (node (node (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) (node (node (node (node (node v2 v2) v2) (node (node v2 v2) v2)) (node (node v2 v2) v2)) v3)) (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) (node (node (node (node (node v2 v2) v2) (node (node v2 v2) v2)) (node (node v2 v2) v2)) v3))) (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) (node (node (node (node (node v2 v2) v2) (node (node v2 v2) v2)) (node (node v2 v2) v2)) v3))) (node v1 v4)) v3 := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c2_elim h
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

theorem ref68 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node (node (node (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) (node (node (node (node (node v2 v2) v2) (node (node v2 v2) v2)) (node (node v2 v2) v2)) v3)) (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) (node (node (node (node (node v2 v2) v2) (node (node v2 v2) v2)) (node (node v2 v2) v2)) v3))) (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) (node (node (node (node (node v2 v2) v2) (node (node v2 v2) v2)) (node (node v2 v2) v2)) v3))) (node v1 v4)) v3 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := e6.1
  subst e7
  have e8 := e4.2
  subst e8
  have e9 := e1.2
  subst e9
  exact absurd (congrArg sz eb) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref69 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node (node (node (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) (node (node (node (node (node v2 v2) v2) (node (node v2 v2) v2)) (node (node v2 v2) v2)) v3)) (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) (node (node (node (node (node v2 v2) v2) (node (node v2 v2) v2)) (node (node v2 v2) v2)) v3))) (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) (node (node (node (node (node v2 v2) v2) (node (node v2 v2) v2)) (node (node v2 v2) v2)) v3))) (node v1 v4)) v3 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c4_elim h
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

theorem ref70 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 (node (node (node (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) (node (node (node (node (node (node v2 v2) v2) v3) (node (node (node v2 v2) v2) v3)) (node (node (node v2 v2) v2) v3)) v4)) (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) (node (node (node (node (node (node v2 v2) v2) v3) (node (node (node v2 v2) v2) v3)) (node (node (node v2 v2) v2) v3)) v4))) (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) (node (node (node (node (node (node v2 v2) v2) v3) (node (node (node v2 v2) v2) v3)) (node (node (node v2 v2) v2) v3)) v4))) (node v1 v5)) v4 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := e3.1
  subst e4
  have e5 := e1.2
  subst e5
  exact absurd (congrArg sz eb) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.r _ _))))))

theorem ref71 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 (node (node (node (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) (node (node (node (node (node (node v2 v2) v2) v3) (node (node (node v2 v2) v2) v3)) (node (node (node v2 v2) v2) v3)) v4)) (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) (node (node (node (node (node (node v2 v2) v2) v3) (node (node (node v2 v2) v2) v3)) (node (node (node v2 v2) v2) v3)) v4))) (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) (node (node (node (node (node (node v2 v2) v2) v3) (node (node (node v2 v2) v2) v3)) (node (node (node v2 v2) v2) v3)) v4))) (node v1 v5)) v4 := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c2_elim h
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

theorem ref72 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c3 (node (node (node (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) (node (node (node (node (node (node v2 v2) v2) v3) (node (node (node v2 v2) v2) v3)) (node (node (node v2 v2) v2) v3)) v4)) (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) (node (node (node (node (node (node v2 v2) v2) v3) (node (node (node v2 v2) v2) v3)) (node (node (node v2 v2) v2) v3)) v4))) (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) (node (node (node (node (node (node v2 v2) v2) v3) (node (node (node v2 v2) v2) v3)) (node (node (node v2 v2) v2) v3)) v4))) (node v1 v5)) v4 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := e6.1
  subst e7
  have e8 := e4.2
  subst e8
  have e9 := e1.2
  subst e9
  exact absurd (congrArg sz eb) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref73 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c4 (node (node (node (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) (node (node (node (node (node (node v2 v2) v2) v3) (node (node (node v2 v2) v2) v3)) (node (node (node v2 v2) v2) v3)) v4)) (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) (node (node (node (node (node (node v2 v2) v2) v3) (node (node (node v2 v2) v2) v3)) (node (node (node v2 v2) v2) v3)) v4))) (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) (node (node (node (node (node (node v2 v2) v2) v3) (node (node (node v2 v2) v2) v3)) (node (node (node v2 v2) v2) v3)) v4))) (node v1 v5)) v4 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c4_elim h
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

theorem ref74 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c1 (node (node (node (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) (node (node (node (node (node (node v2 v2) v2) (node (node (node v3 v3) v3) v4)) (node (node (node v2 v2) v2) (node (node (node v3 v3) v3) v4))) (node (node (node v2 v2) v2) (node (node (node v3 v3) v3) v4))) v5)) (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) (node (node (node (node (node (node v2 v2) v2) (node (node (node v3 v3) v3) v4)) (node (node (node v2 v2) v2) (node (node (node v3 v3) v3) v4))) (node (node (node v2 v2) v2) (node (node (node v3 v3) v3) v4))) v5))) (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) (node (node (node (node (node (node v2 v2) v2) (node (node (node v3 v3) v3) v4)) (node (node (node v2 v2) v2) (node (node (node v3 v3) v3) v4))) (node (node (node v2 v2) v2) (node (node (node v3 v3) v3) v4))) v5))) (node v1 v6)) v5 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := e3.1
  subst e4
  have e5 := e1.2
  subst e5
  exact absurd (congrArg sz eb) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.r _ _))))))

theorem ref75 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c2 (node (node (node (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) (node (node (node (node (node (node v2 v2) v2) (node (node (node v3 v3) v3) v4)) (node (node (node v2 v2) v2) (node (node (node v3 v3) v3) v4))) (node (node (node v2 v2) v2) (node (node (node v3 v3) v3) v4))) v5)) (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) (node (node (node (node (node (node v2 v2) v2) (node (node (node v3 v3) v3) v4)) (node (node (node v2 v2) v2) (node (node (node v3 v3) v3) v4))) (node (node (node v2 v2) v2) (node (node (node v3 v3) v3) v4))) v5))) (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) (node (node (node (node (node (node v2 v2) v2) (node (node (node v3 v3) v3) v4)) (node (node (node v2 v2) v2) (node (node (node v3 v3) v3) v4))) (node (node (node v2 v2) v2) (node (node (node v3 v3) v3) v4))) v5))) (node v1 v6)) v5 := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c2_elim h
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

theorem ref76 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c3 (node (node (node (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) (node (node (node (node (node (node v2 v2) v2) (node (node (node v3 v3) v3) v4)) (node (node (node v2 v2) v2) (node (node (node v3 v3) v3) v4))) (node (node (node v2 v2) v2) (node (node (node v3 v3) v3) v4))) v5)) (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) (node (node (node (node (node (node v2 v2) v2) (node (node (node v3 v3) v3) v4)) (node (node (node v2 v2) v2) (node (node (node v3 v3) v3) v4))) (node (node (node v2 v2) v2) (node (node (node v3 v3) v3) v4))) v5))) (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) (node (node (node (node (node (node v2 v2) v2) (node (node (node v3 v3) v3) v4)) (node (node (node v2 v2) v2) (node (node (node v3 v3) v3) v4))) (node (node (node v2 v2) v2) (node (node (node v3 v3) v3) v4))) v5))) (node v1 v6)) v5 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := e6.1
  subst e7
  have e8 := e4.2
  subst e8
  have e9 := e1.2
  subst e9
  exact absurd (congrArg sz eb) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref77 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c4 (node (node (node (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) (node (node (node (node (node (node v2 v2) v2) (node (node (node v3 v3) v3) v4)) (node (node (node v2 v2) v2) (node (node (node v3 v3) v3) v4))) (node (node (node v2 v2) v2) (node (node (node v3 v3) v3) v4))) v5)) (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) (node (node (node (node (node (node v2 v2) v2) (node (node (node v3 v3) v3) v4)) (node (node (node v2 v2) v2) (node (node (node v3 v3) v3) v4))) (node (node (node v2 v2) v2) (node (node (node v3 v3) v3) v4))) v5))) (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) (node (node (node (node (node (node v2 v2) v2) (node (node (node v3 v3) v3) v4)) (node (node (node v2 v2) v2) (node (node (node v3 v3) v3) v4))) (node (node (node v2 v2) v2) (node (node (node v3 v3) v3) v4))) v5))) (node v1 v6)) v5 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c4_elim h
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

theorem ref78 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node (node (node (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) v2) (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) v2)) (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) v2)) (node v1 v3)) (node v2 v4) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := e3.1
  subst e4
  have e5 := e1.2
  subst e5
  have e6 := Tr.node.inj eb
  exact absurd (congrArg sz e6.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref79 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node (node (node (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) v2) (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) v2)) (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) v2)) (node v1 v3)) (node v2 v4) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c2_elim h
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

theorem ref80 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node v1 v1) v1) v2)) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node v1 v1) v1) v2))) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node v1 v1) v1) v2))) (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node v1 v1) v1) v2)) v3)) v2 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := e3.1
  subst e4
  have e5 := e1.2
  subst e5
  exact absurd (congrArg sz eb) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.r _ _))))))

theorem ref81 (v0 v1 v2 v3 : Tr) : ¬ c2 (node (node (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node v1 v1) v1) v2)) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node v1 v1) v1) v2))) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node v1 v1) v1) v2))) (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node v1 v1) v1) v2)) v3)) v2 := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  have e7 := Tr.node.inj e5.2
  have e8 := Tr.node.inj e7.1
  exact absurd (congrArg sz e8.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref82 (v0 v1 v2 v3 : Tr) : ¬ c3 (node (node (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node v1 v1) v1) v2)) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node v1 v1) v1) v2))) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node v1 v1) v1) v2))) (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node v1 v1) v1) v2)) v3)) v2 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := e6.1
  subst e7
  have e8 := e4.2
  subst e8
  have e9 := e1.2
  subst e9
  exact absurd (congrArg sz eb) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref83 (v0 v1 v2 v3 : Tr) : ¬ c4 (node (node (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node v1 v1) v1) v2)) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node v1 v1) v1) v2))) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node v1 v1) v1) v2))) (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node v1 v1) v1) v2)) v3)) v2 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  have e7 := Tr.node.inj e5.2
  have e8 := Tr.node.inj e7.1
  exact absurd (congrArg sz e8.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref84 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node v1 v1) v1) (node (node v1 v1) v1)) (node (node v1 v1) v1)) v2)) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node v1 v1) v1) (node (node v1 v1) v1)) (node (node v1 v1) v1)) v2))) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node v1 v1) v1) (node (node v1 v1) v1)) (node (node v1 v1) v1)) v2))) (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node v1 v1) v1) (node (node v1 v1) v1)) (node (node v1 v1) v1)) v2)) v3)) v2 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := e3.1
  subst e4
  have e5 := e1.2
  subst e5
  exact absurd (congrArg sz eb) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.r _ _))))))

theorem ref85 (v0 v1 v2 v3 : Tr) : ¬ c2 (node (node (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node v1 v1) v1) (node (node v1 v1) v1)) (node (node v1 v1) v1)) v2)) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node v1 v1) v1) (node (node v1 v1) v1)) (node (node v1 v1) v1)) v2))) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node v1 v1) v1) (node (node v1 v1) v1)) (node (node v1 v1) v1)) v2))) (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node v1 v1) v1) (node (node v1 v1) v1)) (node (node v1 v1) v1)) v2)) v3)) v2 := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  have e7 := Tr.node.inj e5.2
  have e8 := Tr.node.inj e7.1
  exact absurd (congrArg sz e8.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref86 (v0 v1 v2 v3 : Tr) : ¬ c3 (node (node (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node v1 v1) v1) (node (node v1 v1) v1)) (node (node v1 v1) v1)) v2)) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node v1 v1) v1) (node (node v1 v1) v1)) (node (node v1 v1) v1)) v2))) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node v1 v1) v1) (node (node v1 v1) v1)) (node (node v1 v1) v1)) v2))) (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node v1 v1) v1) (node (node v1 v1) v1)) (node (node v1 v1) v1)) v2)) v3)) v2 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := e6.1
  subst e7
  have e8 := e4.2
  subst e8
  have e9 := e1.2
  subst e9
  exact absurd (congrArg sz eb) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref87 (v0 v1 v2 v3 : Tr) : ¬ c4 (node (node (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node v1 v1) v1) (node (node v1 v1) v1)) (node (node v1 v1) v1)) v2)) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node v1 v1) v1) (node (node v1 v1) v1)) (node (node v1 v1) v1)) v2))) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node v1 v1) v1) (node (node v1 v1) v1)) (node (node v1 v1) v1)) v2))) (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node v1 v1) v1) (node (node v1 v1) v1)) (node (node v1 v1) v1)) v2)) v3)) v2 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  have e7 := Tr.node.inj e5.2
  have e8 := Tr.node.inj e7.1
  exact absurd (congrArg sz e8.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref88 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node (node (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v1 v1) v1) v2) (node (node (node v1 v1) v1) v2)) (node (node (node v1 v1) v1) v2)) v3)) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v1 v1) v1) v2) (node (node (node v1 v1) v1) v2)) (node (node (node v1 v1) v1) v2)) v3))) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v1 v1) v1) v2) (node (node (node v1 v1) v1) v2)) (node (node (node v1 v1) v1) v2)) v3))) (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v1 v1) v1) v2) (node (node (node v1 v1) v1) v2)) (node (node (node v1 v1) v1) v2)) v3)) v4)) v3 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := e3.1
  subst e4
  have e5 := e1.2
  subst e5
  exact absurd (congrArg sz eb) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.r _ _))))))

theorem ref89 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node (node (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v1 v1) v1) v2) (node (node (node v1 v1) v1) v2)) (node (node (node v1 v1) v1) v2)) v3)) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v1 v1) v1) v2) (node (node (node v1 v1) v1) v2)) (node (node (node v1 v1) v1) v2)) v3))) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v1 v1) v1) v2) (node (node (node v1 v1) v1) v2)) (node (node (node v1 v1) v1) v2)) v3))) (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v1 v1) v1) v2) (node (node (node v1 v1) v1) v2)) (node (node (node v1 v1) v1) v2)) v3)) v4)) v3 := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  have e7 := Tr.node.inj e5.2
  have e8 := Tr.node.inj e7.1
  exact absurd (congrArg sz e8.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref90 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node (node (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v1 v1) v1) v2) (node (node (node v1 v1) v1) v2)) (node (node (node v1 v1) v1) v2)) v3)) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v1 v1) v1) v2) (node (node (node v1 v1) v1) v2)) (node (node (node v1 v1) v1) v2)) v3))) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v1 v1) v1) v2) (node (node (node v1 v1) v1) v2)) (node (node (node v1 v1) v1) v2)) v3))) (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v1 v1) v1) v2) (node (node (node v1 v1) v1) v2)) (node (node (node v1 v1) v1) v2)) v3)) v4)) v3 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := e6.1
  subst e7
  have e8 := e4.2
  subst e8
  have e9 := e1.2
  subst e9
  exact absurd (congrArg sz eb) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref91 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node (node (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v1 v1) v1) v2) (node (node (node v1 v1) v1) v2)) (node (node (node v1 v1) v1) v2)) v3)) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v1 v1) v1) v2) (node (node (node v1 v1) v1) v2)) (node (node (node v1 v1) v1) v2)) v3))) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v1 v1) v1) v2) (node (node (node v1 v1) v1) v2)) (node (node (node v1 v1) v1) v2)) v3))) (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v1 v1) v1) v2) (node (node (node v1 v1) v1) v2)) (node (node (node v1 v1) v1) v2)) v3)) v4)) v3 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  have e7 := Tr.node.inj e5.2
  have e8 := Tr.node.inj e7.1
  exact absurd (congrArg sz e8.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref92 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 (node (node (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3)) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3))) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3))) v4)) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3)) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3))) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3))) v4))) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3)) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3))) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3))) v4))) (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3)) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3))) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3))) v4)) v5)) v4 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := e3.1
  subst e4
  have e5 := e1.2
  subst e5
  exact absurd (congrArg sz eb) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.r _ _))))))

theorem ref93 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 (node (node (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3)) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3))) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3))) v4)) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3)) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3))) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3))) v4))) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3)) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3))) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3))) v4))) (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3)) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3))) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3))) v4)) v5)) v4 := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  have e7 := Tr.node.inj e5.2
  have e8 := Tr.node.inj e7.1
  exact absurd (congrArg sz e8.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref94 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c3 (node (node (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3)) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3))) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3))) v4)) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3)) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3))) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3))) v4))) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3)) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3))) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3))) v4))) (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3)) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3))) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3))) v4)) v5)) v4 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := e6.1
  subst e7
  have e8 := e4.2
  subst e8
  have e9 := e1.2
  subst e9
  exact absurd (congrArg sz eb) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref95 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c4 (node (node (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3)) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3))) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3))) v4)) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3)) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3))) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3))) v4))) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3)) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3))) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3))) v4))) (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3)) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3))) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3))) v4)) v5)) v4 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  have e7 := Tr.node.inj e5.2
  have e8 := Tr.node.inj e7.1
  exact absurd (congrArg sz e8.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref96 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) v1) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) v1)) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) v1)) (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) v1) v2)) (node v1 v3) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := e3.1
  subst e4
  have e5 := e1.2
  subst e5
  have e6 := Tr.node.inj eb
  exact absurd (congrArg sz e6.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref97 (v0 v1 v2 v3 : Tr) : ¬ c2 (node (node (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) v1) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) v1)) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) v1)) (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) v1) v2)) (node v1 v3) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  have e7 := Tr.node.inj e5.2
  have e8 := Tr.node.inj e7.1
  exact absurd (congrArg sz e8.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref98 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node (node (node (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v3 v3) v3) v4)) (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v3 v3) v3) v4))) (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v3 v3) v3) v4))) v2) v4 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := e3.1
  subst e4
  have e5 := e1.2
  subst e5
  exact absurd (congrArg sz eb) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.r _ _))))))

theorem ref99 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node (node (node (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v3 v3) v3) v4)) (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v3 v3) v3) v4))) (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v3 v3) v3) v4))) v2) v4 := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c2_elim h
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

theorem ref100 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node (node (node (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v3 v3) v3) v4)) (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v3 v3) v3) v4))) (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v3 v3) v3) v4))) v2) v4 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := e6.1
  subst e7
  have e8 := e4.2
  subst e8
  have e9 := e1.2
  subst e9
  exact absurd (congrArg sz eb) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref101 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node (node (node (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v3 v3) v3) v4)) (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v3 v3) v3) v4))) (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v3 v3) v3) v4))) v2) v4 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c4_elim h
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

theorem ref102 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node (node (node (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node (node (node v3 v3) v3) (node (node v3 v3) v3)) (node (node v3 v3) v3)) v4)) (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node (node (node v3 v3) v3) (node (node v3 v3) v3)) (node (node v3 v3) v3)) v4))) (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node (node (node v3 v3) v3) (node (node v3 v3) v3)) (node (node v3 v3) v3)) v4))) v2) v4 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := e3.1
  subst e4
  have e5 := e1.2
  subst e5
  exact absurd (congrArg sz eb) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.r _ _))))))

theorem ref103 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node (node (node (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node (node (node v3 v3) v3) (node (node v3 v3) v3)) (node (node v3 v3) v3)) v4)) (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node (node (node v3 v3) v3) (node (node v3 v3) v3)) (node (node v3 v3) v3)) v4))) (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node (node (node v3 v3) v3) (node (node v3 v3) v3)) (node (node v3 v3) v3)) v4))) v2) v4 := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c2_elim h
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

theorem ref104 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node (node (node (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node (node (node v3 v3) v3) (node (node v3 v3) v3)) (node (node v3 v3) v3)) v4)) (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node (node (node v3 v3) v3) (node (node v3 v3) v3)) (node (node v3 v3) v3)) v4))) (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node (node (node v3 v3) v3) (node (node v3 v3) v3)) (node (node v3 v3) v3)) v4))) v2) v4 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := e6.1
  subst e7
  have e8 := e4.2
  subst e8
  have e9 := e1.2
  subst e9
  exact absurd (congrArg sz eb) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref105 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node (node (node (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node (node (node v3 v3) v3) (node (node v3 v3) v3)) (node (node v3 v3) v3)) v4)) (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node (node (node v3 v3) v3) (node (node v3 v3) v3)) (node (node v3 v3) v3)) v4))) (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node (node (node v3 v3) v3) (node (node v3 v3) v3)) (node (node v3 v3) v3)) v4))) v2) v4 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c4_elim h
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

theorem ref106 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 (node (node (node (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node (node (node (node v3 v3) v3) v4) (node (node (node v3 v3) v3) v4)) (node (node (node v3 v3) v3) v4)) v5)) (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node (node (node (node v3 v3) v3) v4) (node (node (node v3 v3) v3) v4)) (node (node (node v3 v3) v3) v4)) v5))) (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node (node (node (node v3 v3) v3) v4) (node (node (node v3 v3) v3) v4)) (node (node (node v3 v3) v3) v4)) v5))) v2) v5 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := e3.1
  subst e4
  have e5 := e1.2
  subst e5
  exact absurd (congrArg sz eb) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.r _ _))))))

theorem ref107 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 (node (node (node (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node (node (node (node v3 v3) v3) v4) (node (node (node v3 v3) v3) v4)) (node (node (node v3 v3) v3) v4)) v5)) (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node (node (node (node v3 v3) v3) v4) (node (node (node v3 v3) v3) v4)) (node (node (node v3 v3) v3) v4)) v5))) (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node (node (node (node v3 v3) v3) v4) (node (node (node v3 v3) v3) v4)) (node (node (node v3 v3) v3) v4)) v5))) v2) v5 := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c2_elim h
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

theorem ref108 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c3 (node (node (node (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node (node (node (node v3 v3) v3) v4) (node (node (node v3 v3) v3) v4)) (node (node (node v3 v3) v3) v4)) v5)) (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node (node (node (node v3 v3) v3) v4) (node (node (node v3 v3) v3) v4)) (node (node (node v3 v3) v3) v4)) v5))) (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node (node (node (node v3 v3) v3) v4) (node (node (node v3 v3) v3) v4)) (node (node (node v3 v3) v3) v4)) v5))) v2) v5 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := e6.1
  subst e7
  have e8 := e4.2
  subst e8
  have e9 := e1.2
  subst e9
  exact absurd (congrArg sz eb) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref109 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c4 (node (node (node (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node (node (node (node v3 v3) v3) v4) (node (node (node v3 v3) v3) v4)) (node (node (node v3 v3) v3) v4)) v5)) (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node (node (node (node v3 v3) v3) v4) (node (node (node v3 v3) v3) v4)) (node (node (node v3 v3) v3) v4)) v5))) (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node (node (node (node v3 v3) v3) v4) (node (node (node v3 v3) v3) v4)) (node (node (node v3 v3) v3) v4)) v5))) v2) v5 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c4_elim h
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

theorem ref110 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c1 (node (node (node (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node (node (node (node v3 v3) v3) (node (node (node v4 v4) v4) v5)) (node (node (node v3 v3) v3) (node (node (node v4 v4) v4) v5))) (node (node (node v3 v3) v3) (node (node (node v4 v4) v4) v5))) v6)) (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node (node (node (node v3 v3) v3) (node (node (node v4 v4) v4) v5)) (node (node (node v3 v3) v3) (node (node (node v4 v4) v4) v5))) (node (node (node v3 v3) v3) (node (node (node v4 v4) v4) v5))) v6))) (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node (node (node (node v3 v3) v3) (node (node (node v4 v4) v4) v5)) (node (node (node v3 v3) v3) (node (node (node v4 v4) v4) v5))) (node (node (node v3 v3) v3) (node (node (node v4 v4) v4) v5))) v6))) v2) v6 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := e3.1
  subst e4
  have e5 := e1.2
  subst e5
  exact absurd (congrArg sz eb) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.r _ _))))))

theorem ref111 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c2 (node (node (node (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node (node (node (node v3 v3) v3) (node (node (node v4 v4) v4) v5)) (node (node (node v3 v3) v3) (node (node (node v4 v4) v4) v5))) (node (node (node v3 v3) v3) (node (node (node v4 v4) v4) v5))) v6)) (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node (node (node (node v3 v3) v3) (node (node (node v4 v4) v4) v5)) (node (node (node v3 v3) v3) (node (node (node v4 v4) v4) v5))) (node (node (node v3 v3) v3) (node (node (node v4 v4) v4) v5))) v6))) (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node (node (node (node v3 v3) v3) (node (node (node v4 v4) v4) v5)) (node (node (node v3 v3) v3) (node (node (node v4 v4) v4) v5))) (node (node (node v3 v3) v3) (node (node (node v4 v4) v4) v5))) v6))) v2) v6 := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c2_elim h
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

theorem ref112 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c3 (node (node (node (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node (node (node (node v3 v3) v3) (node (node (node v4 v4) v4) v5)) (node (node (node v3 v3) v3) (node (node (node v4 v4) v4) v5))) (node (node (node v3 v3) v3) (node (node (node v4 v4) v4) v5))) v6)) (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node (node (node (node v3 v3) v3) (node (node (node v4 v4) v4) v5)) (node (node (node v3 v3) v3) (node (node (node v4 v4) v4) v5))) (node (node (node v3 v3) v3) (node (node (node v4 v4) v4) v5))) v6))) (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node (node (node (node v3 v3) v3) (node (node (node v4 v4) v4) v5)) (node (node (node v3 v3) v3) (node (node (node v4 v4) v4) v5))) (node (node (node v3 v3) v3) (node (node (node v4 v4) v4) v5))) v6))) v2) v6 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := e6.1
  subst e7
  have e8 := e4.2
  subst e8
  have e9 := e1.2
  subst e9
  exact absurd (congrArg sz eb) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref113 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c4 (node (node (node (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node (node (node (node v3 v3) v3) (node (node (node v4 v4) v4) v5)) (node (node (node v3 v3) v3) (node (node (node v4 v4) v4) v5))) (node (node (node v3 v3) v3) (node (node (node v4 v4) v4) v5))) v6)) (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node (node (node (node v3 v3) v3) (node (node (node v4 v4) v4) v5)) (node (node (node v3 v3) v3) (node (node (node v4 v4) v4) v5))) (node (node (node v3 v3) v3) (node (node (node v4 v4) v4) v5))) v6))) (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node (node (node (node v3 v3) v3) (node (node (node v4 v4) v4) v5)) (node (node (node v3 v3) v3) (node (node (node v4 v4) v4) v5))) (node (node (node v3 v3) v3) (node (node (node v4 v4) v4) v5))) v6))) v2) v6 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c4_elim h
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

theorem ref114 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node (node (node (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) v3) (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) v3)) (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) v3)) v2) (node v3 v4) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := e3.1
  subst e4
  have e5 := e1.2
  subst e5
  have e6 := Tr.node.inj eb
  exact absurd (congrArg sz e6.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref115 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node (node (node (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) v3) (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) v3)) (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) v3)) v2) (node v3 v4) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c2_elim h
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

theorem ref116 (v0 v1 v2 : Tr) (hn : ¬ c2 (node v0 v0) v0) : ¬ c2 (node v0 v1) v2 := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := e1.2
  subst e3
  have e4 := (eb).symm
  subst e4
  exact hn (c2_intro p1501 (node (node (node (node p1501 p1501) p1501) (node (node p1501 p1501) p1501)) (node (node p1501 p1501) p1501)))

theorem ref117 (v0 v1 v2 : Tr) : ¬ c1 (node (node (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1))) (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1))) v2) v2 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := e3.1
  subst e4
  have e5 := e1.2
  subst e5
  exact absurd (congrArg sz eb) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref118 (v0 v1 v2 : Tr) (hn : ¬ c2 (node v0 v0) v0) : ¬ c4 (node v0 v1) v2 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := e1.2
  subst e3
  have e4 := (eb).symm
  subst e4
  exact hn (c2_intro p1501 (node (node (node (node p1501 p1501) p1501) (node (node p1501 p1501) p1501)) (node (node p1501 p1501) p1501)))

theorem ref119 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)))) (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)))) v3) v3 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := e3.1
  subst e4
  have e5 := e1.2
  subst e5
  exact absurd (congrArg sz eb) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem op_nf {v0 v1 : Tr} (hv0 : NF v0) (hv1 : NF v1) : NF (op v0 v1) := by
  by_cases hc1 : c1 v0 v1
  · obtain ⟨p1001, p1002, p1003, ea, eb⟩ := c1_elim hc1
    have e1 := (ea).symm
    subst e1
    have e2 := (eb).symm
    subst e2
    rw [op_c1 p1001 p1002 p1003]
    exact (nf_r hv0)
  by_cases hc2 : c2 v0 v1
  · obtain ⟨p1004, p1005, ea, eb⟩ := c2_elim hc2
    have e3 := (ea).symm
    subst e3
    have e4 := eb
    subst e4
    rw [op_c2 p1004 v1 hc1]
    exact (nf_r hv0)
  by_cases hc3 : c3 v0 v1
  · obtain ⟨p1006, p1007, p1008, p1009, ea, eb⟩ := c3_elim hc3
    have e5 := (ea).symm
    subst e5
    have e6 := (eb).symm
    subst e6
    rw [op_c3 p1006 p1007 p1008 p1009 hc1 hc2]
    exact (nf_r hv0)
  by_cases hc4 : c4 v0 v1
  · obtain ⟨p1010, p1011, p1012, ea, eb⟩ := c4_elim hc4
    have e7 := (ea).symm
    subst e7
    have e8 := (eb).symm
    subst e8
    rw [op_c4 p1010 p1011 p1012 hc1 hc2 hc3]
    exact (nf_r hv0)
  by_cases hc5 : c5 v0 v1
  · obtain ⟨p1013, p1014, p1015, p1016, ea, eb⟩ := c5_elim hc5
    have e9 := (ea).symm
    subst e9
    have e10 := eb
    subst e10
    rw [op_c5 p1013 p1014 v1 p1016 hc1 hc2 hc3 hc4]
    exact (nf_r hv0)
  rw [op_free hc1 hc2 hc3 hc4 hc5]
  exact nf_mk hv0 hv1 hc1 hc2 hc3 hc4 hc5

theorem law (v0 v1 v2 : Tr) (hv0 : NF v0) (hv1 : NF v1) (hv2 : NF v2) : v0 = (op (op (op (op v1 v1) v1) v0) (op (op v1 v0) v2)) := by
  have hn11 := ref1 v1
  have hn12 := ref2 v1
  have hn13 := ref3 v1
  have hn14 := ref4 v1
  have hn15 := ref5 v1
  rw [op_free hn11 hn12 hn13 hn14 hn15]
  have hn16 := ref6 v1
  by_cases hm17 : c2 (node v1 v1) v1
  · obtain ⟨p1017, p1018, ea18, eb19⟩ := c2_elim hm17
    have e20 := Tr.node.inj ea18
    have e21 := (e20.1).symm
    subst e21
    have e22 := e20.2
    subst e22
    rw [op_c2 p1017 (node (node (node (node p1017 p1017) p1017) (node (node p1017 p1017) p1017)) (node (node p1017 p1017) p1017)) hn16]
    have hn23 := ref7 p1017 v0
    have hn24 := ref8 p1017 v0
    have hn25 := ref9 p1017 v0
    have hn26 := ref10 p1017 v0
    have hn27 := ref11 p1017 v0
    rw [op_free hn23 hn24 hn25 hn26 hn27]
    by_cases hm28 : c1 (node (node (node (node (node p1017 p1017) p1017) (node (node p1017 p1017) p1017)) (node (node p1017 p1017) p1017)) v0) v2
    · obtain ⟨p1019, p1020, p1021, ea29, eb30⟩ := c1_elim hm28
      have e31 := Tr.node.inj ea29
      have e32 := Tr.node.inj e31.1
      have e33 := Tr.node.inj e32.1
      have e34 := e33.1
      subst e34
      have e35 := e31.2
      subst e35
      have e36 := (eb30).symm
      subst e36
      rw [op_c1 (node (node p1017 p1017) p1017) v0 p1021]
      have hn37 := ref12 p1017 v0
      rw [op_c2 p1017 v0 hn37]
    by_cases hm38 : c2 (node (node (node (node (node p1017 p1017) p1017) (node (node p1017 p1017) p1017)) (node (node p1017 p1017) p1017)) v0) v2
    · obtain ⟨p1022, p1023, ea39, eb40⟩ := c2_elim hm38
      have e41 := Tr.node.inj ea39
      have e42 := Tr.node.inj e41.1
      have e43 := Tr.node.inj e42.1
      have e44 := Tr.node.inj e43.1
      have e45 := Tr.node.inj e44.1
      have e46 := e45.1
      subst e46
      have e47 := e41.2
      subst e47
      have e48 := (eb40).symm
      subst e48
      rw [op_c2 p1017 v0 hm28]
      rw [op_c2 p1017 v0 hm28]
    have hn49 := ref13 p1017 v0 v2
    by_cases hm50 : c4 (node (node (node (node (node p1017 p1017) p1017) (node (node p1017 p1017) p1017)) (node (node p1017 p1017) p1017)) v0) v2
    · obtain ⟨p1024, p1025, p1026, ea51, eb52⟩ := c4_elim hm50
      have e53 := Tr.node.inj ea51
      have e54 := Tr.node.inj e53.1
      have e55 := Tr.node.inj e54.1
      have e56 := Tr.node.inj e55.1
      have e57 := Tr.node.inj e56.1
      have e58 := e57.1
      subst e58
      have e59 := e53.2
      subst e59
      have e60 := (eb52).symm
      subst e60
      rw [op_c4 p1017 v0 p1026 hm28 hm38 hn49]
      have hn61 := ref12 p1017 v0
      rw [op_c2 p1017 v0 hn61]
    have hn62 := ref14 p1017 v0 v2
    rw [op_free hm28 hm38 hn49 hm50 hn62]
    have hn63 := ref15 p1017 v0 v2
    have hn64 := ref16 p1017 v0 v2
    have hn65 := ref17 p1017 v0 v2
    rw [op_c4 p1017 v0 v2 hn63 hn64 hn65]
  have hn66 := ref18 v1
  have hn67 := ref19 v1
  have hn68 := ref20 v1
  rw [op_free hn16 hm17 hn66 hn67 hn68]
  have hn69 := ref21 v1 v0
  have hn70 := ref22 v1 v0
  have hn71 := ref23 v1 v0
  have hn72 := ref24 v1 v0
  have hn73 := ref25 v1 v0
  rw [op_free hn69 hn70 hn71 hn72 hn73]
  by_cases hm74 : c1 v1 v0
  · obtain ⟨p1027, p1028, p1029, ea75, eb76⟩ := c1_elim hm74
    have e77 := (ea75).symm
    subst e77
    have e78 := (eb76).symm
    subst e78
    rw [op_c1 p1027 p1028 p1029]
    by_cases hm79 : c1 p1028 v2
    · obtain ⟨p1030, p1031, p1032, ea80, eb81⟩ := c1_elim hm79
      have e82 := (ea80).symm
      subst e82
      have e83 := (eb81).symm
      subst e83
      rw [op_c1 p1030 p1031 p1032]
      have hn84 := ref26 p1027 p1030 p1031 p1029
      have hn85 := ref27 p1027 p1030 p1031 p1029
      have hn86 := ref28 p1027 p1030 p1031 p1029
      have hn87 := ref29 p1027 p1030 p1031 p1029
      rw [op_c5 p1027 p1030 p1031 (node (node p1027 (node (node (node p1030 p1030) p1030) p1031)) p1029) hn84 hn85 hn86 hn87]
    by_cases hm88 : c2 p1028 v2
    · obtain ⟨p1033, p1034, ea89, eb90⟩ := c2_elim hm88
      have e91 := (ea89).symm
      subst e91
      have e92 := eb90
      subst e92
      rw [op_c2 p1033 v2 hm79]
      have hn93 := ref30 p1027 p1033 v2 p1029
      have hn94 := ref31 p1027 p1033 v2 p1029
      have hn95 := ref32 p1027 p1033 v2 p1029
      have hn96 := ref33 p1027 p1033 v2 p1029
      rw [op_c5 p1027 (node (node p1033 p1033) p1033) v2 (node (node p1027 (node (node (node (node (node p1033 p1033) p1033) (node (node p1033 p1033) p1033)) (node (node p1033 p1033) p1033)) v2)) p1029) hn93 hn94 hn95 hn96]
    by_cases hm97 : c3 p1028 v2
    · obtain ⟨p1035, p1036, p1037, p1038, ea98, eb99⟩ := c3_elim hm97
      have e100 := (ea98).symm
      subst e100
      have e101 := (eb99).symm
      subst e101
      rw [op_c3 p1035 p1036 p1037 p1038 hm79 hm88]
      have hn102 := ref34 p1027 p1035 p1036 p1037 p1029
      have hn103 := ref35 p1027 p1035 p1036 p1037 p1029
      have hn104 := ref36 p1027 p1035 p1036 p1037 p1029
      have hn105 := ref37 p1027 p1035 p1036 p1037 p1029
      rw [op_c5 p1027 (node (node (node p1035 p1035) p1035) p1036) p1037 (node (node p1027 (node (node (node (node (node (node p1035 p1035) p1035) p1036) (node (node (node p1035 p1035) p1035) p1036)) (node (node (node p1035 p1035) p1035) p1036)) p1037)) p1029) hn102 hn103 hn104 hn105]
    by_cases hm106 : c4 p1028 v2
    · obtain ⟨p1039, p1040, p1041, ea107, eb108⟩ := c4_elim hm106
      have e109 := (ea107).symm
      subst e109
      have e110 := (eb108).symm
      subst e110
      rw [op_c4 p1039 p1040 p1041 hm79 hm88 hm97]
      have hn111 := ref30 p1027 p1039 p1040 p1029
      have hn112 := ref31 p1027 p1039 p1040 p1029
      have hn113 := ref32 p1027 p1039 p1040 p1029
      have hn114 := ref33 p1027 p1039 p1040 p1029
      rw [op_c5 p1027 (node (node p1039 p1039) p1039) p1040 (node (node p1027 (node (node (node (node (node p1039 p1039) p1039) (node (node p1039 p1039) p1039)) (node (node p1039 p1039) p1039)) p1040)) p1029) hn111 hn112 hn113 hn114]
    by_cases hm115 : c5 p1028 v2
    · obtain ⟨p1042, p1043, p1044, p1045, ea116, eb117⟩ := c5_elim hm115
      have e118 := (ea116).symm
      subst e118
      have e119 := eb117
      subst e119
      rw [op_c5 p1042 p1043 v2 p1045 hm79 hm88 hm97 hm106]
      have hn120 := ref38 p1027 p1042 p1043 v2 p1045 p1029
      have hn121 := ref39 p1027 p1042 p1043 v2 p1045 p1029
      have hn122 := ref40 p1027 p1042 p1043 v2 p1045 p1029
      have hn123 := ref41 p1027 p1042 p1043 v2 p1045 p1029
      rw [op_c5 p1027 (node (node (node p1042 p1042) p1042) (node (node (node p1043 p1043) p1043) v2)) p1045 (node (node p1027 (node (node (node (node (node (node p1042 p1042) p1042) (node (node (node p1043 p1043) p1043) v2)) (node (node (node p1042 p1042) p1042) (node (node (node p1043 p1043) p1043) v2))) (node (node (node p1042 p1042) p1042) (node (node (node p1043 p1043) p1043) v2))) p1045)) p1029) hn120 hn121 hn122 hn123]
    rw [op_free hm79 hm88 hm97 hm106 hm115]
    have hn124 := ref42 p1027 p1028 p1029 v2
    have hn125 := ref43 p1027 p1028 p1029 v2
    rw [op_c3 p1027 p1028 (node (node p1027 p1028) p1029) v2 hn124 hn125]
  by_cases hm126 : c2 v1 v0
  · obtain ⟨p1046, p1047, ea127, eb128⟩ := c2_elim hm126
    have e129 := (ea127).symm
    subst e129
    have e130 := eb128
    subst e130
    rw [op_c2 p1046 v0 hm74]
    by_cases hm131 : c1 v0 v2
    · obtain ⟨p1048, p1049, p1050, ea132, eb133⟩ := c1_elim hm131
      have e134 := (ea132).symm
      subst e134
      have e135 := (eb133).symm
      subst e135
      rw [op_c1 p1048 p1049 p1050]
      have hn136 := ref44 p1046 p1048 p1049
      have hn137 := ref45 p1046 p1048 p1049
      have hn138 := ref46 p1046 p1048 p1049
      have hn139 := ref47 p1046 p1048 p1049
      rw [op_c5 (node (node p1046 p1046) p1046) p1048 p1049 (node (node (node p1048 p1048) p1048) p1049) hn136 hn137 hn138 hn139]
    by_cases hm140 : c2 v0 v2
    · obtain ⟨p1051, p1052, ea141, eb142⟩ := c2_elim hm140
      have e143 := (ea141).symm
      subst e143
      have e144 := eb142
      subst e144
      rw [op_c2 p1051 v2 hm131]
      have hn145 := ref48 p1046 p1051 v2
      have hn146 := ref49 p1046 p1051 v2
      have hn147 := ref50 p1046 p1051 v2
      have hn148 := ref51 p1046 p1051 v2
      rw [op_c5 (node (node p1046 p1046) p1046) (node (node p1051 p1051) p1051) v2 (node (node (node (node (node p1051 p1051) p1051) (node (node p1051 p1051) p1051)) (node (node p1051 p1051) p1051)) v2) hn145 hn146 hn147 hn148]
    by_cases hm149 : c3 v0 v2
    · obtain ⟨p1053, p1054, p1055, p1056, ea150, eb151⟩ := c3_elim hm149
      have e152 := (ea150).symm
      subst e152
      have e153 := (eb151).symm
      subst e153
      rw [op_c3 p1053 p1054 p1055 p1056 hm131 hm140]
      have hn154 := ref52 p1046 p1053 p1054 p1055
      have hn155 := ref53 p1046 p1053 p1054 p1055
      have hn156 := ref54 p1046 p1053 p1054 p1055
      have hn157 := ref55 p1046 p1053 p1054 p1055
      rw [op_c5 (node (node p1046 p1046) p1046) (node (node (node p1053 p1053) p1053) p1054) p1055 (node (node (node (node (node (node p1053 p1053) p1053) p1054) (node (node (node p1053 p1053) p1053) p1054)) (node (node (node p1053 p1053) p1053) p1054)) p1055) hn154 hn155 hn156 hn157]
    by_cases hm158 : c4 v0 v2
    · obtain ⟨p1057, p1058, p1059, ea159, eb160⟩ := c4_elim hm158
      have e161 := (ea159).symm
      subst e161
      have e162 := (eb160).symm
      subst e162
      rw [op_c4 p1057 p1058 p1059 hm131 hm140 hm149]
      have hn163 := ref48 p1046 p1057 p1058
      have hn164 := ref49 p1046 p1057 p1058
      have hn165 := ref50 p1046 p1057 p1058
      have hn166 := ref51 p1046 p1057 p1058
      rw [op_c5 (node (node p1046 p1046) p1046) (node (node p1057 p1057) p1057) p1058 (node (node (node (node (node p1057 p1057) p1057) (node (node p1057 p1057) p1057)) (node (node p1057 p1057) p1057)) p1058) hn163 hn164 hn165 hn166]
    by_cases hm167 : c5 v0 v2
    · obtain ⟨p1060, p1061, p1062, p1063, ea168, eb169⟩ := c5_elim hm167
      have e170 := (ea168).symm
      subst e170
      have e171 := eb169
      subst e171
      rw [op_c5 p1060 p1061 v2 p1063 hm131 hm140 hm149 hm158]
      have hn172 := ref56 p1046 p1060 p1061 v2 p1063
      have hn173 := ref57 p1046 p1060 p1061 v2 p1063
      have hn174 := ref58 p1046 p1060 p1061 v2 p1063
      have hn175 := ref59 p1046 p1060 p1061 v2 p1063
      rw [op_c5 (node (node p1046 p1046) p1046) (node (node (node p1060 p1060) p1060) (node (node (node p1061 p1061) p1061) v2)) p1063 (node (node (node (node (node (node p1060 p1060) p1060) (node (node (node p1061 p1061) p1061) v2)) (node (node (node p1060 p1060) p1060) (node (node (node p1061 p1061) p1061) v2))) (node (node (node p1060 p1060) p1060) (node (node (node p1061 p1061) p1061) v2))) p1063) hn172 hn173 hn174 hn175]
    rw [op_free hm131 hm140 hm149 hm158 hm167]
    have hn176 := ref60 p1046 v0 v2
    have hn177 := ref61 p1046 v0 v2
    rw [op_c3 (node (node p1046 p1046) p1046) v0 v0 v2 hn176 hn177]
  by_cases hm178 : c3 v1 v0
  · obtain ⟨p1064, p1065, p1066, p1067, ea179, eb180⟩ := c3_elim hm178
    have e181 := (ea179).symm
    subst e181
    have e182 := (eb180).symm
    subst e182
    rw [op_c3 p1064 p1065 p1066 p1067 hm74 hm126]
    by_cases hm183 : c1 p1066 v2
    · obtain ⟨p1068, p1069, p1070, ea184, eb185⟩ := c1_elim hm183
      have e186 := (ea184).symm
      subst e186
      have e187 := (eb185).symm
      subst e187
      rw [op_c1 p1068 p1069 p1070]
      have hn188 := ref62 p1064 p1065 p1068 p1069 p1067
      have hn189 := ref63 p1064 p1065 p1068 p1069 p1067
      have hn190 := ref64 p1064 p1065 p1068 p1069 p1067
      have hn191 := ref65 p1064 p1065 p1068 p1069 p1067
      rw [op_c5 (node (node (node p1064 p1064) p1064) p1065) p1068 p1069 (node p1065 p1067) hn188 hn189 hn190 hn191]
    by_cases hm192 : c2 p1066 v2
    · obtain ⟨p1071, p1072, ea193, eb194⟩ := c2_elim hm192
      have e195 := (ea193).symm
      subst e195
      have e196 := eb194
      subst e196
      rw [op_c2 p1071 v2 hm183]
      have hn197 := ref66 p1064 p1065 p1071 v2 p1067
      have hn198 := ref67 p1064 p1065 p1071 v2 p1067
      have hn199 := ref68 p1064 p1065 p1071 v2 p1067
      have hn200 := ref69 p1064 p1065 p1071 v2 p1067
      rw [op_c5 (node (node (node p1064 p1064) p1064) p1065) (node (node p1071 p1071) p1071) v2 (node p1065 p1067) hn197 hn198 hn199 hn200]
    by_cases hm201 : c3 p1066 v2
    · obtain ⟨p1073, p1074, p1075, p1076, ea202, eb203⟩ := c3_elim hm201
      have e204 := (ea202).symm
      subst e204
      have e205 := (eb203).symm
      subst e205
      rw [op_c3 p1073 p1074 p1075 p1076 hm183 hm192]
      have hn206 := ref70 p1064 p1065 p1073 p1074 p1075 p1067
      have hn207 := ref71 p1064 p1065 p1073 p1074 p1075 p1067
      have hn208 := ref72 p1064 p1065 p1073 p1074 p1075 p1067
      have hn209 := ref73 p1064 p1065 p1073 p1074 p1075 p1067
      rw [op_c5 (node (node (node p1064 p1064) p1064) p1065) (node (node (node p1073 p1073) p1073) p1074) p1075 (node p1065 p1067) hn206 hn207 hn208 hn209]
    by_cases hm210 : c4 p1066 v2
    · obtain ⟨p1077, p1078, p1079, ea211, eb212⟩ := c4_elim hm210
      have e213 := (ea211).symm
      subst e213
      have e214 := (eb212).symm
      subst e214
      rw [op_c4 p1077 p1078 p1079 hm183 hm192 hm201]
      have hn215 := ref66 p1064 p1065 p1077 p1078 p1067
      have hn216 := ref67 p1064 p1065 p1077 p1078 p1067
      have hn217 := ref68 p1064 p1065 p1077 p1078 p1067
      have hn218 := ref69 p1064 p1065 p1077 p1078 p1067
      rw [op_c5 (node (node (node p1064 p1064) p1064) p1065) (node (node p1077 p1077) p1077) p1078 (node p1065 p1067) hn215 hn216 hn217 hn218]
    by_cases hm219 : c5 p1066 v2
    · obtain ⟨p1080, p1081, p1082, p1083, ea220, eb221⟩ := c5_elim hm219
      have e222 := (ea220).symm
      subst e222
      have e223 := eb221
      subst e223
      rw [op_c5 p1080 p1081 v2 p1083 hm183 hm192 hm201 hm210]
      have hn224 := ref74 p1064 p1065 p1080 p1081 v2 p1083 p1067
      have hn225 := ref75 p1064 p1065 p1080 p1081 v2 p1083 p1067
      have hn226 := ref76 p1064 p1065 p1080 p1081 v2 p1083 p1067
      have hn227 := ref77 p1064 p1065 p1080 p1081 v2 p1083 p1067
      rw [op_c5 (node (node (node p1064 p1064) p1064) p1065) (node (node (node p1080 p1080) p1080) (node (node (node p1081 p1081) p1081) v2)) p1083 (node p1065 p1067) hn224 hn225 hn226 hn227]
    rw [op_free hm183 hm192 hm201 hm210 hm219]
    have hn228 := ref78 p1064 p1065 p1066 p1067 v2
    have hn229 := ref79 p1064 p1065 p1066 p1067 v2
    rw [op_c3 (node (node (node p1064 p1064) p1064) p1065) p1066 (node p1065 p1067) v2 hn228 hn229]
  by_cases hm230 : c4 v1 v0
  · obtain ⟨p1084, p1085, p1086, ea231, eb232⟩ := c4_elim hm230
    have e233 := (ea231).symm
    subst e233
    have e234 := (eb232).symm
    subst e234
    rw [op_c4 p1084 p1085 p1086 hm74 hm126 hm178]
    by_cases hm235 : c1 p1085 v2
    · obtain ⟨p1087, p1088, p1089, ea236, eb237⟩ := c1_elim hm235
      have e238 := (ea236).symm
      subst e238
      have e239 := (eb237).symm
      subst e239
      rw [op_c1 p1087 p1088 p1089]
      have hn240 := ref80 p1084 p1087 p1088 p1086
      have hn241 := ref81 p1084 p1087 p1088 p1086
      have hn242 := ref82 p1084 p1087 p1088 p1086
      have hn243 := ref83 p1084 p1087 p1088 p1086
      rw [op_c5 (node (node p1084 p1084) p1084) p1087 p1088 (node (node (node (node (node (node p1084 p1084) p1084) (node (node p1084 p1084) p1084)) (node (node p1084 p1084) p1084)) (node (node (node p1087 p1087) p1087) p1088)) p1086) hn240 hn241 hn242 hn243]
    by_cases hm244 : c2 p1085 v2
    · obtain ⟨p1090, p1091, ea245, eb246⟩ := c2_elim hm244
      have e247 := (ea245).symm
      subst e247
      have e248 := eb246
      subst e248
      rw [op_c2 p1090 v2 hm235]
      have hn249 := ref84 p1084 p1090 v2 p1086
      have hn250 := ref85 p1084 p1090 v2 p1086
      have hn251 := ref86 p1084 p1090 v2 p1086
      have hn252 := ref87 p1084 p1090 v2 p1086
      rw [op_c5 (node (node p1084 p1084) p1084) (node (node p1090 p1090) p1090) v2 (node (node (node (node (node (node p1084 p1084) p1084) (node (node p1084 p1084) p1084)) (node (node p1084 p1084) p1084)) (node (node (node (node (node p1090 p1090) p1090) (node (node p1090 p1090) p1090)) (node (node p1090 p1090) p1090)) v2)) p1086) hn249 hn250 hn251 hn252]
    by_cases hm253 : c3 p1085 v2
    · obtain ⟨p1092, p1093, p1094, p1095, ea254, eb255⟩ := c3_elim hm253
      have e256 := (ea254).symm
      subst e256
      have e257 := (eb255).symm
      subst e257
      rw [op_c3 p1092 p1093 p1094 p1095 hm235 hm244]
      have hn258 := ref88 p1084 p1092 p1093 p1094 p1086
      have hn259 := ref89 p1084 p1092 p1093 p1094 p1086
      have hn260 := ref90 p1084 p1092 p1093 p1094 p1086
      have hn261 := ref91 p1084 p1092 p1093 p1094 p1086
      rw [op_c5 (node (node p1084 p1084) p1084) (node (node (node p1092 p1092) p1092) p1093) p1094 (node (node (node (node (node (node p1084 p1084) p1084) (node (node p1084 p1084) p1084)) (node (node p1084 p1084) p1084)) (node (node (node (node (node (node p1092 p1092) p1092) p1093) (node (node (node p1092 p1092) p1092) p1093)) (node (node (node p1092 p1092) p1092) p1093)) p1094)) p1086) hn258 hn259 hn260 hn261]
    by_cases hm262 : c4 p1085 v2
    · obtain ⟨p1096, p1097, p1098, ea263, eb264⟩ := c4_elim hm262
      have e265 := (ea263).symm
      subst e265
      have e266 := (eb264).symm
      subst e266
      rw [op_c4 p1096 p1097 p1098 hm235 hm244 hm253]
      have hn267 := ref84 p1084 p1096 p1097 p1086
      have hn268 := ref85 p1084 p1096 p1097 p1086
      have hn269 := ref86 p1084 p1096 p1097 p1086
      have hn270 := ref87 p1084 p1096 p1097 p1086
      rw [op_c5 (node (node p1084 p1084) p1084) (node (node p1096 p1096) p1096) p1097 (node (node (node (node (node (node p1084 p1084) p1084) (node (node p1084 p1084) p1084)) (node (node p1084 p1084) p1084)) (node (node (node (node (node p1096 p1096) p1096) (node (node p1096 p1096) p1096)) (node (node p1096 p1096) p1096)) p1097)) p1086) hn267 hn268 hn269 hn270]
    by_cases hm271 : c5 p1085 v2
    · obtain ⟨p1099, p1100, p1101, p1102, ea272, eb273⟩ := c5_elim hm271
      have e274 := (ea272).symm
      subst e274
      have e275 := eb273
      subst e275
      rw [op_c5 p1099 p1100 v2 p1102 hm235 hm244 hm253 hm262]
      have hn276 := ref92 p1084 p1099 p1100 v2 p1102 p1086
      have hn277 := ref93 p1084 p1099 p1100 v2 p1102 p1086
      have hn278 := ref94 p1084 p1099 p1100 v2 p1102 p1086
      have hn279 := ref95 p1084 p1099 p1100 v2 p1102 p1086
      rw [op_c5 (node (node p1084 p1084) p1084) (node (node (node p1099 p1099) p1099) (node (node (node p1100 p1100) p1100) v2)) p1102 (node (node (node (node (node (node p1084 p1084) p1084) (node (node p1084 p1084) p1084)) (node (node p1084 p1084) p1084)) (node (node (node (node (node (node p1099 p1099) p1099) (node (node (node p1100 p1100) p1100) v2)) (node (node (node p1099 p1099) p1099) (node (node (node p1100 p1100) p1100) v2))) (node (node (node p1099 p1099) p1099) (node (node (node p1100 p1100) p1100) v2))) p1102)) p1086) hn276 hn277 hn278 hn279]
    rw [op_free hm235 hm244 hm253 hm262 hm271]
    have hn280 := ref96 p1084 p1085 p1086 v2
    have hn281 := ref97 p1084 p1085 p1086 v2
    rw [op_c3 (node (node p1084 p1084) p1084) p1085 (node (node (node (node (node (node p1084 p1084) p1084) (node (node p1084 p1084) p1084)) (node (node p1084 p1084) p1084)) p1085) p1086) v2 hn280 hn281]
  by_cases hm282 : c5 v1 v0
  · obtain ⟨p1103, p1104, p1105, p1106, ea283, eb284⟩ := c5_elim hm282
    have e285 := (ea283).symm
    subst e285
    have e286 := eb284
    subst e286
    rw [op_c5 p1103 p1104 v0 p1106 hm74 hm126 hm178 hm230]
    by_cases hm287 : c1 p1106 v2
    · obtain ⟨p1107, p1108, p1109, ea288, eb289⟩ := c1_elim hm287
      have e290 := (ea288).symm
      subst e290
      have e291 := (eb289).symm
      subst e291
      rw [op_c1 p1107 p1108 p1109]
      have hn292 := ref98 p1103 p1104 v0 p1107 p1108
      have hn293 := ref99 p1103 p1104 v0 p1107 p1108
      have hn294 := ref100 p1103 p1104 v0 p1107 p1108
      have hn295 := ref101 p1103 p1104 v0 p1107 p1108
      rw [op_c5 (node (node (node p1103 p1103) p1103) (node (node (node p1104 p1104) p1104) v0)) p1107 p1108 v0 hn292 hn293 hn294 hn295]
    by_cases hm296 : c2 p1106 v2
    · obtain ⟨p1110, p1111, ea297, eb298⟩ := c2_elim hm296
      have e299 := (ea297).symm
      subst e299
      have e300 := eb298
      subst e300
      rw [op_c2 p1110 v2 hm287]
      have hn301 := ref102 p1103 p1104 v0 p1110 v2
      have hn302 := ref103 p1103 p1104 v0 p1110 v2
      have hn303 := ref104 p1103 p1104 v0 p1110 v2
      have hn304 := ref105 p1103 p1104 v0 p1110 v2
      rw [op_c5 (node (node (node p1103 p1103) p1103) (node (node (node p1104 p1104) p1104) v0)) (node (node p1110 p1110) p1110) v2 v0 hn301 hn302 hn303 hn304]
    by_cases hm305 : c3 p1106 v2
    · obtain ⟨p1112, p1113, p1114, p1115, ea306, eb307⟩ := c3_elim hm305
      have e308 := (ea306).symm
      subst e308
      have e309 := (eb307).symm
      subst e309
      rw [op_c3 p1112 p1113 p1114 p1115 hm287 hm296]
      have hn310 := ref106 p1103 p1104 v0 p1112 p1113 p1114
      have hn311 := ref107 p1103 p1104 v0 p1112 p1113 p1114
      have hn312 := ref108 p1103 p1104 v0 p1112 p1113 p1114
      have hn313 := ref109 p1103 p1104 v0 p1112 p1113 p1114
      rw [op_c5 (node (node (node p1103 p1103) p1103) (node (node (node p1104 p1104) p1104) v0)) (node (node (node p1112 p1112) p1112) p1113) p1114 v0 hn310 hn311 hn312 hn313]
    by_cases hm314 : c4 p1106 v2
    · obtain ⟨p1116, p1117, p1118, ea315, eb316⟩ := c4_elim hm314
      have e317 := (ea315).symm
      subst e317
      have e318 := (eb316).symm
      subst e318
      rw [op_c4 p1116 p1117 p1118 hm287 hm296 hm305]
      have hn319 := ref102 p1103 p1104 v0 p1116 p1117
      have hn320 := ref103 p1103 p1104 v0 p1116 p1117
      have hn321 := ref104 p1103 p1104 v0 p1116 p1117
      have hn322 := ref105 p1103 p1104 v0 p1116 p1117
      rw [op_c5 (node (node (node p1103 p1103) p1103) (node (node (node p1104 p1104) p1104) v0)) (node (node p1116 p1116) p1116) p1117 v0 hn319 hn320 hn321 hn322]
    by_cases hm323 : c5 p1106 v2
    · obtain ⟨p1119, p1120, p1121, p1122, ea324, eb325⟩ := c5_elim hm323
      have e326 := (ea324).symm
      subst e326
      have e327 := eb325
      subst e327
      rw [op_c5 p1119 p1120 v2 p1122 hm287 hm296 hm305 hm314]
      have hn328 := ref110 p1103 p1104 v0 p1119 p1120 v2 p1122
      have hn329 := ref111 p1103 p1104 v0 p1119 p1120 v2 p1122
      have hn330 := ref112 p1103 p1104 v0 p1119 p1120 v2 p1122
      have hn331 := ref113 p1103 p1104 v0 p1119 p1120 v2 p1122
      rw [op_c5 (node (node (node p1103 p1103) p1103) (node (node (node p1104 p1104) p1104) v0)) (node (node (node p1119 p1119) p1119) (node (node (node p1120 p1120) p1120) v2)) p1122 v0 hn328 hn329 hn330 hn331]
    rw [op_free hm287 hm296 hm305 hm314 hm323]
    have hn332 := ref114 p1103 p1104 v0 p1106 v2
    have hn333 := ref115 p1103 p1104 v0 p1106 v2
    rw [op_c3 (node (node (node p1103 p1103) p1103) (node (node (node p1104 p1104) p1104) v0)) p1106 v0 v2 hn332 hn333]
  rw [op_free hm74 hm126 hm178 hm230 hm282]
  by_cases hm334 : c1 (node v1 v0) v2
  · obtain ⟨p1123, p1124, p1125, ea335, eb336⟩ := c1_elim hm334
    have e337 := Tr.node.inj ea335
    have e338 := (e337.1).symm
    subst e338
    have e339 := e337.2
    subst e339
    have e340 := (eb336).symm
    subst e340
    rw [op_c1 p1123 v0 p1125]
    have hn341 := ref12 p1123 v0
    rw [op_c2 p1123 v0 hn341]
  have hn342 := ref116 v1 v0 v2 hm17
  by_cases hm343 : c3 (node v1 v0) v2
  · obtain ⟨p1126, p1127, p1128, p1129, ea344, eb345⟩ := c3_elim hm343
    have e346 := Tr.node.inj ea344
    have e347 := (e346.1).symm
    subst e347
    have e348 := e346.2
    subst e348
    have e349 := (eb345).symm
    subst e349
    rw [op_c3 p1126 p1127 v0 p1129 hm334 hn342]
    have hn350 := ref117 p1126 p1127 v0
    rw [op_c2 (node (node (node p1126 p1126) p1126) p1127) v0 hn350]
  have hn351 := ref118 v1 v0 v2 hm17
  by_cases hm352 : c5 (node v1 v0) v2
  · obtain ⟨p1130, p1131, p1132, p1133, ea353, eb354⟩ := c5_elim hm352
    have e355 := Tr.node.inj ea353
    have e356 := (e355.1).symm
    subst e356
    have e357 := e355.2
    subst e357
    have e358 := eb354
    subst e358
    rw [op_c5 p1130 p1131 v2 v0 hm334 hn342 hm343 hn351]
    have hn359 := ref119 p1130 p1131 v2 v0
    rw [op_c2 (node (node (node p1130 p1130) p1130) (node (node (node p1131 p1131) p1131) v2)) v0 hn359]
  rw [op_free hm334 hn342 hm343 hn351 hm352]
  rw [op_c1 v1 v0 v2]

abbrev M : Type := {t : Tr // NF t}
def mop (a b : M) : M := ⟨op a.1 b.1, op_nf a.2 b.2⟩
theorem law_M (v0 v1 v2 : M) : v0 = (mop (mop (mop (mop v1 v1) v1) v0) (mop (mop v1 v0) v2)) :=
  Subtype.ext (law v0.1 v1.1 v2.1 v0.2 v1.2 v2.2)

/-- the model: an infinite magma (a copy of Nat inside) in which  x = (((y*y)*y)*x)*((y*x)*z)  holds -/
theorem model : ∃ (M : Type) (f : M → M → M) (e : Nat → M), (∀ i j : Nat, e i = e j → i = j) ∧
    ∀ (v0 v1 v2 : M), v0 = (f (f (f (f v1 v1) v1) v0) (f (f v1 v0) v2)) :=
  ⟨M, mop, fun i => ⟨leaf i, trivial⟩, fun i j h => Tr.leaf.inj (congrArg Subtype.val h), law_M⟩

end MDLab.TM10.A403f568b5b

#print axioms MDLab.TM10.A403f568b5b.model
