/-!
# A term model for  x = (((y*y)*y)*x)*((y*x)*(z*y))  (5 rules; mode nf; the law itself)

Written by p8/leanmodel10.py from an exact completion (p8/kb9.py).  Carrier: the binary trees in normal form (no subterm is an instance of a left side);
product: the first rule whose left side the pair matches, else the node.  Core Lean 4, no imports.
-/

set_option linter.unusedVariables false

namespace MDLab.TM10.A1cba511d56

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

theorem ref12 (v0 v1 : Tr) : ¬ c1 (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) v1) (node (node v0 v0) v0) := by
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
  exact absurd (congrArg sz e7.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref13 (v0 v1 : Tr) : ¬ c3 (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) v1) (node (node v0 v0) v0) := by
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

theorem ref14 (v0 v1 : Tr) : ¬ c4 (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) v1) (node (node v0 v0) v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  have e7 := e1.2
  subst e7
  have e8 := Tr.node.inj eb
  have e9 := Tr.node.inj e8.1
  exact absurd (congrArg sz e9.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref15 (v0 v1 : Tr) : ¬ c5 (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) v1) (node (node v0 v0) v0) := by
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

theorem ref16 (v0 v1 : Tr) : ¬ c1 (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) v1) (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) v1) (node (node v0 v0) v0)) := by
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

theorem ref17 (v0 v1 : Tr) : ¬ c2 (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) v1) (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) v1) (node (node v0 v0) v0)) := by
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

theorem ref18 (v0 v1 : Tr) : ¬ c3 (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) v1) (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) v1) (node (node v0 v0) v0)) := by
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

theorem ref19 (v0 : Tr) : ¬ c1 (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node v0 v0) v0) := by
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
  exact absurd (congrArg sz e7.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref20 (v0 v1 : Tr) : ¬ c3 (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) v1) (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) := by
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

theorem ref21 (v0 v1 : Tr) : ¬ c4 (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) v1) (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  have e7 := e1.2
  subst e7
  have e8 := Tr.node.inj eb
  have e9 := Tr.node.inj e8.1
  have e10 := Tr.node.inj e9.1
  have e11 := Tr.node.inj e10.1
  exact absurd (congrArg sz e11.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref22 (v0 v1 : Tr) : ¬ c5 (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) v1) (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) := by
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

theorem ref23 (v0 v1 : Tr) : ¬ c1 (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) v1) (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) v1) (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0))) := by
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

theorem ref24 (v0 v1 : Tr) : ¬ c2 (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) v1) (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) v1) (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0))) := by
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

theorem ref25 (v0 v1 : Tr) : ¬ c3 (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) v1) (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) v1) (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0))) := by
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

theorem ref26 (v0 v1 : Tr) : ¬ c1 (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) v1) v1 := by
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

theorem ref27 (v0 v1 v2 : Tr) : ¬ c3 (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) v1) v2 := by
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

theorem ref28 (v0 v1 v2 : Tr) : ¬ c5 (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) v1) v2 := by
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

theorem ref29 (v0 v1 v2 : Tr) : ¬ c1 (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) v1) (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) v1) v2) := by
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

theorem ref30 (v0 v1 v2 : Tr) : ¬ c2 (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) v1) (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) v1) v2) := by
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

theorem ref31 (v0 v1 v2 : Tr) : ¬ c3 (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) v1) (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) v1) v2) := by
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

theorem ref32 (v0 v1 : Tr) (hv : NF (node (node (node (node v1 v1) v1) (node (node v1 v1) v1)) (node (node v1 v1) v1))) : ¬ c4 v0 (node (node (node (node v1 v1) v1) (node (node v1 v1) v1)) (node (node v1 v1) v1)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c4_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := (e5.1).symm
  subst e6
  have e7 := e3.2
  subst e7
  have e8 := e2.2
  subst e8
  exact nf_c2 hv (c2_intro p1501 (node (node (node (node p1501 p1501) p1501) (node (node p1501 p1501) p1501)) (node (node p1501 p1501) p1501)))

theorem ref33 (v0 v1 v2 : Tr) : ¬ c3 (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) v1) (node v2 (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0))) := by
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

theorem ref34 (v0 v1 v2 : Tr) : ¬ c5 (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) v1) (node v2 (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0))) := by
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

theorem ref35 (v0 v1 v2 : Tr) : ¬ c1 (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) v1) (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) v1) (node v2 (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)))) := by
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

theorem ref36 (v0 v1 v2 : Tr) : ¬ c2 (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) v1) (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) v1) (node v2 (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)))) := by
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

theorem ref37 (v0 v1 v2 : Tr) : ¬ c3 (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) v1) (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) v1) (node v2 (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)))) := by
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

theorem ref38 (v0 : Tr) : ¬ c3 (node v0 v0) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := e1.2
  subst e3
  have e4 := Tr.node.inj eb
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref39 (v0 : Tr) : ¬ c4 (node v0 v0) v0 := by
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

theorem ref40 (v0 : Tr) : ¬ c5 (node v0 v0) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := e1.2
  subst e3
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.r _ _))))))

theorem ref41 (v0 v1 : Tr) : ¬ c1 (node (node v0 v0) v0) v1 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := (e2.1).symm
  subst e3
  exact absurd (congrArg sz e2.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref42 (v0 v1 : Tr) : ¬ c2 (node (node v0 v0) v0) v1 := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  exact absurd (congrArg sz e5.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref43 (v0 v1 : Tr) : ¬ c3 (node (node v0 v0) v0) v1 := by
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

theorem ref44 (v0 v1 : Tr) : ¬ c4 (node (node v0 v0) v0) v1 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  exact absurd (congrArg sz e5.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref45 (v0 v1 : Tr) : ¬ c5 (node (node v0 v0) v0) v1 := by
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

theorem ref46 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node (node (node (node (node (node (node v0 v1) v2) (node (node v0 v1) v2)) (node (node v0 v1) v2)) (node (node (node v0 v0) v0) v1)) (node (node (node (node (node v0 v1) v2) (node (node v0 v1) v2)) (node (node v0 v1) v2)) (node (node (node v0 v0) v0) v1))) (node (node (node (node (node v0 v1) v2) (node (node v0 v1) v2)) (node (node v0 v1) v2)) (node (node (node v0 v0) v0) v1))) (node (node (node (node v0 v1) v2) (node (node (node v0 v0) v0) v1)) v3)) v1 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := e3.1
  subst e4
  have e5 := e1.2
  subst e5
  exact absurd (congrArg sz eb) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.r _ _)))))))))

theorem ref47 (v0 v1 v2 v3 : Tr) : ¬ c2 (node (node (node (node (node (node (node (node v0 v1) v2) (node (node v0 v1) v2)) (node (node v0 v1) v2)) (node (node (node v0 v0) v0) v1)) (node (node (node (node (node v0 v1) v2) (node (node v0 v1) v2)) (node (node v0 v1) v2)) (node (node (node v0 v0) v0) v1))) (node (node (node (node (node v0 v1) v2) (node (node v0 v1) v2)) (node (node v0 v1) v2)) (node (node (node v0 v0) v0) v1))) (node (node (node (node v0 v1) v2) (node (node (node v0 v0) v0) v1)) v3)) v1 := by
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

theorem ref48 (v0 v1 v2 v3 : Tr) : ¬ c3 (node (node (node (node (node (node (node (node v0 v1) v2) (node (node v0 v1) v2)) (node (node v0 v1) v2)) (node (node (node v0 v0) v0) v1)) (node (node (node (node (node v0 v1) v2) (node (node v0 v1) v2)) (node (node v0 v1) v2)) (node (node (node v0 v0) v0) v1))) (node (node (node (node (node v0 v1) v2) (node (node v0 v1) v2)) (node (node v0 v1) v2)) (node (node (node v0 v0) v0) v1))) (node (node (node (node v0 v1) v2) (node (node (node v0 v0) v0) v1)) v3)) v1 := by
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

theorem ref49 (v0 v1 v2 v3 : Tr) : ¬ c4 (node (node (node (node (node (node (node (node v0 v1) v2) (node (node v0 v1) v2)) (node (node v0 v1) v2)) (node (node (node v0 v0) v0) v1)) (node (node (node (node (node v0 v1) v2) (node (node v0 v1) v2)) (node (node v0 v1) v2)) (node (node (node v0 v0) v0) v1))) (node (node (node (node (node v0 v1) v2) (node (node v0 v1) v2)) (node (node v0 v1) v2)) (node (node (node v0 v0) v0) v1))) (node (node (node (node v0 v1) v2) (node (node (node v0 v0) v0) v1)) v3)) v1 := by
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

theorem ref50 (v0 v1 v2 : Tr) : ¬ c1 (node (node (node (node (node (node v0 v0) v0) (node (node (node (node (node v1 v1) v1) (node (node v1 v1) v1)) (node (node v1 v1) v1)) v0)) (node (node (node v0 v0) v0) (node (node (node (node (node v1 v1) v1) (node (node v1 v1) v1)) (node (node v1 v1) v1)) v0))) (node (node (node v0 v0) v0) (node (node (node (node (node v1 v1) v1) (node (node v1 v1) v1)) (node (node v1 v1) v1)) v0))) (node (node v0 (node (node (node (node (node v1 v1) v1) (node (node v1 v1) v1)) (node (node v1 v1) v1)) v0)) v2)) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := e3.1
  subst e4
  have e5 := e1.2
  subst e5
  exact absurd (congrArg sz eb) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref51 (v0 v1 v2 : Tr) : ¬ c2 (node (node (node (node (node (node v0 v0) v0) (node (node (node (node (node v1 v1) v1) (node (node v1 v1) v1)) (node (node v1 v1) v1)) v0)) (node (node (node v0 v0) v0) (node (node (node (node (node v1 v1) v1) (node (node v1 v1) v1)) (node (node v1 v1) v1)) v0))) (node (node (node v0 v0) v0) (node (node (node (node (node v1 v1) v1) (node (node v1 v1) v1)) (node (node v1 v1) v1)) v0))) (node (node v0 (node (node (node (node (node v1 v1) v1) (node (node v1 v1) v1)) (node (node v1 v1) v1)) v0)) v2)) v0 := by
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

theorem ref52 (v0 v1 v2 : Tr) : ¬ c3 (node (node (node (node (node (node v0 v0) v0) (node (node (node (node (node v1 v1) v1) (node (node v1 v1) v1)) (node (node v1 v1) v1)) v0)) (node (node (node v0 v0) v0) (node (node (node (node (node v1 v1) v1) (node (node v1 v1) v1)) (node (node v1 v1) v1)) v0))) (node (node (node v0 v0) v0) (node (node (node (node (node v1 v1) v1) (node (node v1 v1) v1)) (node (node v1 v1) v1)) v0))) (node (node v0 (node (node (node (node (node v1 v1) v1) (node (node v1 v1) v1)) (node (node v1 v1) v1)) v0)) v2)) v0 := by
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

theorem ref53 (v0 v1 v2 : Tr) : ¬ c4 (node (node (node (node (node (node v0 v0) v0) (node (node (node (node (node v1 v1) v1) (node (node v1 v1) v1)) (node (node v1 v1) v1)) v0)) (node (node (node v0 v0) v0) (node (node (node (node (node v1 v1) v1) (node (node v1 v1) v1)) (node (node v1 v1) v1)) v0))) (node (node (node v0 v0) v0) (node (node (node (node (node v1 v1) v1) (node (node v1 v1) v1)) (node (node v1 v1) v1)) v0))) (node (node v0 (node (node (node (node (node v1 v1) v1) (node (node v1 v1) v1)) (node (node v1 v1) v1)) v0)) v2)) v0 := by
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

theorem ref54 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node (node (node (node (node (node (node v0 v1) (node v0 v1)) (node v0 v1)) (node (node (node (node (node (node v2 v2) v2) v0) (node (node (node v2 v2) v2) v0)) (node (node (node v2 v2) v2) v0)) v3)) (node (node (node (node v0 v1) (node v0 v1)) (node v0 v1)) (node (node (node (node (node (node v2 v2) v2) v0) (node (node (node v2 v2) v2) v0)) (node (node (node v2 v2) v2) v0)) v3))) (node (node (node (node v0 v1) (node v0 v1)) (node v0 v1)) (node (node (node (node (node (node v2 v2) v2) v0) (node (node (node v2 v2) v2) v0)) (node (node (node v2 v2) v2) v0)) v3))) (node (node (node v0 v1) (node (node (node (node (node (node v2 v2) v2) v0) (node (node (node v2 v2) v2) v0)) (node (node (node v2 v2) v2) v0)) v3)) v4)) v3 := by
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

theorem ref55 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node (node (node (node (node (node (node v0 v1) (node v0 v1)) (node v0 v1)) (node (node (node (node (node (node v2 v2) v2) v0) (node (node (node v2 v2) v2) v0)) (node (node (node v2 v2) v2) v0)) v3)) (node (node (node (node v0 v1) (node v0 v1)) (node v0 v1)) (node (node (node (node (node (node v2 v2) v2) v0) (node (node (node v2 v2) v2) v0)) (node (node (node v2 v2) v2) v0)) v3))) (node (node (node (node v0 v1) (node v0 v1)) (node v0 v1)) (node (node (node (node (node (node v2 v2) v2) v0) (node (node (node v2 v2) v2) v0)) (node (node (node v2 v2) v2) v0)) v3))) (node (node (node v0 v1) (node (node (node (node (node (node v2 v2) v2) v0) (node (node (node v2 v2) v2) v0)) (node (node (node v2 v2) v2) v0)) v3)) v4)) v3 := by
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
  exact absurd (congrArg sz e7.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref56 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node (node (node (node (node (node (node v0 v1) (node v0 v1)) (node v0 v1)) (node (node (node (node (node (node v2 v2) v2) v0) (node (node (node v2 v2) v2) v0)) (node (node (node v2 v2) v2) v0)) v3)) (node (node (node (node v0 v1) (node v0 v1)) (node v0 v1)) (node (node (node (node (node (node v2 v2) v2) v0) (node (node (node v2 v2) v2) v0)) (node (node (node v2 v2) v2) v0)) v3))) (node (node (node (node v0 v1) (node v0 v1)) (node v0 v1)) (node (node (node (node (node (node v2 v2) v2) v0) (node (node (node v2 v2) v2) v0)) (node (node (node v2 v2) v2) v0)) v3))) (node (node (node v0 v1) (node (node (node (node (node (node v2 v2) v2) v0) (node (node (node v2 v2) v2) v0)) (node (node (node v2 v2) v2) v0)) v3)) v4)) v3 := by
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

theorem ref57 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node (node (node (node (node (node (node v0 v1) (node v0 v1)) (node v0 v1)) (node (node (node (node (node (node v2 v2) v2) v0) (node (node (node v2 v2) v2) v0)) (node (node (node v2 v2) v2) v0)) v3)) (node (node (node (node v0 v1) (node v0 v1)) (node v0 v1)) (node (node (node (node (node (node v2 v2) v2) v0) (node (node (node v2 v2) v2) v0)) (node (node (node v2 v2) v2) v0)) v3))) (node (node (node (node v0 v1) (node v0 v1)) (node v0 v1)) (node (node (node (node (node (node v2 v2) v2) v0) (node (node (node v2 v2) v2) v0)) (node (node (node v2 v2) v2) v0)) v3))) (node (node (node v0 v1) (node (node (node (node (node (node v2 v2) v2) v0) (node (node (node v2 v2) v2) v0)) (node (node (node v2 v2) v2) v0)) v3)) v4)) v3 := by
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
  exact absurd (congrArg sz e7.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref58 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node (node (node (node (node (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) v1) v2) (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) v1) v2)) (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) v1) v2)) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) v1)) (node (node (node (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) v1) v2) (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) v1) v2)) (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) v1) v2)) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) v1))) (node (node (node (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) v1) v2) (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) v1) v2)) (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) v1) v2)) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) v1))) (node (node (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) v1) v2) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) v1)) v3)) v1 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := e3.1
  subst e4
  have e5 := e1.2
  subst e5
  exact absurd (congrArg sz eb) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.r _ _)))))))))

theorem ref59 (v0 v1 v2 v3 : Tr) : ¬ c2 (node (node (node (node (node (node (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) v1) v2) (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) v1) v2)) (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) v1) v2)) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) v1)) (node (node (node (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) v1) v2) (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) v1) v2)) (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) v1) v2)) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) v1))) (node (node (node (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) v1) v2) (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) v1) v2)) (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) v1) v2)) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) v1))) (node (node (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) v1) v2) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) v1)) v3)) v1 := by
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
  have e10 := Tr.node.inj e9.1
  have e11 := Tr.node.inj e10.1
  have e12 := Tr.node.inj e11.1
  exact absurd (congrArg sz e12.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref60 (v0 v1 v2 v3 : Tr) : ¬ c3 (node (node (node (node (node (node (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) v1) v2) (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) v1) v2)) (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) v1) v2)) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) v1)) (node (node (node (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) v1) v2) (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) v1) v2)) (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) v1) v2)) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) v1))) (node (node (node (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) v1) v2) (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) v1) v2)) (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) v1) v2)) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) v1))) (node (node (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) v1) v2) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) v1)) v3)) v1 := by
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

theorem ref61 (v0 v1 v2 v3 : Tr) : ¬ c4 (node (node (node (node (node (node (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) v1) v2) (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) v1) v2)) (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) v1) v2)) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) v1)) (node (node (node (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) v1) v2) (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) v1) v2)) (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) v1) v2)) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) v1))) (node (node (node (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) v1) v2) (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) v1) v2)) (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) v1) v2)) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) v1))) (node (node (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) v1) v2) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) v1)) v3)) v1 := by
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
  have e10 := Tr.node.inj e9.1
  have e11 := Tr.node.inj e10.1
  have e12 := Tr.node.inj e11.1
  exact absurd (congrArg sz e12.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref62 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node (node (node (node (node (node v0 v0) v0) (node (node (node (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v0)) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v0))) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v0))) v3)) (node (node (node v0 v0) v0) (node (node (node (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v0)) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v0))) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v0))) v3))) (node (node (node v0 v0) v0) (node (node (node (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v0)) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v0))) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v0))) v3))) (node (node v0 (node (node (node (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v0)) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v0))) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v0))) v3)) v4)) v3 := by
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

theorem ref63 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node (node (node (node (node (node v0 v0) v0) (node (node (node (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v0)) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v0))) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v0))) v3)) (node (node (node v0 v0) v0) (node (node (node (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v0)) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v0))) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v0))) v3))) (node (node (node v0 v0) v0) (node (node (node (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v0)) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v0))) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v0))) v3))) (node (node v0 (node (node (node (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v0)) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v0))) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v0))) v3)) v4)) v3 := by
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

theorem ref64 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node (node (node (node (node (node v0 v0) v0) (node (node (node (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v0)) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v0))) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v0))) v3)) (node (node (node v0 v0) v0) (node (node (node (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v0)) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v0))) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v0))) v3))) (node (node (node v0 v0) v0) (node (node (node (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v0)) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v0))) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v0))) v3))) (node (node v0 (node (node (node (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v0)) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v0))) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v0))) v3)) v4)) v3 := by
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

theorem ref65 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node (node (node (node (node (node v0 v0) v0) (node (node (node (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v0)) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v0))) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v0))) v3)) (node (node (node v0 v0) v0) (node (node (node (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v0)) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v0))) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v0))) v3))) (node (node (node v0 v0) v0) (node (node (node (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v0)) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v0))) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v0))) v3))) (node (node v0 (node (node (node (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v0)) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v0))) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v0))) v3)) v4)) v3 := by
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

theorem ref66 (v0 v1 v2 : Tr) : ¬ c1 (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) (node (node v0 v1) v2)) (node v1 v0) := by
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

theorem ref67 (v0 v1 v2 : Tr) : ¬ c2 (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) (node (node v0 v1) v2)) (node v1 v0) := by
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

theorem ref68 (v0 v1 : Tr) : ¬ c1 (node (node (node (node (node (node v0 v0) v0) (node (node (node (node v0 v0) (node v0 v0)) (node v0 v0)) v0)) (node (node (node v0 v0) v0) (node (node (node (node v0 v0) (node v0 v0)) (node v0 v0)) v0))) (node (node (node v0 v0) v0) (node (node (node (node v0 v0) (node v0 v0)) (node v0 v0)) v0))) (node (node v0 (node (node (node (node v0 v0) (node v0 v0)) (node v0 v0)) v0)) v1)) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := e3.1
  subst e4
  have e5 := e1.2
  subst e5
  exact absurd (congrArg sz eb) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref69 (v0 v1 : Tr) : ¬ c2 (node (node (node (node (node (node v0 v0) v0) (node (node (node (node v0 v0) (node v0 v0)) (node v0 v0)) v0)) (node (node (node v0 v0) v0) (node (node (node (node v0 v0) (node v0 v0)) (node v0 v0)) v0))) (node (node (node v0 v0) v0) (node (node (node (node v0 v0) (node v0 v0)) (node v0 v0)) v0))) (node (node v0 (node (node (node (node v0 v0) (node v0 v0)) (node v0 v0)) v0)) v1)) v0 := by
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

theorem ref70 (v0 v1 : Tr) : ¬ c3 (node (node (node (node (node (node v0 v0) v0) (node (node (node (node v0 v0) (node v0 v0)) (node v0 v0)) v0)) (node (node (node v0 v0) v0) (node (node (node (node v0 v0) (node v0 v0)) (node v0 v0)) v0))) (node (node (node v0 v0) v0) (node (node (node (node v0 v0) (node v0 v0)) (node v0 v0)) v0))) (node (node v0 (node (node (node (node v0 v0) (node v0 v0)) (node v0 v0)) v0)) v1)) v0 := by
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
  exact absurd (congrArg sz eb) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref71 (v0 v1 : Tr) : ¬ c4 (node (node (node (node (node (node v0 v0) v0) (node (node (node (node v0 v0) (node v0 v0)) (node v0 v0)) v0)) (node (node (node v0 v0) v0) (node (node (node (node v0 v0) (node v0 v0)) (node v0 v0)) v0))) (node (node (node v0 v0) v0) (node (node (node (node v0 v0) (node v0 v0)) (node v0 v0)) v0))) (node (node v0 (node (node (node (node v0 v0) (node v0 v0)) (node v0 v0)) v0)) v1)) v0 := by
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

theorem ref72 (v0 v1 : Tr) : ¬ c2 v0 (node (node (node v1 v1) v1) v0) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c2_elim h
  have e1 := (ea).symm
  subst e1
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.r _ _))))

theorem ref73 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node (node (node (node (node v0 v0) v0) (node (node (node (node (node (node v1 v1) v1) (node (node v0 v0) v0)) (node (node (node v1 v1) v1) (node (node v0 v0) v0))) (node (node (node v1 v1) v1) (node (node v0 v0) v0))) v2)) (node (node (node v0 v0) v0) (node (node (node (node (node (node v1 v1) v1) (node (node v0 v0) v0)) (node (node (node v1 v1) v1) (node (node v0 v0) v0))) (node (node (node v1 v1) v1) (node (node v0 v0) v0))) v2))) (node (node (node v0 v0) v0) (node (node (node (node (node (node v1 v1) v1) (node (node v0 v0) v0)) (node (node (node v1 v1) v1) (node (node v0 v0) v0))) (node (node (node v1 v1) v1) (node (node v0 v0) v0))) v2))) (node (node v0 (node (node (node (node (node (node v1 v1) v1) (node (node v0 v0) v0)) (node (node (node v1 v1) v1) (node (node v0 v0) v0))) (node (node (node v1 v1) v1) (node (node v0 v0) v0))) v2)) v3)) v2 := by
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

theorem ref74 (v0 v1 v2 v3 : Tr) : ¬ c2 (node (node (node (node (node (node v0 v0) v0) (node (node (node (node (node (node v1 v1) v1) (node (node v0 v0) v0)) (node (node (node v1 v1) v1) (node (node v0 v0) v0))) (node (node (node v1 v1) v1) (node (node v0 v0) v0))) v2)) (node (node (node v0 v0) v0) (node (node (node (node (node (node v1 v1) v1) (node (node v0 v0) v0)) (node (node (node v1 v1) v1) (node (node v0 v0) v0))) (node (node (node v1 v1) v1) (node (node v0 v0) v0))) v2))) (node (node (node v0 v0) v0) (node (node (node (node (node (node v1 v1) v1) (node (node v0 v0) v0)) (node (node (node v1 v1) v1) (node (node v0 v0) v0))) (node (node (node v1 v1) v1) (node (node v0 v0) v0))) v2))) (node (node v0 (node (node (node (node (node (node v1 v1) v1) (node (node v0 v0) v0)) (node (node (node v1 v1) v1) (node (node v0 v0) v0))) (node (node (node v1 v1) v1) (node (node v0 v0) v0))) v2)) v3)) v2 := by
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

theorem ref75 (v0 v1 v2 v3 : Tr) : ¬ c3 (node (node (node (node (node (node v0 v0) v0) (node (node (node (node (node (node v1 v1) v1) (node (node v0 v0) v0)) (node (node (node v1 v1) v1) (node (node v0 v0) v0))) (node (node (node v1 v1) v1) (node (node v0 v0) v0))) v2)) (node (node (node v0 v0) v0) (node (node (node (node (node (node v1 v1) v1) (node (node v0 v0) v0)) (node (node (node v1 v1) v1) (node (node v0 v0) v0))) (node (node (node v1 v1) v1) (node (node v0 v0) v0))) v2))) (node (node (node v0 v0) v0) (node (node (node (node (node (node v1 v1) v1) (node (node v0 v0) v0)) (node (node (node v1 v1) v1) (node (node v0 v0) v0))) (node (node (node v1 v1) v1) (node (node v0 v0) v0))) v2))) (node (node v0 (node (node (node (node (node (node v1 v1) v1) (node (node v0 v0) v0)) (node (node (node v1 v1) v1) (node (node v0 v0) v0))) (node (node (node v1 v1) v1) (node (node v0 v0) v0))) v2)) v3)) v2 := by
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

theorem ref76 (v0 v1 v2 v3 : Tr) : ¬ c4 (node (node (node (node (node (node v0 v0) v0) (node (node (node (node (node (node v1 v1) v1) (node (node v0 v0) v0)) (node (node (node v1 v1) v1) (node (node v0 v0) v0))) (node (node (node v1 v1) v1) (node (node v0 v0) v0))) v2)) (node (node (node v0 v0) v0) (node (node (node (node (node (node v1 v1) v1) (node (node v0 v0) v0)) (node (node (node v1 v1) v1) (node (node v0 v0) v0))) (node (node (node v1 v1) v1) (node (node v0 v0) v0))) v2))) (node (node (node v0 v0) v0) (node (node (node (node (node (node v1 v1) v1) (node (node v0 v0) v0)) (node (node (node v1 v1) v1) (node (node v0 v0) v0))) (node (node (node v1 v1) v1) (node (node v0 v0) v0))) v2))) (node (node v0 (node (node (node (node (node (node v1 v1) v1) (node (node v0 v0) v0)) (node (node (node v1 v1) v1) (node (node v0 v0) v0))) (node (node (node v1 v1) v1) (node (node v0 v0) v0))) v2)) v3)) v2 := by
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

theorem ref77 (v0 v1 : Tr) : ¬ c4 v0 (node (node (node v1 v1) v1) v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c4_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := (e4.1).symm
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := Tr.node.inj e6.1
  exact absurd (congrArg sz e7.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref78 (v0 v1 : Tr) : ¬ c5 v0 (node (node (node v1 v1) v1) v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c5_elim h
  have e1 := (ea).symm
  subst e1
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.r _ _))))))))

theorem ref79 (v0 v1 v2 : Tr) : ¬ c1 (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) (node (node v0 v1) v2)) (node v1 (node (node (node v0 v0) v0) v1)) := by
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

theorem ref80 (v0 v1 v2 : Tr) : ¬ c2 (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) (node (node v0 v1) v2)) (node v1 (node (node (node v0 v0) v0) v1)) := by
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

theorem ref81 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node v0 (node (node (node v1 v1) v1) v2)) v3)) v2 := by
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

theorem ref82 (v0 v1 v2 v3 : Tr) : ¬ c2 (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node v0 (node (node (node v1 v1) v1) v2)) v3)) v2 := by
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

theorem ref83 (v0 v1 v2 v3 : Tr) : ¬ c3 (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node v0 (node (node (node v1 v1) v1) v2)) v3)) v2 := by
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

theorem ref84 (v0 v1 v2 v3 : Tr) : ¬ c4 (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node v0 (node (node (node v1 v1) v1) v2)) v3)) v2 := by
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

theorem ref85 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node (node (node (node (node v0 v0) v0) (node (node (node (node (node v1 v1) v1) (node (node v1 v1) v1)) (node (node v1 v1) v1)) v2)) (node (node (node v0 v0) v0) (node (node (node (node (node v1 v1) v1) (node (node v1 v1) v1)) (node (node v1 v1) v1)) v2))) (node (node (node v0 v0) v0) (node (node (node (node (node v1 v1) v1) (node (node v1 v1) v1)) (node (node v1 v1) v1)) v2))) (node (node v0 (node (node (node (node (node v1 v1) v1) (node (node v1 v1) v1)) (node (node v1 v1) v1)) v2)) v3)) v2 := by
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

theorem ref86 (v0 v1 v2 v3 : Tr) : ¬ c2 (node (node (node (node (node (node v0 v0) v0) (node (node (node (node (node v1 v1) v1) (node (node v1 v1) v1)) (node (node v1 v1) v1)) v2)) (node (node (node v0 v0) v0) (node (node (node (node (node v1 v1) v1) (node (node v1 v1) v1)) (node (node v1 v1) v1)) v2))) (node (node (node v0 v0) v0) (node (node (node (node (node v1 v1) v1) (node (node v1 v1) v1)) (node (node v1 v1) v1)) v2))) (node (node v0 (node (node (node (node (node v1 v1) v1) (node (node v1 v1) v1)) (node (node v1 v1) v1)) v2)) v3)) v2 := by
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

theorem ref87 (v0 v1 v2 v3 : Tr) : ¬ c3 (node (node (node (node (node (node v0 v0) v0) (node (node (node (node (node v1 v1) v1) (node (node v1 v1) v1)) (node (node v1 v1) v1)) v2)) (node (node (node v0 v0) v0) (node (node (node (node (node v1 v1) v1) (node (node v1 v1) v1)) (node (node v1 v1) v1)) v2))) (node (node (node v0 v0) v0) (node (node (node (node (node v1 v1) v1) (node (node v1 v1) v1)) (node (node v1 v1) v1)) v2))) (node (node v0 (node (node (node (node (node v1 v1) v1) (node (node v1 v1) v1)) (node (node v1 v1) v1)) v2)) v3)) v2 := by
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

theorem ref88 (v0 v1 v2 v3 : Tr) : ¬ c4 (node (node (node (node (node (node v0 v0) v0) (node (node (node (node (node v1 v1) v1) (node (node v1 v1) v1)) (node (node v1 v1) v1)) v2)) (node (node (node v0 v0) v0) (node (node (node (node (node v1 v1) v1) (node (node v1 v1) v1)) (node (node v1 v1) v1)) v2))) (node (node (node v0 v0) v0) (node (node (node (node (node v1 v1) v1) (node (node v1 v1) v1)) (node (node v1 v1) v1)) v2))) (node (node v0 (node (node (node (node (node v1 v1) v1) (node (node v1 v1) v1)) (node (node v1 v1) v1)) v2)) v3)) v2 := by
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

theorem ref89 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node (node (node (node (node (node v0 v0) v0) (node (node (node (node (node (node v1 v1) v1) v2) (node (node (node v1 v1) v1) v2)) (node (node (node v1 v1) v1) v2)) v3)) (node (node (node v0 v0) v0) (node (node (node (node (node (node v1 v1) v1) v2) (node (node (node v1 v1) v1) v2)) (node (node (node v1 v1) v1) v2)) v3))) (node (node (node v0 v0) v0) (node (node (node (node (node (node v1 v1) v1) v2) (node (node (node v1 v1) v1) v2)) (node (node (node v1 v1) v1) v2)) v3))) (node (node v0 (node (node (node (node (node (node v1 v1) v1) v2) (node (node (node v1 v1) v1) v2)) (node (node (node v1 v1) v1) v2)) v3)) v4)) v3 := by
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

theorem ref90 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node (node (node (node (node (node v0 v0) v0) (node (node (node (node (node (node v1 v1) v1) v2) (node (node (node v1 v1) v1) v2)) (node (node (node v1 v1) v1) v2)) v3)) (node (node (node v0 v0) v0) (node (node (node (node (node (node v1 v1) v1) v2) (node (node (node v1 v1) v1) v2)) (node (node (node v1 v1) v1) v2)) v3))) (node (node (node v0 v0) v0) (node (node (node (node (node (node v1 v1) v1) v2) (node (node (node v1 v1) v1) v2)) (node (node (node v1 v1) v1) v2)) v3))) (node (node v0 (node (node (node (node (node (node v1 v1) v1) v2) (node (node (node v1 v1) v1) v2)) (node (node (node v1 v1) v1) v2)) v3)) v4)) v3 := by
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

theorem ref91 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node (node (node (node (node (node v0 v0) v0) (node (node (node (node (node (node v1 v1) v1) v2) (node (node (node v1 v1) v1) v2)) (node (node (node v1 v1) v1) v2)) v3)) (node (node (node v0 v0) v0) (node (node (node (node (node (node v1 v1) v1) v2) (node (node (node v1 v1) v1) v2)) (node (node (node v1 v1) v1) v2)) v3))) (node (node (node v0 v0) v0) (node (node (node (node (node (node v1 v1) v1) v2) (node (node (node v1 v1) v1) v2)) (node (node (node v1 v1) v1) v2)) v3))) (node (node v0 (node (node (node (node (node (node v1 v1) v1) v2) (node (node (node v1 v1) v1) v2)) (node (node (node v1 v1) v1) v2)) v3)) v4)) v3 := by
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

theorem ref92 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node (node (node (node (node (node v0 v0) v0) (node (node (node (node (node (node v1 v1) v1) v2) (node (node (node v1 v1) v1) v2)) (node (node (node v1 v1) v1) v2)) v3)) (node (node (node v0 v0) v0) (node (node (node (node (node (node v1 v1) v1) v2) (node (node (node v1 v1) v1) v2)) (node (node (node v1 v1) v1) v2)) v3))) (node (node (node v0 v0) v0) (node (node (node (node (node (node v1 v1) v1) v2) (node (node (node v1 v1) v1) v2)) (node (node (node v1 v1) v1) v2)) v3))) (node (node v0 (node (node (node (node (node (node v1 v1) v1) v2) (node (node (node v1 v1) v1) v2)) (node (node (node v1 v1) v1) v2)) v3)) v4)) v3 := by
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

theorem ref93 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 (node (node (node (node (node (node v0 v0) v0) (node (node (node (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3)) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3))) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3))) v4)) (node (node (node v0 v0) v0) (node (node (node (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3)) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3))) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3))) v4))) (node (node (node v0 v0) v0) (node (node (node (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3)) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3))) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3))) v4))) (node (node v0 (node (node (node (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3)) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3))) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3))) v4)) v5)) v4 := by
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

theorem ref94 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 (node (node (node (node (node (node v0 v0) v0) (node (node (node (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3)) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3))) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3))) v4)) (node (node (node v0 v0) v0) (node (node (node (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3)) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3))) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3))) v4))) (node (node (node v0 v0) v0) (node (node (node (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3)) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3))) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3))) v4))) (node (node v0 (node (node (node (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3)) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3))) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3))) v4)) v5)) v4 := by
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

theorem ref95 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c3 (node (node (node (node (node (node v0 v0) v0) (node (node (node (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3)) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3))) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3))) v4)) (node (node (node v0 v0) v0) (node (node (node (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3)) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3))) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3))) v4))) (node (node (node v0 v0) v0) (node (node (node (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3)) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3))) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3))) v4))) (node (node v0 (node (node (node (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3)) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3))) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3))) v4)) v5)) v4 := by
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

theorem ref96 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c4 (node (node (node (node (node (node v0 v0) v0) (node (node (node (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3)) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3))) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3))) v4)) (node (node (node v0 v0) v0) (node (node (node (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3)) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3))) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3))) v4))) (node (node (node v0 v0) v0) (node (node (node (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3)) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3))) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3))) v4))) (node (node v0 (node (node (node (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3)) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3))) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3))) v4)) v5)) v4 := by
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

theorem ref97 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) (node (node v0 v1) v2)) (node v1 v3) := by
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

theorem ref98 (v0 v1 v2 v3 : Tr) : ¬ c2 (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) (node (node v0 v1) v2)) (node v1 v3) := by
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

theorem ref99 (v0 v1 v2 : Tr) : ¬ c4 v0 (node (node (node v1 v1) v1) v2) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c4_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := (e4.1).symm
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := Tr.node.inj e6.1
  exact absurd (congrArg sz e7.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref100 (v0 v1 v2 : Tr) : ¬ c2 v0 (node v1 (node (node (node v2 v2) v2) v0)) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c2_elim h
  have e1 := (ea).symm
  subst e1
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.r _ _)))))

theorem ref101 (v0 v1 v2 : Tr) : ¬ c5 v0 (node v1 (node (node (node v2 v2) v2) v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c5_elim h
  have e1 := (ea).symm
  subst e1
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.r _ _)))))))))

theorem ref102 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) (node (node v0 v1) v2)) (node v1 (node v3 (node (node (node v0 v0) v0) v1))) := by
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

theorem ref103 (v0 v1 v2 v3 : Tr) : ¬ c2 (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) (node (node v0 v1) v2)) (node v1 (node v3 (node (node (node v0 v0) v0) v1))) := by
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

theorem ref104 (v0 : Tr) : ¬ c1 (node (node (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node v0 v0) v0) v0)) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node v0 v0) v0) v0))) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node v0 v0) v0) v0))) (node (node (node v0 v0) v0) v0)) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := e3.1
  subst e4
  have e5 := e1.2
  subst e5
  exact absurd (congrArg sz eb) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))))

theorem ref105 (v0 : Tr) : ¬ c2 (node (node (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node v0 v0) v0) v0)) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node v0 v0) v0) v0))) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node v0 v0) v0) v0))) (node (node (node v0 v0) v0) v0)) v0 := by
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

theorem ref106 (v0 : Tr) : ¬ c3 (node (node (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node v0 v0) v0) v0)) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node v0 v0) v0) v0))) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node v0 v0) v0) v0))) (node (node (node v0 v0) v0) v0)) v0 := by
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
  exact absurd (congrArg sz eb) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref107 (v0 : Tr) : ¬ c4 (node (node (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node v0 v0) v0) v0)) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node v0 v0) v0) v0))) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node v0 v0) v0) v0))) (node (node (node v0 v0) v0) v0)) v0 := by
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

theorem ref108 (v0 v1 : Tr) : ¬ c1 (node (node (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node v1 v1) v1) (node (node v1 v1) v1)) (node (node v1 v1) v1)) (node (node v0 v0) v0))) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node v1 v1) v1) (node (node v1 v1) v1)) (node (node v1 v1) v1)) (node (node v0 v0) v0)))) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node v1 v1) v1) (node (node v1 v1) v1)) (node (node v1 v1) v1)) (node (node v0 v0) v0)))) (node (node (node (node (node v1 v1) v1) (node (node v1 v1) v1)) (node (node v1 v1) v1)) (node (node v0 v0) v0))) (node (node v0 v0) v0) := by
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
  exact absurd (congrArg sz e7.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref109 (v0 v1 : Tr) : ¬ c2 (node (node (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node v1 v1) v1) (node (node v1 v1) v1)) (node (node v1 v1) v1)) (node (node v0 v0) v0))) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node v1 v1) v1) (node (node v1 v1) v1)) (node (node v1 v1) v1)) (node (node v0 v0) v0)))) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node v1 v1) v1) (node (node v1 v1) v1)) (node (node v1 v1) v1)) (node (node v0 v0) v0)))) (node (node (node (node (node v1 v1) v1) (node (node v1 v1) v1)) (node (node v1 v1) v1)) (node (node v0 v0) v0))) (node (node v0 v0) v0) := by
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

theorem ref110 (v0 v1 : Tr) : ¬ c3 (node (node (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node v1 v1) v1) (node (node v1 v1) v1)) (node (node v1 v1) v1)) (node (node v0 v0) v0))) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node v1 v1) v1) (node (node v1 v1) v1)) (node (node v1 v1) v1)) (node (node v0 v0) v0)))) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node v1 v1) v1) (node (node v1 v1) v1)) (node (node v1 v1) v1)) (node (node v0 v0) v0)))) (node (node (node (node (node v1 v1) v1) (node (node v1 v1) v1)) (node (node v1 v1) v1)) (node (node v0 v0) v0))) (node (node v0 v0) v0) := by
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
  have e10 := Tr.node.inj eb
  have e11 := Tr.node.inj e10.1
  have e12 := (e11.1).symm
  subst e12
  have e13 := Tr.node.inj e11.2
  have e14 := Tr.node.inj e13.1
  have e15 := Tr.node.inj e14.1
  have e16 := Tr.node.inj e15.1
  exact absurd (congrArg sz e16.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref111 (v0 v1 : Tr) : ¬ c4 (node (node (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node v1 v1) v1) (node (node v1 v1) v1)) (node (node v1 v1) v1)) (node (node v0 v0) v0))) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node v1 v1) v1) (node (node v1 v1) v1)) (node (node v1 v1) v1)) (node (node v0 v0) v0)))) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node v1 v1) v1) (node (node v1 v1) v1)) (node (node v1 v1) v1)) (node (node v0 v0) v0)))) (node (node (node (node (node v1 v1) v1) (node (node v1 v1) v1)) (node (node v1 v1) v1)) (node (node v0 v0) v0))) (node (node v0 v0) v0) := by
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

theorem ref112 (v0 v1 v2 : Tr) : ¬ c1 (node (node (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v1 v1) v1) (node v0 v0)) (node (node (node v1 v1) v1) (node v0 v0))) (node (node (node v1 v1) v1) (node v0 v0))) v2)) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v1 v1) v1) (node v0 v0)) (node (node (node v1 v1) v1) (node v0 v0))) (node (node (node v1 v1) v1) (node v0 v0))) v2))) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v1 v1) v1) (node v0 v0)) (node (node (node v1 v1) v1) (node v0 v0))) (node (node (node v1 v1) v1) (node v0 v0))) v2))) (node (node (node (node (node (node v1 v1) v1) (node v0 v0)) (node (node (node v1 v1) v1) (node v0 v0))) (node (node (node v1 v1) v1) (node v0 v0))) v2)) v2 := by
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

theorem ref113 (v0 v1 v2 : Tr) : ¬ c2 (node (node (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v1 v1) v1) (node v0 v0)) (node (node (node v1 v1) v1) (node v0 v0))) (node (node (node v1 v1) v1) (node v0 v0))) v2)) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v1 v1) v1) (node v0 v0)) (node (node (node v1 v1) v1) (node v0 v0))) (node (node (node v1 v1) v1) (node v0 v0))) v2))) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v1 v1) v1) (node v0 v0)) (node (node (node v1 v1) v1) (node v0 v0))) (node (node (node v1 v1) v1) (node v0 v0))) v2))) (node (node (node (node (node (node v1 v1) v1) (node v0 v0)) (node (node (node v1 v1) v1) (node v0 v0))) (node (node (node v1 v1) v1) (node v0 v0))) v2)) v2 := by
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

theorem ref114 (v0 v1 v2 : Tr) : ¬ c3 (node (node (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v1 v1) v1) (node v0 v0)) (node (node (node v1 v1) v1) (node v0 v0))) (node (node (node v1 v1) v1) (node v0 v0))) v2)) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v1 v1) v1) (node v0 v0)) (node (node (node v1 v1) v1) (node v0 v0))) (node (node (node v1 v1) v1) (node v0 v0))) v2))) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v1 v1) v1) (node v0 v0)) (node (node (node v1 v1) v1) (node v0 v0))) (node (node (node v1 v1) v1) (node v0 v0))) v2))) (node (node (node (node (node (node v1 v1) v1) (node v0 v0)) (node (node (node v1 v1) v1) (node v0 v0))) (node (node (node v1 v1) v1) (node v0 v0))) v2)) v2 := by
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

theorem ref115 (v0 v1 v2 : Tr) : ¬ c4 (node (node (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v1 v1) v1) (node v0 v0)) (node (node (node v1 v1) v1) (node v0 v0))) (node (node (node v1 v1) v1) (node v0 v0))) v2)) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v1 v1) v1) (node v0 v0)) (node (node (node v1 v1) v1) (node v0 v0))) (node (node (node v1 v1) v1) (node v0 v0))) v2))) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v1 v1) v1) (node v0 v0)) (node (node (node v1 v1) v1) (node v0 v0))) (node (node (node v1 v1) v1) (node v0 v0))) v2))) (node (node (node (node (node (node v1 v1) v1) (node v0 v0)) (node (node (node v1 v1) v1) (node v0 v0))) (node (node (node v1 v1) v1) (node v0 v0))) v2)) v2 := by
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

theorem ref116 (v0 v1 : Tr) (hv : NF (node (node (node (node (node v1 v1) v1) (node (node v1 v1) v1)) (node (node v1 v1) v1)) v0)) : ¬ c4 v0 (node (node v1 v1) v1) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c4_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := (e3.1).symm
  subst e4
  have e5 := e3.2
  subst e5
  have e6 := e2.2
  subst e6
  exact nf_c2 (nf_l hv) (c2_intro (node (node p1501 p1501) p1501) (node (node (node (node (node (node p1501 p1501) p1501) (node (node p1501 p1501) p1501)) (node (node p1501 p1501) p1501)) (node (node (node (node p1501 p1501) p1501) (node (node p1501 p1501) p1501)) (node (node p1501 p1501) p1501))) (node (node (node (node p1501 p1501) p1501) (node (node p1501 p1501) p1501)) (node (node p1501 p1501) p1501))))

theorem ref117 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) (node (node v0 v0) v0))) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) (node (node v0 v0) v0)))) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) (node (node v0 v0) v0)))) v3)) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) (node (node v0 v0) v0))) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) (node (node v0 v0) v0)))) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) (node (node v0 v0) v0)))) v3))) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) (node (node v0 v0) v0))) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) (node (node v0 v0) v0)))) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) (node (node v0 v0) v0)))) v3))) (node (node (node (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) (node (node v0 v0) v0))) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) (node (node v0 v0) v0)))) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) (node (node v0 v0) v0)))) v3)) v3 := by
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

theorem ref118 (v0 v1 v2 v3 : Tr) : ¬ c2 (node (node (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) (node (node v0 v0) v0))) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) (node (node v0 v0) v0)))) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) (node (node v0 v0) v0)))) v3)) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) (node (node v0 v0) v0))) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) (node (node v0 v0) v0)))) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) (node (node v0 v0) v0)))) v3))) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) (node (node v0 v0) v0))) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) (node (node v0 v0) v0)))) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) (node (node v0 v0) v0)))) v3))) (node (node (node (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) (node (node v0 v0) v0))) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) (node (node v0 v0) v0)))) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) (node (node v0 v0) v0)))) v3)) v3 := by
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

theorem ref119 (v0 v1 v2 v3 : Tr) : ¬ c3 (node (node (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) (node (node v0 v0) v0))) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) (node (node v0 v0) v0)))) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) (node (node v0 v0) v0)))) v3)) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) (node (node v0 v0) v0))) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) (node (node v0 v0) v0)))) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) (node (node v0 v0) v0)))) v3))) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) (node (node v0 v0) v0))) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) (node (node v0 v0) v0)))) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) (node (node v0 v0) v0)))) v3))) (node (node (node (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) (node (node v0 v0) v0))) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) (node (node v0 v0) v0)))) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) (node (node v0 v0) v0)))) v3)) v3 := by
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

theorem ref120 (v0 v1 v2 v3 : Tr) : ¬ c4 (node (node (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) (node (node v0 v0) v0))) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) (node (node v0 v0) v0)))) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) (node (node v0 v0) v0)))) v3)) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) (node (node v0 v0) v0))) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) (node (node v0 v0) v0)))) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) (node (node v0 v0) v0)))) v3))) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) (node (node v0 v0) v0))) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) (node (node v0 v0) v0)))) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) (node (node v0 v0) v0)))) v3))) (node (node (node (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) (node (node v0 v0) v0))) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) (node (node v0 v0) v0)))) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) (node (node v0 v0) v0)))) v3)) v3 := by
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

theorem ref121 (v0 v1 : Tr) : ¬ c1 (node (node (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) v1) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) v1)) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) v1)) v1) (node v1 (node (node v0 v0) v0)) := by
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

theorem ref122 (v0 v1 : Tr) : ¬ c2 (node (node (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) v1) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) v1)) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) v1)) v1) (node v1 (node (node v0 v0) v0)) := by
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

theorem ref123 (v0 : Tr) : ¬ c1 (node (node (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node (node v0 v0) v0) (node (node v0 v0) v0))) (node (node (node v0 v0) v0) (node (node v0 v0) v0))) (node (node v0 v0) v0))) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node (node v0 v0) v0) (node (node v0 v0) v0))) (node (node (node v0 v0) v0) (node (node v0 v0) v0))) (node (node v0 v0) v0)))) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node (node v0 v0) v0) (node (node v0 v0) v0))) (node (node (node v0 v0) v0) (node (node v0 v0) v0))) (node (node v0 v0) v0)))) (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node (node v0 v0) v0) (node (node v0 v0) v0))) (node (node (node v0 v0) v0) (node (node v0 v0) v0))) (node (node v0 v0) v0))) (node (node v0 v0) v0) := by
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
  exact absurd (congrArg sz e7.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref124 (v0 : Tr) : ¬ c2 (node (node (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node (node v0 v0) v0) (node (node v0 v0) v0))) (node (node (node v0 v0) v0) (node (node v0 v0) v0))) (node (node v0 v0) v0))) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node (node v0 v0) v0) (node (node v0 v0) v0))) (node (node (node v0 v0) v0) (node (node v0 v0) v0))) (node (node v0 v0) v0)))) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node (node v0 v0) v0) (node (node v0 v0) v0))) (node (node (node v0 v0) v0) (node (node v0 v0) v0))) (node (node v0 v0) v0)))) (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node (node v0 v0) v0) (node (node v0 v0) v0))) (node (node (node v0 v0) v0) (node (node v0 v0) v0))) (node (node v0 v0) v0))) (node (node v0 v0) v0) := by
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

theorem ref125 (v0 : Tr) : ¬ c3 (node (node (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node (node v0 v0) v0) (node (node v0 v0) v0))) (node (node (node v0 v0) v0) (node (node v0 v0) v0))) (node (node v0 v0) v0))) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node (node v0 v0) v0) (node (node v0 v0) v0))) (node (node (node v0 v0) v0) (node (node v0 v0) v0))) (node (node v0 v0) v0)))) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node (node v0 v0) v0) (node (node v0 v0) v0))) (node (node (node v0 v0) v0) (node (node v0 v0) v0))) (node (node v0 v0) v0)))) (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node (node v0 v0) v0) (node (node v0 v0) v0))) (node (node (node v0 v0) v0) (node (node v0 v0) v0))) (node (node v0 v0) v0))) (node (node v0 v0) v0) := by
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
  have e10 := Tr.node.inj eb
  have e11 := Tr.node.inj e10.1
  exact absurd (congrArg sz e11.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref126 (v0 : Tr) : ¬ c4 (node (node (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node (node v0 v0) v0) (node (node v0 v0) v0))) (node (node (node v0 v0) v0) (node (node v0 v0) v0))) (node (node v0 v0) v0))) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node (node v0 v0) v0) (node (node v0 v0) v0))) (node (node (node v0 v0) v0) (node (node v0 v0) v0))) (node (node v0 v0) v0)))) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node (node v0 v0) v0) (node (node v0 v0) v0))) (node (node (node v0 v0) v0) (node (node v0 v0) v0))) (node (node v0 v0) v0)))) (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node (node v0 v0) v0) (node (node v0 v0) v0))) (node (node (node v0 v0) v0) (node (node v0 v0) v0))) (node (node v0 v0) v0))) (node (node v0 v0) v0) := by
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

theorem ref127 (v0 v1 : Tr) : ¬ c2 v0 (node (node (node (node (node v1 v1) v1) (node (node v1 v1) v1)) (node (node v1 v1) v1)) v0) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c2_elim h
  have e1 := (ea).symm
  subst e1
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.r _ _))))

theorem ref128 (v0 v1 v2 : Tr) : ¬ c1 (node (node (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v1 v1) v1) (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0))) (node (node (node v1 v1) v1) (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)))) (node (node (node v1 v1) v1) (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)))) v2)) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v1 v1) v1) (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0))) (node (node (node v1 v1) v1) (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)))) (node (node (node v1 v1) v1) (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)))) v2))) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v1 v1) v1) (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0))) (node (node (node v1 v1) v1) (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)))) (node (node (node v1 v1) v1) (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)))) v2))) (node (node (node (node (node (node v1 v1) v1) (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0))) (node (node (node v1 v1) v1) (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)))) (node (node (node v1 v1) v1) (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)))) v2)) v2 := by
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

theorem ref129 (v0 v1 v2 : Tr) : ¬ c2 (node (node (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v1 v1) v1) (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0))) (node (node (node v1 v1) v1) (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)))) (node (node (node v1 v1) v1) (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)))) v2)) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v1 v1) v1) (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0))) (node (node (node v1 v1) v1) (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)))) (node (node (node v1 v1) v1) (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)))) v2))) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v1 v1) v1) (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0))) (node (node (node v1 v1) v1) (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)))) (node (node (node v1 v1) v1) (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)))) v2))) (node (node (node (node (node (node v1 v1) v1) (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0))) (node (node (node v1 v1) v1) (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)))) (node (node (node v1 v1) v1) (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)))) v2)) v2 := by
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

theorem ref130 (v0 v1 v2 : Tr) : ¬ c3 (node (node (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v1 v1) v1) (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0))) (node (node (node v1 v1) v1) (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)))) (node (node (node v1 v1) v1) (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)))) v2)) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v1 v1) v1) (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0))) (node (node (node v1 v1) v1) (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)))) (node (node (node v1 v1) v1) (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)))) v2))) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v1 v1) v1) (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0))) (node (node (node v1 v1) v1) (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)))) (node (node (node v1 v1) v1) (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)))) v2))) (node (node (node (node (node (node v1 v1) v1) (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0))) (node (node (node v1 v1) v1) (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)))) (node (node (node v1 v1) v1) (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)))) v2)) v2 := by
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

theorem ref131 (v0 v1 v2 : Tr) : ¬ c4 (node (node (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v1 v1) v1) (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0))) (node (node (node v1 v1) v1) (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)))) (node (node (node v1 v1) v1) (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)))) v2)) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v1 v1) v1) (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0))) (node (node (node v1 v1) v1) (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)))) (node (node (node v1 v1) v1) (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)))) v2))) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v1 v1) v1) (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0))) (node (node (node v1 v1) v1) (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)))) (node (node (node v1 v1) v1) (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)))) v2))) (node (node (node (node (node (node v1 v1) v1) (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0))) (node (node (node v1 v1) v1) (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)))) (node (node (node v1 v1) v1) (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)))) v2)) v2 := by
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

theorem ref132 (v0 v1 : Tr) : ¬ c4 v0 (node (node (node (node (node v1 v1) v1) (node (node v1 v1) v1)) (node (node v1 v1) v1)) v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c4_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := (e6.1).symm
  subst e7
  exact absurd (congrArg sz e6.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref133 (v0 v1 : Tr) : ¬ c5 v0 (node (node (node (node (node v1 v1) v1) (node (node v1 v1) v1)) (node (node v1 v1) v1)) v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c5_elim h
  have e1 := (ea).symm
  subst e1
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.r _ _))))))))

theorem ref134 (v0 v1 : Tr) : ¬ c1 (node (node (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) v1) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) v1)) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) v1)) v1) (node v1 (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) v1)) := by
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

theorem ref135 (v0 v1 : Tr) : ¬ c2 (node (node (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) v1) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) v1)) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) v1)) v1) (node v1 (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) v1)) := by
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

theorem ref136 (v0 v1 v2 : Tr) : ¬ c1 (node (node (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node v1 v1) v1) v2)) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node v1 v1) v1) v2))) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node v1 v1) v1) v2))) (node (node (node v1 v1) v1) v2)) v2 := by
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

theorem ref137 (v0 v1 v2 : Tr) : ¬ c2 (node (node (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node v1 v1) v1) v2)) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node v1 v1) v1) v2))) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node v1 v1) v1) v2))) (node (node (node v1 v1) v1) v2)) v2 := by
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

theorem ref138 (v0 v1 v2 : Tr) : ¬ c3 (node (node (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node v1 v1) v1) v2)) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node v1 v1) v1) v2))) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node v1 v1) v1) v2))) (node (node (node v1 v1) v1) v2)) v2 := by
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

theorem ref139 (v0 v1 v2 : Tr) : ¬ c4 (node (node (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node v1 v1) v1) v2)) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node v1 v1) v1) v2))) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node v1 v1) v1) v2))) (node (node (node v1 v1) v1) v2)) v2 := by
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

theorem ref140 (v0 v1 v2 : Tr) : ¬ c1 (node (node (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node v1 v1) v1) (node (node v1 v1) v1)) (node (node v1 v1) v1)) v2)) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node v1 v1) v1) (node (node v1 v1) v1)) (node (node v1 v1) v1)) v2))) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node v1 v1) v1) (node (node v1 v1) v1)) (node (node v1 v1) v1)) v2))) (node (node (node (node (node v1 v1) v1) (node (node v1 v1) v1)) (node (node v1 v1) v1)) v2)) v2 := by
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

theorem ref141 (v0 v1 v2 : Tr) : ¬ c2 (node (node (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node v1 v1) v1) (node (node v1 v1) v1)) (node (node v1 v1) v1)) v2)) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node v1 v1) v1) (node (node v1 v1) v1)) (node (node v1 v1) v1)) v2))) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node v1 v1) v1) (node (node v1 v1) v1)) (node (node v1 v1) v1)) v2))) (node (node (node (node (node v1 v1) v1) (node (node v1 v1) v1)) (node (node v1 v1) v1)) v2)) v2 := by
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

theorem ref142 (v0 v1 v2 : Tr) : ¬ c3 (node (node (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node v1 v1) v1) (node (node v1 v1) v1)) (node (node v1 v1) v1)) v2)) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node v1 v1) v1) (node (node v1 v1) v1)) (node (node v1 v1) v1)) v2))) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node v1 v1) v1) (node (node v1 v1) v1)) (node (node v1 v1) v1)) v2))) (node (node (node (node (node v1 v1) v1) (node (node v1 v1) v1)) (node (node v1 v1) v1)) v2)) v2 := by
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

theorem ref143 (v0 v1 v2 : Tr) : ¬ c4 (node (node (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node v1 v1) v1) (node (node v1 v1) v1)) (node (node v1 v1) v1)) v2)) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node v1 v1) v1) (node (node v1 v1) v1)) (node (node v1 v1) v1)) v2))) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node v1 v1) v1) (node (node v1 v1) v1)) (node (node v1 v1) v1)) v2))) (node (node (node (node (node v1 v1) v1) (node (node v1 v1) v1)) (node (node v1 v1) v1)) v2)) v2 := by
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

theorem ref144 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v1 v1) v1) v2) (node (node (node v1 v1) v1) v2)) (node (node (node v1 v1) v1) v2)) v3)) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v1 v1) v1) v2) (node (node (node v1 v1) v1) v2)) (node (node (node v1 v1) v1) v2)) v3))) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v1 v1) v1) v2) (node (node (node v1 v1) v1) v2)) (node (node (node v1 v1) v1) v2)) v3))) (node (node (node (node (node (node v1 v1) v1) v2) (node (node (node v1 v1) v1) v2)) (node (node (node v1 v1) v1) v2)) v3)) v3 := by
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

theorem ref145 (v0 v1 v2 v3 : Tr) : ¬ c2 (node (node (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v1 v1) v1) v2) (node (node (node v1 v1) v1) v2)) (node (node (node v1 v1) v1) v2)) v3)) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v1 v1) v1) v2) (node (node (node v1 v1) v1) v2)) (node (node (node v1 v1) v1) v2)) v3))) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v1 v1) v1) v2) (node (node (node v1 v1) v1) v2)) (node (node (node v1 v1) v1) v2)) v3))) (node (node (node (node (node (node v1 v1) v1) v2) (node (node (node v1 v1) v1) v2)) (node (node (node v1 v1) v1) v2)) v3)) v3 := by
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

theorem ref146 (v0 v1 v2 v3 : Tr) : ¬ c3 (node (node (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v1 v1) v1) v2) (node (node (node v1 v1) v1) v2)) (node (node (node v1 v1) v1) v2)) v3)) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v1 v1) v1) v2) (node (node (node v1 v1) v1) v2)) (node (node (node v1 v1) v1) v2)) v3))) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v1 v1) v1) v2) (node (node (node v1 v1) v1) v2)) (node (node (node v1 v1) v1) v2)) v3))) (node (node (node (node (node (node v1 v1) v1) v2) (node (node (node v1 v1) v1) v2)) (node (node (node v1 v1) v1) v2)) v3)) v3 := by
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

theorem ref147 (v0 v1 v2 v3 : Tr) : ¬ c4 (node (node (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v1 v1) v1) v2) (node (node (node v1 v1) v1) v2)) (node (node (node v1 v1) v1) v2)) v3)) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v1 v1) v1) v2) (node (node (node v1 v1) v1) v2)) (node (node (node v1 v1) v1) v2)) v3))) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v1 v1) v1) v2) (node (node (node v1 v1) v1) v2)) (node (node (node v1 v1) v1) v2)) v3))) (node (node (node (node (node (node v1 v1) v1) v2) (node (node (node v1 v1) v1) v2)) (node (node (node v1 v1) v1) v2)) v3)) v3 := by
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

theorem ref148 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node (node (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3)) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3))) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3))) v4)) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3)) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3))) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3))) v4))) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3)) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3))) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3))) v4))) (node (node (node (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3)) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3))) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3))) v4)) v4 := by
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

theorem ref149 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node (node (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3)) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3))) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3))) v4)) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3)) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3))) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3))) v4))) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3)) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3))) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3))) v4))) (node (node (node (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3)) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3))) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3))) v4)) v4 := by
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

theorem ref150 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node (node (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3)) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3))) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3))) v4)) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3)) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3))) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3))) v4))) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3)) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3))) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3))) v4))) (node (node (node (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3)) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3))) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3))) v4)) v4 := by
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

theorem ref151 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node (node (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3)) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3))) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3))) v4)) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3)) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3))) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3))) v4))) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3)) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3))) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3))) v4))) (node (node (node (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3)) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3))) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3))) v4)) v4 := by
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

theorem ref152 (v0 v1 v2 : Tr) : ¬ c1 (node (node (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) v1) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) v1)) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) v1)) v1) (node v1 v2) := by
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

theorem ref153 (v0 v1 v2 : Tr) : ¬ c2 (node (node (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) v1) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) v1)) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) v1)) v1) (node v1 v2) := by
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

theorem ref154 (v0 v1 v2 : Tr) : ¬ c4 v0 (node (node (node (node (node v1 v1) v1) (node (node v1 v1) v1)) (node (node v1 v1) v1)) v2) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c4_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := (e6.1).symm
  subst e7
  exact absurd (congrArg sz e6.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref155 (v0 v1 v2 : Tr) : ¬ c2 v0 (node v1 (node (node (node (node (node v2 v2) v2) (node (node v2 v2) v2)) (node (node v2 v2) v2)) v0)) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c2_elim h
  have e1 := (ea).symm
  subst e1
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.r _ _)))))

theorem ref156 (v0 v1 v2 : Tr) : ¬ c5 v0 (node v1 (node (node (node (node (node v2 v2) v2) (node (node v2 v2) v2)) (node (node v2 v2) v2)) v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c5_elim h
  have e1 := (ea).symm
  subst e1
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.r _ _)))))))))

theorem ref157 (v0 v1 v2 : Tr) : ¬ c1 (node (node (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) v1) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) v1)) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) v1)) v1) (node v1 (node v2 (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) v1))) := by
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

theorem ref158 (v0 v1 v2 : Tr) : ¬ c2 (node (node (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) v1) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) v1)) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) v1)) v1) (node v1 (node v2 (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) v1))) := by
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

theorem ref159 (v0 v1 v2 : Tr) : ¬ c1 (node (node (node (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) (node (node (node (node v0 v0) (node v0 v0)) (node v0 v0)) v0)) (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) (node (node (node (node v0 v0) (node v0 v0)) (node v0 v0)) v0))) (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) (node (node (node (node v0 v0) (node v0 v0)) (node v0 v0)) v0))) (node v1 v2)) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := e3.1
  subst e4
  have e5 := e1.2
  subst e5
  exact absurd (congrArg sz eb) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))))

theorem ref160 (v0 v1 v2 : Tr) : ¬ c2 (node (node (node (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) (node (node (node (node v0 v0) (node v0 v0)) (node v0 v0)) v0)) (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) (node (node (node (node v0 v0) (node v0 v0)) (node v0 v0)) v0))) (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) (node (node (node (node v0 v0) (node v0 v0)) (node v0 v0)) v0))) (node v1 v2)) v0 := by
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

theorem ref161 (v0 v1 v2 : Tr) : ¬ c3 (node (node (node (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) (node (node (node (node v0 v0) (node v0 v0)) (node v0 v0)) v0)) (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) (node (node (node (node v0 v0) (node v0 v0)) (node v0 v0)) v0))) (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) (node (node (node (node v0 v0) (node v0 v0)) (node v0 v0)) v0))) (node v1 v2)) v0 := by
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
  exact absurd (congrArg sz eb) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref162 (v0 v1 v2 : Tr) : ¬ c4 (node (node (node (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) (node (node (node (node v0 v0) (node v0 v0)) (node v0 v0)) v0)) (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) (node (node (node (node v0 v0) (node v0 v0)) (node v0 v0)) v0))) (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) (node (node (node (node v0 v0) (node v0 v0)) (node v0 v0)) v0))) (node v1 v2)) v0 := by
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

theorem ref163 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node (node (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) (node (node (node (node (node v2 v2) v2) (node (node v2 v2) v2)) (node (node v2 v2) v2)) (node (node (node v0 v0) v0) v1))) (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) (node (node (node (node (node v2 v2) v2) (node (node v2 v2) v2)) (node (node v2 v2) v2)) (node (node (node v0 v0) v0) v1)))) (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) (node (node (node (node (node v2 v2) v2) (node (node v2 v2) v2)) (node (node v2 v2) v2)) (node (node (node v0 v0) v0) v1)))) (node v1 v3)) (node (node (node v0 v0) v0) v1) := by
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
  exact absurd (congrArg sz e8.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref164 (v0 v1 v2 v3 : Tr) : ¬ c2 (node (node (node (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) (node (node (node (node (node v2 v2) v2) (node (node v2 v2) v2)) (node (node v2 v2) v2)) (node (node (node v0 v0) v0) v1))) (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) (node (node (node (node (node v2 v2) v2) (node (node v2 v2) v2)) (node (node v2 v2) v2)) (node (node (node v0 v0) v0) v1)))) (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) (node (node (node (node (node v2 v2) v2) (node (node v2 v2) v2)) (node (node v2 v2) v2)) (node (node (node v0 v0) v0) v1)))) (node v1 v3)) (node (node (node v0 v0) v0) v1) := by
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

theorem ref165 (v0 v1 v2 v3 : Tr) : ¬ c3 (node (node (node (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) (node (node (node (node (node v2 v2) v2) (node (node v2 v2) v2)) (node (node v2 v2) v2)) (node (node (node v0 v0) v0) v1))) (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) (node (node (node (node (node v2 v2) v2) (node (node v2 v2) v2)) (node (node v2 v2) v2)) (node (node (node v0 v0) v0) v1)))) (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) (node (node (node (node (node v2 v2) v2) (node (node v2 v2) v2)) (node (node v2 v2) v2)) (node (node (node v0 v0) v0) v1)))) (node v1 v3)) (node (node (node v0 v0) v0) v1) := by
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
  have e10 := Tr.node.inj eb
  have e11 := Tr.node.inj e10.1
  have e12 := Tr.node.inj e11.1
  have e13 := (e12.1).symm
  subst e13
  have e14 := Tr.node.inj e12.2
  have e15 := Tr.node.inj e14.1
  exact absurd (congrArg sz e15.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref166 (v0 v1 v2 v3 : Tr) : ¬ c4 (node (node (node (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) (node (node (node (node (node v2 v2) v2) (node (node v2 v2) v2)) (node (node v2 v2) v2)) (node (node (node v0 v0) v0) v1))) (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) (node (node (node (node (node v2 v2) v2) (node (node v2 v2) v2)) (node (node v2 v2) v2)) (node (node (node v0 v0) v0) v1)))) (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) (node (node (node (node (node v2 v2) v2) (node (node v2 v2) v2)) (node (node v2 v2) v2)) (node (node (node v0 v0) v0) v1)))) (node v1 v3)) (node (node (node v0 v0) v0) v1) := by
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

theorem ref167 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node (node (node (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) (node (node (node (node (node (node v2 v2) v2) (node (node v0 v0) v0)) (node (node (node v2 v2) v2) (node (node v0 v0) v0))) (node (node (node v2 v2) v2) (node (node v0 v0) v0))) v3)) (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) (node (node (node (node (node (node v2 v2) v2) (node (node v0 v0) v0)) (node (node (node v2 v2) v2) (node (node v0 v0) v0))) (node (node (node v2 v2) v2) (node (node v0 v0) v0))) v3))) (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) (node (node (node (node (node (node v2 v2) v2) (node (node v0 v0) v0)) (node (node (node v2 v2) v2) (node (node v0 v0) v0))) (node (node (node v2 v2) v2) (node (node v0 v0) v0))) v3))) (node v1 v4)) v3 := by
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

theorem ref168 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node (node (node (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) (node (node (node (node (node (node v2 v2) v2) (node (node v0 v0) v0)) (node (node (node v2 v2) v2) (node (node v0 v0) v0))) (node (node (node v2 v2) v2) (node (node v0 v0) v0))) v3)) (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) (node (node (node (node (node (node v2 v2) v2) (node (node v0 v0) v0)) (node (node (node v2 v2) v2) (node (node v0 v0) v0))) (node (node (node v2 v2) v2) (node (node v0 v0) v0))) v3))) (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) (node (node (node (node (node (node v2 v2) v2) (node (node v0 v0) v0)) (node (node (node v2 v2) v2) (node (node v0 v0) v0))) (node (node (node v2 v2) v2) (node (node v0 v0) v0))) v3))) (node v1 v4)) v3 := by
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

theorem ref169 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node (node (node (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) (node (node (node (node (node (node v2 v2) v2) (node (node v0 v0) v0)) (node (node (node v2 v2) v2) (node (node v0 v0) v0))) (node (node (node v2 v2) v2) (node (node v0 v0) v0))) v3)) (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) (node (node (node (node (node (node v2 v2) v2) (node (node v0 v0) v0)) (node (node (node v2 v2) v2) (node (node v0 v0) v0))) (node (node (node v2 v2) v2) (node (node v0 v0) v0))) v3))) (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) (node (node (node (node (node (node v2 v2) v2) (node (node v0 v0) v0)) (node (node (node v2 v2) v2) (node (node v0 v0) v0))) (node (node (node v2 v2) v2) (node (node v0 v0) v0))) v3))) (node v1 v4)) v3 := by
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

theorem ref170 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node (node (node (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) (node (node (node (node (node (node v2 v2) v2) (node (node v0 v0) v0)) (node (node (node v2 v2) v2) (node (node v0 v0) v0))) (node (node (node v2 v2) v2) (node (node v0 v0) v0))) v3)) (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) (node (node (node (node (node (node v2 v2) v2) (node (node v0 v0) v0)) (node (node (node v2 v2) v2) (node (node v0 v0) v0))) (node (node (node v2 v2) v2) (node (node v0 v0) v0))) v3))) (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) (node (node (node (node (node (node v2 v2) v2) (node (node v0 v0) v0)) (node (node (node v2 v2) v2) (node (node v0 v0) v0))) (node (node (node v2 v2) v2) (node (node v0 v0) v0))) v3))) (node v1 v4)) v3 := by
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

theorem ref171 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 (node (node (node (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) (node (node (node (node (node (node v2 v2) v2) (node (node (node v3 v3) v3) (node (node (node v0 v0) v0) v1))) (node (node (node v2 v2) v2) (node (node (node v3 v3) v3) (node (node (node v0 v0) v0) v1)))) (node (node (node v2 v2) v2) (node (node (node v3 v3) v3) (node (node (node v0 v0) v0) v1)))) v4)) (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) (node (node (node (node (node (node v2 v2) v2) (node (node (node v3 v3) v3) (node (node (node v0 v0) v0) v1))) (node (node (node v2 v2) v2) (node (node (node v3 v3) v3) (node (node (node v0 v0) v0) v1)))) (node (node (node v2 v2) v2) (node (node (node v3 v3) v3) (node (node (node v0 v0) v0) v1)))) v4))) (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) (node (node (node (node (node (node v2 v2) v2) (node (node (node v3 v3) v3) (node (node (node v0 v0) v0) v1))) (node (node (node v2 v2) v2) (node (node (node v3 v3) v3) (node (node (node v0 v0) v0) v1)))) (node (node (node v2 v2) v2) (node (node (node v3 v3) v3) (node (node (node v0 v0) v0) v1)))) v4))) (node v1 v5)) v4 := by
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

theorem ref172 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 (node (node (node (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) (node (node (node (node (node (node v2 v2) v2) (node (node (node v3 v3) v3) (node (node (node v0 v0) v0) v1))) (node (node (node v2 v2) v2) (node (node (node v3 v3) v3) (node (node (node v0 v0) v0) v1)))) (node (node (node v2 v2) v2) (node (node (node v3 v3) v3) (node (node (node v0 v0) v0) v1)))) v4)) (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) (node (node (node (node (node (node v2 v2) v2) (node (node (node v3 v3) v3) (node (node (node v0 v0) v0) v1))) (node (node (node v2 v2) v2) (node (node (node v3 v3) v3) (node (node (node v0 v0) v0) v1)))) (node (node (node v2 v2) v2) (node (node (node v3 v3) v3) (node (node (node v0 v0) v0) v1)))) v4))) (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) (node (node (node (node (node (node v2 v2) v2) (node (node (node v3 v3) v3) (node (node (node v0 v0) v0) v1))) (node (node (node v2 v2) v2) (node (node (node v3 v3) v3) (node (node (node v0 v0) v0) v1)))) (node (node (node v2 v2) v2) (node (node (node v3 v3) v3) (node (node (node v0 v0) v0) v1)))) v4))) (node v1 v5)) v4 := by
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

theorem ref173 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c3 (node (node (node (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) (node (node (node (node (node (node v2 v2) v2) (node (node (node v3 v3) v3) (node (node (node v0 v0) v0) v1))) (node (node (node v2 v2) v2) (node (node (node v3 v3) v3) (node (node (node v0 v0) v0) v1)))) (node (node (node v2 v2) v2) (node (node (node v3 v3) v3) (node (node (node v0 v0) v0) v1)))) v4)) (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) (node (node (node (node (node (node v2 v2) v2) (node (node (node v3 v3) v3) (node (node (node v0 v0) v0) v1))) (node (node (node v2 v2) v2) (node (node (node v3 v3) v3) (node (node (node v0 v0) v0) v1)))) (node (node (node v2 v2) v2) (node (node (node v3 v3) v3) (node (node (node v0 v0) v0) v1)))) v4))) (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) (node (node (node (node (node (node v2 v2) v2) (node (node (node v3 v3) v3) (node (node (node v0 v0) v0) v1))) (node (node (node v2 v2) v2) (node (node (node v3 v3) v3) (node (node (node v0 v0) v0) v1)))) (node (node (node v2 v2) v2) (node (node (node v3 v3) v3) (node (node (node v0 v0) v0) v1)))) v4))) (node v1 v5)) v4 := by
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

theorem ref174 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c4 (node (node (node (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) (node (node (node (node (node (node v2 v2) v2) (node (node (node v3 v3) v3) (node (node (node v0 v0) v0) v1))) (node (node (node v2 v2) v2) (node (node (node v3 v3) v3) (node (node (node v0 v0) v0) v1)))) (node (node (node v2 v2) v2) (node (node (node v3 v3) v3) (node (node (node v0 v0) v0) v1)))) v4)) (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) (node (node (node (node (node (node v2 v2) v2) (node (node (node v3 v3) v3) (node (node (node v0 v0) v0) v1))) (node (node (node v2 v2) v2) (node (node (node v3 v3) v3) (node (node (node v0 v0) v0) v1)))) (node (node (node v2 v2) v2) (node (node (node v3 v3) v3) (node (node (node v0 v0) v0) v1)))) v4))) (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) (node (node (node (node (node (node v2 v2) v2) (node (node (node v3 v3) v3) (node (node (node v0 v0) v0) v1))) (node (node (node v2 v2) v2) (node (node (node v3 v3) v3) (node (node (node v0 v0) v0) v1)))) (node (node (node v2 v2) v2) (node (node (node v3 v3) v3) (node (node (node v0 v0) v0) v1)))) v4))) (node v1 v5)) v4 := by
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

theorem ref175 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node (node (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) v2) (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) v2)) (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) v2)) (node v1 v3)) (node v2 (node (node (node v0 v0) v0) v1)) := by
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

theorem ref176 (v0 v1 v2 v3 : Tr) : ¬ c2 (node (node (node (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) v2) (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) v2)) (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) v2)) (node v1 v3)) (node v2 (node (node (node v0 v0) v0) v1)) := by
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

theorem ref177 (v0 v1 v2 : Tr) : ¬ c1 (node (node (node (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) (node (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1))) (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1))) (node (node (node v0 v0) v0) v1))) (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) (node (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1))) (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1))) (node (node (node v0 v0) v0) v1)))) (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) (node (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1))) (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1))) (node (node (node v0 v0) v0) v1)))) (node v1 v2)) (node (node (node v0 v0) v0) v1) := by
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
  exact absurd (congrArg sz e8.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref178 (v0 v1 v2 : Tr) : ¬ c2 (node (node (node (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) (node (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1))) (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1))) (node (node (node v0 v0) v0) v1))) (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) (node (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1))) (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1))) (node (node (node v0 v0) v0) v1)))) (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) (node (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1))) (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1))) (node (node (node v0 v0) v0) v1)))) (node v1 v2)) (node (node (node v0 v0) v0) v1) := by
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

theorem ref179 (v0 v1 v2 : Tr) : ¬ c3 (node (node (node (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) (node (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1))) (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1))) (node (node (node v0 v0) v0) v1))) (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) (node (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1))) (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1))) (node (node (node v0 v0) v0) v1)))) (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) (node (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1))) (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1))) (node (node (node v0 v0) v0) v1)))) (node v1 v2)) (node (node (node v0 v0) v0) v1) := by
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
  have e10 := Tr.node.inj eb
  have e11 := Tr.node.inj e10.1
  have e12 := Tr.node.inj e11.1
  exact absurd (congrArg sz e12.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref180 (v0 v1 v2 : Tr) : ¬ c4 (node (node (node (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) (node (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1))) (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1))) (node (node (node v0 v0) v0) v1))) (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) (node (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1))) (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1))) (node (node (node v0 v0) v0) v1)))) (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) (node (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1))) (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1))) (node (node (node v0 v0) v0) v1)))) (node v1 v2)) (node (node (node v0 v0) v0) v1) := by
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

theorem ref181 (v0 v1 v2 : Tr) : ¬ c2 v0 (node (node (node (node (node (node v1 v1) v1) v2) (node (node (node v1 v1) v1) v2)) (node (node (node v1 v1) v1) v2)) v0) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c2_elim h
  have e1 := (ea).symm
  subst e1
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.r _ _))))

theorem ref182 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node (node (node (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) (node (node (node (node (node (node v2 v2) v2) (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1))) (node (node (node v2 v2) v2) (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)))) (node (node (node v2 v2) v2) (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)))) v3)) (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) (node (node (node (node (node (node v2 v2) v2) (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1))) (node (node (node v2 v2) v2) (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)))) (node (node (node v2 v2) v2) (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)))) v3))) (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) (node (node (node (node (node (node v2 v2) v2) (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1))) (node (node (node v2 v2) v2) (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)))) (node (node (node v2 v2) v2) (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)))) v3))) (node v1 v4)) v3 := by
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

theorem ref183 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node (node (node (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) (node (node (node (node (node (node v2 v2) v2) (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1))) (node (node (node v2 v2) v2) (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)))) (node (node (node v2 v2) v2) (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)))) v3)) (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) (node (node (node (node (node (node v2 v2) v2) (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1))) (node (node (node v2 v2) v2) (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)))) (node (node (node v2 v2) v2) (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)))) v3))) (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) (node (node (node (node (node (node v2 v2) v2) (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1))) (node (node (node v2 v2) v2) (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)))) (node (node (node v2 v2) v2) (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)))) v3))) (node v1 v4)) v3 := by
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

theorem ref184 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node (node (node (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) (node (node (node (node (node (node v2 v2) v2) (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1))) (node (node (node v2 v2) v2) (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)))) (node (node (node v2 v2) v2) (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)))) v3)) (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) (node (node (node (node (node (node v2 v2) v2) (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1))) (node (node (node v2 v2) v2) (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)))) (node (node (node v2 v2) v2) (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)))) v3))) (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) (node (node (node (node (node (node v2 v2) v2) (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1))) (node (node (node v2 v2) v2) (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)))) (node (node (node v2 v2) v2) (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)))) v3))) (node v1 v4)) v3 := by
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

theorem ref185 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node (node (node (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) (node (node (node (node (node (node v2 v2) v2) (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1))) (node (node (node v2 v2) v2) (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)))) (node (node (node v2 v2) v2) (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)))) v3)) (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) (node (node (node (node (node (node v2 v2) v2) (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1))) (node (node (node v2 v2) v2) (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)))) (node (node (node v2 v2) v2) (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)))) v3))) (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) (node (node (node (node (node (node v2 v2) v2) (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1))) (node (node (node v2 v2) v2) (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)))) (node (node (node v2 v2) v2) (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)))) v3))) (node v1 v4)) v3 := by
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

theorem ref186 (v0 v1 v2 : Tr) : ¬ c4 v0 (node (node (node (node (node (node v1 v1) v1) v2) (node (node (node v1 v1) v1) v2)) (node (node (node v1 v1) v1) v2)) v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c4_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := Tr.node.inj e6.1
  have e8 := e7.1
  subst e8
  have e9 := (e5.2).symm
  subst e9
  have e10 := Tr.node.inj e4.2
  have e11 := Tr.node.inj e10.1
  exact absurd (congrArg sz e11.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref187 (v0 v1 v2 : Tr) : ¬ c5 v0 (node (node (node (node (node (node v1 v1) v1) v2) (node (node (node v1 v1) v1) v2)) (node (node (node v1 v1) v1) v2)) v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c5_elim h
  have e1 := (ea).symm
  subst e1
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.r _ _))))))))

theorem ref188 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node (node (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) v2) (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) v2)) (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) v2)) (node v1 v3)) (node v2 (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) v2)) := by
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

theorem ref189 (v0 v1 v2 v3 : Tr) : ¬ c2 (node (node (node (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) v2) (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) v2)) (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) v2)) (node v1 v3)) (node v2 (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) v2)) := by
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

theorem ref190 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node (node (node (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) (node (node (node v2 v2) v2) v3)) (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) (node (node (node v2 v2) v2) v3))) (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) (node (node (node v2 v2) v2) v3))) (node v1 v4)) v3 := by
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

theorem ref191 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node (node (node (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) (node (node (node v2 v2) v2) v3)) (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) (node (node (node v2 v2) v2) v3))) (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) (node (node (node v2 v2) v2) v3))) (node v1 v4)) v3 := by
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

theorem ref192 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node (node (node (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) (node (node (node v2 v2) v2) v3)) (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) (node (node (node v2 v2) v2) v3))) (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) (node (node (node v2 v2) v2) v3))) (node v1 v4)) v3 := by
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

theorem ref193 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node (node (node (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) (node (node (node v2 v2) v2) v3)) (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) (node (node (node v2 v2) v2) v3))) (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) (node (node (node v2 v2) v2) v3))) (node v1 v4)) v3 := by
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

theorem ref194 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node (node (node (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) (node (node (node (node (node v2 v2) v2) (node (node v2 v2) v2)) (node (node v2 v2) v2)) v3)) (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) (node (node (node (node (node v2 v2) v2) (node (node v2 v2) v2)) (node (node v2 v2) v2)) v3))) (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) (node (node (node (node (node v2 v2) v2) (node (node v2 v2) v2)) (node (node v2 v2) v2)) v3))) (node v1 v4)) v3 := by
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

theorem ref195 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node (node (node (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) (node (node (node (node (node v2 v2) v2) (node (node v2 v2) v2)) (node (node v2 v2) v2)) v3)) (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) (node (node (node (node (node v2 v2) v2) (node (node v2 v2) v2)) (node (node v2 v2) v2)) v3))) (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) (node (node (node (node (node v2 v2) v2) (node (node v2 v2) v2)) (node (node v2 v2) v2)) v3))) (node v1 v4)) v3 := by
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

theorem ref196 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node (node (node (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) (node (node (node (node (node v2 v2) v2) (node (node v2 v2) v2)) (node (node v2 v2) v2)) v3)) (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) (node (node (node (node (node v2 v2) v2) (node (node v2 v2) v2)) (node (node v2 v2) v2)) v3))) (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) (node (node (node (node (node v2 v2) v2) (node (node v2 v2) v2)) (node (node v2 v2) v2)) v3))) (node v1 v4)) v3 := by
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

theorem ref197 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node (node (node (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) (node (node (node (node (node v2 v2) v2) (node (node v2 v2) v2)) (node (node v2 v2) v2)) v3)) (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) (node (node (node (node (node v2 v2) v2) (node (node v2 v2) v2)) (node (node v2 v2) v2)) v3))) (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) (node (node (node (node (node v2 v2) v2) (node (node v2 v2) v2)) (node (node v2 v2) v2)) v3))) (node v1 v4)) v3 := by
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

theorem ref198 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 (node (node (node (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) (node (node (node (node (node (node v2 v2) v2) v3) (node (node (node v2 v2) v2) v3)) (node (node (node v2 v2) v2) v3)) v4)) (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) (node (node (node (node (node (node v2 v2) v2) v3) (node (node (node v2 v2) v2) v3)) (node (node (node v2 v2) v2) v3)) v4))) (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) (node (node (node (node (node (node v2 v2) v2) v3) (node (node (node v2 v2) v2) v3)) (node (node (node v2 v2) v2) v3)) v4))) (node v1 v5)) v4 := by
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

theorem ref199 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 (node (node (node (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) (node (node (node (node (node (node v2 v2) v2) v3) (node (node (node v2 v2) v2) v3)) (node (node (node v2 v2) v2) v3)) v4)) (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) (node (node (node (node (node (node v2 v2) v2) v3) (node (node (node v2 v2) v2) v3)) (node (node (node v2 v2) v2) v3)) v4))) (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) (node (node (node (node (node (node v2 v2) v2) v3) (node (node (node v2 v2) v2) v3)) (node (node (node v2 v2) v2) v3)) v4))) (node v1 v5)) v4 := by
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

theorem ref200 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c3 (node (node (node (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) (node (node (node (node (node (node v2 v2) v2) v3) (node (node (node v2 v2) v2) v3)) (node (node (node v2 v2) v2) v3)) v4)) (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) (node (node (node (node (node (node v2 v2) v2) v3) (node (node (node v2 v2) v2) v3)) (node (node (node v2 v2) v2) v3)) v4))) (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) (node (node (node (node (node (node v2 v2) v2) v3) (node (node (node v2 v2) v2) v3)) (node (node (node v2 v2) v2) v3)) v4))) (node v1 v5)) v4 := by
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

theorem ref201 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c4 (node (node (node (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) (node (node (node (node (node (node v2 v2) v2) v3) (node (node (node v2 v2) v2) v3)) (node (node (node v2 v2) v2) v3)) v4)) (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) (node (node (node (node (node (node v2 v2) v2) v3) (node (node (node v2 v2) v2) v3)) (node (node (node v2 v2) v2) v3)) v4))) (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) (node (node (node (node (node (node v2 v2) v2) v3) (node (node (node v2 v2) v2) v3)) (node (node (node v2 v2) v2) v3)) v4))) (node v1 v5)) v4 := by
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

theorem ref202 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c1 (node (node (node (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) (node (node (node (node (node (node v2 v2) v2) (node (node (node v3 v3) v3) v4)) (node (node (node v2 v2) v2) (node (node (node v3 v3) v3) v4))) (node (node (node v2 v2) v2) (node (node (node v3 v3) v3) v4))) v5)) (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) (node (node (node (node (node (node v2 v2) v2) (node (node (node v3 v3) v3) v4)) (node (node (node v2 v2) v2) (node (node (node v3 v3) v3) v4))) (node (node (node v2 v2) v2) (node (node (node v3 v3) v3) v4))) v5))) (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) (node (node (node (node (node (node v2 v2) v2) (node (node (node v3 v3) v3) v4)) (node (node (node v2 v2) v2) (node (node (node v3 v3) v3) v4))) (node (node (node v2 v2) v2) (node (node (node v3 v3) v3) v4))) v5))) (node v1 v6)) v5 := by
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

theorem ref203 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c2 (node (node (node (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) (node (node (node (node (node (node v2 v2) v2) (node (node (node v3 v3) v3) v4)) (node (node (node v2 v2) v2) (node (node (node v3 v3) v3) v4))) (node (node (node v2 v2) v2) (node (node (node v3 v3) v3) v4))) v5)) (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) (node (node (node (node (node (node v2 v2) v2) (node (node (node v3 v3) v3) v4)) (node (node (node v2 v2) v2) (node (node (node v3 v3) v3) v4))) (node (node (node v2 v2) v2) (node (node (node v3 v3) v3) v4))) v5))) (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) (node (node (node (node (node (node v2 v2) v2) (node (node (node v3 v3) v3) v4)) (node (node (node v2 v2) v2) (node (node (node v3 v3) v3) v4))) (node (node (node v2 v2) v2) (node (node (node v3 v3) v3) v4))) v5))) (node v1 v6)) v5 := by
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

theorem ref204 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c3 (node (node (node (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) (node (node (node (node (node (node v2 v2) v2) (node (node (node v3 v3) v3) v4)) (node (node (node v2 v2) v2) (node (node (node v3 v3) v3) v4))) (node (node (node v2 v2) v2) (node (node (node v3 v3) v3) v4))) v5)) (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) (node (node (node (node (node (node v2 v2) v2) (node (node (node v3 v3) v3) v4)) (node (node (node v2 v2) v2) (node (node (node v3 v3) v3) v4))) (node (node (node v2 v2) v2) (node (node (node v3 v3) v3) v4))) v5))) (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) (node (node (node (node (node (node v2 v2) v2) (node (node (node v3 v3) v3) v4)) (node (node (node v2 v2) v2) (node (node (node v3 v3) v3) v4))) (node (node (node v2 v2) v2) (node (node (node v3 v3) v3) v4))) v5))) (node v1 v6)) v5 := by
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

theorem ref205 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c4 (node (node (node (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) (node (node (node (node (node (node v2 v2) v2) (node (node (node v3 v3) v3) v4)) (node (node (node v2 v2) v2) (node (node (node v3 v3) v3) v4))) (node (node (node v2 v2) v2) (node (node (node v3 v3) v3) v4))) v5)) (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) (node (node (node (node (node (node v2 v2) v2) (node (node (node v3 v3) v3) v4)) (node (node (node v2 v2) v2) (node (node (node v3 v3) v3) v4))) (node (node (node v2 v2) v2) (node (node (node v3 v3) v3) v4))) v5))) (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) (node (node (node (node (node (node v2 v2) v2) (node (node (node v3 v3) v3) v4)) (node (node (node v2 v2) v2) (node (node (node v3 v3) v3) v4))) (node (node (node v2 v2) v2) (node (node (node v3 v3) v3) v4))) v5))) (node v1 v6)) v5 := by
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

theorem ref206 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node (node (node (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) v2) (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) v2)) (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) v2)) (node v1 v3)) (node v2 v4) := by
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

theorem ref207 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node (node (node (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) v2) (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) v2)) (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) v2)) (node v1 v3)) (node v2 v4) := by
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

theorem ref208 (v0 v1 v2 v3 : Tr) : ¬ c4 v0 (node (node (node (node (node (node v1 v1) v1) v2) (node (node (node v1 v1) v1) v2)) (node (node (node v1 v1) v1) v2)) v3) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c4_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := Tr.node.inj e6.1
  have e8 := e7.1
  subst e8
  have e9 := (e5.2).symm
  subst e9
  have e10 := Tr.node.inj e4.2
  have e11 := Tr.node.inj e10.1
  exact absurd (congrArg sz e11.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref209 (v0 v1 v2 v3 : Tr) : ¬ c2 v0 (node v1 (node (node (node (node (node (node v2 v2) v2) v3) (node (node (node v2 v2) v2) v3)) (node (node (node v2 v2) v2) v3)) v0)) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c2_elim h
  have e1 := (ea).symm
  subst e1
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.r _ _)))))

theorem ref210 (v0 v1 v2 v3 : Tr) : ¬ c5 v0 (node v1 (node (node (node (node (node (node v2 v2) v2) v3) (node (node (node v2 v2) v2) v3)) (node (node (node v2 v2) v2) v3)) v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c5_elim h
  have e1 := (ea).symm
  subst e1
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.r _ _)))))))))

theorem ref211 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node (node (node (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) v2) (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) v2)) (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) v2)) (node v1 v3)) (node v2 (node v4 (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) v2))) := by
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

theorem ref212 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node (node (node (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) v2) (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) v2)) (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) v2)) (node v1 v3)) (node v2 (node v4 (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) v2))) := by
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

theorem ref213 (v0 v1 : Tr) : ¬ c1 (node (node (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node v0 v0) v0) v0)) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node v0 v0) v0) v0))) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node v0 v0) v0) v0))) (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node v0 v0) v0) v0)) v1)) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := e3.1
  subst e4
  have e5 := e1.2
  subst e5
  exact absurd (congrArg sz eb) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))))

theorem ref214 (v0 v1 : Tr) : ¬ c2 (node (node (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node v0 v0) v0) v0)) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node v0 v0) v0) v0))) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node v0 v0) v0) v0))) (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node v0 v0) v0) v0)) v1)) v0 := by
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

theorem ref215 (v0 v1 : Tr) : ¬ c3 (node (node (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node v0 v0) v0) v0)) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node v0 v0) v0) v0))) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node v0 v0) v0) v0))) (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node v0 v0) v0) v0)) v1)) v0 := by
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
  exact absurd (congrArg sz eb) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref216 (v0 v1 : Tr) : ¬ c4 (node (node (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node v0 v0) v0) v0)) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node v0 v0) v0) v0))) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node v0 v0) v0) v0))) (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node v0 v0) v0) v0)) v1)) v0 := by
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

theorem ref217 (v0 v1 v2 : Tr) : ¬ c1 (node (node (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node v1 v1) v1) (node (node v1 v1) v1)) (node (node v1 v1) v1)) (node (node v0 v0) v0))) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node v1 v1) v1) (node (node v1 v1) v1)) (node (node v1 v1) v1)) (node (node v0 v0) v0)))) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node v1 v1) v1) (node (node v1 v1) v1)) (node (node v1 v1) v1)) (node (node v0 v0) v0)))) (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node v1 v1) v1) (node (node v1 v1) v1)) (node (node v1 v1) v1)) (node (node v0 v0) v0))) v2)) (node (node v0 v0) v0) := by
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
  exact absurd (congrArg sz e7.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref218 (v0 v1 v2 : Tr) : ¬ c2 (node (node (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node v1 v1) v1) (node (node v1 v1) v1)) (node (node v1 v1) v1)) (node (node v0 v0) v0))) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node v1 v1) v1) (node (node v1 v1) v1)) (node (node v1 v1) v1)) (node (node v0 v0) v0)))) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node v1 v1) v1) (node (node v1 v1) v1)) (node (node v1 v1) v1)) (node (node v0 v0) v0)))) (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node v1 v1) v1) (node (node v1 v1) v1)) (node (node v1 v1) v1)) (node (node v0 v0) v0))) v2)) (node (node v0 v0) v0) := by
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

theorem ref219 (v0 v1 v2 : Tr) : ¬ c3 (node (node (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node v1 v1) v1) (node (node v1 v1) v1)) (node (node v1 v1) v1)) (node (node v0 v0) v0))) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node v1 v1) v1) (node (node v1 v1) v1)) (node (node v1 v1) v1)) (node (node v0 v0) v0)))) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node v1 v1) v1) (node (node v1 v1) v1)) (node (node v1 v1) v1)) (node (node v0 v0) v0)))) (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node v1 v1) v1) (node (node v1 v1) v1)) (node (node v1 v1) v1)) (node (node v0 v0) v0))) v2)) (node (node v0 v0) v0) := by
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
  have e10 := Tr.node.inj eb
  have e11 := Tr.node.inj e10.1
  have e12 := (e11.1).symm
  subst e12
  have e13 := Tr.node.inj e11.2
  have e14 := Tr.node.inj e13.1
  have e15 := Tr.node.inj e14.1
  have e16 := Tr.node.inj e15.1
  exact absurd (congrArg sz e16.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref220 (v0 v1 v2 : Tr) : ¬ c4 (node (node (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node v1 v1) v1) (node (node v1 v1) v1)) (node (node v1 v1) v1)) (node (node v0 v0) v0))) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node v1 v1) v1) (node (node v1 v1) v1)) (node (node v1 v1) v1)) (node (node v0 v0) v0)))) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node v1 v1) v1) (node (node v1 v1) v1)) (node (node v1 v1) v1)) (node (node v0 v0) v0)))) (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node v1 v1) v1) (node (node v1 v1) v1)) (node (node v1 v1) v1)) (node (node v0 v0) v0))) v2)) (node (node v0 v0) v0) := by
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

theorem ref221 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v1 v1) v1) (node v0 v0)) (node (node (node v1 v1) v1) (node v0 v0))) (node (node (node v1 v1) v1) (node v0 v0))) v2)) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v1 v1) v1) (node v0 v0)) (node (node (node v1 v1) v1) (node v0 v0))) (node (node (node v1 v1) v1) (node v0 v0))) v2))) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v1 v1) v1) (node v0 v0)) (node (node (node v1 v1) v1) (node v0 v0))) (node (node (node v1 v1) v1) (node v0 v0))) v2))) (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v1 v1) v1) (node v0 v0)) (node (node (node v1 v1) v1) (node v0 v0))) (node (node (node v1 v1) v1) (node v0 v0))) v2)) v3)) v2 := by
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

theorem ref222 (v0 v1 v2 v3 : Tr) : ¬ c2 (node (node (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v1 v1) v1) (node v0 v0)) (node (node (node v1 v1) v1) (node v0 v0))) (node (node (node v1 v1) v1) (node v0 v0))) v2)) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v1 v1) v1) (node v0 v0)) (node (node (node v1 v1) v1) (node v0 v0))) (node (node (node v1 v1) v1) (node v0 v0))) v2))) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v1 v1) v1) (node v0 v0)) (node (node (node v1 v1) v1) (node v0 v0))) (node (node (node v1 v1) v1) (node v0 v0))) v2))) (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v1 v1) v1) (node v0 v0)) (node (node (node v1 v1) v1) (node v0 v0))) (node (node (node v1 v1) v1) (node v0 v0))) v2)) v3)) v2 := by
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

theorem ref223 (v0 v1 v2 v3 : Tr) : ¬ c3 (node (node (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v1 v1) v1) (node v0 v0)) (node (node (node v1 v1) v1) (node v0 v0))) (node (node (node v1 v1) v1) (node v0 v0))) v2)) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v1 v1) v1) (node v0 v0)) (node (node (node v1 v1) v1) (node v0 v0))) (node (node (node v1 v1) v1) (node v0 v0))) v2))) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v1 v1) v1) (node v0 v0)) (node (node (node v1 v1) v1) (node v0 v0))) (node (node (node v1 v1) v1) (node v0 v0))) v2))) (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v1 v1) v1) (node v0 v0)) (node (node (node v1 v1) v1) (node v0 v0))) (node (node (node v1 v1) v1) (node v0 v0))) v2)) v3)) v2 := by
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

theorem ref224 (v0 v1 v2 v3 : Tr) : ¬ c4 (node (node (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v1 v1) v1) (node v0 v0)) (node (node (node v1 v1) v1) (node v0 v0))) (node (node (node v1 v1) v1) (node v0 v0))) v2)) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v1 v1) v1) (node v0 v0)) (node (node (node v1 v1) v1) (node v0 v0))) (node (node (node v1 v1) v1) (node v0 v0))) v2))) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v1 v1) v1) (node v0 v0)) (node (node (node v1 v1) v1) (node v0 v0))) (node (node (node v1 v1) v1) (node v0 v0))) v2))) (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v1 v1) v1) (node v0 v0)) (node (node (node v1 v1) v1) (node v0 v0))) (node (node (node v1 v1) v1) (node v0 v0))) v2)) v3)) v2 := by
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

theorem ref225 (v0 v1 v2 : Tr) (hv : NF (node (node (node (node (node (node v1 v1) v1) (node (node v1 v1) v1)) (node (node v1 v1) v1)) v0) v2)) : ¬ c4 v0 (node (node v1 v1) v1) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c4_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := (e3.1).symm
  subst e4
  have e5 := e3.2
  subst e5
  have e6 := e2.2
  subst e6
  exact nf_c2 (nf_l (nf_l hv)) (c2_intro (node (node p1501 p1501) p1501) (node (node (node (node (node (node p1501 p1501) p1501) (node (node p1501 p1501) p1501)) (node (node p1501 p1501) p1501)) (node (node (node (node p1501 p1501) p1501) (node (node p1501 p1501) p1501)) (node (node p1501 p1501) p1501))) (node (node (node (node p1501 p1501) p1501) (node (node p1501 p1501) p1501)) (node (node p1501 p1501) p1501))))

theorem ref226 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node (node (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) (node (node v0 v0) v0))) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) (node (node v0 v0) v0)))) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) (node (node v0 v0) v0)))) v3)) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) (node (node v0 v0) v0))) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) (node (node v0 v0) v0)))) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) (node (node v0 v0) v0)))) v3))) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) (node (node v0 v0) v0))) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) (node (node v0 v0) v0)))) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) (node (node v0 v0) v0)))) v3))) (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) (node (node v0 v0) v0))) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) (node (node v0 v0) v0)))) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) (node (node v0 v0) v0)))) v3)) v4)) v3 := by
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

theorem ref227 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node (node (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) (node (node v0 v0) v0))) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) (node (node v0 v0) v0)))) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) (node (node v0 v0) v0)))) v3)) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) (node (node v0 v0) v0))) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) (node (node v0 v0) v0)))) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) (node (node v0 v0) v0)))) v3))) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) (node (node v0 v0) v0))) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) (node (node v0 v0) v0)))) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) (node (node v0 v0) v0)))) v3))) (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) (node (node v0 v0) v0))) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) (node (node v0 v0) v0)))) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) (node (node v0 v0) v0)))) v3)) v4)) v3 := by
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

theorem ref228 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node (node (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) (node (node v0 v0) v0))) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) (node (node v0 v0) v0)))) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) (node (node v0 v0) v0)))) v3)) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) (node (node v0 v0) v0))) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) (node (node v0 v0) v0)))) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) (node (node v0 v0) v0)))) v3))) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) (node (node v0 v0) v0))) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) (node (node v0 v0) v0)))) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) (node (node v0 v0) v0)))) v3))) (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) (node (node v0 v0) v0))) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) (node (node v0 v0) v0)))) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) (node (node v0 v0) v0)))) v3)) v4)) v3 := by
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

theorem ref229 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node (node (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) (node (node v0 v0) v0))) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) (node (node v0 v0) v0)))) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) (node (node v0 v0) v0)))) v3)) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) (node (node v0 v0) v0))) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) (node (node v0 v0) v0)))) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) (node (node v0 v0) v0)))) v3))) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) (node (node v0 v0) v0))) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) (node (node v0 v0) v0)))) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) (node (node v0 v0) v0)))) v3))) (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) (node (node v0 v0) v0))) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) (node (node v0 v0) v0)))) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) (node (node v0 v0) v0)))) v3)) v4)) v3 := by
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

theorem ref230 (v0 v1 v2 : Tr) : ¬ c1 (node (node (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) v1) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) v1)) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) v1)) (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) v1) v2)) (node v1 (node (node v0 v0) v0)) := by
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

theorem ref231 (v0 v1 v2 : Tr) : ¬ c2 (node (node (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) v1) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) v1)) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) v1)) (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) v1) v2)) (node v1 (node (node v0 v0) v0)) := by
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

theorem ref232 (v0 v1 : Tr) : ¬ c1 (node (node (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node (node v0 v0) v0) (node (node v0 v0) v0))) (node (node (node v0 v0) v0) (node (node v0 v0) v0))) (node (node v0 v0) v0))) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node (node v0 v0) v0) (node (node v0 v0) v0))) (node (node (node v0 v0) v0) (node (node v0 v0) v0))) (node (node v0 v0) v0)))) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node (node v0 v0) v0) (node (node v0 v0) v0))) (node (node (node v0 v0) v0) (node (node v0 v0) v0))) (node (node v0 v0) v0)))) (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node (node v0 v0) v0) (node (node v0 v0) v0))) (node (node (node v0 v0) v0) (node (node v0 v0) v0))) (node (node v0 v0) v0))) v1)) (node (node v0 v0) v0) := by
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
  exact absurd (congrArg sz e7.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref233 (v0 v1 : Tr) : ¬ c2 (node (node (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node (node v0 v0) v0) (node (node v0 v0) v0))) (node (node (node v0 v0) v0) (node (node v0 v0) v0))) (node (node v0 v0) v0))) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node (node v0 v0) v0) (node (node v0 v0) v0))) (node (node (node v0 v0) v0) (node (node v0 v0) v0))) (node (node v0 v0) v0)))) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node (node v0 v0) v0) (node (node v0 v0) v0))) (node (node (node v0 v0) v0) (node (node v0 v0) v0))) (node (node v0 v0) v0)))) (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node (node v0 v0) v0) (node (node v0 v0) v0))) (node (node (node v0 v0) v0) (node (node v0 v0) v0))) (node (node v0 v0) v0))) v1)) (node (node v0 v0) v0) := by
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

theorem ref234 (v0 v1 : Tr) : ¬ c3 (node (node (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node (node v0 v0) v0) (node (node v0 v0) v0))) (node (node (node v0 v0) v0) (node (node v0 v0) v0))) (node (node v0 v0) v0))) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node (node v0 v0) v0) (node (node v0 v0) v0))) (node (node (node v0 v0) v0) (node (node v0 v0) v0))) (node (node v0 v0) v0)))) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node (node v0 v0) v0) (node (node v0 v0) v0))) (node (node (node v0 v0) v0) (node (node v0 v0) v0))) (node (node v0 v0) v0)))) (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node (node v0 v0) v0) (node (node v0 v0) v0))) (node (node (node v0 v0) v0) (node (node v0 v0) v0))) (node (node v0 v0) v0))) v1)) (node (node v0 v0) v0) := by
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
  have e10 := Tr.node.inj eb
  have e11 := Tr.node.inj e10.1
  exact absurd (congrArg sz e11.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref235 (v0 v1 : Tr) : ¬ c4 (node (node (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node (node v0 v0) v0) (node (node v0 v0) v0))) (node (node (node v0 v0) v0) (node (node v0 v0) v0))) (node (node v0 v0) v0))) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node (node v0 v0) v0) (node (node v0 v0) v0))) (node (node (node v0 v0) v0) (node (node v0 v0) v0))) (node (node v0 v0) v0)))) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node (node v0 v0) v0) (node (node v0 v0) v0))) (node (node (node v0 v0) v0) (node (node v0 v0) v0))) (node (node v0 v0) v0)))) (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node (node v0 v0) v0) (node (node v0 v0) v0))) (node (node (node v0 v0) v0) (node (node v0 v0) v0))) (node (node v0 v0) v0))) v1)) (node (node v0 v0) v0) := by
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

theorem ref236 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v1 v1) v1) (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0))) (node (node (node v1 v1) v1) (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)))) (node (node (node v1 v1) v1) (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)))) v2)) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v1 v1) v1) (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0))) (node (node (node v1 v1) v1) (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)))) (node (node (node v1 v1) v1) (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)))) v2))) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v1 v1) v1) (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0))) (node (node (node v1 v1) v1) (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)))) (node (node (node v1 v1) v1) (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)))) v2))) (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v1 v1) v1) (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0))) (node (node (node v1 v1) v1) (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)))) (node (node (node v1 v1) v1) (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)))) v2)) v3)) v2 := by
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

theorem ref237 (v0 v1 v2 v3 : Tr) : ¬ c2 (node (node (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v1 v1) v1) (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0))) (node (node (node v1 v1) v1) (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)))) (node (node (node v1 v1) v1) (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)))) v2)) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v1 v1) v1) (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0))) (node (node (node v1 v1) v1) (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)))) (node (node (node v1 v1) v1) (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)))) v2))) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v1 v1) v1) (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0))) (node (node (node v1 v1) v1) (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)))) (node (node (node v1 v1) v1) (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)))) v2))) (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v1 v1) v1) (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0))) (node (node (node v1 v1) v1) (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)))) (node (node (node v1 v1) v1) (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)))) v2)) v3)) v2 := by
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

theorem ref238 (v0 v1 v2 v3 : Tr) : ¬ c3 (node (node (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v1 v1) v1) (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0))) (node (node (node v1 v1) v1) (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)))) (node (node (node v1 v1) v1) (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)))) v2)) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v1 v1) v1) (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0))) (node (node (node v1 v1) v1) (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)))) (node (node (node v1 v1) v1) (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)))) v2))) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v1 v1) v1) (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0))) (node (node (node v1 v1) v1) (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)))) (node (node (node v1 v1) v1) (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)))) v2))) (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v1 v1) v1) (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0))) (node (node (node v1 v1) v1) (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)))) (node (node (node v1 v1) v1) (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)))) v2)) v3)) v2 := by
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

theorem ref239 (v0 v1 v2 v3 : Tr) : ¬ c4 (node (node (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v1 v1) v1) (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0))) (node (node (node v1 v1) v1) (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)))) (node (node (node v1 v1) v1) (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)))) v2)) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v1 v1) v1) (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0))) (node (node (node v1 v1) v1) (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)))) (node (node (node v1 v1) v1) (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)))) v2))) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v1 v1) v1) (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0))) (node (node (node v1 v1) v1) (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)))) (node (node (node v1 v1) v1) (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)))) v2))) (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v1 v1) v1) (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0))) (node (node (node v1 v1) v1) (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)))) (node (node (node v1 v1) v1) (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)))) v2)) v3)) v2 := by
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

theorem ref240 (v0 v1 v2 : Tr) : ¬ c1 (node (node (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) v1) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) v1)) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) v1)) (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) v1) v2)) (node v1 (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) v1)) := by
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

theorem ref241 (v0 v1 v2 : Tr) : ¬ c2 (node (node (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) v1) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) v1)) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) v1)) (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) v1) v2)) (node v1 (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) v1)) := by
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

theorem ref242 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node v1 v1) v1) v2)) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node v1 v1) v1) v2))) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node v1 v1) v1) v2))) (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node v1 v1) v1) v2)) v3)) v2 := by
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

theorem ref243 (v0 v1 v2 v3 : Tr) : ¬ c2 (node (node (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node v1 v1) v1) v2)) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node v1 v1) v1) v2))) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node v1 v1) v1) v2))) (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node v1 v1) v1) v2)) v3)) v2 := by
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

theorem ref244 (v0 v1 v2 v3 : Tr) : ¬ c3 (node (node (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node v1 v1) v1) v2)) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node v1 v1) v1) v2))) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node v1 v1) v1) v2))) (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node v1 v1) v1) v2)) v3)) v2 := by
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

theorem ref245 (v0 v1 v2 v3 : Tr) : ¬ c4 (node (node (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node v1 v1) v1) v2)) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node v1 v1) v1) v2))) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node v1 v1) v1) v2))) (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node v1 v1) v1) v2)) v3)) v2 := by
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

theorem ref246 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node v1 v1) v1) (node (node v1 v1) v1)) (node (node v1 v1) v1)) v2)) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node v1 v1) v1) (node (node v1 v1) v1)) (node (node v1 v1) v1)) v2))) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node v1 v1) v1) (node (node v1 v1) v1)) (node (node v1 v1) v1)) v2))) (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node v1 v1) v1) (node (node v1 v1) v1)) (node (node v1 v1) v1)) v2)) v3)) v2 := by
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

theorem ref247 (v0 v1 v2 v3 : Tr) : ¬ c2 (node (node (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node v1 v1) v1) (node (node v1 v1) v1)) (node (node v1 v1) v1)) v2)) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node v1 v1) v1) (node (node v1 v1) v1)) (node (node v1 v1) v1)) v2))) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node v1 v1) v1) (node (node v1 v1) v1)) (node (node v1 v1) v1)) v2))) (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node v1 v1) v1) (node (node v1 v1) v1)) (node (node v1 v1) v1)) v2)) v3)) v2 := by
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

theorem ref248 (v0 v1 v2 v3 : Tr) : ¬ c3 (node (node (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node v1 v1) v1) (node (node v1 v1) v1)) (node (node v1 v1) v1)) v2)) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node v1 v1) v1) (node (node v1 v1) v1)) (node (node v1 v1) v1)) v2))) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node v1 v1) v1) (node (node v1 v1) v1)) (node (node v1 v1) v1)) v2))) (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node v1 v1) v1) (node (node v1 v1) v1)) (node (node v1 v1) v1)) v2)) v3)) v2 := by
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

theorem ref249 (v0 v1 v2 v3 : Tr) : ¬ c4 (node (node (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node v1 v1) v1) (node (node v1 v1) v1)) (node (node v1 v1) v1)) v2)) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node v1 v1) v1) (node (node v1 v1) v1)) (node (node v1 v1) v1)) v2))) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node v1 v1) v1) (node (node v1 v1) v1)) (node (node v1 v1) v1)) v2))) (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node v1 v1) v1) (node (node v1 v1) v1)) (node (node v1 v1) v1)) v2)) v3)) v2 := by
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

theorem ref250 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node (node (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v1 v1) v1) v2) (node (node (node v1 v1) v1) v2)) (node (node (node v1 v1) v1) v2)) v3)) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v1 v1) v1) v2) (node (node (node v1 v1) v1) v2)) (node (node (node v1 v1) v1) v2)) v3))) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v1 v1) v1) v2) (node (node (node v1 v1) v1) v2)) (node (node (node v1 v1) v1) v2)) v3))) (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v1 v1) v1) v2) (node (node (node v1 v1) v1) v2)) (node (node (node v1 v1) v1) v2)) v3)) v4)) v3 := by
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

theorem ref251 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node (node (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v1 v1) v1) v2) (node (node (node v1 v1) v1) v2)) (node (node (node v1 v1) v1) v2)) v3)) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v1 v1) v1) v2) (node (node (node v1 v1) v1) v2)) (node (node (node v1 v1) v1) v2)) v3))) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v1 v1) v1) v2) (node (node (node v1 v1) v1) v2)) (node (node (node v1 v1) v1) v2)) v3))) (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v1 v1) v1) v2) (node (node (node v1 v1) v1) v2)) (node (node (node v1 v1) v1) v2)) v3)) v4)) v3 := by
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

theorem ref252 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node (node (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v1 v1) v1) v2) (node (node (node v1 v1) v1) v2)) (node (node (node v1 v1) v1) v2)) v3)) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v1 v1) v1) v2) (node (node (node v1 v1) v1) v2)) (node (node (node v1 v1) v1) v2)) v3))) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v1 v1) v1) v2) (node (node (node v1 v1) v1) v2)) (node (node (node v1 v1) v1) v2)) v3))) (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v1 v1) v1) v2) (node (node (node v1 v1) v1) v2)) (node (node (node v1 v1) v1) v2)) v3)) v4)) v3 := by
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

theorem ref253 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node (node (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v1 v1) v1) v2) (node (node (node v1 v1) v1) v2)) (node (node (node v1 v1) v1) v2)) v3)) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v1 v1) v1) v2) (node (node (node v1 v1) v1) v2)) (node (node (node v1 v1) v1) v2)) v3))) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v1 v1) v1) v2) (node (node (node v1 v1) v1) v2)) (node (node (node v1 v1) v1) v2)) v3))) (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v1 v1) v1) v2) (node (node (node v1 v1) v1) v2)) (node (node (node v1 v1) v1) v2)) v3)) v4)) v3 := by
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

theorem ref254 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 (node (node (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3)) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3))) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3))) v4)) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3)) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3))) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3))) v4))) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3)) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3))) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3))) v4))) (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3)) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3))) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3))) v4)) v5)) v4 := by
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

theorem ref255 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 (node (node (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3)) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3))) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3))) v4)) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3)) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3))) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3))) v4))) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3)) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3))) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3))) v4))) (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3)) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3))) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3))) v4)) v5)) v4 := by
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

theorem ref256 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c3 (node (node (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3)) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3))) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3))) v4)) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3)) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3))) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3))) v4))) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3)) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3))) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3))) v4))) (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3)) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3))) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3))) v4)) v5)) v4 := by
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

theorem ref257 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c4 (node (node (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3)) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3))) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3))) v4)) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3)) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3))) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3))) v4))) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3)) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3))) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3))) v4))) (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3)) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3))) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3))) v4)) v5)) v4 := by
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

theorem ref258 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) v1) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) v1)) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) v1)) (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) v1) v2)) (node v1 v3) := by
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

theorem ref259 (v0 v1 v2 v3 : Tr) : ¬ c2 (node (node (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) v1) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) v1)) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) v1)) (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) v1) v2)) (node v1 v3) := by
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

theorem ref260 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) v1) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) v1)) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) v1)) (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) v1) v2)) (node v1 (node v3 (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) v1))) := by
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

theorem ref261 (v0 v1 v2 v3 : Tr) : ¬ c2 (node (node (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) v1) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) v1)) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) v1)) (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) v1) v2)) (node v1 (node v3 (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) v1))) := by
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

theorem ref262 (v0 v1 v2 : Tr) : ¬ c1 (node (node (node (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node (node v0 v0) (node v0 v0)) (node v0 v0)) v0)) (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node (node v0 v0) (node v0 v0)) (node v0 v0)) v0))) (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node (node v0 v0) (node v0 v0)) (node v0 v0)) v0))) v2) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := e3.1
  subst e4
  have e5 := e1.2
  subst e5
  exact absurd (congrArg sz eb) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))))

theorem ref263 (v0 v1 v2 : Tr) : ¬ c2 (node (node (node (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node (node v0 v0) (node v0 v0)) (node v0 v0)) v0)) (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node (node v0 v0) (node v0 v0)) (node v0 v0)) v0))) (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node (node v0 v0) (node v0 v0)) (node v0 v0)) v0))) v2) v0 := by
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

theorem ref264 (v0 v1 v2 : Tr) : ¬ c3 (node (node (node (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node (node v0 v0) (node v0 v0)) (node v0 v0)) v0)) (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node (node v0 v0) (node v0 v0)) (node v0 v0)) v0))) (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node (node v0 v0) (node v0 v0)) (node v0 v0)) v0))) v2) v0 := by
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
  exact absurd (congrArg sz eb) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref265 (v0 v1 v2 : Tr) : ¬ c4 (node (node (node (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node (node v0 v0) (node v0 v0)) (node v0 v0)) v0)) (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node (node v0 v0) (node v0 v0)) (node v0 v0)) v0))) (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node (node v0 v0) (node v0 v0)) (node v0 v0)) v0))) v2) v0 := by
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

theorem ref266 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node (node (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node (node (node v3 v3) v3) (node (node v3 v3) v3)) (node (node v3 v3) v3)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)))) (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node (node (node v3 v3) v3) (node (node v3 v3) v3)) (node (node v3 v3) v3)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))))) (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node (node (node v3 v3) v3) (node (node v3 v3) v3)) (node (node v3 v3) v3)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))))) v2) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) := by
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
  exact absurd (congrArg sz e8.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref267 (v0 v1 v2 v3 : Tr) : ¬ c2 (node (node (node (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node (node (node v3 v3) v3) (node (node v3 v3) v3)) (node (node v3 v3) v3)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)))) (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node (node (node v3 v3) v3) (node (node v3 v3) v3)) (node (node v3 v3) v3)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))))) (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node (node (node v3 v3) v3) (node (node v3 v3) v3)) (node (node v3 v3) v3)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))))) v2) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) := by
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

theorem ref268 (v0 v1 v2 v3 : Tr) : ¬ c3 (node (node (node (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node (node (node v3 v3) v3) (node (node v3 v3) v3)) (node (node v3 v3) v3)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)))) (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node (node (node v3 v3) v3) (node (node v3 v3) v3)) (node (node v3 v3) v3)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))))) (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node (node (node v3 v3) v3) (node (node v3 v3) v3)) (node (node v3 v3) v3)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))))) v2) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) := by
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
  have e10 := Tr.node.inj eb
  have e11 := Tr.node.inj e10.1
  have e12 := Tr.node.inj e11.1
  have e13 := (e12.1).symm
  subst e13
  have e14 := Tr.node.inj e12.2
  have e15 := Tr.node.inj e14.1
  exact absurd (congrArg sz e15.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref269 (v0 v1 v2 v3 : Tr) : ¬ c4 (node (node (node (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node (node (node v3 v3) v3) (node (node v3 v3) v3)) (node (node v3 v3) v3)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)))) (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node (node (node v3 v3) v3) (node (node v3 v3) v3)) (node (node v3 v3) v3)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))))) (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node (node (node v3 v3) v3) (node (node v3 v3) v3)) (node (node v3 v3) v3)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))))) v2) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) := by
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

theorem ref270 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node (node (node (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node (node (node (node v3 v3) v3) (node (node v0 v0) v0)) (node (node (node v3 v3) v3) (node (node v0 v0) v0))) (node (node (node v3 v3) v3) (node (node v0 v0) v0))) v4)) (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node (node (node (node v3 v3) v3) (node (node v0 v0) v0)) (node (node (node v3 v3) v3) (node (node v0 v0) v0))) (node (node (node v3 v3) v3) (node (node v0 v0) v0))) v4))) (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node (node (node (node v3 v3) v3) (node (node v0 v0) v0)) (node (node (node v3 v3) v3) (node (node v0 v0) v0))) (node (node (node v3 v3) v3) (node (node v0 v0) v0))) v4))) v2) v4 := by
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

theorem ref271 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node (node (node (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node (node (node (node v3 v3) v3) (node (node v0 v0) v0)) (node (node (node v3 v3) v3) (node (node v0 v0) v0))) (node (node (node v3 v3) v3) (node (node v0 v0) v0))) v4)) (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node (node (node (node v3 v3) v3) (node (node v0 v0) v0)) (node (node (node v3 v3) v3) (node (node v0 v0) v0))) (node (node (node v3 v3) v3) (node (node v0 v0) v0))) v4))) (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node (node (node (node v3 v3) v3) (node (node v0 v0) v0)) (node (node (node v3 v3) v3) (node (node v0 v0) v0))) (node (node (node v3 v3) v3) (node (node v0 v0) v0))) v4))) v2) v4 := by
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

theorem ref272 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node (node (node (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node (node (node (node v3 v3) v3) (node (node v0 v0) v0)) (node (node (node v3 v3) v3) (node (node v0 v0) v0))) (node (node (node v3 v3) v3) (node (node v0 v0) v0))) v4)) (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node (node (node (node v3 v3) v3) (node (node v0 v0) v0)) (node (node (node v3 v3) v3) (node (node v0 v0) v0))) (node (node (node v3 v3) v3) (node (node v0 v0) v0))) v4))) (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node (node (node (node v3 v3) v3) (node (node v0 v0) v0)) (node (node (node v3 v3) v3) (node (node v0 v0) v0))) (node (node (node v3 v3) v3) (node (node v0 v0) v0))) v4))) v2) v4 := by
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

theorem ref273 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node (node (node (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node (node (node (node v3 v3) v3) (node (node v0 v0) v0)) (node (node (node v3 v3) v3) (node (node v0 v0) v0))) (node (node (node v3 v3) v3) (node (node v0 v0) v0))) v4)) (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node (node (node (node v3 v3) v3) (node (node v0 v0) v0)) (node (node (node v3 v3) v3) (node (node v0 v0) v0))) (node (node (node v3 v3) v3) (node (node v0 v0) v0))) v4))) (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node (node (node (node v3 v3) v3) (node (node v0 v0) v0)) (node (node (node v3 v3) v3) (node (node v0 v0) v0))) (node (node (node v3 v3) v3) (node (node v0 v0) v0))) v4))) v2) v4 := by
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

theorem ref274 (v0 v1 v2 v3 : Tr) : ¬ c4 v0 (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c4_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := (e4.1).symm
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := Tr.node.inj e6.1
  exact absurd (congrArg sz e7.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref275 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 (node (node (node (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node (node (node (node v3 v3) v3) (node (node (node v4 v4) v4) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)))) (node (node (node v3 v3) v3) (node (node (node v4 v4) v4) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))))) (node (node (node v3 v3) v3) (node (node (node v4 v4) v4) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))))) v5)) (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node (node (node (node v3 v3) v3) (node (node (node v4 v4) v4) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)))) (node (node (node v3 v3) v3) (node (node (node v4 v4) v4) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))))) (node (node (node v3 v3) v3) (node (node (node v4 v4) v4) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))))) v5))) (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node (node (node (node v3 v3) v3) (node (node (node v4 v4) v4) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)))) (node (node (node v3 v3) v3) (node (node (node v4 v4) v4) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))))) (node (node (node v3 v3) v3) (node (node (node v4 v4) v4) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))))) v5))) v2) v5 := by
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

theorem ref276 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 (node (node (node (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node (node (node (node v3 v3) v3) (node (node (node v4 v4) v4) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)))) (node (node (node v3 v3) v3) (node (node (node v4 v4) v4) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))))) (node (node (node v3 v3) v3) (node (node (node v4 v4) v4) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))))) v5)) (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node (node (node (node v3 v3) v3) (node (node (node v4 v4) v4) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)))) (node (node (node v3 v3) v3) (node (node (node v4 v4) v4) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))))) (node (node (node v3 v3) v3) (node (node (node v4 v4) v4) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))))) v5))) (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node (node (node (node v3 v3) v3) (node (node (node v4 v4) v4) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)))) (node (node (node v3 v3) v3) (node (node (node v4 v4) v4) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))))) (node (node (node v3 v3) v3) (node (node (node v4 v4) v4) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))))) v5))) v2) v5 := by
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

theorem ref277 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c3 (node (node (node (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node (node (node (node v3 v3) v3) (node (node (node v4 v4) v4) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)))) (node (node (node v3 v3) v3) (node (node (node v4 v4) v4) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))))) (node (node (node v3 v3) v3) (node (node (node v4 v4) v4) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))))) v5)) (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node (node (node (node v3 v3) v3) (node (node (node v4 v4) v4) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)))) (node (node (node v3 v3) v3) (node (node (node v4 v4) v4) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))))) (node (node (node v3 v3) v3) (node (node (node v4 v4) v4) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))))) v5))) (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node (node (node (node v3 v3) v3) (node (node (node v4 v4) v4) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)))) (node (node (node v3 v3) v3) (node (node (node v4 v4) v4) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))))) (node (node (node v3 v3) v3) (node (node (node v4 v4) v4) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))))) v5))) v2) v5 := by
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

theorem ref278 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c4 (node (node (node (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node (node (node (node v3 v3) v3) (node (node (node v4 v4) v4) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)))) (node (node (node v3 v3) v3) (node (node (node v4 v4) v4) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))))) (node (node (node v3 v3) v3) (node (node (node v4 v4) v4) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))))) v5)) (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node (node (node (node v3 v3) v3) (node (node (node v4 v4) v4) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)))) (node (node (node v3 v3) v3) (node (node (node v4 v4) v4) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))))) (node (node (node v3 v3) v3) (node (node (node v4 v4) v4) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))))) v5))) (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node (node (node (node v3 v3) v3) (node (node (node v4 v4) v4) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)))) (node (node (node v3 v3) v3) (node (node (node v4 v4) v4) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))))) (node (node (node v3 v3) v3) (node (node (node v4 v4) v4) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))))) v5))) v2) v5 := by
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

theorem ref279 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node (node (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) v3) (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) v3)) (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) v3)) v2) (node v3 (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) := by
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

theorem ref280 (v0 v1 v2 v3 : Tr) : ¬ c2 (node (node (node (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) v3) (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) v3)) (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) v3)) v2) (node v3 (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) := by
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

theorem ref281 (v0 v1 v2 : Tr) : ¬ c1 (node (node (node (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)))) (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)))) (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)))) (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))))) (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)))) (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))))) v2) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) := by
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
  exact absurd (congrArg sz e8.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref282 (v0 v1 v2 : Tr) : ¬ c2 (node (node (node (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)))) (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)))) (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)))) (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))))) (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)))) (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))))) v2) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) := by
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

theorem ref283 (v0 v1 v2 : Tr) : ¬ c3 (node (node (node (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)))) (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)))) (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)))) (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))))) (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)))) (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))))) v2) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) := by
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
  have e10 := Tr.node.inj eb
  have e11 := Tr.node.inj e10.1
  have e12 := Tr.node.inj e11.1
  exact absurd (congrArg sz e12.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref284 (v0 v1 v2 : Tr) : ¬ c4 (node (node (node (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)))) (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)))) (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)))) (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))))) (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)))) (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))))) v2) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) := by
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

theorem ref285 (v0 v1 v2 v3 : Tr) : ¬ c2 v0 (node (node (node (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3)) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3))) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3))) v0) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c2_elim h
  have e1 := (ea).symm
  subst e1
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.r _ _))))

theorem ref286 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node (node (node (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node (node (node (node v3 v3) v3) (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)))) (node (node (node v3 v3) v3) (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))))) (node (node (node v3 v3) v3) (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))))) v4)) (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node (node (node (node v3 v3) v3) (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)))) (node (node (node v3 v3) v3) (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))))) (node (node (node v3 v3) v3) (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))))) v4))) (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node (node (node (node v3 v3) v3) (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)))) (node (node (node v3 v3) v3) (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))))) (node (node (node v3 v3) v3) (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))))) v4))) v2) v4 := by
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

theorem ref287 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node (node (node (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node (node (node (node v3 v3) v3) (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)))) (node (node (node v3 v3) v3) (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))))) (node (node (node v3 v3) v3) (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))))) v4)) (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node (node (node (node v3 v3) v3) (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)))) (node (node (node v3 v3) v3) (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))))) (node (node (node v3 v3) v3) (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))))) v4))) (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node (node (node (node v3 v3) v3) (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)))) (node (node (node v3 v3) v3) (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))))) (node (node (node v3 v3) v3) (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))))) v4))) v2) v4 := by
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

theorem ref288 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node (node (node (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node (node (node (node v3 v3) v3) (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)))) (node (node (node v3 v3) v3) (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))))) (node (node (node v3 v3) v3) (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))))) v4)) (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node (node (node (node v3 v3) v3) (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)))) (node (node (node v3 v3) v3) (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))))) (node (node (node v3 v3) v3) (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))))) v4))) (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node (node (node (node v3 v3) v3) (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)))) (node (node (node v3 v3) v3) (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))))) (node (node (node v3 v3) v3) (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))))) v4))) v2) v4 := by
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

theorem ref289 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node (node (node (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node (node (node (node v3 v3) v3) (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)))) (node (node (node v3 v3) v3) (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))))) (node (node (node v3 v3) v3) (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))))) v4)) (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node (node (node (node v3 v3) v3) (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)))) (node (node (node v3 v3) v3) (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))))) (node (node (node v3 v3) v3) (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))))) v4))) (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node (node (node (node v3 v3) v3) (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)))) (node (node (node v3 v3) v3) (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))))) (node (node (node v3 v3) v3) (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))))) v4))) v2) v4 := by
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

theorem ref290 (v0 v1 v2 v3 : Tr) : ¬ c4 v0 (node (node (node (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3)) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3))) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3))) v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c4_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := Tr.node.inj e6.1
  have e8 := e7.1
  subst e8
  have e9 := Tr.node.inj e5.2
  have e10 := Tr.node.inj e9.1
  have e11 := e10.1
  subst e11
  exact absurd (congrArg sz e10.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref291 (v0 v1 v2 v3 : Tr) : ¬ c5 v0 (node (node (node (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3)) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3))) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3))) v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c5_elim h
  have e1 := (ea).symm
  subst e1
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.r _ _))))))))

theorem ref292 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node (node (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) v3) (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) v3)) (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) v3)) v2) (node v3 (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) v3)) := by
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

theorem ref293 (v0 v1 v2 v3 : Tr) : ¬ c2 (node (node (node (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) v3) (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) v3)) (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) v3)) v2) (node v3 (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) v3)) := by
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

theorem ref294 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node (node (node (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v3 v3) v3) v4)) (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v3 v3) v3) v4))) (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v3 v3) v3) v4))) v2) v4 := by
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

theorem ref295 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node (node (node (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v3 v3) v3) v4)) (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v3 v3) v3) v4))) (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v3 v3) v3) v4))) v2) v4 := by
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

theorem ref296 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node (node (node (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v3 v3) v3) v4)) (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v3 v3) v3) v4))) (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v3 v3) v3) v4))) v2) v4 := by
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

theorem ref297 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node (node (node (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v3 v3) v3) v4)) (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v3 v3) v3) v4))) (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v3 v3) v3) v4))) v2) v4 := by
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

theorem ref298 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node (node (node (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node (node (node v3 v3) v3) (node (node v3 v3) v3)) (node (node v3 v3) v3)) v4)) (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node (node (node v3 v3) v3) (node (node v3 v3) v3)) (node (node v3 v3) v3)) v4))) (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node (node (node v3 v3) v3) (node (node v3 v3) v3)) (node (node v3 v3) v3)) v4))) v2) v4 := by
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

theorem ref299 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node (node (node (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node (node (node v3 v3) v3) (node (node v3 v3) v3)) (node (node v3 v3) v3)) v4)) (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node (node (node v3 v3) v3) (node (node v3 v3) v3)) (node (node v3 v3) v3)) v4))) (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node (node (node v3 v3) v3) (node (node v3 v3) v3)) (node (node v3 v3) v3)) v4))) v2) v4 := by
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

theorem ref300 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node (node (node (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node (node (node v3 v3) v3) (node (node v3 v3) v3)) (node (node v3 v3) v3)) v4)) (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node (node (node v3 v3) v3) (node (node v3 v3) v3)) (node (node v3 v3) v3)) v4))) (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node (node (node v3 v3) v3) (node (node v3 v3) v3)) (node (node v3 v3) v3)) v4))) v2) v4 := by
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

theorem ref301 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node (node (node (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node (node (node v3 v3) v3) (node (node v3 v3) v3)) (node (node v3 v3) v3)) v4)) (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node (node (node v3 v3) v3) (node (node v3 v3) v3)) (node (node v3 v3) v3)) v4))) (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node (node (node v3 v3) v3) (node (node v3 v3) v3)) (node (node v3 v3) v3)) v4))) v2) v4 := by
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

theorem ref302 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 (node (node (node (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node (node (node (node v3 v3) v3) v4) (node (node (node v3 v3) v3) v4)) (node (node (node v3 v3) v3) v4)) v5)) (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node (node (node (node v3 v3) v3) v4) (node (node (node v3 v3) v3) v4)) (node (node (node v3 v3) v3) v4)) v5))) (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node (node (node (node v3 v3) v3) v4) (node (node (node v3 v3) v3) v4)) (node (node (node v3 v3) v3) v4)) v5))) v2) v5 := by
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

theorem ref303 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 (node (node (node (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node (node (node (node v3 v3) v3) v4) (node (node (node v3 v3) v3) v4)) (node (node (node v3 v3) v3) v4)) v5)) (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node (node (node (node v3 v3) v3) v4) (node (node (node v3 v3) v3) v4)) (node (node (node v3 v3) v3) v4)) v5))) (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node (node (node (node v3 v3) v3) v4) (node (node (node v3 v3) v3) v4)) (node (node (node v3 v3) v3) v4)) v5))) v2) v5 := by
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

theorem ref304 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c3 (node (node (node (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node (node (node (node v3 v3) v3) v4) (node (node (node v3 v3) v3) v4)) (node (node (node v3 v3) v3) v4)) v5)) (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node (node (node (node v3 v3) v3) v4) (node (node (node v3 v3) v3) v4)) (node (node (node v3 v3) v3) v4)) v5))) (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node (node (node (node v3 v3) v3) v4) (node (node (node v3 v3) v3) v4)) (node (node (node v3 v3) v3) v4)) v5))) v2) v5 := by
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

theorem ref305 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c4 (node (node (node (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node (node (node (node v3 v3) v3) v4) (node (node (node v3 v3) v3) v4)) (node (node (node v3 v3) v3) v4)) v5)) (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node (node (node (node v3 v3) v3) v4) (node (node (node v3 v3) v3) v4)) (node (node (node v3 v3) v3) v4)) v5))) (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node (node (node (node v3 v3) v3) v4) (node (node (node v3 v3) v3) v4)) (node (node (node v3 v3) v3) v4)) v5))) v2) v5 := by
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

theorem ref306 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c1 (node (node (node (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node (node (node (node v3 v3) v3) (node (node (node v4 v4) v4) v5)) (node (node (node v3 v3) v3) (node (node (node v4 v4) v4) v5))) (node (node (node v3 v3) v3) (node (node (node v4 v4) v4) v5))) v6)) (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node (node (node (node v3 v3) v3) (node (node (node v4 v4) v4) v5)) (node (node (node v3 v3) v3) (node (node (node v4 v4) v4) v5))) (node (node (node v3 v3) v3) (node (node (node v4 v4) v4) v5))) v6))) (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node (node (node (node v3 v3) v3) (node (node (node v4 v4) v4) v5)) (node (node (node v3 v3) v3) (node (node (node v4 v4) v4) v5))) (node (node (node v3 v3) v3) (node (node (node v4 v4) v4) v5))) v6))) v2) v6 := by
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

theorem ref307 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c2 (node (node (node (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node (node (node (node v3 v3) v3) (node (node (node v4 v4) v4) v5)) (node (node (node v3 v3) v3) (node (node (node v4 v4) v4) v5))) (node (node (node v3 v3) v3) (node (node (node v4 v4) v4) v5))) v6)) (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node (node (node (node v3 v3) v3) (node (node (node v4 v4) v4) v5)) (node (node (node v3 v3) v3) (node (node (node v4 v4) v4) v5))) (node (node (node v3 v3) v3) (node (node (node v4 v4) v4) v5))) v6))) (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node (node (node (node v3 v3) v3) (node (node (node v4 v4) v4) v5)) (node (node (node v3 v3) v3) (node (node (node v4 v4) v4) v5))) (node (node (node v3 v3) v3) (node (node (node v4 v4) v4) v5))) v6))) v2) v6 := by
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

theorem ref308 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c3 (node (node (node (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node (node (node (node v3 v3) v3) (node (node (node v4 v4) v4) v5)) (node (node (node v3 v3) v3) (node (node (node v4 v4) v4) v5))) (node (node (node v3 v3) v3) (node (node (node v4 v4) v4) v5))) v6)) (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node (node (node (node v3 v3) v3) (node (node (node v4 v4) v4) v5)) (node (node (node v3 v3) v3) (node (node (node v4 v4) v4) v5))) (node (node (node v3 v3) v3) (node (node (node v4 v4) v4) v5))) v6))) (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node (node (node (node v3 v3) v3) (node (node (node v4 v4) v4) v5)) (node (node (node v3 v3) v3) (node (node (node v4 v4) v4) v5))) (node (node (node v3 v3) v3) (node (node (node v4 v4) v4) v5))) v6))) v2) v6 := by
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

theorem ref309 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c4 (node (node (node (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node (node (node (node v3 v3) v3) (node (node (node v4 v4) v4) v5)) (node (node (node v3 v3) v3) (node (node (node v4 v4) v4) v5))) (node (node (node v3 v3) v3) (node (node (node v4 v4) v4) v5))) v6)) (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node (node (node (node v3 v3) v3) (node (node (node v4 v4) v4) v5)) (node (node (node v3 v3) v3) (node (node (node v4 v4) v4) v5))) (node (node (node v3 v3) v3) (node (node (node v4 v4) v4) v5))) v6))) (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node (node (node (node v3 v3) v3) (node (node (node v4 v4) v4) v5)) (node (node (node v3 v3) v3) (node (node (node v4 v4) v4) v5))) (node (node (node v3 v3) v3) (node (node (node v4 v4) v4) v5))) v6))) v2) v6 := by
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

theorem ref310 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node (node (node (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) v3) (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) v3)) (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) v3)) v2) (node v3 v4) := by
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

theorem ref311 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node (node (node (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) v3) (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) v3)) (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) v3)) v2) (node v3 v4) := by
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

theorem ref312 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 v0 (node (node (node (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3)) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3))) (node (node (node v1 v1) v1) (node (node (node v2 v2) v2) v3))) v4) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c4_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := Tr.node.inj e6.1
  have e8 := e7.1
  subst e8
  have e9 := Tr.node.inj e5.2
  have e10 := Tr.node.inj e9.1
  have e11 := e10.1
  subst e11
  exact absurd (congrArg sz e10.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref313 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 v0 (node v1 (node (node (node (node (node (node v2 v2) v2) (node (node (node v3 v3) v3) v4)) (node (node (node v2 v2) v2) (node (node (node v3 v3) v3) v4))) (node (node (node v2 v2) v2) (node (node (node v3 v3) v3) v4))) v0)) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c2_elim h
  have e1 := (ea).symm
  subst e1
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.r _ _)))))

theorem ref314 (v0 v1 v2 v3 v4 : Tr) : ¬ c5 v0 (node v1 (node (node (node (node (node (node v2 v2) v2) (node (node (node v3 v3) v3) v4)) (node (node (node v2 v2) v2) (node (node (node v3 v3) v3) v4))) (node (node (node v2 v2) v2) (node (node (node v3 v3) v3) v4))) v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c5_elim h
  have e1 := (ea).symm
  subst e1
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.r _ _)))))))))

theorem ref315 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node (node (node (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) v3) (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) v3)) (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) v3)) v2) (node v3 (node v4 (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) v3))) := by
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

theorem ref316 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node (node (node (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) v3) (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) v3)) (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) v3)) v2) (node v3 (node v4 (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) v3))) := by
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

theorem ref317 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node (node v0 v1) v2) v3) v1 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := e3.1
  subst e4
  have e5 := (e3.2).symm
  subst e5
  have e6 := (e2.2).symm
  subst e6
  have e7 := e1.2
  subst e7
  exact absurd (congrArg sz eb) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref318 (v0 v1 v2 v3 : Tr) (hn : ¬ c2 (node (node (node v0 v1) v2) (node (node v0 v1) v2)) (node (node v0 v1) v2)) : ¬ c2 (node (node (node v0 v1) v2) v3) v1 := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := (e3.1).symm
  subst e4
  have e5 := (e3.2).symm
  subst e5
  have e6 := (e2.2).symm
  subst e6
  have e7 := e1.2
  subst e7
  have e8 := eb
  subst e8
  exact hn (c2_intro p1501 (node (node (node (node p1501 p1501) p1501) (node (node p1501 p1501) p1501)) (node (node p1501 p1501) p1501)))

theorem ref319 (v0 v1 : Tr) : ¬ c1 (node (node (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node (node v0 v0) v0) (node (node v0 v0) v0))) (node (node (node v0 v0) v0) (node (node v0 v0) v0))) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node (node v0 v0) v0) (node (node v0 v0) v0))) (node (node (node v0 v0) v0) (node (node v0 v0) v0)))) (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node (node v0 v0) v0) (node (node v0 v0) v0))) (node (node (node v0 v0) v0) (node (node v0 v0) v0)))) v1) v1 := by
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

theorem ref320 (v0 v1 v2 v3 : Tr) : ¬ c4 (node (node (node v0 v1) v2) v3) v1 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := (e3.1).symm
  subst e4
  have e5 := (e3.2).symm
  subst e5
  have e6 := (e2.2).symm
  subst e6
  have e7 := e1.2
  subst e7
  have e8 := Tr.node.inj eb
  have e9 := Tr.node.inj e8.1
  exact absurd (congrArg sz e9.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref321 (v0 v1 v2 v3 : Tr) : ¬ c5 (node (node (node v0 v1) v2) v3) v1 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := (e3.1).symm
  subst e4
  have e5 := (e3.2).symm
  subst e5
  have e6 := (e2.2).symm
  subst e6
  have e7 := e1.2
  subst e7
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.r _ _))))

theorem ref322 (v0 : Tr) : ¬ c1 (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) v0) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := e3.1
  subst e4
  have e5 := e1.2
  subst e5
  exact absurd (congrArg sz eb) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref323 (v0 v1 : Tr) (hn : ¬ c2 (node v0 v0) v0) : ¬ c2 (node v0 v1) v0 := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := e1.2
  subst e3
  have e4 := eb
  subst e4
  exact hn (c2_intro p1501 (node (node (node (node p1501 p1501) p1501) (node (node p1501 p1501) p1501)) (node (node p1501 p1501) p1501)))

theorem ref324 (v0 v1 : Tr) : ¬ c3 (node v0 v1) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := e1.2
  subst e3
  have e4 := Tr.node.inj eb
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref325 (v0 v1 : Tr) : ¬ c4 (node v0 v1) v0 := by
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

theorem ref326 (v0 v1 : Tr) : ¬ c5 (node v0 v1) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := e1.2
  subst e3
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.r _ _))))))

theorem ref327 (v0 v1 v2 v3 : Tr) (hn : ¬ c2 (node (node v0 v1) (node v0 v1)) (node v0 v1)) : ¬ c2 (node (node v0 v1) v2) v3 := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := (e2.1).symm
  subst e3
  have e4 := (e2.2).symm
  subst e4
  have e5 := e1.2
  subst e5
  have e6 := (eb).symm
  subst e6
  exact hn (c2_intro p1501 (node (node (node (node p1501 p1501) p1501) (node (node p1501 p1501) p1501)) (node (node p1501 p1501) p1501)))

theorem ref328 (v0 v1 v2 : Tr) : ¬ c1 (node (node (node (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1)) (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1))) (node (node (node (node (node v0 v0) v0) v1) (node (node (node v0 v0) v0) v1)) (node (node (node v0 v0) v0) v1))) v2) v2 := by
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

theorem ref329 (v0 v1 v2 v3 : Tr) (hn : ¬ c2 (node (node v0 v1) (node v0 v1)) (node v0 v1)) : ¬ c4 (node (node v0 v1) v2) v3 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := (e2.1).symm
  subst e3
  have e4 := (e2.2).symm
  subst e4
  have e5 := e1.2
  subst e5
  have e6 := (eb).symm
  subst e6
  exact hn (c2_intro p1501 (node (node (node (node p1501 p1501) p1501) (node (node p1501 p1501) p1501)) (node (node p1501 p1501) p1501)))

theorem ref330 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node (node (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)))) (node (node (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2))) (node (node (node v0 v0) v0) (node (node (node v1 v1) v1) v2)))) v3) v3 := by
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

theorem ref331 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) v1) v2) v3) v1 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := e3.1
  subst e4
  have e5 := (e3.2).symm
  subst e5
  have e6 := (e2.2).symm
  subst e6
  have e7 := e1.2
  subst e7
  have e8 := Tr.node.inj eb
  have e9 := Tr.node.inj e8.1
  have e10 := Tr.node.inj e9.1
  have e11 := Tr.node.inj e10.1
  exact absurd (congrArg sz e11.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref332 (v0 v1 v2 v3 : Tr) (hn : ¬ c2 (node (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) v1) v2) (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) v1) v2)) (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) v1) v2)) : ¬ c2 (node (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) v1) v2) v3) v1 := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  have e7 := (e3.2).symm
  subst e7
  have e8 := (e2.2).symm
  subst e8
  have e9 := e1.2
  subst e9
  have e10 := eb
  subst e10
  exact hn (c2_intro (node (node v0 v0) v0) (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0))) (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0))))

theorem ref333 (v0 v1 v2 v3 : Tr) : ¬ c3 (node (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) v1) v2) v3) v1 := by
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
  exact absurd (congrArg sz e6.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref334 (v0 v1 v2 v3 : Tr) : ¬ c4 (node (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) v1) v2) v3) v1 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  have e7 := (e3.2).symm
  subst e7
  have e8 := (e2.2).symm
  subst e8
  have e9 := e1.2
  subst e9
  have e10 := Tr.node.inj eb
  have e11 := Tr.node.inj e10.1
  have e12 := Tr.node.inj e11.1
  have e13 := Tr.node.inj e12.1
  exact absurd (congrArg sz e13.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref335 (v0 v1 v2 v3 : Tr) : ¬ c5 (node (node (node (node (node (node (node v0 v0) v0) (node (node v0 v0) v0)) (node (node v0 v0) v0)) v1) v2) v3) v1 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := e6.1
  subst e7
  exact absurd (congrArg sz e6.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref336 (v0 v1 v2 : Tr) (hn : ¬ c2 (node v0 v0) v0) : ¬ c2 (node v0 v1) v2 := by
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

theorem ref337 (v0 v1 v2 : Tr) (hn : ¬ c2 (node v0 v0) v0) : ¬ c4 (node v0 v1) v2 := by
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

theorem ref338 (v0 v1 v2 : Tr) (hn : ¬ c2 (node v0 v0) v0) : ¬ c2 (node v0 v1) (node v2 v0) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := e1.2
  subst e3
  have e4 := eb
  subst e4
  exact hn (c2_intro p1501 (node (node (node (node p1501 p1501) p1501) (node (node p1501 p1501) p1501)) (node (node p1501 p1501) p1501)))

theorem ref339 (v0 v1 v2 : Tr) (hn : ¬ c2 (node v0 v0) v0) : ¬ c4 (node v0 v1) (node v2 v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := e1.2
  subst e3
  have e4 := Tr.node.inj eb
  have e5 := (e4.1).symm
  subst e5
  have e6 := e4.2
  subst e6
  exact hn (c2_intro p1501 (node (node (node (node p1501 p1501) p1501) (node (node p1501 p1501) p1501)) (node (node p1501 p1501) p1501)))

theorem ref340 (v0 v1 v2 : Tr) : ¬ c5 (node v0 v1) (node v2 v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := e1.2
  subst e3
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tr (Psub.r _ _)))))))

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

theorem law (v0 v1 v2 : Tr) (hv0 : NF v0) (hv1 : NF v1) (hv2 : NF v2) : v0 = (op (op (op (op v1 v1) v1) v0) (op (op v1 v0) (op v2 v1))) := by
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
    by_cases hm28 : c1 v2 (node (node (node (node p1017 p1017) p1017) (node (node p1017 p1017) p1017)) (node (node p1017 p1017) p1017))
    · obtain ⟨p1019, p1020, p1021, ea29, eb30⟩ := c1_elim hm28
      have e31 := (ea29).symm
      subst e31
      have e32 := Tr.node.inj eb30
      have e33 := Tr.node.inj e32.1
      have e34 := e33.1
      subst e34
      have e35 := e33.2
      subst e35
      have e36 := e32.2
      subst e36
      rw [op_c1 (node (node p1017 p1017) p1017) (node (node p1017 p1017) p1017) (node (node p1017 p1017) p1017)]
      have hn37 := ref12 p1017 v0
      by_cases hm38 : c2 (node (node (node (node (node p1017 p1017) p1017) (node (node p1017 p1017) p1017)) (node (node p1017 p1017) p1017)) v0) (node (node p1017 p1017) p1017)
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
        have e48 := eb40
        subst e48
        rw [op_c2 p1017 (node (node p1017 p1017) p1017) hn37]
        rw [op_c2 p1017 (node (node p1017 p1017) p1017) hn37]
      have hn49 := ref13 p1017 v0
      have hn50 := ref14 p1017 v0
      have hn51 := ref15 p1017 v0
      rw [op_free hn37 hm38 hn49 hn50 hn51]
      have hn52 := ref16 p1017 v0
      have hn53 := ref17 p1017 v0
      have hn54 := ref18 p1017 v0
      rw [op_c4 p1017 v0 (node (node p1017 p1017) p1017) hn52 hn53 hn54]
    by_cases hm55 : c2 v2 (node (node (node (node p1017 p1017) p1017) (node (node p1017 p1017) p1017)) (node (node p1017 p1017) p1017))
    · obtain ⟨p1024, p1025, ea56, eb57⟩ := c2_elim hm55
      have e58 := (ea56).symm
      subst e58
      have e59 := eb57
      subst e59
      rw [op_c2 p1024 (node (node (node (node p1017 p1017) p1017) (node (node p1017 p1017) p1017)) (node (node p1017 p1017) p1017)) hm28]
      by_cases hm60 : c1 (node (node (node (node (node p1017 p1017) p1017) (node (node p1017 p1017) p1017)) (node (node p1017 p1017) p1017)) v0) (node (node (node (node p1017 p1017) p1017) (node (node p1017 p1017) p1017)) (node (node p1017 p1017) p1017))
      · obtain ⟨p1026, p1027, p1028, ea61, eb62⟩ := c1_elim hm60
        have e63 := Tr.node.inj ea61
        have e64 := Tr.node.inj e63.1
        have e65 := Tr.node.inj e64.1
        have e66 := e65.1
        subst e66
        have e67 := e63.2
        subst e67
        have e68 := Tr.node.inj eb62
        have e69 := Tr.node.inj e68.1
        have e70 := e69.2
        subst e70
        have e71 := e68.2
        subst e71
        rw [op_c1 (node (node p1017 p1017) p1017) (node (node p1017 p1017) p1017) (node (node p1017 p1017) p1017)]
        have hn72 := ref19 p1017
        rw [op_c2 p1017 (node (node p1017 p1017) p1017) hn72]
      by_cases hm73 : c2 (node (node (node (node (node p1017 p1017) p1017) (node (node p1017 p1017) p1017)) (node (node p1017 p1017) p1017)) v0) (node (node (node (node p1017 p1017) p1017) (node (node p1017 p1017) p1017)) (node (node p1017 p1017) p1017))
      · obtain ⟨p1029, p1030, ea74, eb75⟩ := c2_elim hm73
        have e76 := Tr.node.inj ea74
        have e77 := Tr.node.inj e76.1
        have e78 := Tr.node.inj e77.1
        have e79 := Tr.node.inj e78.1
        have e80 := Tr.node.inj e79.1
        have e81 := e80.1
        subst e81
        have e82 := e76.2
        subst e82
        have e83 := eb75
        subst e83
        rw [op_c2 p1017 (node (node (node (node p1017 p1017) p1017) (node (node p1017 p1017) p1017)) (node (node p1017 p1017) p1017)) hm60]
        rw [op_c2 p1017 (node (node (node (node p1017 p1017) p1017) (node (node p1017 p1017) p1017)) (node (node p1017 p1017) p1017)) hn16]
      have hn84 := ref20 p1017 v0
      have hn85 := ref21 p1017 v0
      have hn86 := ref22 p1017 v0
      rw [op_free hm60 hm73 hn84 hn85 hn86]
      have hn87 := ref23 p1017 v0
      have hn88 := ref24 p1017 v0
      have hn89 := ref25 p1017 v0
      rw [op_c4 p1017 v0 (node (node (node (node p1017 p1017) p1017) (node (node p1017 p1017) p1017)) (node (node p1017 p1017) p1017)) hn87 hn88 hn89]
    by_cases hm90 : c3 v2 (node (node (node (node p1017 p1017) p1017) (node (node p1017 p1017) p1017)) (node (node p1017 p1017) p1017))
    · obtain ⟨p1031, p1032, p1033, p1034, ea91, eb92⟩ := c3_elim hm90
      have e93 := (ea91).symm
      subst e93
      have e94 := Tr.node.inj eb92
      have e95 := e94.1
      subst e95
      have e96 := e94.2
      subst e96
      rw [op_c3 p1031 (node (node (node p1017 p1017) p1017) (node (node p1017 p1017) p1017)) p1033 (node (node p1017 p1017) p1017) hm28 hm55]
      by_cases hm97 : c1 (node (node (node (node (node p1017 p1017) p1017) (node (node p1017 p1017) p1017)) (node (node p1017 p1017) p1017)) v0) p1033
      · obtain ⟨p1035, p1036, p1037, ea98, eb99⟩ := c1_elim hm97
        have e100 := Tr.node.inj ea98
        have e101 := Tr.node.inj e100.1
        have e102 := Tr.node.inj e101.1
        have e103 := e102.1
        subst e103
        have e104 := e100.2
        subst e104
        have e105 := (eb99).symm
        subst e105
        rw [op_c1 (node (node p1017 p1017) p1017) v0 p1037]
        have hn106 := ref26 p1017 v0
        rw [op_c2 p1017 v0 hn106]
      by_cases hm107 : c2 (node (node (node (node (node p1017 p1017) p1017) (node (node p1017 p1017) p1017)) (node (node p1017 p1017) p1017)) v0) p1033
      · obtain ⟨p1038, p1039, ea108, eb109⟩ := c2_elim hm107
        have e110 := Tr.node.inj ea108
        have e111 := Tr.node.inj e110.1
        have e112 := Tr.node.inj e111.1
        have e113 := Tr.node.inj e112.1
        have e114 := Tr.node.inj e113.1
        have e115 := e114.1
        subst e115
        have e116 := e110.2
        subst e116
        have e117 := (eb109).symm
        subst e117
        rw [op_c2 p1017 v0 hm97]
        rw [op_c2 p1017 v0 hm97]
      have hn118 := ref27 p1017 v0 p1033
      by_cases hm119 : c4 (node (node (node (node (node p1017 p1017) p1017) (node (node p1017 p1017) p1017)) (node (node p1017 p1017) p1017)) v0) p1033
      · obtain ⟨p1040, p1041, p1042, ea120, eb121⟩ := c4_elim hm119
        have e122 := Tr.node.inj ea120
        have e123 := Tr.node.inj e122.1
        have e124 := Tr.node.inj e123.1
        have e125 := Tr.node.inj e124.1
        have e126 := Tr.node.inj e125.1
        have e127 := e126.1
        subst e127
        have e128 := e122.2
        subst e128
        have e129 := (eb121).symm
        subst e129
        rw [op_c4 p1017 v0 p1042 hm97 hm107 hn118]
        have hn130 := ref26 p1017 v0
        rw [op_c2 p1017 v0 hn130]
      have hn131 := ref28 p1017 v0 p1033
      rw [op_free hm97 hm107 hn118 hm119 hn131]
      have hn132 := ref29 p1017 v0 p1033
      have hn133 := ref30 p1017 v0 p1033
      have hn134 := ref31 p1017 v0 p1033
      rw [op_c4 p1017 v0 p1033 hn132 hn133 hn134]
    have hn135 := ref32 v2 p1017 hv1
    by_cases hm136 : c5 v2 (node (node (node (node p1017 p1017) p1017) (node (node p1017 p1017) p1017)) (node (node p1017 p1017) p1017))
    · obtain ⟨p1043, p1044, p1045, p1046, ea137, eb138⟩ := c5_elim hm136
      have e139 := (ea137).symm
      subst e139
      have e140 := eb138
      subst e140
      rw [op_c5 p1043 p1044 (node (node (node (node p1017 p1017) p1017) (node (node p1017 p1017) p1017)) (node (node p1017 p1017) p1017)) p1046 hm28 hm55 hm90 hn135]
      by_cases hm141 : c1 (node (node (node (node (node p1017 p1017) p1017) (node (node p1017 p1017) p1017)) (node (node p1017 p1017) p1017)) v0) p1046
      · obtain ⟨p1047, p1048, p1049, ea142, eb143⟩ := c1_elim hm141
        have e144 := Tr.node.inj ea142
        have e145 := Tr.node.inj e144.1
        have e146 := Tr.node.inj e145.1
        have e147 := e146.1
        subst e147
        have e148 := e144.2
        subst e148
        have e149 := (eb143).symm
        subst e149
        rw [op_c1 (node (node p1017 p1017) p1017) v0 p1049]
        have hn150 := ref26 p1017 v0
        rw [op_c2 p1017 v0 hn150]
      by_cases hm151 : c2 (node (node (node (node (node p1017 p1017) p1017) (node (node p1017 p1017) p1017)) (node (node p1017 p1017) p1017)) v0) p1046
      · obtain ⟨p1050, p1051, ea152, eb153⟩ := c2_elim hm151
        have e154 := Tr.node.inj ea152
        have e155 := Tr.node.inj e154.1
        have e156 := Tr.node.inj e155.1
        have e157 := Tr.node.inj e156.1
        have e158 := Tr.node.inj e157.1
        have e159 := e158.1
        subst e159
        have e160 := e154.2
        subst e160
        have e161 := (eb153).symm
        subst e161
        rw [op_c2 p1017 v0 hm141]
        rw [op_c2 p1017 v0 hm141]
      have hn162 := ref27 p1017 v0 p1046
      by_cases hm163 : c4 (node (node (node (node (node p1017 p1017) p1017) (node (node p1017 p1017) p1017)) (node (node p1017 p1017) p1017)) v0) p1046
      · obtain ⟨p1052, p1053, p1054, ea164, eb165⟩ := c4_elim hm163
        have e166 := Tr.node.inj ea164
        have e167 := Tr.node.inj e166.1
        have e168 := Tr.node.inj e167.1
        have e169 := Tr.node.inj e168.1
        have e170 := Tr.node.inj e169.1
        have e171 := e170.1
        subst e171
        have e172 := e166.2
        subst e172
        have e173 := (eb165).symm
        subst e173
        rw [op_c4 p1017 v0 p1054 hm141 hm151 hn162]
        have hn174 := ref26 p1017 v0
        rw [op_c2 p1017 v0 hn174]
      have hn175 := ref28 p1017 v0 p1046
      rw [op_free hm141 hm151 hn162 hm163 hn175]
      have hn176 := ref29 p1017 v0 p1046
      have hn177 := ref30 p1017 v0 p1046
      have hn178 := ref31 p1017 v0 p1046
      rw [op_c4 p1017 v0 p1046 hn176 hn177 hn178]
    rw [op_free hm28 hm55 hm90 hn135 hm136]
    by_cases hm179 : c1 (node (node (node (node (node p1017 p1017) p1017) (node (node p1017 p1017) p1017)) (node (node p1017 p1017) p1017)) v0) (node v2 (node (node (node (node p1017 p1017) p1017) (node (node p1017 p1017) p1017)) (node (node p1017 p1017) p1017)))
    · obtain ⟨p1055, p1056, p1057, ea180, eb181⟩ := c1_elim hm179
      have e182 := Tr.node.inj ea180
      have e183 := Tr.node.inj e182.1
      have e184 := Tr.node.inj e183.1
      have e185 := e184.1
      subst e185
      have e186 := e182.2
      subst e186
      have e187 := Tr.node.inj eb181
      have e188 := (e187.1).symm
      subst e188
      have e189 := e187.2
      subst e189
      rw [op_c1 (node (node p1017 p1017) p1017) v0 (node (node (node (node p1017 p1017) p1017) (node (node p1017 p1017) p1017)) (node (node p1017 p1017) p1017))]
      have hn190 := ref26 p1017 v0
      rw [op_c2 p1017 v0 hn190]
    by_cases hm191 : c2 (node (node (node (node (node p1017 p1017) p1017) (node (node p1017 p1017) p1017)) (node (node p1017 p1017) p1017)) v0) (node v2 (node (node (node (node p1017 p1017) p1017) (node (node p1017 p1017) p1017)) (node (node p1017 p1017) p1017)))
    · obtain ⟨p1058, p1059, ea192, eb193⟩ := c2_elim hm191
      have e194 := Tr.node.inj ea192
      have e195 := Tr.node.inj e194.1
      have e196 := Tr.node.inj e195.1
      have e197 := Tr.node.inj e196.1
      have e198 := Tr.node.inj e197.1
      have e199 := e198.1
      subst e199
      have e200 := e194.2
      subst e200
      have e201 := eb193
      subst e201
      rw [op_c2 p1017 (node v2 (node (node (node (node p1017 p1017) p1017) (node (node p1017 p1017) p1017)) (node (node p1017 p1017) p1017))) hm179]
      rw [op_c2 p1017 (node v2 (node (node (node (node p1017 p1017) p1017) (node (node p1017 p1017) p1017)) (node (node p1017 p1017) p1017))) hm179]
    have hn202 := ref33 p1017 v0 v2
    by_cases hm203 : c4 (node (node (node (node (node p1017 p1017) p1017) (node (node p1017 p1017) p1017)) (node (node p1017 p1017) p1017)) v0) (node v2 (node (node (node (node p1017 p1017) p1017) (node (node p1017 p1017) p1017)) (node (node p1017 p1017) p1017)))
    · obtain ⟨p1060, p1061, p1062, ea204, eb205⟩ := c4_elim hm203
      have e206 := Tr.node.inj ea204
      have e207 := Tr.node.inj e206.1
      have e208 := Tr.node.inj e207.1
      have e209 := Tr.node.inj e208.1
      have e210 := Tr.node.inj e209.1
      have e211 := e210.1
      subst e211
      have e212 := e206.2
      subst e212
      have e213 := Tr.node.inj eb205
      have e214 := (e213.1).symm
      subst e214
      have e215 := e213.2
      subst e215
      rw [op_c4 p1017 v0 (node (node (node (node p1017 p1017) p1017) (node (node p1017 p1017) p1017)) (node (node p1017 p1017) p1017)) hm179 hm191 hn202]
      have hn216 := ref26 p1017 v0
      rw [op_c2 p1017 v0 hn216]
    have hn217 := ref34 p1017 v0 v2
    rw [op_free hm179 hm191 hn202 hm203 hn217]
    have hn218 := ref35 p1017 v0 v2
    have hn219 := ref36 p1017 v0 v2
    have hn220 := ref37 p1017 v0 v2
    rw [op_c4 p1017 v0 (node v2 (node (node (node (node p1017 p1017) p1017) (node (node p1017 p1017) p1017)) (node (node p1017 p1017) p1017))) hn218 hn219 hn220]
  have hn221 := ref38 v1
  have hn222 := ref39 v1
  have hn223 := ref40 v1
  rw [op_free hn16 hm17 hn221 hn222 hn223]
  have hn224 := ref41 v1 v0
  have hn225 := ref42 v1 v0
  have hn226 := ref43 v1 v0
  have hn227 := ref44 v1 v0
  have hn228 := ref45 v1 v0
  rw [op_free hn224 hn225 hn226 hn227 hn228]
  by_cases hm229 : c1 v1 v0
  · obtain ⟨p1063, p1064, p1065, ea230, eb231⟩ := c1_elim hm229
    have e232 := (ea230).symm
    subst e232
    have e233 := (eb231).symm
    subst e233
    rw [op_c1 p1063 p1064 p1065]
    by_cases hm234 : c1 v2 (node (node (node p1063 p1063) p1063) p1064)
    · obtain ⟨p1066, p1067, p1068, ea235, eb236⟩ := c1_elim hm234
      have e237 := (ea235).symm
      subst e237
      have e238 := Tr.node.inj eb236
      have e239 := Tr.node.inj e238.1
      have e240 := e239.1
      subst e240
      have e241 := e239.2
      subst e241
      have e242 := e238.2
      subst e242
      rw [op_c1 (node p1063 p1063) p1063 p1064]
      by_cases hm243 : c1 p1064 p1063
      · obtain ⟨p1069, p1070, p1071, ea244, eb245⟩ := c1_elim hm243
        have e246 := (ea244).symm
        subst e246
        have e247 := (eb245).symm
        subst e247
        rw [op_c1 p1069 p1070 p1071]
        have hn248 := ref46 p1069 p1070 p1071 p1065
        have hn249 := ref47 p1069 p1070 p1071 p1065
        have hn250 := ref48 p1069 p1070 p1071 p1065
        have hn251 := ref49 p1069 p1070 p1071 p1065
        rw [op_c5 (node (node p1069 p1070) p1071) p1069 p1070 (node (node (node (node p1069 p1070) p1071) (node (node (node p1069 p1069) p1069) p1070)) p1065) hn248 hn249 hn250 hn251]
      by_cases hm252 : c2 p1064 p1063
      · obtain ⟨p1072, p1073, ea253, eb254⟩ := c2_elim hm252
        have e255 := (ea253).symm
        subst e255
        have e256 := eb254
        subst e256
        rw [op_c2 p1072 p1063 hm243]
        have hn257 := ref50 p1063 p1072 p1065
        have hn258 := ref51 p1063 p1072 p1065
        have hn259 := ref52 p1063 p1072 p1065
        have hn260 := ref53 p1063 p1072 p1065
        rw [op_c5 p1063 (node (node p1072 p1072) p1072) p1063 (node (node p1063 (node (node (node (node (node p1072 p1072) p1072) (node (node p1072 p1072) p1072)) (node (node p1072 p1072) p1072)) p1063)) p1065) hn257 hn258 hn259 hn260]
      by_cases hm261 : c3 p1064 p1063
      · obtain ⟨p1074, p1075, p1076, p1077, ea262, eb263⟩ := c3_elim hm261
        have e264 := (ea262).symm
        subst e264
        have e265 := (eb263).symm
        subst e265
        rw [op_c3 p1074 p1075 p1076 p1077 hm243 hm252]
        have hn266 := ref54 p1075 p1077 p1074 p1076 p1065
        have hn267 := ref55 p1075 p1077 p1074 p1076 p1065
        have hn268 := ref56 p1075 p1077 p1074 p1076 p1065
        have hn269 := ref57 p1075 p1077 p1074 p1076 p1065
        rw [op_c5 (node p1075 p1077) (node (node (node p1074 p1074) p1074) p1075) p1076 (node (node (node p1075 p1077) (node (node (node (node (node (node p1074 p1074) p1074) p1075) (node (node (node p1074 p1074) p1074) p1075)) (node (node (node p1074 p1074) p1074) p1075)) p1076)) p1065) hn266 hn267 hn268 hn269]
      by_cases hm270 : c4 p1064 p1063
      · obtain ⟨p1078, p1079, p1080, ea271, eb272⟩ := c4_elim hm270
        have e273 := (ea271).symm
        subst e273
        have e274 := (eb272).symm
        subst e274
        rw [op_c4 p1078 p1079 p1080 hm243 hm252 hm261]
        have hn275 := ref58 p1078 p1079 p1080 p1065
        have hn276 := ref59 p1078 p1079 p1080 p1065
        have hn277 := ref60 p1078 p1079 p1080 p1065
        have hn278 := ref61 p1078 p1079 p1080 p1065
        rw [op_c5 (node (node (node (node (node (node p1078 p1078) p1078) (node (node p1078 p1078) p1078)) (node (node p1078 p1078) p1078)) p1079) p1080) (node (node p1078 p1078) p1078) p1079 (node (node (node (node (node (node (node (node p1078 p1078) p1078) (node (node p1078 p1078) p1078)) (node (node p1078 p1078) p1078)) p1079) p1080) (node (node (node (node (node p1078 p1078) p1078) (node (node p1078 p1078) p1078)) (node (node p1078 p1078) p1078)) p1079)) p1065) hn275 hn276 hn277 hn278]
      by_cases hm279 : c5 p1064 p1063
      · obtain ⟨p1081, p1082, p1083, p1084, ea280, eb281⟩ := c5_elim hm279
        have e282 := (ea280).symm
        subst e282
        have e283 := eb281
        subst e283
        rw [op_c5 p1081 p1082 p1063 p1084 hm243 hm252 hm261 hm270]
        have hn284 := ref62 p1063 p1081 p1082 p1084 p1065
        have hn285 := ref63 p1063 p1081 p1082 p1084 p1065
        have hn286 := ref64 p1063 p1081 p1082 p1084 p1065
        have hn287 := ref65 p1063 p1081 p1082 p1084 p1065
        rw [op_c5 p1063 (node (node (node p1081 p1081) p1081) (node (node (node p1082 p1082) p1082) p1063)) p1084 (node (node p1063 (node (node (node (node (node (node p1081 p1081) p1081) (node (node (node p1082 p1082) p1082) p1063)) (node (node (node p1081 p1081) p1081) (node (node (node p1082 p1082) p1082) p1063))) (node (node (node p1081 p1081) p1081) (node (node (node p1082 p1082) p1082) p1063))) p1084)) p1065) hn284 hn285 hn286 hn287]
      rw [op_free hm243 hm252 hm261 hm270 hm279]
      have hn288 := ref66 p1063 p1064 p1065
      have hn289 := ref67 p1063 p1064 p1065
      rw [op_c3 p1063 p1064 (node (node p1063 p1064) p1065) p1063 hn288 hn289]
    by_cases hm290 : c2 v2 (node (node (node p1063 p1063) p1063) p1064)
    · obtain ⟨p1085, p1086, ea291, eb292⟩ := c2_elim hm290
      have e293 := (ea291).symm
      subst e293
      have e294 := eb292
      subst e294
      rw [op_c2 p1085 (node (node (node p1063 p1063) p1063) p1064) hm234]
      by_cases hm295 : c1 p1064 (node (node (node p1063 p1063) p1063) p1064)
      · obtain ⟨p1087, p1088, p1089, ea296, eb297⟩ := c1_elim hm295
        have e298 := (ea296).symm
        subst e298
        have e299 := Tr.node.inj eb297
        have e300 := Tr.node.inj e299.1
        have e301 := e300.1
        subst e301
        have e302 := e300.2
        subst e302
        have e303 := e299.2
        subst e303
        rw [op_c1 (node p1063 p1063) p1063 (node (node (node (node p1063 p1063) (node p1063 p1063)) (node p1063 p1063)) p1063)]
        have hn304 := ref68 p1063 p1065
        have hn305 := ref69 p1063 p1065
        have hn306 := ref70 p1063 p1065
        have hn307 := ref71 p1063 p1065
        rw [op_c5 p1063 (node p1063 p1063) p1063 (node (node p1063 (node (node (node (node p1063 p1063) (node p1063 p1063)) (node p1063 p1063)) p1063)) p1065) hn304 hn305 hn306 hn307]
      have hn308 := ref72 p1064 p1063
      by_cases hm309 : c3 p1064 (node (node (node p1063 p1063) p1063) p1064)
      · obtain ⟨p1090, p1091, p1092, p1093, ea310, eb311⟩ := c3_elim hm309
        have e312 := (ea310).symm
        subst e312
        have e313 := Tr.node.inj eb311
        have e314 := e313.1
        subst e314
        have e315 := e313.2
        subst e315
        rw [op_c3 p1090 (node (node p1063 p1063) p1063) p1092 (node (node (node (node (node (node p1090 p1090) p1090) (node (node p1063 p1063) p1063)) (node (node (node p1090 p1090) p1090) (node (node p1063 p1063) p1063))) (node (node (node p1090 p1090) p1090) (node (node p1063 p1063) p1063))) p1092) hm295 hn308]
        have hn316 := ref73 p1063 p1090 p1092 p1065
        have hn317 := ref74 p1063 p1090 p1092 p1065
        have hn318 := ref75 p1063 p1090 p1092 p1065
        have hn319 := ref76 p1063 p1090 p1092 p1065
        rw [op_c5 p1063 (node (node (node p1090 p1090) p1090) (node (node p1063 p1063) p1063)) p1092 (node (node p1063 (node (node (node (node (node (node p1090 p1090) p1090) (node (node p1063 p1063) p1063)) (node (node (node p1090 p1090) p1090) (node (node p1063 p1063) p1063))) (node (node (node p1090 p1090) p1090) (node (node p1063 p1063) p1063))) p1092)) p1065) hn316 hn317 hn318 hn319]
      have hn320 := ref77 p1064 p1063
      have hn321 := ref78 p1064 p1063
      rw [op_free hm295 hn308 hm309 hn320 hn321]
      have hn322 := ref79 p1063 p1064 p1065
      have hn323 := ref80 p1063 p1064 p1065
      rw [op_c3 p1063 p1064 (node (node p1063 p1064) p1065) (node (node (node p1063 p1063) p1063) p1064) hn322 hn323]
    by_cases hm324 : c3 v2 (node (node (node p1063 p1063) p1063) p1064)
    · obtain ⟨p1094, p1095, p1096, p1097, ea325, eb326⟩ := c3_elim hm324
      have e327 := (ea325).symm
      subst e327
      have e328 := Tr.node.inj eb326
      have e329 := e328.1
      subst e329
      have e330 := e328.2
      subst e330
      rw [op_c3 p1094 (node (node p1063 p1063) p1063) p1096 p1064 hm234 hm290]
      by_cases hm331 : c1 p1064 p1096
      · obtain ⟨p1098, p1099, p1100, ea332, eb333⟩ := c1_elim hm331
        have e334 := (ea332).symm
        subst e334
        have e335 := (eb333).symm
        subst e335
        rw [op_c1 p1098 p1099 p1100]
        have hn336 := ref81 p1063 p1098 p1099 p1065
        have hn337 := ref82 p1063 p1098 p1099 p1065
        have hn338 := ref83 p1063 p1098 p1099 p1065
        have hn339 := ref84 p1063 p1098 p1099 p1065
        rw [op_c5 p1063 p1098 p1099 (node (node p1063 (node (node (node p1098 p1098) p1098) p1099)) p1065) hn336 hn337 hn338 hn339]
      by_cases hm340 : c2 p1064 p1096
      · obtain ⟨p1101, p1102, ea341, eb342⟩ := c2_elim hm340
        have e343 := (ea341).symm
        subst e343
        have e344 := eb342
        subst e344
        rw [op_c2 p1101 p1096 hm331]
        have hn345 := ref85 p1063 p1101 p1096 p1065
        have hn346 := ref86 p1063 p1101 p1096 p1065
        have hn347 := ref87 p1063 p1101 p1096 p1065
        have hn348 := ref88 p1063 p1101 p1096 p1065
        rw [op_c5 p1063 (node (node p1101 p1101) p1101) p1096 (node (node p1063 (node (node (node (node (node p1101 p1101) p1101) (node (node p1101 p1101) p1101)) (node (node p1101 p1101) p1101)) p1096)) p1065) hn345 hn346 hn347 hn348]
      by_cases hm349 : c3 p1064 p1096
      · obtain ⟨p1103, p1104, p1105, p1106, ea350, eb351⟩ := c3_elim hm349
        have e352 := (ea350).symm
        subst e352
        have e353 := (eb351).symm
        subst e353
        rw [op_c3 p1103 p1104 p1105 p1106 hm331 hm340]
        have hn354 := ref89 p1063 p1103 p1104 p1105 p1065
        have hn355 := ref90 p1063 p1103 p1104 p1105 p1065
        have hn356 := ref91 p1063 p1103 p1104 p1105 p1065
        have hn357 := ref92 p1063 p1103 p1104 p1105 p1065
        rw [op_c5 p1063 (node (node (node p1103 p1103) p1103) p1104) p1105 (node (node p1063 (node (node (node (node (node (node p1103 p1103) p1103) p1104) (node (node (node p1103 p1103) p1103) p1104)) (node (node (node p1103 p1103) p1103) p1104)) p1105)) p1065) hn354 hn355 hn356 hn357]
      by_cases hm358 : c4 p1064 p1096
      · obtain ⟨p1107, p1108, p1109, ea359, eb360⟩ := c4_elim hm358
        have e361 := (ea359).symm
        subst e361
        have e362 := (eb360).symm
        subst e362
        rw [op_c4 p1107 p1108 p1109 hm331 hm340 hm349]
        have hn363 := ref85 p1063 p1107 p1108 p1065
        have hn364 := ref86 p1063 p1107 p1108 p1065
        have hn365 := ref87 p1063 p1107 p1108 p1065
        have hn366 := ref88 p1063 p1107 p1108 p1065
        rw [op_c5 p1063 (node (node p1107 p1107) p1107) p1108 (node (node p1063 (node (node (node (node (node p1107 p1107) p1107) (node (node p1107 p1107) p1107)) (node (node p1107 p1107) p1107)) p1108)) p1065) hn363 hn364 hn365 hn366]
      by_cases hm367 : c5 p1064 p1096
      · obtain ⟨p1110, p1111, p1112, p1113, ea368, eb369⟩ := c5_elim hm367
        have e370 := (ea368).symm
        subst e370
        have e371 := eb369
        subst e371
        rw [op_c5 p1110 p1111 p1096 p1113 hm331 hm340 hm349 hm358]
        have hn372 := ref93 p1063 p1110 p1111 p1096 p1113 p1065
        have hn373 := ref94 p1063 p1110 p1111 p1096 p1113 p1065
        have hn374 := ref95 p1063 p1110 p1111 p1096 p1113 p1065
        have hn375 := ref96 p1063 p1110 p1111 p1096 p1113 p1065
        rw [op_c5 p1063 (node (node (node p1110 p1110) p1110) (node (node (node p1111 p1111) p1111) p1096)) p1113 (node (node p1063 (node (node (node (node (node (node p1110 p1110) p1110) (node (node (node p1111 p1111) p1111) p1096)) (node (node (node p1110 p1110) p1110) (node (node (node p1111 p1111) p1111) p1096))) (node (node (node p1110 p1110) p1110) (node (node (node p1111 p1111) p1111) p1096))) p1113)) p1065) hn372 hn373 hn374 hn375]
      rw [op_free hm331 hm340 hm349 hm358 hm367]
      have hn376 := ref97 p1063 p1064 p1065 p1096
      have hn377 := ref98 p1063 p1064 p1065 p1096
      rw [op_c3 p1063 p1064 (node (node p1063 p1064) p1065) p1096 hn376 hn377]
    have hn378 := ref99 v2 p1063 p1064
    by_cases hm379 : c5 v2 (node (node (node p1063 p1063) p1063) p1064)
    · obtain ⟨p1114, p1115, p1116, p1117, ea380, eb381⟩ := c5_elim hm379
      have e382 := (ea380).symm
      subst e382
      have e383 := eb381
      subst e383
      rw [op_c5 p1114 p1115 (node (node (node p1063 p1063) p1063) p1064) p1117 hm234 hm290 hm324 hn378]
      by_cases hm384 : c1 p1064 p1117
      · obtain ⟨p1118, p1119, p1120, ea385, eb386⟩ := c1_elim hm384
        have e387 := (ea385).symm
        subst e387
        have e388 := (eb386).symm
        subst e388
        rw [op_c1 p1118 p1119 p1120]
        have hn389 := ref81 p1063 p1118 p1119 p1065
        have hn390 := ref82 p1063 p1118 p1119 p1065
        have hn391 := ref83 p1063 p1118 p1119 p1065
        have hn392 := ref84 p1063 p1118 p1119 p1065
        rw [op_c5 p1063 p1118 p1119 (node (node p1063 (node (node (node p1118 p1118) p1118) p1119)) p1065) hn389 hn390 hn391 hn392]
      by_cases hm393 : c2 p1064 p1117
      · obtain ⟨p1121, p1122, ea394, eb395⟩ := c2_elim hm393
        have e396 := (ea394).symm
        subst e396
        have e397 := eb395
        subst e397
        rw [op_c2 p1121 p1117 hm384]
        have hn398 := ref85 p1063 p1121 p1117 p1065
        have hn399 := ref86 p1063 p1121 p1117 p1065
        have hn400 := ref87 p1063 p1121 p1117 p1065
        have hn401 := ref88 p1063 p1121 p1117 p1065
        rw [op_c5 p1063 (node (node p1121 p1121) p1121) p1117 (node (node p1063 (node (node (node (node (node p1121 p1121) p1121) (node (node p1121 p1121) p1121)) (node (node p1121 p1121) p1121)) p1117)) p1065) hn398 hn399 hn400 hn401]
      by_cases hm402 : c3 p1064 p1117
      · obtain ⟨p1123, p1124, p1125, p1126, ea403, eb404⟩ := c3_elim hm402
        have e405 := (ea403).symm
        subst e405
        have e406 := (eb404).symm
        subst e406
        rw [op_c3 p1123 p1124 p1125 p1126 hm384 hm393]
        have hn407 := ref89 p1063 p1123 p1124 p1125 p1065
        have hn408 := ref90 p1063 p1123 p1124 p1125 p1065
        have hn409 := ref91 p1063 p1123 p1124 p1125 p1065
        have hn410 := ref92 p1063 p1123 p1124 p1125 p1065
        rw [op_c5 p1063 (node (node (node p1123 p1123) p1123) p1124) p1125 (node (node p1063 (node (node (node (node (node (node p1123 p1123) p1123) p1124) (node (node (node p1123 p1123) p1123) p1124)) (node (node (node p1123 p1123) p1123) p1124)) p1125)) p1065) hn407 hn408 hn409 hn410]
      by_cases hm411 : c4 p1064 p1117
      · obtain ⟨p1127, p1128, p1129, ea412, eb413⟩ := c4_elim hm411
        have e414 := (ea412).symm
        subst e414
        have e415 := (eb413).symm
        subst e415
        rw [op_c4 p1127 p1128 p1129 hm384 hm393 hm402]
        have hn416 := ref85 p1063 p1127 p1128 p1065
        have hn417 := ref86 p1063 p1127 p1128 p1065
        have hn418 := ref87 p1063 p1127 p1128 p1065
        have hn419 := ref88 p1063 p1127 p1128 p1065
        rw [op_c5 p1063 (node (node p1127 p1127) p1127) p1128 (node (node p1063 (node (node (node (node (node p1127 p1127) p1127) (node (node p1127 p1127) p1127)) (node (node p1127 p1127) p1127)) p1128)) p1065) hn416 hn417 hn418 hn419]
      by_cases hm420 : c5 p1064 p1117
      · obtain ⟨p1130, p1131, p1132, p1133, ea421, eb422⟩ := c5_elim hm420
        have e423 := (ea421).symm
        subst e423
        have e424 := eb422
        subst e424
        rw [op_c5 p1130 p1131 p1117 p1133 hm384 hm393 hm402 hm411]
        have hn425 := ref93 p1063 p1130 p1131 p1117 p1133 p1065
        have hn426 := ref94 p1063 p1130 p1131 p1117 p1133 p1065
        have hn427 := ref95 p1063 p1130 p1131 p1117 p1133 p1065
        have hn428 := ref96 p1063 p1130 p1131 p1117 p1133 p1065
        rw [op_c5 p1063 (node (node (node p1130 p1130) p1130) (node (node (node p1131 p1131) p1131) p1117)) p1133 (node (node p1063 (node (node (node (node (node (node p1130 p1130) p1130) (node (node (node p1131 p1131) p1131) p1117)) (node (node (node p1130 p1130) p1130) (node (node (node p1131 p1131) p1131) p1117))) (node (node (node p1130 p1130) p1130) (node (node (node p1131 p1131) p1131) p1117))) p1133)) p1065) hn425 hn426 hn427 hn428]
      rw [op_free hm384 hm393 hm402 hm411 hm420]
      have hn429 := ref97 p1063 p1064 p1065 p1117
      have hn430 := ref98 p1063 p1064 p1065 p1117
      rw [op_c3 p1063 p1064 (node (node p1063 p1064) p1065) p1117 hn429 hn430]
    rw [op_free hm234 hm290 hm324 hn378 hm379]
    by_cases hm431 : c1 p1064 (node v2 (node (node (node p1063 p1063) p1063) p1064))
    · obtain ⟨p1134, p1135, p1136, ea432, eb433⟩ := c1_elim hm431
      have e434 := (ea432).symm
      subst e434
      have e435 := Tr.node.inj eb433
      have e436 := (e435.1).symm
      subst e436
      have e437 := e435.2
      subst e437
      rw [op_c1 p1134 p1135 (node (node (node p1063 p1063) p1063) (node (node (node p1134 p1134) p1134) p1135))]
      have hn438 := ref81 p1063 p1134 p1135 p1065
      have hn439 := ref82 p1063 p1134 p1135 p1065
      have hn440 := ref83 p1063 p1134 p1135 p1065
      have hn441 := ref84 p1063 p1134 p1135 p1065
      rw [op_c5 p1063 p1134 p1135 (node (node p1063 (node (node (node p1134 p1134) p1134) p1135)) p1065) hn438 hn439 hn440 hn441]
    have hn442 := ref100 p1064 v2 p1063
    by_cases hm443 : c3 p1064 (node v2 (node (node (node p1063 p1063) p1063) p1064))
    · obtain ⟨p1137, p1138, p1139, p1140, ea444, eb445⟩ := c3_elim hm443
      have e446 := (ea444).symm
      subst e446
      have e447 := Tr.node.inj eb445
      have e448 := e447.1
      subst e448
      have e449 := e447.2
      subst e449
      rw [op_c3 p1137 v2 p1139 (node (node (node p1063 p1063) p1063) (node (node (node (node (node (node p1137 p1137) p1137) v2) (node (node (node p1137 p1137) p1137) v2)) (node (node (node p1137 p1137) p1137) v2)) p1139)) hm431 hn442]
      have hn450 := ref89 p1063 p1137 v2 p1139 p1065
      have hn451 := ref90 p1063 p1137 v2 p1139 p1065
      have hn452 := ref91 p1063 p1137 v2 p1139 p1065
      have hn453 := ref92 p1063 p1137 v2 p1139 p1065
      rw [op_c5 p1063 (node (node (node p1137 p1137) p1137) v2) p1139 (node (node p1063 (node (node (node (node (node (node p1137 p1137) p1137) v2) (node (node (node p1137 p1137) p1137) v2)) (node (node (node p1137 p1137) p1137) v2)) p1139)) p1065) hn450 hn451 hn452 hn453]
    by_cases hm454 : c4 p1064 (node v2 (node (node (node p1063 p1063) p1063) p1064))
    · obtain ⟨p1141, p1142, p1143, ea455, eb456⟩ := c4_elim hm454
      have e457 := (ea455).symm
      subst e457
      have e458 := Tr.node.inj eb456
      have e459 := (e458.1).symm
      subst e459
      have e460 := e458.2
      subst e460
      rw [op_c4 p1141 p1142 (node (node (node p1063 p1063) p1063) (node (node (node (node (node p1141 p1141) p1141) (node (node p1141 p1141) p1141)) (node (node p1141 p1141) p1141)) p1142)) hm431 hn442 hm443]
      have hn461 := ref85 p1063 p1141 p1142 p1065
      have hn462 := ref86 p1063 p1141 p1142 p1065
      have hn463 := ref87 p1063 p1141 p1142 p1065
      have hn464 := ref88 p1063 p1141 p1142 p1065
      rw [op_c5 p1063 (node (node p1141 p1141) p1141) p1142 (node (node p1063 (node (node (node (node (node p1141 p1141) p1141) (node (node p1141 p1141) p1141)) (node (node p1141 p1141) p1141)) p1142)) p1065) hn461 hn462 hn463 hn464]
    have hn465 := ref101 p1064 v2 p1063
    rw [op_free hm431 hn442 hm443 hm454 hn465]
    have hn466 := ref102 p1063 p1064 p1065 v2
    have hn467 := ref103 p1063 p1064 p1065 v2
    rw [op_c3 p1063 p1064 (node (node p1063 p1064) p1065) (node v2 (node (node (node p1063 p1063) p1063) p1064)) hn466 hn467]
  by_cases hm468 : c2 v1 v0
  · obtain ⟨p1144, p1145, ea469, eb470⟩ := c2_elim hm468
    have e471 := (ea469).symm
    subst e471
    have e472 := eb470
    subst e472
    rw [op_c2 p1144 v0 hm229]
    by_cases hm473 : c1 v2 (node (node (node (node (node p1144 p1144) p1144) (node (node p1144 p1144) p1144)) (node (node p1144 p1144) p1144)) v0)
    · obtain ⟨p1146, p1147, p1148, ea474, eb475⟩ := c1_elim hm473
      have e476 := (ea474).symm
      subst e476
      have e477 := Tr.node.inj eb475
      have e478 := Tr.node.inj e477.1
      have e479 := e478.1
      subst e479
      have e480 := e478.2
      subst e480
      have e481 := e477.2
      subst e481
      rw [op_c1 (node (node (node p1144 p1144) p1144) (node (node p1144 p1144) p1144)) (node (node p1144 p1144) p1144) v0]
      by_cases hm482 : c1 v0 (node (node p1144 p1144) p1144)
      · obtain ⟨p1149, p1150, p1151, ea483, eb484⟩ := c1_elim hm482
        have e485 := (ea483).symm
        subst e485
        have e486 := Tr.node.inj eb484
        have e487 := Tr.node.inj e486.1
        have e488 := e487.1
        subst e488
        have e489 := e487.2
        subst e489
        have e490 := e486.2
        subst e490
        rw [op_c1 p1144 p1144 p1144]
        have hn491 := ref104 p1144
        have hn492 := ref105 p1144
        have hn493 := ref106 p1144
        have hn494 := ref107 p1144
        rw [op_c5 (node (node p1144 p1144) p1144) p1144 p1144 (node (node (node p1144 p1144) p1144) p1144) hn491 hn492 hn493 hn494]
      by_cases hm495 : c2 v0 (node (node p1144 p1144) p1144)
      · obtain ⟨p1152, p1153, ea496, eb497⟩ := c2_elim hm495
        have e498 := (ea496).symm
        subst e498
        have e499 := eb497
        subst e499
        rw [op_c2 p1152 (node (node p1144 p1144) p1144) hm482]
        have hn500 := ref108 p1144 p1152
        have hn501 := ref109 p1144 p1152
        have hn502 := ref110 p1144 p1152
        have hn503 := ref111 p1144 p1152
        rw [op_c5 (node (node p1144 p1144) p1144) (node (node p1152 p1152) p1152) (node (node p1144 p1144) p1144) (node (node (node (node (node p1152 p1152) p1152) (node (node p1152 p1152) p1152)) (node (node p1152 p1152) p1152)) (node (node p1144 p1144) p1144)) hn500 hn501 hn502 hn503]
      by_cases hm504 : c3 v0 (node (node p1144 p1144) p1144)
      · obtain ⟨p1154, p1155, p1156, p1157, ea505, eb506⟩ := c3_elim hm504
        have e507 := (ea505).symm
        subst e507
        have e508 := Tr.node.inj eb506
        have e509 := e508.1
        subst e509
        have e510 := e508.2
        subst e510
        rw [op_c3 p1154 (node p1144 p1144) p1156 p1144 hm482 hm495]
        have hn511 := ref112 p1144 p1154 p1156
        have hn512 := ref113 p1144 p1154 p1156
        have hn513 := ref114 p1144 p1154 p1156
        have hn514 := ref115 p1144 p1154 p1156
        rw [op_c5 (node (node p1144 p1144) p1144) (node (node (node p1154 p1154) p1154) (node p1144 p1144)) p1156 (node (node (node (node (node (node p1154 p1154) p1154) (node p1144 p1144)) (node (node (node p1154 p1154) p1154) (node p1144 p1144))) (node (node (node p1154 p1154) p1154) (node p1144 p1144))) p1156) hn511 hn512 hn513 hn514]
      have hn515 := ref116 v0 p1144 hv1
      by_cases hm516 : c5 v0 (node (node p1144 p1144) p1144)
      · obtain ⟨p1158, p1159, p1160, p1161, ea517, eb518⟩ := c5_elim hm516
        have e519 := (ea517).symm
        subst e519
        have e520 := eb518
        subst e520
        rw [op_c5 p1158 p1159 (node (node p1144 p1144) p1144) p1161 hm482 hm495 hm504 hn515]
        have hn521 := ref117 p1144 p1158 p1159 p1161
        have hn522 := ref118 p1144 p1158 p1159 p1161
        have hn523 := ref119 p1144 p1158 p1159 p1161
        have hn524 := ref120 p1144 p1158 p1159 p1161
        rw [op_c5 (node (node p1144 p1144) p1144) (node (node (node p1158 p1158) p1158) (node (node (node p1159 p1159) p1159) (node (node p1144 p1144) p1144))) p1161 (node (node (node (node (node (node p1158 p1158) p1158) (node (node (node p1159 p1159) p1159) (node (node p1144 p1144) p1144))) (node (node (node p1158 p1158) p1158) (node (node (node p1159 p1159) p1159) (node (node p1144 p1144) p1144)))) (node (node (node p1158 p1158) p1158) (node (node (node p1159 p1159) p1159) (node (node p1144 p1144) p1144)))) p1161) hn521 hn522 hn523 hn524]
      rw [op_free hm482 hm495 hm504 hn515 hm516]
      have hn525 := ref121 p1144 v0
      have hn526 := ref122 p1144 v0
      rw [op_c3 (node (node p1144 p1144) p1144) v0 v0 (node (node p1144 p1144) p1144) hn525 hn526]
    by_cases hm527 : c2 v2 (node (node (node (node (node p1144 p1144) p1144) (node (node p1144 p1144) p1144)) (node (node p1144 p1144) p1144)) v0)
    · obtain ⟨p1162, p1163, ea528, eb529⟩ := c2_elim hm527
      have e530 := (ea528).symm
      subst e530
      have e531 := eb529
      subst e531
      rw [op_c2 p1162 (node (node (node (node (node p1144 p1144) p1144) (node (node p1144 p1144) p1144)) (node (node p1144 p1144) p1144)) v0) hm473]
      by_cases hm532 : c1 v0 (node (node (node (node (node p1144 p1144) p1144) (node (node p1144 p1144) p1144)) (node (node p1144 p1144) p1144)) v0)
      · obtain ⟨p1164, p1165, p1166, ea533, eb534⟩ := c1_elim hm532
        have e535 := (ea533).symm
        subst e535
        have e536 := Tr.node.inj eb534
        have e537 := Tr.node.inj e536.1
        have e538 := e537.1
        subst e538
        have e539 := e537.2
        subst e539
        have e540 := e536.2
        subst e540
        rw [op_c1 (node (node (node p1144 p1144) p1144) (node (node p1144 p1144) p1144)) (node (node p1144 p1144) p1144) (node (node (node (node (node (node p1144 p1144) p1144) (node (node p1144 p1144) p1144)) (node (node (node p1144 p1144) p1144) (node (node p1144 p1144) p1144))) (node (node (node p1144 p1144) p1144) (node (node p1144 p1144) p1144))) (node (node p1144 p1144) p1144))]
        have hn541 := ref123 p1144
        have hn542 := ref124 p1144
        have hn543 := ref125 p1144
        have hn544 := ref126 p1144
        rw [op_c5 (node (node p1144 p1144) p1144) (node (node (node p1144 p1144) p1144) (node (node p1144 p1144) p1144)) (node (node p1144 p1144) p1144) (node (node (node (node (node (node p1144 p1144) p1144) (node (node p1144 p1144) p1144)) (node (node (node p1144 p1144) p1144) (node (node p1144 p1144) p1144))) (node (node (node p1144 p1144) p1144) (node (node p1144 p1144) p1144))) (node (node p1144 p1144) p1144)) hn541 hn542 hn543 hn544]
      have hn545 := ref127 v0 p1144
      by_cases hm546 : c3 v0 (node (node (node (node (node p1144 p1144) p1144) (node (node p1144 p1144) p1144)) (node (node p1144 p1144) p1144)) v0)
      · obtain ⟨p1167, p1168, p1169, p1170, ea547, eb548⟩ := c3_elim hm546
        have e549 := (ea547).symm
        subst e549
        have e550 := Tr.node.inj eb548
        have e551 := e550.1
        subst e551
        have e552 := e550.2
        subst e552
        rw [op_c3 p1167 (node (node (node (node p1144 p1144) p1144) (node (node p1144 p1144) p1144)) (node (node p1144 p1144) p1144)) p1169 (node (node (node (node (node (node p1167 p1167) p1167) (node (node (node (node p1144 p1144) p1144) (node (node p1144 p1144) p1144)) (node (node p1144 p1144) p1144))) (node (node (node p1167 p1167) p1167) (node (node (node (node p1144 p1144) p1144) (node (node p1144 p1144) p1144)) (node (node p1144 p1144) p1144)))) (node (node (node p1167 p1167) p1167) (node (node (node (node p1144 p1144) p1144) (node (node p1144 p1144) p1144)) (node (node p1144 p1144) p1144)))) p1169) hm532 hn545]
        have hn553 := ref128 p1144 p1167 p1169
        have hn554 := ref129 p1144 p1167 p1169
        have hn555 := ref130 p1144 p1167 p1169
        have hn556 := ref131 p1144 p1167 p1169
        rw [op_c5 (node (node p1144 p1144) p1144) (node (node (node p1167 p1167) p1167) (node (node (node (node p1144 p1144) p1144) (node (node p1144 p1144) p1144)) (node (node p1144 p1144) p1144))) p1169 (node (node (node (node (node (node p1167 p1167) p1167) (node (node (node (node p1144 p1144) p1144) (node (node p1144 p1144) p1144)) (node (node p1144 p1144) p1144))) (node (node (node p1167 p1167) p1167) (node (node (node (node p1144 p1144) p1144) (node (node p1144 p1144) p1144)) (node (node p1144 p1144) p1144)))) (node (node (node p1167 p1167) p1167) (node (node (node (node p1144 p1144) p1144) (node (node p1144 p1144) p1144)) (node (node p1144 p1144) p1144)))) p1169) hn553 hn554 hn555 hn556]
      have hn557 := ref132 v0 p1144
      have hn558 := ref133 v0 p1144
      rw [op_free hm532 hn545 hm546 hn557 hn558]
      have hn559 := ref134 p1144 v0
      have hn560 := ref135 p1144 v0
      rw [op_c3 (node (node p1144 p1144) p1144) v0 v0 (node (node (node (node (node p1144 p1144) p1144) (node (node p1144 p1144) p1144)) (node (node p1144 p1144) p1144)) v0) hn559 hn560]
    by_cases hm561 : c3 v2 (node (node (node (node (node p1144 p1144) p1144) (node (node p1144 p1144) p1144)) (node (node p1144 p1144) p1144)) v0)
    · obtain ⟨p1171, p1172, p1173, p1174, ea562, eb563⟩ := c3_elim hm561
      have e564 := (ea562).symm
      subst e564
      have e565 := Tr.node.inj eb563
      have e566 := e565.1
      subst e566
      have e567 := e565.2
      subst e567
      rw [op_c3 p1171 (node (node (node (node p1144 p1144) p1144) (node (node p1144 p1144) p1144)) (node (node p1144 p1144) p1144)) p1173 v0 hm473 hm527]
      by_cases hm568 : c1 v0 p1173
      · obtain ⟨p1175, p1176, p1177, ea569, eb570⟩ := c1_elim hm568
        have e571 := (ea569).symm
        subst e571
        have e572 := (eb570).symm
        subst e572
        rw [op_c1 p1175 p1176 p1177]
        have hn573 := ref136 p1144 p1175 p1176
        have hn574 := ref137 p1144 p1175 p1176
        have hn575 := ref138 p1144 p1175 p1176
        have hn576 := ref139 p1144 p1175 p1176
        rw [op_c5 (node (node p1144 p1144) p1144) p1175 p1176 (node (node (node p1175 p1175) p1175) p1176) hn573 hn574 hn575 hn576]
      by_cases hm577 : c2 v0 p1173
      · obtain ⟨p1178, p1179, ea578, eb579⟩ := c2_elim hm577
        have e580 := (ea578).symm
        subst e580
        have e581 := eb579
        subst e581
        rw [op_c2 p1178 p1173 hm568]
        have hn582 := ref140 p1144 p1178 p1173
        have hn583 := ref141 p1144 p1178 p1173
        have hn584 := ref142 p1144 p1178 p1173
        have hn585 := ref143 p1144 p1178 p1173
        rw [op_c5 (node (node p1144 p1144) p1144) (node (node p1178 p1178) p1178) p1173 (node (node (node (node (node p1178 p1178) p1178) (node (node p1178 p1178) p1178)) (node (node p1178 p1178) p1178)) p1173) hn582 hn583 hn584 hn585]
      by_cases hm586 : c3 v0 p1173
      · obtain ⟨p1180, p1181, p1182, p1183, ea587, eb588⟩ := c3_elim hm586
        have e589 := (ea587).symm
        subst e589
        have e590 := (eb588).symm
        subst e590
        rw [op_c3 p1180 p1181 p1182 p1183 hm568 hm577]
        have hn591 := ref144 p1144 p1180 p1181 p1182
        have hn592 := ref145 p1144 p1180 p1181 p1182
        have hn593 := ref146 p1144 p1180 p1181 p1182
        have hn594 := ref147 p1144 p1180 p1181 p1182
        rw [op_c5 (node (node p1144 p1144) p1144) (node (node (node p1180 p1180) p1180) p1181) p1182 (node (node (node (node (node (node p1180 p1180) p1180) p1181) (node (node (node p1180 p1180) p1180) p1181)) (node (node (node p1180 p1180) p1180) p1181)) p1182) hn591 hn592 hn593 hn594]
      by_cases hm595 : c4 v0 p1173
      · obtain ⟨p1184, p1185, p1186, ea596, eb597⟩ := c4_elim hm595
        have e598 := (ea596).symm
        subst e598
        have e599 := (eb597).symm
        subst e599
        rw [op_c4 p1184 p1185 p1186 hm568 hm577 hm586]
        have hn600 := ref140 p1144 p1184 p1185
        have hn601 := ref141 p1144 p1184 p1185
        have hn602 := ref142 p1144 p1184 p1185
        have hn603 := ref143 p1144 p1184 p1185
        rw [op_c5 (node (node p1144 p1144) p1144) (node (node p1184 p1184) p1184) p1185 (node (node (node (node (node p1184 p1184) p1184) (node (node p1184 p1184) p1184)) (node (node p1184 p1184) p1184)) p1185) hn600 hn601 hn602 hn603]
      by_cases hm604 : c5 v0 p1173
      · obtain ⟨p1187, p1188, p1189, p1190, ea605, eb606⟩ := c5_elim hm604
        have e607 := (ea605).symm
        subst e607
        have e608 := eb606
        subst e608
        rw [op_c5 p1187 p1188 p1173 p1190 hm568 hm577 hm586 hm595]
        have hn609 := ref148 p1144 p1187 p1188 p1173 p1190
        have hn610 := ref149 p1144 p1187 p1188 p1173 p1190
        have hn611 := ref150 p1144 p1187 p1188 p1173 p1190
        have hn612 := ref151 p1144 p1187 p1188 p1173 p1190
        rw [op_c5 (node (node p1144 p1144) p1144) (node (node (node p1187 p1187) p1187) (node (node (node p1188 p1188) p1188) p1173)) p1190 (node (node (node (node (node (node p1187 p1187) p1187) (node (node (node p1188 p1188) p1188) p1173)) (node (node (node p1187 p1187) p1187) (node (node (node p1188 p1188) p1188) p1173))) (node (node (node p1187 p1187) p1187) (node (node (node p1188 p1188) p1188) p1173))) p1190) hn609 hn610 hn611 hn612]
      rw [op_free hm568 hm577 hm586 hm595 hm604]
      have hn613 := ref152 p1144 v0 p1173
      have hn614 := ref153 p1144 v0 p1173
      rw [op_c3 (node (node p1144 p1144) p1144) v0 v0 p1173 hn613 hn614]
    have hn615 := ref154 v2 p1144 v0
    by_cases hm616 : c5 v2 (node (node (node (node (node p1144 p1144) p1144) (node (node p1144 p1144) p1144)) (node (node p1144 p1144) p1144)) v0)
    · obtain ⟨p1191, p1192, p1193, p1194, ea617, eb618⟩ := c5_elim hm616
      have e619 := (ea617).symm
      subst e619
      have e620 := eb618
      subst e620
      rw [op_c5 p1191 p1192 (node (node (node (node (node p1144 p1144) p1144) (node (node p1144 p1144) p1144)) (node (node p1144 p1144) p1144)) v0) p1194 hm473 hm527 hm561 hn615]
      by_cases hm621 : c1 v0 p1194
      · obtain ⟨p1195, p1196, p1197, ea622, eb623⟩ := c1_elim hm621
        have e624 := (ea622).symm
        subst e624
        have e625 := (eb623).symm
        subst e625
        rw [op_c1 p1195 p1196 p1197]
        have hn626 := ref136 p1144 p1195 p1196
        have hn627 := ref137 p1144 p1195 p1196
        have hn628 := ref138 p1144 p1195 p1196
        have hn629 := ref139 p1144 p1195 p1196
        rw [op_c5 (node (node p1144 p1144) p1144) p1195 p1196 (node (node (node p1195 p1195) p1195) p1196) hn626 hn627 hn628 hn629]
      by_cases hm630 : c2 v0 p1194
      · obtain ⟨p1198, p1199, ea631, eb632⟩ := c2_elim hm630
        have e633 := (ea631).symm
        subst e633
        have e634 := eb632
        subst e634
        rw [op_c2 p1198 p1194 hm621]
        have hn635 := ref140 p1144 p1198 p1194
        have hn636 := ref141 p1144 p1198 p1194
        have hn637 := ref142 p1144 p1198 p1194
        have hn638 := ref143 p1144 p1198 p1194
        rw [op_c5 (node (node p1144 p1144) p1144) (node (node p1198 p1198) p1198) p1194 (node (node (node (node (node p1198 p1198) p1198) (node (node p1198 p1198) p1198)) (node (node p1198 p1198) p1198)) p1194) hn635 hn636 hn637 hn638]
      by_cases hm639 : c3 v0 p1194
      · obtain ⟨p1200, p1201, p1202, p1203, ea640, eb641⟩ := c3_elim hm639
        have e642 := (ea640).symm
        subst e642
        have e643 := (eb641).symm
        subst e643
        rw [op_c3 p1200 p1201 p1202 p1203 hm621 hm630]
        have hn644 := ref144 p1144 p1200 p1201 p1202
        have hn645 := ref145 p1144 p1200 p1201 p1202
        have hn646 := ref146 p1144 p1200 p1201 p1202
        have hn647 := ref147 p1144 p1200 p1201 p1202
        rw [op_c5 (node (node p1144 p1144) p1144) (node (node (node p1200 p1200) p1200) p1201) p1202 (node (node (node (node (node (node p1200 p1200) p1200) p1201) (node (node (node p1200 p1200) p1200) p1201)) (node (node (node p1200 p1200) p1200) p1201)) p1202) hn644 hn645 hn646 hn647]
      by_cases hm648 : c4 v0 p1194
      · obtain ⟨p1204, p1205, p1206, ea649, eb650⟩ := c4_elim hm648
        have e651 := (ea649).symm
        subst e651
        have e652 := (eb650).symm
        subst e652
        rw [op_c4 p1204 p1205 p1206 hm621 hm630 hm639]
        have hn653 := ref140 p1144 p1204 p1205
        have hn654 := ref141 p1144 p1204 p1205
        have hn655 := ref142 p1144 p1204 p1205
        have hn656 := ref143 p1144 p1204 p1205
        rw [op_c5 (node (node p1144 p1144) p1144) (node (node p1204 p1204) p1204) p1205 (node (node (node (node (node p1204 p1204) p1204) (node (node p1204 p1204) p1204)) (node (node p1204 p1204) p1204)) p1205) hn653 hn654 hn655 hn656]
      by_cases hm657 : c5 v0 p1194
      · obtain ⟨p1207, p1208, p1209, p1210, ea658, eb659⟩ := c5_elim hm657
        have e660 := (ea658).symm
        subst e660
        have e661 := eb659
        subst e661
        rw [op_c5 p1207 p1208 p1194 p1210 hm621 hm630 hm639 hm648]
        have hn662 := ref148 p1144 p1207 p1208 p1194 p1210
        have hn663 := ref149 p1144 p1207 p1208 p1194 p1210
        have hn664 := ref150 p1144 p1207 p1208 p1194 p1210
        have hn665 := ref151 p1144 p1207 p1208 p1194 p1210
        rw [op_c5 (node (node p1144 p1144) p1144) (node (node (node p1207 p1207) p1207) (node (node (node p1208 p1208) p1208) p1194)) p1210 (node (node (node (node (node (node p1207 p1207) p1207) (node (node (node p1208 p1208) p1208) p1194)) (node (node (node p1207 p1207) p1207) (node (node (node p1208 p1208) p1208) p1194))) (node (node (node p1207 p1207) p1207) (node (node (node p1208 p1208) p1208) p1194))) p1210) hn662 hn663 hn664 hn665]
      rw [op_free hm621 hm630 hm639 hm648 hm657]
      have hn666 := ref152 p1144 v0 p1194
      have hn667 := ref153 p1144 v0 p1194
      rw [op_c3 (node (node p1144 p1144) p1144) v0 v0 p1194 hn666 hn667]
    rw [op_free hm473 hm527 hm561 hn615 hm616]
    by_cases hm668 : c1 v0 (node v2 (node (node (node (node (node p1144 p1144) p1144) (node (node p1144 p1144) p1144)) (node (node p1144 p1144) p1144)) v0))
    · obtain ⟨p1211, p1212, p1213, ea669, eb670⟩ := c1_elim hm668
      have e671 := (ea669).symm
      subst e671
      have e672 := Tr.node.inj eb670
      have e673 := (e672.1).symm
      subst e673
      have e674 := e672.2
      subst e674
      rw [op_c1 p1211 p1212 (node (node (node (node (node p1144 p1144) p1144) (node (node p1144 p1144) p1144)) (node (node p1144 p1144) p1144)) (node (node (node p1211 p1211) p1211) p1212))]
      have hn675 := ref136 p1144 p1211 p1212
      have hn676 := ref137 p1144 p1211 p1212
      have hn677 := ref138 p1144 p1211 p1212
      have hn678 := ref139 p1144 p1211 p1212
      rw [op_c5 (node (node p1144 p1144) p1144) p1211 p1212 (node (node (node p1211 p1211) p1211) p1212) hn675 hn676 hn677 hn678]
    have hn679 := ref155 v0 v2 p1144
    by_cases hm680 : c3 v0 (node v2 (node (node (node (node (node p1144 p1144) p1144) (node (node p1144 p1144) p1144)) (node (node p1144 p1144) p1144)) v0))
    · obtain ⟨p1214, p1215, p1216, p1217, ea681, eb682⟩ := c3_elim hm680
      have e683 := (ea681).symm
      subst e683
      have e684 := Tr.node.inj eb682
      have e685 := e684.1
      subst e685
      have e686 := e684.2
      subst e686
      rw [op_c3 p1214 v2 p1216 (node (node (node (node (node p1144 p1144) p1144) (node (node p1144 p1144) p1144)) (node (node p1144 p1144) p1144)) (node (node (node (node (node (node p1214 p1214) p1214) v2) (node (node (node p1214 p1214) p1214) v2)) (node (node (node p1214 p1214) p1214) v2)) p1216)) hm668 hn679]
      have hn687 := ref144 p1144 p1214 v2 p1216
      have hn688 := ref145 p1144 p1214 v2 p1216
      have hn689 := ref146 p1144 p1214 v2 p1216
      have hn690 := ref147 p1144 p1214 v2 p1216
      rw [op_c5 (node (node p1144 p1144) p1144) (node (node (node p1214 p1214) p1214) v2) p1216 (node (node (node (node (node (node p1214 p1214) p1214) v2) (node (node (node p1214 p1214) p1214) v2)) (node (node (node p1214 p1214) p1214) v2)) p1216) hn687 hn688 hn689 hn690]
    by_cases hm691 : c4 v0 (node v2 (node (node (node (node (node p1144 p1144) p1144) (node (node p1144 p1144) p1144)) (node (node p1144 p1144) p1144)) v0))
    · obtain ⟨p1218, p1219, p1220, ea692, eb693⟩ := c4_elim hm691
      have e694 := (ea692).symm
      subst e694
      have e695 := Tr.node.inj eb693
      have e696 := (e695.1).symm
      subst e696
      have e697 := e695.2
      subst e697
      rw [op_c4 p1218 p1219 (node (node (node (node (node p1144 p1144) p1144) (node (node p1144 p1144) p1144)) (node (node p1144 p1144) p1144)) (node (node (node (node (node p1218 p1218) p1218) (node (node p1218 p1218) p1218)) (node (node p1218 p1218) p1218)) p1219)) hm668 hn679 hm680]
      have hn698 := ref140 p1144 p1218 p1219
      have hn699 := ref141 p1144 p1218 p1219
      have hn700 := ref142 p1144 p1218 p1219
      have hn701 := ref143 p1144 p1218 p1219
      rw [op_c5 (node (node p1144 p1144) p1144) (node (node p1218 p1218) p1218) p1219 (node (node (node (node (node p1218 p1218) p1218) (node (node p1218 p1218) p1218)) (node (node p1218 p1218) p1218)) p1219) hn698 hn699 hn700 hn701]
    have hn702 := ref156 v0 v2 p1144
    rw [op_free hm668 hn679 hm680 hm691 hn702]
    have hn703 := ref157 p1144 v0 v2
    have hn704 := ref158 p1144 v0 v2
    rw [op_c3 (node (node p1144 p1144) p1144) v0 v0 (node v2 (node (node (node (node (node p1144 p1144) p1144) (node (node p1144 p1144) p1144)) (node (node p1144 p1144) p1144)) v0)) hn703 hn704]
  by_cases hm705 : c3 v1 v0
  · obtain ⟨p1221, p1222, p1223, p1224, ea706, eb707⟩ := c3_elim hm705
    have e708 := (ea706).symm
    subst e708
    have e709 := (eb707).symm
    subst e709
    rw [op_c3 p1221 p1222 p1223 p1224 hm229 hm468]
    by_cases hm710 : c1 v2 (node (node (node (node (node (node p1221 p1221) p1221) p1222) (node (node (node p1221 p1221) p1221) p1222)) (node (node (node p1221 p1221) p1221) p1222)) p1223)
    · obtain ⟨p1225, p1226, p1227, ea711, eb712⟩ := c1_elim hm710
      have e713 := (ea711).symm
      subst e713
      have e714 := Tr.node.inj eb712
      have e715 := Tr.node.inj e714.1
      have e716 := e715.1
      subst e716
      have e717 := e715.2
      subst e717
      have e718 := e714.2
      subst e718
      rw [op_c1 (node (node (node (node p1221 p1221) p1221) p1222) (node (node (node p1221 p1221) p1221) p1222)) (node (node (node p1221 p1221) p1221) p1222) p1223]
      by_cases hm719 : c1 p1223 (node (node (node p1221 p1221) p1221) p1222)
      · obtain ⟨p1228, p1229, p1230, ea720, eb721⟩ := c1_elim hm719
        have e722 := (ea720).symm
        subst e722
        have e723 := Tr.node.inj eb721
        have e724 := Tr.node.inj e723.1
        have e725 := e724.1
        subst e725
        have e726 := e724.2
        subst e726
        have e727 := e723.2
        subst e727
        rw [op_c1 (node p1221 p1221) p1221 p1222]
        have hn728 := ref159 p1221 p1222 p1224
        have hn729 := ref160 p1221 p1222 p1224
        have hn730 := ref161 p1221 p1222 p1224
        have hn731 := ref162 p1221 p1222 p1224
        rw [op_c5 (node (node (node p1221 p1221) p1221) p1222) (node p1221 p1221) p1221 (node p1222 p1224) hn728 hn729 hn730 hn731]
      by_cases hm732 : c2 p1223 (node (node (node p1221 p1221) p1221) p1222)
      · obtain ⟨p1231, p1232, ea733, eb734⟩ := c2_elim hm732
        have e735 := (ea733).symm
        subst e735
        have e736 := eb734
        subst e736
        rw [op_c2 p1231 (node (node (node p1221 p1221) p1221) p1222) hm719]
        have hn737 := ref163 p1221 p1222 p1231 p1224
        have hn738 := ref164 p1221 p1222 p1231 p1224
        have hn739 := ref165 p1221 p1222 p1231 p1224
        have hn740 := ref166 p1221 p1222 p1231 p1224
        rw [op_c5 (node (node (node p1221 p1221) p1221) p1222) (node (node p1231 p1231) p1231) (node (node (node p1221 p1221) p1221) p1222) (node p1222 p1224) hn737 hn738 hn739 hn740]
      by_cases hm741 : c3 p1223 (node (node (node p1221 p1221) p1221) p1222)
      · obtain ⟨p1233, p1234, p1235, p1236, ea742, eb743⟩ := c3_elim hm741
        have e744 := (ea742).symm
        subst e744
        have e745 := Tr.node.inj eb743
        have e746 := e745.1
        subst e746
        have e747 := e745.2
        subst e747
        rw [op_c3 p1233 (node (node p1221 p1221) p1221) p1235 p1222 hm719 hm732]
        have hn748 := ref167 p1221 p1222 p1233 p1235 p1224
        have hn749 := ref168 p1221 p1222 p1233 p1235 p1224
        have hn750 := ref169 p1221 p1222 p1233 p1235 p1224
        have hn751 := ref170 p1221 p1222 p1233 p1235 p1224
        rw [op_c5 (node (node (node p1221 p1221) p1221) p1222) (node (node (node p1233 p1233) p1233) (node (node p1221 p1221) p1221)) p1235 (node p1222 p1224) hn748 hn749 hn750 hn751]
      have hn752 := ref99 p1223 p1221 p1222
      by_cases hm753 : c5 p1223 (node (node (node p1221 p1221) p1221) p1222)
      · obtain ⟨p1237, p1238, p1239, p1240, ea754, eb755⟩ := c5_elim hm753
        have e756 := (ea754).symm
        subst e756
        have e757 := eb755
        subst e757
        rw [op_c5 p1237 p1238 (node (node (node p1221 p1221) p1221) p1222) p1240 hm719 hm732 hm741 hn752]
        have hn758 := ref171 p1221 p1222 p1237 p1238 p1240 p1224
        have hn759 := ref172 p1221 p1222 p1237 p1238 p1240 p1224
        have hn760 := ref173 p1221 p1222 p1237 p1238 p1240 p1224
        have hn761 := ref174 p1221 p1222 p1237 p1238 p1240 p1224
        rw [op_c5 (node (node (node p1221 p1221) p1221) p1222) (node (node (node p1237 p1237) p1237) (node (node (node p1238 p1238) p1238) (node (node (node p1221 p1221) p1221) p1222))) p1240 (node p1222 p1224) hn758 hn759 hn760 hn761]
      rw [op_free hm719 hm732 hm741 hn752 hm753]
      have hn762 := ref175 p1221 p1222 p1223 p1224
      have hn763 := ref176 p1221 p1222 p1223 p1224
      rw [op_c3 (node (node (node p1221 p1221) p1221) p1222) p1223 (node p1222 p1224) (node (node (node p1221 p1221) p1221) p1222) hn762 hn763]
    by_cases hm764 : c2 v2 (node (node (node (node (node (node p1221 p1221) p1221) p1222) (node (node (node p1221 p1221) p1221) p1222)) (node (node (node p1221 p1221) p1221) p1222)) p1223)
    · obtain ⟨p1241, p1242, ea765, eb766⟩ := c2_elim hm764
      have e767 := (ea765).symm
      subst e767
      have e768 := eb766
      subst e768
      rw [op_c2 p1241 (node (node (node (node (node (node p1221 p1221) p1221) p1222) (node (node (node p1221 p1221) p1221) p1222)) (node (node (node p1221 p1221) p1221) p1222)) p1223) hm710]
      by_cases hm769 : c1 p1223 (node (node (node (node (node (node p1221 p1221) p1221) p1222) (node (node (node p1221 p1221) p1221) p1222)) (node (node (node p1221 p1221) p1221) p1222)) p1223)
      · obtain ⟨p1243, p1244, p1245, ea770, eb771⟩ := c1_elim hm769
        have e772 := (ea770).symm
        subst e772
        have e773 := Tr.node.inj eb771
        have e774 := Tr.node.inj e773.1
        have e775 := e774.1
        subst e775
        have e776 := e774.2
        subst e776
        have e777 := e773.2
        subst e777
        rw [op_c1 (node (node (node (node p1221 p1221) p1221) p1222) (node (node (node p1221 p1221) p1221) p1222)) (node (node (node p1221 p1221) p1221) p1222) (node (node (node (node (node (node (node p1221 p1221) p1221) p1222) (node (node (node p1221 p1221) p1221) p1222)) (node (node (node (node p1221 p1221) p1221) p1222) (node (node (node p1221 p1221) p1221) p1222))) (node (node (node (node p1221 p1221) p1221) p1222) (node (node (node p1221 p1221) p1221) p1222))) (node (node (node p1221 p1221) p1221) p1222))]
        have hn778 := ref177 p1221 p1222 p1224
        have hn779 := ref178 p1221 p1222 p1224
        have hn780 := ref179 p1221 p1222 p1224
        have hn781 := ref180 p1221 p1222 p1224
        rw [op_c5 (node (node (node p1221 p1221) p1221) p1222) (node (node (node (node p1221 p1221) p1221) p1222) (node (node (node p1221 p1221) p1221) p1222)) (node (node (node p1221 p1221) p1221) p1222) (node p1222 p1224) hn778 hn779 hn780 hn781]
      have hn782 := ref181 p1223 p1221 p1222
      by_cases hm783 : c3 p1223 (node (node (node (node (node (node p1221 p1221) p1221) p1222) (node (node (node p1221 p1221) p1221) p1222)) (node (node (node p1221 p1221) p1221) p1222)) p1223)
      · obtain ⟨p1246, p1247, p1248, p1249, ea784, eb785⟩ := c3_elim hm783
        have e786 := (ea784).symm
        subst e786
        have e787 := Tr.node.inj eb785
        have e788 := e787.1
        subst e788
        have e789 := e787.2
        subst e789
        rw [op_c3 p1246 (node (node (node (node (node p1221 p1221) p1221) p1222) (node (node (node p1221 p1221) p1221) p1222)) (node (node (node p1221 p1221) p1221) p1222)) p1248 (node (node (node (node (node (node p1246 p1246) p1246) (node (node (node (node (node p1221 p1221) p1221) p1222) (node (node (node p1221 p1221) p1221) p1222)) (node (node (node p1221 p1221) p1221) p1222))) (node (node (node p1246 p1246) p1246) (node (node (node (node (node p1221 p1221) p1221) p1222) (node (node (node p1221 p1221) p1221) p1222)) (node (node (node p1221 p1221) p1221) p1222)))) (node (node (node p1246 p1246) p1246) (node (node (node (node (node p1221 p1221) p1221) p1222) (node (node (node p1221 p1221) p1221) p1222)) (node (node (node p1221 p1221) p1221) p1222)))) p1248) hm769 hn782]
        have hn790 := ref182 p1221 p1222 p1246 p1248 p1224
        have hn791 := ref183 p1221 p1222 p1246 p1248 p1224
        have hn792 := ref184 p1221 p1222 p1246 p1248 p1224
        have hn793 := ref185 p1221 p1222 p1246 p1248 p1224
        rw [op_c5 (node (node (node p1221 p1221) p1221) p1222) (node (node (node p1246 p1246) p1246) (node (node (node (node (node p1221 p1221) p1221) p1222) (node (node (node p1221 p1221) p1221) p1222)) (node (node (node p1221 p1221) p1221) p1222))) p1248 (node p1222 p1224) hn790 hn791 hn792 hn793]
      have hn794 := ref186 p1223 p1221 p1222
      have hn795 := ref187 p1223 p1221 p1222
      rw [op_free hm769 hn782 hm783 hn794 hn795]
      have hn796 := ref188 p1221 p1222 p1223 p1224
      have hn797 := ref189 p1221 p1222 p1223 p1224
      rw [op_c3 (node (node (node p1221 p1221) p1221) p1222) p1223 (node p1222 p1224) (node (node (node (node (node (node p1221 p1221) p1221) p1222) (node (node (node p1221 p1221) p1221) p1222)) (node (node (node p1221 p1221) p1221) p1222)) p1223) hn796 hn797]
    by_cases hm798 : c3 v2 (node (node (node (node (node (node p1221 p1221) p1221) p1222) (node (node (node p1221 p1221) p1221) p1222)) (node (node (node p1221 p1221) p1221) p1222)) p1223)
    · obtain ⟨p1250, p1251, p1252, p1253, ea799, eb800⟩ := c3_elim hm798
      have e801 := (ea799).symm
      subst e801
      have e802 := Tr.node.inj eb800
      have e803 := e802.1
      subst e803
      have e804 := e802.2
      subst e804
      rw [op_c3 p1250 (node (node (node (node (node p1221 p1221) p1221) p1222) (node (node (node p1221 p1221) p1221) p1222)) (node (node (node p1221 p1221) p1221) p1222)) p1252 p1223 hm710 hm764]
      by_cases hm805 : c1 p1223 p1252
      · obtain ⟨p1254, p1255, p1256, ea806, eb807⟩ := c1_elim hm805
        have e808 := (ea806).symm
        subst e808
        have e809 := (eb807).symm
        subst e809
        rw [op_c1 p1254 p1255 p1256]
        have hn810 := ref190 p1221 p1222 p1254 p1255 p1224
        have hn811 := ref191 p1221 p1222 p1254 p1255 p1224
        have hn812 := ref192 p1221 p1222 p1254 p1255 p1224
        have hn813 := ref193 p1221 p1222 p1254 p1255 p1224
        rw [op_c5 (node (node (node p1221 p1221) p1221) p1222) p1254 p1255 (node p1222 p1224) hn810 hn811 hn812 hn813]
      by_cases hm814 : c2 p1223 p1252
      · obtain ⟨p1257, p1258, ea815, eb816⟩ := c2_elim hm814
        have e817 := (ea815).symm
        subst e817
        have e818 := eb816
        subst e818
        rw [op_c2 p1257 p1252 hm805]
        have hn819 := ref194 p1221 p1222 p1257 p1252 p1224
        have hn820 := ref195 p1221 p1222 p1257 p1252 p1224
        have hn821 := ref196 p1221 p1222 p1257 p1252 p1224
        have hn822 := ref197 p1221 p1222 p1257 p1252 p1224
        rw [op_c5 (node (node (node p1221 p1221) p1221) p1222) (node (node p1257 p1257) p1257) p1252 (node p1222 p1224) hn819 hn820 hn821 hn822]
      by_cases hm823 : c3 p1223 p1252
      · obtain ⟨p1259, p1260, p1261, p1262, ea824, eb825⟩ := c3_elim hm823
        have e826 := (ea824).symm
        subst e826
        have e827 := (eb825).symm
        subst e827
        rw [op_c3 p1259 p1260 p1261 p1262 hm805 hm814]
        have hn828 := ref198 p1221 p1222 p1259 p1260 p1261 p1224
        have hn829 := ref199 p1221 p1222 p1259 p1260 p1261 p1224
        have hn830 := ref200 p1221 p1222 p1259 p1260 p1261 p1224
        have hn831 := ref201 p1221 p1222 p1259 p1260 p1261 p1224
        rw [op_c5 (node (node (node p1221 p1221) p1221) p1222) (node (node (node p1259 p1259) p1259) p1260) p1261 (node p1222 p1224) hn828 hn829 hn830 hn831]
      by_cases hm832 : c4 p1223 p1252
      · obtain ⟨p1263, p1264, p1265, ea833, eb834⟩ := c4_elim hm832
        have e835 := (ea833).symm
        subst e835
        have e836 := (eb834).symm
        subst e836
        rw [op_c4 p1263 p1264 p1265 hm805 hm814 hm823]
        have hn837 := ref194 p1221 p1222 p1263 p1264 p1224
        have hn838 := ref195 p1221 p1222 p1263 p1264 p1224
        have hn839 := ref196 p1221 p1222 p1263 p1264 p1224
        have hn840 := ref197 p1221 p1222 p1263 p1264 p1224
        rw [op_c5 (node (node (node p1221 p1221) p1221) p1222) (node (node p1263 p1263) p1263) p1264 (node p1222 p1224) hn837 hn838 hn839 hn840]
      by_cases hm841 : c5 p1223 p1252
      · obtain ⟨p1266, p1267, p1268, p1269, ea842, eb843⟩ := c5_elim hm841
        have e844 := (ea842).symm
        subst e844
        have e845 := eb843
        subst e845
        rw [op_c5 p1266 p1267 p1252 p1269 hm805 hm814 hm823 hm832]
        have hn846 := ref202 p1221 p1222 p1266 p1267 p1252 p1269 p1224
        have hn847 := ref203 p1221 p1222 p1266 p1267 p1252 p1269 p1224
        have hn848 := ref204 p1221 p1222 p1266 p1267 p1252 p1269 p1224
        have hn849 := ref205 p1221 p1222 p1266 p1267 p1252 p1269 p1224
        rw [op_c5 (node (node (node p1221 p1221) p1221) p1222) (node (node (node p1266 p1266) p1266) (node (node (node p1267 p1267) p1267) p1252)) p1269 (node p1222 p1224) hn846 hn847 hn848 hn849]
      rw [op_free hm805 hm814 hm823 hm832 hm841]
      have hn850 := ref206 p1221 p1222 p1223 p1224 p1252
      have hn851 := ref207 p1221 p1222 p1223 p1224 p1252
      rw [op_c3 (node (node (node p1221 p1221) p1221) p1222) p1223 (node p1222 p1224) p1252 hn850 hn851]
    have hn852 := ref208 v2 p1221 p1222 p1223
    by_cases hm853 : c5 v2 (node (node (node (node (node (node p1221 p1221) p1221) p1222) (node (node (node p1221 p1221) p1221) p1222)) (node (node (node p1221 p1221) p1221) p1222)) p1223)
    · obtain ⟨p1270, p1271, p1272, p1273, ea854, eb855⟩ := c5_elim hm853
      have e856 := (ea854).symm
      subst e856
      have e857 := eb855
      subst e857
      rw [op_c5 p1270 p1271 (node (node (node (node (node (node p1221 p1221) p1221) p1222) (node (node (node p1221 p1221) p1221) p1222)) (node (node (node p1221 p1221) p1221) p1222)) p1223) p1273 hm710 hm764 hm798 hn852]
      by_cases hm858 : c1 p1223 p1273
      · obtain ⟨p1274, p1275, p1276, ea859, eb860⟩ := c1_elim hm858
        have e861 := (ea859).symm
        subst e861
        have e862 := (eb860).symm
        subst e862
        rw [op_c1 p1274 p1275 p1276]
        have hn863 := ref190 p1221 p1222 p1274 p1275 p1224
        have hn864 := ref191 p1221 p1222 p1274 p1275 p1224
        have hn865 := ref192 p1221 p1222 p1274 p1275 p1224
        have hn866 := ref193 p1221 p1222 p1274 p1275 p1224
        rw [op_c5 (node (node (node p1221 p1221) p1221) p1222) p1274 p1275 (node p1222 p1224) hn863 hn864 hn865 hn866]
      by_cases hm867 : c2 p1223 p1273
      · obtain ⟨p1277, p1278, ea868, eb869⟩ := c2_elim hm867
        have e870 := (ea868).symm
        subst e870
        have e871 := eb869
        subst e871
        rw [op_c2 p1277 p1273 hm858]
        have hn872 := ref194 p1221 p1222 p1277 p1273 p1224
        have hn873 := ref195 p1221 p1222 p1277 p1273 p1224
        have hn874 := ref196 p1221 p1222 p1277 p1273 p1224
        have hn875 := ref197 p1221 p1222 p1277 p1273 p1224
        rw [op_c5 (node (node (node p1221 p1221) p1221) p1222) (node (node p1277 p1277) p1277) p1273 (node p1222 p1224) hn872 hn873 hn874 hn875]
      by_cases hm876 : c3 p1223 p1273
      · obtain ⟨p1279, p1280, p1281, p1282, ea877, eb878⟩ := c3_elim hm876
        have e879 := (ea877).symm
        subst e879
        have e880 := (eb878).symm
        subst e880
        rw [op_c3 p1279 p1280 p1281 p1282 hm858 hm867]
        have hn881 := ref198 p1221 p1222 p1279 p1280 p1281 p1224
        have hn882 := ref199 p1221 p1222 p1279 p1280 p1281 p1224
        have hn883 := ref200 p1221 p1222 p1279 p1280 p1281 p1224
        have hn884 := ref201 p1221 p1222 p1279 p1280 p1281 p1224
        rw [op_c5 (node (node (node p1221 p1221) p1221) p1222) (node (node (node p1279 p1279) p1279) p1280) p1281 (node p1222 p1224) hn881 hn882 hn883 hn884]
      by_cases hm885 : c4 p1223 p1273
      · obtain ⟨p1283, p1284, p1285, ea886, eb887⟩ := c4_elim hm885
        have e888 := (ea886).symm
        subst e888
        have e889 := (eb887).symm
        subst e889
        rw [op_c4 p1283 p1284 p1285 hm858 hm867 hm876]
        have hn890 := ref194 p1221 p1222 p1283 p1284 p1224
        have hn891 := ref195 p1221 p1222 p1283 p1284 p1224
        have hn892 := ref196 p1221 p1222 p1283 p1284 p1224
        have hn893 := ref197 p1221 p1222 p1283 p1284 p1224
        rw [op_c5 (node (node (node p1221 p1221) p1221) p1222) (node (node p1283 p1283) p1283) p1284 (node p1222 p1224) hn890 hn891 hn892 hn893]
      by_cases hm894 : c5 p1223 p1273
      · obtain ⟨p1286, p1287, p1288, p1289, ea895, eb896⟩ := c5_elim hm894
        have e897 := (ea895).symm
        subst e897
        have e898 := eb896
        subst e898
        rw [op_c5 p1286 p1287 p1273 p1289 hm858 hm867 hm876 hm885]
        have hn899 := ref202 p1221 p1222 p1286 p1287 p1273 p1289 p1224
        have hn900 := ref203 p1221 p1222 p1286 p1287 p1273 p1289 p1224
        have hn901 := ref204 p1221 p1222 p1286 p1287 p1273 p1289 p1224
        have hn902 := ref205 p1221 p1222 p1286 p1287 p1273 p1289 p1224
        rw [op_c5 (node (node (node p1221 p1221) p1221) p1222) (node (node (node p1286 p1286) p1286) (node (node (node p1287 p1287) p1287) p1273)) p1289 (node p1222 p1224) hn899 hn900 hn901 hn902]
      rw [op_free hm858 hm867 hm876 hm885 hm894]
      have hn903 := ref206 p1221 p1222 p1223 p1224 p1273
      have hn904 := ref207 p1221 p1222 p1223 p1224 p1273
      rw [op_c3 (node (node (node p1221 p1221) p1221) p1222) p1223 (node p1222 p1224) p1273 hn903 hn904]
    rw [op_free hm710 hm764 hm798 hn852 hm853]
    by_cases hm905 : c1 p1223 (node v2 (node (node (node (node (node (node p1221 p1221) p1221) p1222) (node (node (node p1221 p1221) p1221) p1222)) (node (node (node p1221 p1221) p1221) p1222)) p1223))
    · obtain ⟨p1290, p1291, p1292, ea906, eb907⟩ := c1_elim hm905
      have e908 := (ea906).symm
      subst e908
      have e909 := Tr.node.inj eb907
      have e910 := (e909.1).symm
      subst e910
      have e911 := e909.2
      subst e911
      rw [op_c1 p1290 p1291 (node (node (node (node (node (node p1221 p1221) p1221) p1222) (node (node (node p1221 p1221) p1221) p1222)) (node (node (node p1221 p1221) p1221) p1222)) (node (node (node p1290 p1290) p1290) p1291))]
      have hn912 := ref190 p1221 p1222 p1290 p1291 p1224
      have hn913 := ref191 p1221 p1222 p1290 p1291 p1224
      have hn914 := ref192 p1221 p1222 p1290 p1291 p1224
      have hn915 := ref193 p1221 p1222 p1290 p1291 p1224
      rw [op_c5 (node (node (node p1221 p1221) p1221) p1222) p1290 p1291 (node p1222 p1224) hn912 hn913 hn914 hn915]
    have hn916 := ref209 p1223 v2 p1221 p1222
    by_cases hm917 : c3 p1223 (node v2 (node (node (node (node (node (node p1221 p1221) p1221) p1222) (node (node (node p1221 p1221) p1221) p1222)) (node (node (node p1221 p1221) p1221) p1222)) p1223))
    · obtain ⟨p1293, p1294, p1295, p1296, ea918, eb919⟩ := c3_elim hm917
      have e920 := (ea918).symm
      subst e920
      have e921 := Tr.node.inj eb919
      have e922 := e921.1
      subst e922
      have e923 := e921.2
      subst e923
      rw [op_c3 p1293 v2 p1295 (node (node (node (node (node (node p1221 p1221) p1221) p1222) (node (node (node p1221 p1221) p1221) p1222)) (node (node (node p1221 p1221) p1221) p1222)) (node (node (node (node (node (node p1293 p1293) p1293) v2) (node (node (node p1293 p1293) p1293) v2)) (node (node (node p1293 p1293) p1293) v2)) p1295)) hm905 hn916]
      have hn924 := ref198 p1221 p1222 p1293 v2 p1295 p1224
      have hn925 := ref199 p1221 p1222 p1293 v2 p1295 p1224
      have hn926 := ref200 p1221 p1222 p1293 v2 p1295 p1224
      have hn927 := ref201 p1221 p1222 p1293 v2 p1295 p1224
      rw [op_c5 (node (node (node p1221 p1221) p1221) p1222) (node (node (node p1293 p1293) p1293) v2) p1295 (node p1222 p1224) hn924 hn925 hn926 hn927]
    by_cases hm928 : c4 p1223 (node v2 (node (node (node (node (node (node p1221 p1221) p1221) p1222) (node (node (node p1221 p1221) p1221) p1222)) (node (node (node p1221 p1221) p1221) p1222)) p1223))
    · obtain ⟨p1297, p1298, p1299, ea929, eb930⟩ := c4_elim hm928
      have e931 := (ea929).symm
      subst e931
      have e932 := Tr.node.inj eb930
      have e933 := (e932.1).symm
      subst e933
      have e934 := e932.2
      subst e934
      rw [op_c4 p1297 p1298 (node (node (node (node (node (node p1221 p1221) p1221) p1222) (node (node (node p1221 p1221) p1221) p1222)) (node (node (node p1221 p1221) p1221) p1222)) (node (node (node (node (node p1297 p1297) p1297) (node (node p1297 p1297) p1297)) (node (node p1297 p1297) p1297)) p1298)) hm905 hn916 hm917]
      have hn935 := ref194 p1221 p1222 p1297 p1298 p1224
      have hn936 := ref195 p1221 p1222 p1297 p1298 p1224
      have hn937 := ref196 p1221 p1222 p1297 p1298 p1224
      have hn938 := ref197 p1221 p1222 p1297 p1298 p1224
      rw [op_c5 (node (node (node p1221 p1221) p1221) p1222) (node (node p1297 p1297) p1297) p1298 (node p1222 p1224) hn935 hn936 hn937 hn938]
    have hn939 := ref210 p1223 v2 p1221 p1222
    rw [op_free hm905 hn916 hm917 hm928 hn939]
    have hn940 := ref211 p1221 p1222 p1223 p1224 v2
    have hn941 := ref212 p1221 p1222 p1223 p1224 v2
    rw [op_c3 (node (node (node p1221 p1221) p1221) p1222) p1223 (node p1222 p1224) (node v2 (node (node (node (node (node (node p1221 p1221) p1221) p1222) (node (node (node p1221 p1221) p1221) p1222)) (node (node (node p1221 p1221) p1221) p1222)) p1223)) hn940 hn941]
  by_cases hm942 : c4 v1 v0
  · obtain ⟨p1300, p1301, p1302, ea943, eb944⟩ := c4_elim hm942
    have e945 := (ea943).symm
    subst e945
    have e946 := (eb944).symm
    subst e946
    rw [op_c4 p1300 p1301 p1302 hm229 hm468 hm705]
    by_cases hm947 : c1 v2 (node (node (node (node (node p1300 p1300) p1300) (node (node p1300 p1300) p1300)) (node (node p1300 p1300) p1300)) p1301)
    · obtain ⟨p1303, p1304, p1305, ea948, eb949⟩ := c1_elim hm947
      have e950 := (ea948).symm
      subst e950
      have e951 := Tr.node.inj eb949
      have e952 := Tr.node.inj e951.1
      have e953 := e952.1
      subst e953
      have e954 := e952.2
      subst e954
      have e955 := e951.2
      subst e955
      rw [op_c1 (node (node (node p1300 p1300) p1300) (node (node p1300 p1300) p1300)) (node (node p1300 p1300) p1300) p1301]
      by_cases hm956 : c1 p1301 (node (node p1300 p1300) p1300)
      · obtain ⟨p1306, p1307, p1308, ea957, eb958⟩ := c1_elim hm956
        have e959 := (ea957).symm
        subst e959
        have e960 := Tr.node.inj eb958
        have e961 := Tr.node.inj e960.1
        have e962 := e961.1
        subst e962
        have e963 := e961.2
        subst e963
        have e964 := e960.2
        subst e964
        rw [op_c1 p1300 p1300 p1300]
        have hn965 := ref213 p1300 p1302
        have hn966 := ref214 p1300 p1302
        have hn967 := ref215 p1300 p1302
        have hn968 := ref216 p1300 p1302
        rw [op_c5 (node (node p1300 p1300) p1300) p1300 p1300 (node (node (node (node (node (node p1300 p1300) p1300) (node (node p1300 p1300) p1300)) (node (node p1300 p1300) p1300)) (node (node (node p1300 p1300) p1300) p1300)) p1302) hn965 hn966 hn967 hn968]
      by_cases hm969 : c2 p1301 (node (node p1300 p1300) p1300)
      · obtain ⟨p1309, p1310, ea970, eb971⟩ := c2_elim hm969
        have e972 := (ea970).symm
        subst e972
        have e973 := eb971
        subst e973
        rw [op_c2 p1309 (node (node p1300 p1300) p1300) hm956]
        have hn974 := ref217 p1300 p1309 p1302
        have hn975 := ref218 p1300 p1309 p1302
        have hn976 := ref219 p1300 p1309 p1302
        have hn977 := ref220 p1300 p1309 p1302
        rw [op_c5 (node (node p1300 p1300) p1300) (node (node p1309 p1309) p1309) (node (node p1300 p1300) p1300) (node (node (node (node (node (node p1300 p1300) p1300) (node (node p1300 p1300) p1300)) (node (node p1300 p1300) p1300)) (node (node (node (node (node p1309 p1309) p1309) (node (node p1309 p1309) p1309)) (node (node p1309 p1309) p1309)) (node (node p1300 p1300) p1300))) p1302) hn974 hn975 hn976 hn977]
      by_cases hm978 : c3 p1301 (node (node p1300 p1300) p1300)
      · obtain ⟨p1311, p1312, p1313, p1314, ea979, eb980⟩ := c3_elim hm978
        have e981 := (ea979).symm
        subst e981
        have e982 := Tr.node.inj eb980
        have e983 := e982.1
        subst e983
        have e984 := e982.2
        subst e984
        rw [op_c3 p1311 (node p1300 p1300) p1313 p1300 hm956 hm969]
        have hn985 := ref221 p1300 p1311 p1313 p1302
        have hn986 := ref222 p1300 p1311 p1313 p1302
        have hn987 := ref223 p1300 p1311 p1313 p1302
        have hn988 := ref224 p1300 p1311 p1313 p1302
        rw [op_c5 (node (node p1300 p1300) p1300) (node (node (node p1311 p1311) p1311) (node p1300 p1300)) p1313 (node (node (node (node (node (node p1300 p1300) p1300) (node (node p1300 p1300) p1300)) (node (node p1300 p1300) p1300)) (node (node (node (node (node (node p1311 p1311) p1311) (node p1300 p1300)) (node (node (node p1311 p1311) p1311) (node p1300 p1300))) (node (node (node p1311 p1311) p1311) (node p1300 p1300))) p1313)) p1302) hn985 hn986 hn987 hn988]
      have hn989 := ref225 p1301 p1300 p1302 hv0
      by_cases hm990 : c5 p1301 (node (node p1300 p1300) p1300)
      · obtain ⟨p1315, p1316, p1317, p1318, ea991, eb992⟩ := c5_elim hm990
        have e993 := (ea991).symm
        subst e993
        have e994 := eb992
        subst e994
        rw [op_c5 p1315 p1316 (node (node p1300 p1300) p1300) p1318 hm956 hm969 hm978 hn989]
        have hn995 := ref226 p1300 p1315 p1316 p1318 p1302
        have hn996 := ref227 p1300 p1315 p1316 p1318 p1302
        have hn997 := ref228 p1300 p1315 p1316 p1318 p1302
        have hn998 := ref229 p1300 p1315 p1316 p1318 p1302
        rw [op_c5 (node (node p1300 p1300) p1300) (node (node (node p1315 p1315) p1315) (node (node (node p1316 p1316) p1316) (node (node p1300 p1300) p1300))) p1318 (node (node (node (node (node (node p1300 p1300) p1300) (node (node p1300 p1300) p1300)) (node (node p1300 p1300) p1300)) (node (node (node (node (node (node p1315 p1315) p1315) (node (node (node p1316 p1316) p1316) (node (node p1300 p1300) p1300))) (node (node (node p1315 p1315) p1315) (node (node (node p1316 p1316) p1316) (node (node p1300 p1300) p1300)))) (node (node (node p1315 p1315) p1315) (node (node (node p1316 p1316) p1316) (node (node p1300 p1300) p1300)))) p1318)) p1302) hn995 hn996 hn997 hn998]
      rw [op_free hm956 hm969 hm978 hn989 hm990]
      have hn999 := ref230 p1300 p1301 p1302
      have hn1000 := ref231 p1300 p1301 p1302
      rw [op_c3 (node (node p1300 p1300) p1300) p1301 (node (node (node (node (node (node p1300 p1300) p1300) (node (node p1300 p1300) p1300)) (node (node p1300 p1300) p1300)) p1301) p1302) (node (node p1300 p1300) p1300) hn999 hn1000]
    by_cases hm1001 : c2 v2 (node (node (node (node (node p1300 p1300) p1300) (node (node p1300 p1300) p1300)) (node (node p1300 p1300) p1300)) p1301)
    · obtain ⟨p1319, p1320, ea1002, eb1003⟩ := c2_elim hm1001
      have e1004 := (ea1002).symm
      subst e1004
      have e1005 := eb1003
      subst e1005
      rw [op_c2 p1319 (node (node (node (node (node p1300 p1300) p1300) (node (node p1300 p1300) p1300)) (node (node p1300 p1300) p1300)) p1301) hm947]
      by_cases hm1006 : c1 p1301 (node (node (node (node (node p1300 p1300) p1300) (node (node p1300 p1300) p1300)) (node (node p1300 p1300) p1300)) p1301)
      · obtain ⟨p1321, p1322, p1323, ea1007, eb1008⟩ := c1_elim hm1006
        have e1009 := (ea1007).symm
        subst e1009
        have e1010 := Tr.node.inj eb1008
        have e1011 := Tr.node.inj e1010.1
        have e1012 := e1011.1
        subst e1012
        have e1013 := e1011.2
        subst e1013
        have e1014 := e1010.2
        subst e1014
        rw [op_c1 (node (node (node p1300 p1300) p1300) (node (node p1300 p1300) p1300)) (node (node p1300 p1300) p1300) (node (node (node (node (node (node p1300 p1300) p1300) (node (node p1300 p1300) p1300)) (node (node (node p1300 p1300) p1300) (node (node p1300 p1300) p1300))) (node (node (node p1300 p1300) p1300) (node (node p1300 p1300) p1300))) (node (node p1300 p1300) p1300))]
        have hn1015 := ref232 p1300 p1302
        have hn1016 := ref233 p1300 p1302
        have hn1017 := ref234 p1300 p1302
        have hn1018 := ref235 p1300 p1302
        rw [op_c5 (node (node p1300 p1300) p1300) (node (node (node p1300 p1300) p1300) (node (node p1300 p1300) p1300)) (node (node p1300 p1300) p1300) (node (node (node (node (node (node p1300 p1300) p1300) (node (node p1300 p1300) p1300)) (node (node p1300 p1300) p1300)) (node (node (node (node (node (node p1300 p1300) p1300) (node (node p1300 p1300) p1300)) (node (node (node p1300 p1300) p1300) (node (node p1300 p1300) p1300))) (node (node (node p1300 p1300) p1300) (node (node p1300 p1300) p1300))) (node (node p1300 p1300) p1300))) p1302) hn1015 hn1016 hn1017 hn1018]
      have hn1019 := ref127 p1301 p1300
      by_cases hm1020 : c3 p1301 (node (node (node (node (node p1300 p1300) p1300) (node (node p1300 p1300) p1300)) (node (node p1300 p1300) p1300)) p1301)
      · obtain ⟨p1324, p1325, p1326, p1327, ea1021, eb1022⟩ := c3_elim hm1020
        have e1023 := (ea1021).symm
        subst e1023
        have e1024 := Tr.node.inj eb1022
        have e1025 := e1024.1
        subst e1025
        have e1026 := e1024.2
        subst e1026
        rw [op_c3 p1324 (node (node (node (node p1300 p1300) p1300) (node (node p1300 p1300) p1300)) (node (node p1300 p1300) p1300)) p1326 (node (node (node (node (node (node p1324 p1324) p1324) (node (node (node (node p1300 p1300) p1300) (node (node p1300 p1300) p1300)) (node (node p1300 p1300) p1300))) (node (node (node p1324 p1324) p1324) (node (node (node (node p1300 p1300) p1300) (node (node p1300 p1300) p1300)) (node (node p1300 p1300) p1300)))) (node (node (node p1324 p1324) p1324) (node (node (node (node p1300 p1300) p1300) (node (node p1300 p1300) p1300)) (node (node p1300 p1300) p1300)))) p1326) hm1006 hn1019]
        have hn1027 := ref236 p1300 p1324 p1326 p1302
        have hn1028 := ref237 p1300 p1324 p1326 p1302
        have hn1029 := ref238 p1300 p1324 p1326 p1302
        have hn1030 := ref239 p1300 p1324 p1326 p1302
        rw [op_c5 (node (node p1300 p1300) p1300) (node (node (node p1324 p1324) p1324) (node (node (node (node p1300 p1300) p1300) (node (node p1300 p1300) p1300)) (node (node p1300 p1300) p1300))) p1326 (node (node (node (node (node (node p1300 p1300) p1300) (node (node p1300 p1300) p1300)) (node (node p1300 p1300) p1300)) (node (node (node (node (node (node p1324 p1324) p1324) (node (node (node (node p1300 p1300) p1300) (node (node p1300 p1300) p1300)) (node (node p1300 p1300) p1300))) (node (node (node p1324 p1324) p1324) (node (node (node (node p1300 p1300) p1300) (node (node p1300 p1300) p1300)) (node (node p1300 p1300) p1300)))) (node (node (node p1324 p1324) p1324) (node (node (node (node p1300 p1300) p1300) (node (node p1300 p1300) p1300)) (node (node p1300 p1300) p1300)))) p1326)) p1302) hn1027 hn1028 hn1029 hn1030]
      have hn1031 := ref132 p1301 p1300
      have hn1032 := ref133 p1301 p1300
      rw [op_free hm1006 hn1019 hm1020 hn1031 hn1032]
      have hn1033 := ref240 p1300 p1301 p1302
      have hn1034 := ref241 p1300 p1301 p1302
      rw [op_c3 (node (node p1300 p1300) p1300) p1301 (node (node (node (node (node (node p1300 p1300) p1300) (node (node p1300 p1300) p1300)) (node (node p1300 p1300) p1300)) p1301) p1302) (node (node (node (node (node p1300 p1300) p1300) (node (node p1300 p1300) p1300)) (node (node p1300 p1300) p1300)) p1301) hn1033 hn1034]
    by_cases hm1035 : c3 v2 (node (node (node (node (node p1300 p1300) p1300) (node (node p1300 p1300) p1300)) (node (node p1300 p1300) p1300)) p1301)
    · obtain ⟨p1328, p1329, p1330, p1331, ea1036, eb1037⟩ := c3_elim hm1035
      have e1038 := (ea1036).symm
      subst e1038
      have e1039 := Tr.node.inj eb1037
      have e1040 := e1039.1
      subst e1040
      have e1041 := e1039.2
      subst e1041
      rw [op_c3 p1328 (node (node (node (node p1300 p1300) p1300) (node (node p1300 p1300) p1300)) (node (node p1300 p1300) p1300)) p1330 p1301 hm947 hm1001]
      by_cases hm1042 : c1 p1301 p1330
      · obtain ⟨p1332, p1333, p1334, ea1043, eb1044⟩ := c1_elim hm1042
        have e1045 := (ea1043).symm
        subst e1045
        have e1046 := (eb1044).symm
        subst e1046
        rw [op_c1 p1332 p1333 p1334]
        have hn1047 := ref242 p1300 p1332 p1333 p1302
        have hn1048 := ref243 p1300 p1332 p1333 p1302
        have hn1049 := ref244 p1300 p1332 p1333 p1302
        have hn1050 := ref245 p1300 p1332 p1333 p1302
        rw [op_c5 (node (node p1300 p1300) p1300) p1332 p1333 (node (node (node (node (node (node p1300 p1300) p1300) (node (node p1300 p1300) p1300)) (node (node p1300 p1300) p1300)) (node (node (node p1332 p1332) p1332) p1333)) p1302) hn1047 hn1048 hn1049 hn1050]
      by_cases hm1051 : c2 p1301 p1330
      · obtain ⟨p1335, p1336, ea1052, eb1053⟩ := c2_elim hm1051
        have e1054 := (ea1052).symm
        subst e1054
        have e1055 := eb1053
        subst e1055
        rw [op_c2 p1335 p1330 hm1042]
        have hn1056 := ref246 p1300 p1335 p1330 p1302
        have hn1057 := ref247 p1300 p1335 p1330 p1302
        have hn1058 := ref248 p1300 p1335 p1330 p1302
        have hn1059 := ref249 p1300 p1335 p1330 p1302
        rw [op_c5 (node (node p1300 p1300) p1300) (node (node p1335 p1335) p1335) p1330 (node (node (node (node (node (node p1300 p1300) p1300) (node (node p1300 p1300) p1300)) (node (node p1300 p1300) p1300)) (node (node (node (node (node p1335 p1335) p1335) (node (node p1335 p1335) p1335)) (node (node p1335 p1335) p1335)) p1330)) p1302) hn1056 hn1057 hn1058 hn1059]
      by_cases hm1060 : c3 p1301 p1330
      · obtain ⟨p1337, p1338, p1339, p1340, ea1061, eb1062⟩ := c3_elim hm1060
        have e1063 := (ea1061).symm
        subst e1063
        have e1064 := (eb1062).symm
        subst e1064
        rw [op_c3 p1337 p1338 p1339 p1340 hm1042 hm1051]
        have hn1065 := ref250 p1300 p1337 p1338 p1339 p1302
        have hn1066 := ref251 p1300 p1337 p1338 p1339 p1302
        have hn1067 := ref252 p1300 p1337 p1338 p1339 p1302
        have hn1068 := ref253 p1300 p1337 p1338 p1339 p1302
        rw [op_c5 (node (node p1300 p1300) p1300) (node (node (node p1337 p1337) p1337) p1338) p1339 (node (node (node (node (node (node p1300 p1300) p1300) (node (node p1300 p1300) p1300)) (node (node p1300 p1300) p1300)) (node (node (node (node (node (node p1337 p1337) p1337) p1338) (node (node (node p1337 p1337) p1337) p1338)) (node (node (node p1337 p1337) p1337) p1338)) p1339)) p1302) hn1065 hn1066 hn1067 hn1068]
      by_cases hm1069 : c4 p1301 p1330
      · obtain ⟨p1341, p1342, p1343, ea1070, eb1071⟩ := c4_elim hm1069
        have e1072 := (ea1070).symm
        subst e1072
        have e1073 := (eb1071).symm
        subst e1073
        rw [op_c4 p1341 p1342 p1343 hm1042 hm1051 hm1060]
        have hn1074 := ref246 p1300 p1341 p1342 p1302
        have hn1075 := ref247 p1300 p1341 p1342 p1302
        have hn1076 := ref248 p1300 p1341 p1342 p1302
        have hn1077 := ref249 p1300 p1341 p1342 p1302
        rw [op_c5 (node (node p1300 p1300) p1300) (node (node p1341 p1341) p1341) p1342 (node (node (node (node (node (node p1300 p1300) p1300) (node (node p1300 p1300) p1300)) (node (node p1300 p1300) p1300)) (node (node (node (node (node p1341 p1341) p1341) (node (node p1341 p1341) p1341)) (node (node p1341 p1341) p1341)) p1342)) p1302) hn1074 hn1075 hn1076 hn1077]
      by_cases hm1078 : c5 p1301 p1330
      · obtain ⟨p1344, p1345, p1346, p1347, ea1079, eb1080⟩ := c5_elim hm1078
        have e1081 := (ea1079).symm
        subst e1081
        have e1082 := eb1080
        subst e1082
        rw [op_c5 p1344 p1345 p1330 p1347 hm1042 hm1051 hm1060 hm1069]
        have hn1083 := ref254 p1300 p1344 p1345 p1330 p1347 p1302
        have hn1084 := ref255 p1300 p1344 p1345 p1330 p1347 p1302
        have hn1085 := ref256 p1300 p1344 p1345 p1330 p1347 p1302
        have hn1086 := ref257 p1300 p1344 p1345 p1330 p1347 p1302
        rw [op_c5 (node (node p1300 p1300) p1300) (node (node (node p1344 p1344) p1344) (node (node (node p1345 p1345) p1345) p1330)) p1347 (node (node (node (node (node (node p1300 p1300) p1300) (node (node p1300 p1300) p1300)) (node (node p1300 p1300) p1300)) (node (node (node (node (node (node p1344 p1344) p1344) (node (node (node p1345 p1345) p1345) p1330)) (node (node (node p1344 p1344) p1344) (node (node (node p1345 p1345) p1345) p1330))) (node (node (node p1344 p1344) p1344) (node (node (node p1345 p1345) p1345) p1330))) p1347)) p1302) hn1083 hn1084 hn1085 hn1086]
      rw [op_free hm1042 hm1051 hm1060 hm1069 hm1078]
      have hn1087 := ref258 p1300 p1301 p1302 p1330
      have hn1088 := ref259 p1300 p1301 p1302 p1330
      rw [op_c3 (node (node p1300 p1300) p1300) p1301 (node (node (node (node (node (node p1300 p1300) p1300) (node (node p1300 p1300) p1300)) (node (node p1300 p1300) p1300)) p1301) p1302) p1330 hn1087 hn1088]
    have hn1089 := ref154 v2 p1300 p1301
    by_cases hm1090 : c5 v2 (node (node (node (node (node p1300 p1300) p1300) (node (node p1300 p1300) p1300)) (node (node p1300 p1300) p1300)) p1301)
    · obtain ⟨p1348, p1349, p1350, p1351, ea1091, eb1092⟩ := c5_elim hm1090
      have e1093 := (ea1091).symm
      subst e1093
      have e1094 := eb1092
      subst e1094
      rw [op_c5 p1348 p1349 (node (node (node (node (node p1300 p1300) p1300) (node (node p1300 p1300) p1300)) (node (node p1300 p1300) p1300)) p1301) p1351 hm947 hm1001 hm1035 hn1089]
      by_cases hm1095 : c1 p1301 p1351
      · obtain ⟨p1352, p1353, p1354, ea1096, eb1097⟩ := c1_elim hm1095
        have e1098 := (ea1096).symm
        subst e1098
        have e1099 := (eb1097).symm
        subst e1099
        rw [op_c1 p1352 p1353 p1354]
        have hn1100 := ref242 p1300 p1352 p1353 p1302
        have hn1101 := ref243 p1300 p1352 p1353 p1302
        have hn1102 := ref244 p1300 p1352 p1353 p1302
        have hn1103 := ref245 p1300 p1352 p1353 p1302
        rw [op_c5 (node (node p1300 p1300) p1300) p1352 p1353 (node (node (node (node (node (node p1300 p1300) p1300) (node (node p1300 p1300) p1300)) (node (node p1300 p1300) p1300)) (node (node (node p1352 p1352) p1352) p1353)) p1302) hn1100 hn1101 hn1102 hn1103]
      by_cases hm1104 : c2 p1301 p1351
      · obtain ⟨p1355, p1356, ea1105, eb1106⟩ := c2_elim hm1104
        have e1107 := (ea1105).symm
        subst e1107
        have e1108 := eb1106
        subst e1108
        rw [op_c2 p1355 p1351 hm1095]
        have hn1109 := ref246 p1300 p1355 p1351 p1302
        have hn1110 := ref247 p1300 p1355 p1351 p1302
        have hn1111 := ref248 p1300 p1355 p1351 p1302
        have hn1112 := ref249 p1300 p1355 p1351 p1302
        rw [op_c5 (node (node p1300 p1300) p1300) (node (node p1355 p1355) p1355) p1351 (node (node (node (node (node (node p1300 p1300) p1300) (node (node p1300 p1300) p1300)) (node (node p1300 p1300) p1300)) (node (node (node (node (node p1355 p1355) p1355) (node (node p1355 p1355) p1355)) (node (node p1355 p1355) p1355)) p1351)) p1302) hn1109 hn1110 hn1111 hn1112]
      by_cases hm1113 : c3 p1301 p1351
      · obtain ⟨p1357, p1358, p1359, p1360, ea1114, eb1115⟩ := c3_elim hm1113
        have e1116 := (ea1114).symm
        subst e1116
        have e1117 := (eb1115).symm
        subst e1117
        rw [op_c3 p1357 p1358 p1359 p1360 hm1095 hm1104]
        have hn1118 := ref250 p1300 p1357 p1358 p1359 p1302
        have hn1119 := ref251 p1300 p1357 p1358 p1359 p1302
        have hn1120 := ref252 p1300 p1357 p1358 p1359 p1302
        have hn1121 := ref253 p1300 p1357 p1358 p1359 p1302
        rw [op_c5 (node (node p1300 p1300) p1300) (node (node (node p1357 p1357) p1357) p1358) p1359 (node (node (node (node (node (node p1300 p1300) p1300) (node (node p1300 p1300) p1300)) (node (node p1300 p1300) p1300)) (node (node (node (node (node (node p1357 p1357) p1357) p1358) (node (node (node p1357 p1357) p1357) p1358)) (node (node (node p1357 p1357) p1357) p1358)) p1359)) p1302) hn1118 hn1119 hn1120 hn1121]
      by_cases hm1122 : c4 p1301 p1351
      · obtain ⟨p1361, p1362, p1363, ea1123, eb1124⟩ := c4_elim hm1122
        have e1125 := (ea1123).symm
        subst e1125
        have e1126 := (eb1124).symm
        subst e1126
        rw [op_c4 p1361 p1362 p1363 hm1095 hm1104 hm1113]
        have hn1127 := ref246 p1300 p1361 p1362 p1302
        have hn1128 := ref247 p1300 p1361 p1362 p1302
        have hn1129 := ref248 p1300 p1361 p1362 p1302
        have hn1130 := ref249 p1300 p1361 p1362 p1302
        rw [op_c5 (node (node p1300 p1300) p1300) (node (node p1361 p1361) p1361) p1362 (node (node (node (node (node (node p1300 p1300) p1300) (node (node p1300 p1300) p1300)) (node (node p1300 p1300) p1300)) (node (node (node (node (node p1361 p1361) p1361) (node (node p1361 p1361) p1361)) (node (node p1361 p1361) p1361)) p1362)) p1302) hn1127 hn1128 hn1129 hn1130]
      by_cases hm1131 : c5 p1301 p1351
      · obtain ⟨p1364, p1365, p1366, p1367, ea1132, eb1133⟩ := c5_elim hm1131
        have e1134 := (ea1132).symm
        subst e1134
        have e1135 := eb1133
        subst e1135
        rw [op_c5 p1364 p1365 p1351 p1367 hm1095 hm1104 hm1113 hm1122]
        have hn1136 := ref254 p1300 p1364 p1365 p1351 p1367 p1302
        have hn1137 := ref255 p1300 p1364 p1365 p1351 p1367 p1302
        have hn1138 := ref256 p1300 p1364 p1365 p1351 p1367 p1302
        have hn1139 := ref257 p1300 p1364 p1365 p1351 p1367 p1302
        rw [op_c5 (node (node p1300 p1300) p1300) (node (node (node p1364 p1364) p1364) (node (node (node p1365 p1365) p1365) p1351)) p1367 (node (node (node (node (node (node p1300 p1300) p1300) (node (node p1300 p1300) p1300)) (node (node p1300 p1300) p1300)) (node (node (node (node (node (node p1364 p1364) p1364) (node (node (node p1365 p1365) p1365) p1351)) (node (node (node p1364 p1364) p1364) (node (node (node p1365 p1365) p1365) p1351))) (node (node (node p1364 p1364) p1364) (node (node (node p1365 p1365) p1365) p1351))) p1367)) p1302) hn1136 hn1137 hn1138 hn1139]
      rw [op_free hm1095 hm1104 hm1113 hm1122 hm1131]
      have hn1140 := ref258 p1300 p1301 p1302 p1351
      have hn1141 := ref259 p1300 p1301 p1302 p1351
      rw [op_c3 (node (node p1300 p1300) p1300) p1301 (node (node (node (node (node (node p1300 p1300) p1300) (node (node p1300 p1300) p1300)) (node (node p1300 p1300) p1300)) p1301) p1302) p1351 hn1140 hn1141]
    rw [op_free hm947 hm1001 hm1035 hn1089 hm1090]
    by_cases hm1142 : c1 p1301 (node v2 (node (node (node (node (node p1300 p1300) p1300) (node (node p1300 p1300) p1300)) (node (node p1300 p1300) p1300)) p1301))
    · obtain ⟨p1368, p1369, p1370, ea1143, eb1144⟩ := c1_elim hm1142
      have e1145 := (ea1143).symm
      subst e1145
      have e1146 := Tr.node.inj eb1144
      have e1147 := (e1146.1).symm
      subst e1147
      have e1148 := e1146.2
      subst e1148
      rw [op_c1 p1368 p1369 (node (node (node (node (node p1300 p1300) p1300) (node (node p1300 p1300) p1300)) (node (node p1300 p1300) p1300)) (node (node (node p1368 p1368) p1368) p1369))]
      have hn1149 := ref242 p1300 p1368 p1369 p1302
      have hn1150 := ref243 p1300 p1368 p1369 p1302
      have hn1151 := ref244 p1300 p1368 p1369 p1302
      have hn1152 := ref245 p1300 p1368 p1369 p1302
      rw [op_c5 (node (node p1300 p1300) p1300) p1368 p1369 (node (node (node (node (node (node p1300 p1300) p1300) (node (node p1300 p1300) p1300)) (node (node p1300 p1300) p1300)) (node (node (node p1368 p1368) p1368) p1369)) p1302) hn1149 hn1150 hn1151 hn1152]
    have hn1153 := ref155 p1301 v2 p1300
    by_cases hm1154 : c3 p1301 (node v2 (node (node (node (node (node p1300 p1300) p1300) (node (node p1300 p1300) p1300)) (node (node p1300 p1300) p1300)) p1301))
    · obtain ⟨p1371, p1372, p1373, p1374, ea1155, eb1156⟩ := c3_elim hm1154
      have e1157 := (ea1155).symm
      subst e1157
      have e1158 := Tr.node.inj eb1156
      have e1159 := e1158.1
      subst e1159
      have e1160 := e1158.2
      subst e1160
      rw [op_c3 p1371 v2 p1373 (node (node (node (node (node p1300 p1300) p1300) (node (node p1300 p1300) p1300)) (node (node p1300 p1300) p1300)) (node (node (node (node (node (node p1371 p1371) p1371) v2) (node (node (node p1371 p1371) p1371) v2)) (node (node (node p1371 p1371) p1371) v2)) p1373)) hm1142 hn1153]
      have hn1161 := ref250 p1300 p1371 v2 p1373 p1302
      have hn1162 := ref251 p1300 p1371 v2 p1373 p1302
      have hn1163 := ref252 p1300 p1371 v2 p1373 p1302
      have hn1164 := ref253 p1300 p1371 v2 p1373 p1302
      rw [op_c5 (node (node p1300 p1300) p1300) (node (node (node p1371 p1371) p1371) v2) p1373 (node (node (node (node (node (node p1300 p1300) p1300) (node (node p1300 p1300) p1300)) (node (node p1300 p1300) p1300)) (node (node (node (node (node (node p1371 p1371) p1371) v2) (node (node (node p1371 p1371) p1371) v2)) (node (node (node p1371 p1371) p1371) v2)) p1373)) p1302) hn1161 hn1162 hn1163 hn1164]
    by_cases hm1165 : c4 p1301 (node v2 (node (node (node (node (node p1300 p1300) p1300) (node (node p1300 p1300) p1300)) (node (node p1300 p1300) p1300)) p1301))
    · obtain ⟨p1375, p1376, p1377, ea1166, eb1167⟩ := c4_elim hm1165
      have e1168 := (ea1166).symm
      subst e1168
      have e1169 := Tr.node.inj eb1167
      have e1170 := (e1169.1).symm
      subst e1170
      have e1171 := e1169.2
      subst e1171
      rw [op_c4 p1375 p1376 (node (node (node (node (node p1300 p1300) p1300) (node (node p1300 p1300) p1300)) (node (node p1300 p1300) p1300)) (node (node (node (node (node p1375 p1375) p1375) (node (node p1375 p1375) p1375)) (node (node p1375 p1375) p1375)) p1376)) hm1142 hn1153 hm1154]
      have hn1172 := ref246 p1300 p1375 p1376 p1302
      have hn1173 := ref247 p1300 p1375 p1376 p1302
      have hn1174 := ref248 p1300 p1375 p1376 p1302
      have hn1175 := ref249 p1300 p1375 p1376 p1302
      rw [op_c5 (node (node p1300 p1300) p1300) (node (node p1375 p1375) p1375) p1376 (node (node (node (node (node (node p1300 p1300) p1300) (node (node p1300 p1300) p1300)) (node (node p1300 p1300) p1300)) (node (node (node (node (node p1375 p1375) p1375) (node (node p1375 p1375) p1375)) (node (node p1375 p1375) p1375)) p1376)) p1302) hn1172 hn1173 hn1174 hn1175]
    have hn1176 := ref156 p1301 v2 p1300
    rw [op_free hm1142 hn1153 hm1154 hm1165 hn1176]
    have hn1177 := ref260 p1300 p1301 p1302 v2
    have hn1178 := ref261 p1300 p1301 p1302 v2
    rw [op_c3 (node (node p1300 p1300) p1300) p1301 (node (node (node (node (node (node p1300 p1300) p1300) (node (node p1300 p1300) p1300)) (node (node p1300 p1300) p1300)) p1301) p1302) (node v2 (node (node (node (node (node p1300 p1300) p1300) (node (node p1300 p1300) p1300)) (node (node p1300 p1300) p1300)) p1301)) hn1177 hn1178]
  by_cases hm1179 : c5 v1 v0
  · obtain ⟨p1378, p1379, p1380, p1381, ea1180, eb1181⟩ := c5_elim hm1179
    have e1182 := (ea1180).symm
    subst e1182
    have e1183 := eb1181
    subst e1183
    rw [op_c5 p1378 p1379 v0 p1381 hm229 hm468 hm705 hm942]
    by_cases hm1184 : c1 v2 (node (node (node (node (node (node p1378 p1378) p1378) (node (node (node p1379 p1379) p1379) v0)) (node (node (node p1378 p1378) p1378) (node (node (node p1379 p1379) p1379) v0))) (node (node (node p1378 p1378) p1378) (node (node (node p1379 p1379) p1379) v0))) p1381)
    · obtain ⟨p1382, p1383, p1384, ea1185, eb1186⟩ := c1_elim hm1184
      have e1187 := (ea1185).symm
      subst e1187
      have e1188 := Tr.node.inj eb1186
      have e1189 := Tr.node.inj e1188.1
      have e1190 := e1189.1
      subst e1190
      have e1191 := e1189.2
      subst e1191
      have e1192 := e1188.2
      subst e1192
      rw [op_c1 (node (node (node (node p1378 p1378) p1378) (node (node (node p1379 p1379) p1379) v0)) (node (node (node p1378 p1378) p1378) (node (node (node p1379 p1379) p1379) v0))) (node (node (node p1378 p1378) p1378) (node (node (node p1379 p1379) p1379) v0)) p1381]
      by_cases hm1193 : c1 p1381 (node (node (node p1378 p1378) p1378) (node (node (node p1379 p1379) p1379) v0))
      · obtain ⟨p1385, p1386, p1387, ea1194, eb1195⟩ := c1_elim hm1193
        have e1196 := (ea1194).symm
        subst e1196
        have e1197 := Tr.node.inj eb1195
        have e1198 := Tr.node.inj e1197.1
        have e1199 := e1198.1
        subst e1199
        have e1200 := e1198.2
        subst e1200
        have e1201 := e1197.2
        subst e1201
        rw [op_c1 (node p1378 p1378) p1378 (node (node (node p1379 p1379) p1379) v0)]
        have hn1202 := ref262 p1378 p1379 v0
        have hn1203 := ref263 p1378 p1379 v0
        have hn1204 := ref264 p1378 p1379 v0
        have hn1205 := ref265 p1378 p1379 v0
        rw [op_c5 (node (node (node p1378 p1378) p1378) (node (node (node p1379 p1379) p1379) v0)) (node p1378 p1378) p1378 v0 hn1202 hn1203 hn1204 hn1205]
      by_cases hm1206 : c2 p1381 (node (node (node p1378 p1378) p1378) (node (node (node p1379 p1379) p1379) v0))
      · obtain ⟨p1388, p1389, ea1207, eb1208⟩ := c2_elim hm1206
        have e1209 := (ea1207).symm
        subst e1209
        have e1210 := eb1208
        subst e1210
        rw [op_c2 p1388 (node (node (node p1378 p1378) p1378) (node (node (node p1379 p1379) p1379) v0)) hm1193]
        have hn1211 := ref266 p1378 p1379 v0 p1388
        have hn1212 := ref267 p1378 p1379 v0 p1388
        have hn1213 := ref268 p1378 p1379 v0 p1388
        have hn1214 := ref269 p1378 p1379 v0 p1388
        rw [op_c5 (node (node (node p1378 p1378) p1378) (node (node (node p1379 p1379) p1379) v0)) (node (node p1388 p1388) p1388) (node (node (node p1378 p1378) p1378) (node (node (node p1379 p1379) p1379) v0)) v0 hn1211 hn1212 hn1213 hn1214]
      by_cases hm1215 : c3 p1381 (node (node (node p1378 p1378) p1378) (node (node (node p1379 p1379) p1379) v0))
      · obtain ⟨p1390, p1391, p1392, p1393, ea1216, eb1217⟩ := c3_elim hm1215
        have e1218 := (ea1216).symm
        subst e1218
        have e1219 := Tr.node.inj eb1217
        have e1220 := e1219.1
        subst e1220
        have e1221 := e1219.2
        subst e1221
        rw [op_c3 p1390 (node (node p1378 p1378) p1378) p1392 (node (node (node p1379 p1379) p1379) v0) hm1193 hm1206]
        have hn1222 := ref270 p1378 p1379 v0 p1390 p1392
        have hn1223 := ref271 p1378 p1379 v0 p1390 p1392
        have hn1224 := ref272 p1378 p1379 v0 p1390 p1392
        have hn1225 := ref273 p1378 p1379 v0 p1390 p1392
        rw [op_c5 (node (node (node p1378 p1378) p1378) (node (node (node p1379 p1379) p1379) v0)) (node (node (node p1390 p1390) p1390) (node (node p1378 p1378) p1378)) p1392 v0 hn1222 hn1223 hn1224 hn1225]
      have hn1226 := ref274 p1381 p1378 p1379 v0
      by_cases hm1227 : c5 p1381 (node (node (node p1378 p1378) p1378) (node (node (node p1379 p1379) p1379) v0))
      · obtain ⟨p1394, p1395, p1396, p1397, ea1228, eb1229⟩ := c5_elim hm1227
        have e1230 := (ea1228).symm
        subst e1230
        have e1231 := eb1229
        subst e1231
        rw [op_c5 p1394 p1395 (node (node (node p1378 p1378) p1378) (node (node (node p1379 p1379) p1379) v0)) p1397 hm1193 hm1206 hm1215 hn1226]
        have hn1232 := ref275 p1378 p1379 v0 p1394 p1395 p1397
        have hn1233 := ref276 p1378 p1379 v0 p1394 p1395 p1397
        have hn1234 := ref277 p1378 p1379 v0 p1394 p1395 p1397
        have hn1235 := ref278 p1378 p1379 v0 p1394 p1395 p1397
        rw [op_c5 (node (node (node p1378 p1378) p1378) (node (node (node p1379 p1379) p1379) v0)) (node (node (node p1394 p1394) p1394) (node (node (node p1395 p1395) p1395) (node (node (node p1378 p1378) p1378) (node (node (node p1379 p1379) p1379) v0)))) p1397 v0 hn1232 hn1233 hn1234 hn1235]
      rw [op_free hm1193 hm1206 hm1215 hn1226 hm1227]
      have hn1236 := ref279 p1378 p1379 v0 p1381
      have hn1237 := ref280 p1378 p1379 v0 p1381
      rw [op_c3 (node (node (node p1378 p1378) p1378) (node (node (node p1379 p1379) p1379) v0)) p1381 v0 (node (node (node p1378 p1378) p1378) (node (node (node p1379 p1379) p1379) v0)) hn1236 hn1237]
    by_cases hm1238 : c2 v2 (node (node (node (node (node (node p1378 p1378) p1378) (node (node (node p1379 p1379) p1379) v0)) (node (node (node p1378 p1378) p1378) (node (node (node p1379 p1379) p1379) v0))) (node (node (node p1378 p1378) p1378) (node (node (node p1379 p1379) p1379) v0))) p1381)
    · obtain ⟨p1398, p1399, ea1239, eb1240⟩ := c2_elim hm1238
      have e1241 := (ea1239).symm
      subst e1241
      have e1242 := eb1240
      subst e1242
      rw [op_c2 p1398 (node (node (node (node (node (node p1378 p1378) p1378) (node (node (node p1379 p1379) p1379) v0)) (node (node (node p1378 p1378) p1378) (node (node (node p1379 p1379) p1379) v0))) (node (node (node p1378 p1378) p1378) (node (node (node p1379 p1379) p1379) v0))) p1381) hm1184]
      by_cases hm1243 : c1 p1381 (node (node (node (node (node (node p1378 p1378) p1378) (node (node (node p1379 p1379) p1379) v0)) (node (node (node p1378 p1378) p1378) (node (node (node p1379 p1379) p1379) v0))) (node (node (node p1378 p1378) p1378) (node (node (node p1379 p1379) p1379) v0))) p1381)
      · obtain ⟨p1400, p1401, p1402, ea1244, eb1245⟩ := c1_elim hm1243
        have e1246 := (ea1244).symm
        subst e1246
        have e1247 := Tr.node.inj eb1245
        have e1248 := Tr.node.inj e1247.1
        have e1249 := e1248.1
        subst e1249
        have e1250 := e1248.2
        subst e1250
        have e1251 := e1247.2
        subst e1251
        rw [op_c1 (node (node (node (node p1378 p1378) p1378) (node (node (node p1379 p1379) p1379) v0)) (node (node (node p1378 p1378) p1378) (node (node (node p1379 p1379) p1379) v0))) (node (node (node p1378 p1378) p1378) (node (node (node p1379 p1379) p1379) v0)) (node (node (node (node (node (node (node p1378 p1378) p1378) (node (node (node p1379 p1379) p1379) v0)) (node (node (node p1378 p1378) p1378) (node (node (node p1379 p1379) p1379) v0))) (node (node (node (node p1378 p1378) p1378) (node (node (node p1379 p1379) p1379) v0)) (node (node (node p1378 p1378) p1378) (node (node (node p1379 p1379) p1379) v0)))) (node (node (node (node p1378 p1378) p1378) (node (node (node p1379 p1379) p1379) v0)) (node (node (node p1378 p1378) p1378) (node (node (node p1379 p1379) p1379) v0)))) (node (node (node p1378 p1378) p1378) (node (node (node p1379 p1379) p1379) v0)))]
        have hn1252 := ref281 p1378 p1379 v0
        have hn1253 := ref282 p1378 p1379 v0
        have hn1254 := ref283 p1378 p1379 v0
        have hn1255 := ref284 p1378 p1379 v0
        rw [op_c5 (node (node (node p1378 p1378) p1378) (node (node (node p1379 p1379) p1379) v0)) (node (node (node (node p1378 p1378) p1378) (node (node (node p1379 p1379) p1379) v0)) (node (node (node p1378 p1378) p1378) (node (node (node p1379 p1379) p1379) v0))) (node (node (node p1378 p1378) p1378) (node (node (node p1379 p1379) p1379) v0)) v0 hn1252 hn1253 hn1254 hn1255]
      have hn1256 := ref285 p1381 p1378 p1379 v0
      by_cases hm1257 : c3 p1381 (node (node (node (node (node (node p1378 p1378) p1378) (node (node (node p1379 p1379) p1379) v0)) (node (node (node p1378 p1378) p1378) (node (node (node p1379 p1379) p1379) v0))) (node (node (node p1378 p1378) p1378) (node (node (node p1379 p1379) p1379) v0))) p1381)
      · obtain ⟨p1403, p1404, p1405, p1406, ea1258, eb1259⟩ := c3_elim hm1257
        have e1260 := (ea1258).symm
        subst e1260
        have e1261 := Tr.node.inj eb1259
        have e1262 := e1261.1
        subst e1262
        have e1263 := e1261.2
        subst e1263
        rw [op_c3 p1403 (node (node (node (node (node p1378 p1378) p1378) (node (node (node p1379 p1379) p1379) v0)) (node (node (node p1378 p1378) p1378) (node (node (node p1379 p1379) p1379) v0))) (node (node (node p1378 p1378) p1378) (node (node (node p1379 p1379) p1379) v0))) p1405 (node (node (node (node (node (node p1403 p1403) p1403) (node (node (node (node (node p1378 p1378) p1378) (node (node (node p1379 p1379) p1379) v0)) (node (node (node p1378 p1378) p1378) (node (node (node p1379 p1379) p1379) v0))) (node (node (node p1378 p1378) p1378) (node (node (node p1379 p1379) p1379) v0)))) (node (node (node p1403 p1403) p1403) (node (node (node (node (node p1378 p1378) p1378) (node (node (node p1379 p1379) p1379) v0)) (node (node (node p1378 p1378) p1378) (node (node (node p1379 p1379) p1379) v0))) (node (node (node p1378 p1378) p1378) (node (node (node p1379 p1379) p1379) v0))))) (node (node (node p1403 p1403) p1403) (node (node (node (node (node p1378 p1378) p1378) (node (node (node p1379 p1379) p1379) v0)) (node (node (node p1378 p1378) p1378) (node (node (node p1379 p1379) p1379) v0))) (node (node (node p1378 p1378) p1378) (node (node (node p1379 p1379) p1379) v0))))) p1405) hm1243 hn1256]
        have hn1264 := ref286 p1378 p1379 v0 p1403 p1405
        have hn1265 := ref287 p1378 p1379 v0 p1403 p1405
        have hn1266 := ref288 p1378 p1379 v0 p1403 p1405
        have hn1267 := ref289 p1378 p1379 v0 p1403 p1405
        rw [op_c5 (node (node (node p1378 p1378) p1378) (node (node (node p1379 p1379) p1379) v0)) (node (node (node p1403 p1403) p1403) (node (node (node (node (node p1378 p1378) p1378) (node (node (node p1379 p1379) p1379) v0)) (node (node (node p1378 p1378) p1378) (node (node (node p1379 p1379) p1379) v0))) (node (node (node p1378 p1378) p1378) (node (node (node p1379 p1379) p1379) v0)))) p1405 v0 hn1264 hn1265 hn1266 hn1267]
      have hn1268 := ref290 p1381 p1378 p1379 v0
      have hn1269 := ref291 p1381 p1378 p1379 v0
      rw [op_free hm1243 hn1256 hm1257 hn1268 hn1269]
      have hn1270 := ref292 p1378 p1379 v0 p1381
      have hn1271 := ref293 p1378 p1379 v0 p1381
      rw [op_c3 (node (node (node p1378 p1378) p1378) (node (node (node p1379 p1379) p1379) v0)) p1381 v0 (node (node (node (node (node (node p1378 p1378) p1378) (node (node (node p1379 p1379) p1379) v0)) (node (node (node p1378 p1378) p1378) (node (node (node p1379 p1379) p1379) v0))) (node (node (node p1378 p1378) p1378) (node (node (node p1379 p1379) p1379) v0))) p1381) hn1270 hn1271]
    by_cases hm1272 : c3 v2 (node (node (node (node (node (node p1378 p1378) p1378) (node (node (node p1379 p1379) p1379) v0)) (node (node (node p1378 p1378) p1378) (node (node (node p1379 p1379) p1379) v0))) (node (node (node p1378 p1378) p1378) (node (node (node p1379 p1379) p1379) v0))) p1381)
    · obtain ⟨p1407, p1408, p1409, p1410, ea1273, eb1274⟩ := c3_elim hm1272
      have e1275 := (ea1273).symm
      subst e1275
      have e1276 := Tr.node.inj eb1274
      have e1277 := e1276.1
      subst e1277
      have e1278 := e1276.2
      subst e1278
      rw [op_c3 p1407 (node (node (node (node (node p1378 p1378) p1378) (node (node (node p1379 p1379) p1379) v0)) (node (node (node p1378 p1378) p1378) (node (node (node p1379 p1379) p1379) v0))) (node (node (node p1378 p1378) p1378) (node (node (node p1379 p1379) p1379) v0))) p1409 p1381 hm1184 hm1238]
      by_cases hm1279 : c1 p1381 p1409
      · obtain ⟨p1411, p1412, p1413, ea1280, eb1281⟩ := c1_elim hm1279
        have e1282 := (ea1280).symm
        subst e1282
        have e1283 := (eb1281).symm
        subst e1283
        rw [op_c1 p1411 p1412 p1413]
        have hn1284 := ref294 p1378 p1379 v0 p1411 p1412
        have hn1285 := ref295 p1378 p1379 v0 p1411 p1412
        have hn1286 := ref296 p1378 p1379 v0 p1411 p1412
        have hn1287 := ref297 p1378 p1379 v0 p1411 p1412
        rw [op_c5 (node (node (node p1378 p1378) p1378) (node (node (node p1379 p1379) p1379) v0)) p1411 p1412 v0 hn1284 hn1285 hn1286 hn1287]
      by_cases hm1288 : c2 p1381 p1409
      · obtain ⟨p1414, p1415, ea1289, eb1290⟩ := c2_elim hm1288
        have e1291 := (ea1289).symm
        subst e1291
        have e1292 := eb1290
        subst e1292
        rw [op_c2 p1414 p1409 hm1279]
        have hn1293 := ref298 p1378 p1379 v0 p1414 p1409
        have hn1294 := ref299 p1378 p1379 v0 p1414 p1409
        have hn1295 := ref300 p1378 p1379 v0 p1414 p1409
        have hn1296 := ref301 p1378 p1379 v0 p1414 p1409
        rw [op_c5 (node (node (node p1378 p1378) p1378) (node (node (node p1379 p1379) p1379) v0)) (node (node p1414 p1414) p1414) p1409 v0 hn1293 hn1294 hn1295 hn1296]
      by_cases hm1297 : c3 p1381 p1409
      · obtain ⟨p1416, p1417, p1418, p1419, ea1298, eb1299⟩ := c3_elim hm1297
        have e1300 := (ea1298).symm
        subst e1300
        have e1301 := (eb1299).symm
        subst e1301
        rw [op_c3 p1416 p1417 p1418 p1419 hm1279 hm1288]
        have hn1302 := ref302 p1378 p1379 v0 p1416 p1417 p1418
        have hn1303 := ref303 p1378 p1379 v0 p1416 p1417 p1418
        have hn1304 := ref304 p1378 p1379 v0 p1416 p1417 p1418
        have hn1305 := ref305 p1378 p1379 v0 p1416 p1417 p1418
        rw [op_c5 (node (node (node p1378 p1378) p1378) (node (node (node p1379 p1379) p1379) v0)) (node (node (node p1416 p1416) p1416) p1417) p1418 v0 hn1302 hn1303 hn1304 hn1305]
      by_cases hm1306 : c4 p1381 p1409
      · obtain ⟨p1420, p1421, p1422, ea1307, eb1308⟩ := c4_elim hm1306
        have e1309 := (ea1307).symm
        subst e1309
        have e1310 := (eb1308).symm
        subst e1310
        rw [op_c4 p1420 p1421 p1422 hm1279 hm1288 hm1297]
        have hn1311 := ref298 p1378 p1379 v0 p1420 p1421
        have hn1312 := ref299 p1378 p1379 v0 p1420 p1421
        have hn1313 := ref300 p1378 p1379 v0 p1420 p1421
        have hn1314 := ref301 p1378 p1379 v0 p1420 p1421
        rw [op_c5 (node (node (node p1378 p1378) p1378) (node (node (node p1379 p1379) p1379) v0)) (node (node p1420 p1420) p1420) p1421 v0 hn1311 hn1312 hn1313 hn1314]
      by_cases hm1315 : c5 p1381 p1409
      · obtain ⟨p1423, p1424, p1425, p1426, ea1316, eb1317⟩ := c5_elim hm1315
        have e1318 := (ea1316).symm
        subst e1318
        have e1319 := eb1317
        subst e1319
        rw [op_c5 p1423 p1424 p1409 p1426 hm1279 hm1288 hm1297 hm1306]
        have hn1320 := ref306 p1378 p1379 v0 p1423 p1424 p1409 p1426
        have hn1321 := ref307 p1378 p1379 v0 p1423 p1424 p1409 p1426
        have hn1322 := ref308 p1378 p1379 v0 p1423 p1424 p1409 p1426
        have hn1323 := ref309 p1378 p1379 v0 p1423 p1424 p1409 p1426
        rw [op_c5 (node (node (node p1378 p1378) p1378) (node (node (node p1379 p1379) p1379) v0)) (node (node (node p1423 p1423) p1423) (node (node (node p1424 p1424) p1424) p1409)) p1426 v0 hn1320 hn1321 hn1322 hn1323]
      rw [op_free hm1279 hm1288 hm1297 hm1306 hm1315]
      have hn1324 := ref310 p1378 p1379 v0 p1381 p1409
      have hn1325 := ref311 p1378 p1379 v0 p1381 p1409
      rw [op_c3 (node (node (node p1378 p1378) p1378) (node (node (node p1379 p1379) p1379) v0)) p1381 v0 p1409 hn1324 hn1325]
    have hn1326 := ref312 v2 p1378 p1379 v0 p1381
    by_cases hm1327 : c5 v2 (node (node (node (node (node (node p1378 p1378) p1378) (node (node (node p1379 p1379) p1379) v0)) (node (node (node p1378 p1378) p1378) (node (node (node p1379 p1379) p1379) v0))) (node (node (node p1378 p1378) p1378) (node (node (node p1379 p1379) p1379) v0))) p1381)
    · obtain ⟨p1427, p1428, p1429, p1430, ea1328, eb1329⟩ := c5_elim hm1327
      have e1330 := (ea1328).symm
      subst e1330
      have e1331 := eb1329
      subst e1331
      rw [op_c5 p1427 p1428 (node (node (node (node (node (node p1378 p1378) p1378) (node (node (node p1379 p1379) p1379) v0)) (node (node (node p1378 p1378) p1378) (node (node (node p1379 p1379) p1379) v0))) (node (node (node p1378 p1378) p1378) (node (node (node p1379 p1379) p1379) v0))) p1381) p1430 hm1184 hm1238 hm1272 hn1326]
      by_cases hm1332 : c1 p1381 p1430
      · obtain ⟨p1431, p1432, p1433, ea1333, eb1334⟩ := c1_elim hm1332
        have e1335 := (ea1333).symm
        subst e1335
        have e1336 := (eb1334).symm
        subst e1336
        rw [op_c1 p1431 p1432 p1433]
        have hn1337 := ref294 p1378 p1379 v0 p1431 p1432
        have hn1338 := ref295 p1378 p1379 v0 p1431 p1432
        have hn1339 := ref296 p1378 p1379 v0 p1431 p1432
        have hn1340 := ref297 p1378 p1379 v0 p1431 p1432
        rw [op_c5 (node (node (node p1378 p1378) p1378) (node (node (node p1379 p1379) p1379) v0)) p1431 p1432 v0 hn1337 hn1338 hn1339 hn1340]
      by_cases hm1341 : c2 p1381 p1430
      · obtain ⟨p1434, p1435, ea1342, eb1343⟩ := c2_elim hm1341
        have e1344 := (ea1342).symm
        subst e1344
        have e1345 := eb1343
        subst e1345
        rw [op_c2 p1434 p1430 hm1332]
        have hn1346 := ref298 p1378 p1379 v0 p1434 p1430
        have hn1347 := ref299 p1378 p1379 v0 p1434 p1430
        have hn1348 := ref300 p1378 p1379 v0 p1434 p1430
        have hn1349 := ref301 p1378 p1379 v0 p1434 p1430
        rw [op_c5 (node (node (node p1378 p1378) p1378) (node (node (node p1379 p1379) p1379) v0)) (node (node p1434 p1434) p1434) p1430 v0 hn1346 hn1347 hn1348 hn1349]
      by_cases hm1350 : c3 p1381 p1430
      · obtain ⟨p1436, p1437, p1438, p1439, ea1351, eb1352⟩ := c3_elim hm1350
        have e1353 := (ea1351).symm
        subst e1353
        have e1354 := (eb1352).symm
        subst e1354
        rw [op_c3 p1436 p1437 p1438 p1439 hm1332 hm1341]
        have hn1355 := ref302 p1378 p1379 v0 p1436 p1437 p1438
        have hn1356 := ref303 p1378 p1379 v0 p1436 p1437 p1438
        have hn1357 := ref304 p1378 p1379 v0 p1436 p1437 p1438
        have hn1358 := ref305 p1378 p1379 v0 p1436 p1437 p1438
        rw [op_c5 (node (node (node p1378 p1378) p1378) (node (node (node p1379 p1379) p1379) v0)) (node (node (node p1436 p1436) p1436) p1437) p1438 v0 hn1355 hn1356 hn1357 hn1358]
      by_cases hm1359 : c4 p1381 p1430
      · obtain ⟨p1440, p1441, p1442, ea1360, eb1361⟩ := c4_elim hm1359
        have e1362 := (ea1360).symm
        subst e1362
        have e1363 := (eb1361).symm
        subst e1363
        rw [op_c4 p1440 p1441 p1442 hm1332 hm1341 hm1350]
        have hn1364 := ref298 p1378 p1379 v0 p1440 p1441
        have hn1365 := ref299 p1378 p1379 v0 p1440 p1441
        have hn1366 := ref300 p1378 p1379 v0 p1440 p1441
        have hn1367 := ref301 p1378 p1379 v0 p1440 p1441
        rw [op_c5 (node (node (node p1378 p1378) p1378) (node (node (node p1379 p1379) p1379) v0)) (node (node p1440 p1440) p1440) p1441 v0 hn1364 hn1365 hn1366 hn1367]
      by_cases hm1368 : c5 p1381 p1430
      · obtain ⟨p1443, p1444, p1445, p1446, ea1369, eb1370⟩ := c5_elim hm1368
        have e1371 := (ea1369).symm
        subst e1371
        have e1372 := eb1370
        subst e1372
        rw [op_c5 p1443 p1444 p1430 p1446 hm1332 hm1341 hm1350 hm1359]
        have hn1373 := ref306 p1378 p1379 v0 p1443 p1444 p1430 p1446
        have hn1374 := ref307 p1378 p1379 v0 p1443 p1444 p1430 p1446
        have hn1375 := ref308 p1378 p1379 v0 p1443 p1444 p1430 p1446
        have hn1376 := ref309 p1378 p1379 v0 p1443 p1444 p1430 p1446
        rw [op_c5 (node (node (node p1378 p1378) p1378) (node (node (node p1379 p1379) p1379) v0)) (node (node (node p1443 p1443) p1443) (node (node (node p1444 p1444) p1444) p1430)) p1446 v0 hn1373 hn1374 hn1375 hn1376]
      rw [op_free hm1332 hm1341 hm1350 hm1359 hm1368]
      have hn1377 := ref310 p1378 p1379 v0 p1381 p1430
      have hn1378 := ref311 p1378 p1379 v0 p1381 p1430
      rw [op_c3 (node (node (node p1378 p1378) p1378) (node (node (node p1379 p1379) p1379) v0)) p1381 v0 p1430 hn1377 hn1378]
    rw [op_free hm1184 hm1238 hm1272 hn1326 hm1327]
    by_cases hm1379 : c1 p1381 (node v2 (node (node (node (node (node (node p1378 p1378) p1378) (node (node (node p1379 p1379) p1379) v0)) (node (node (node p1378 p1378) p1378) (node (node (node p1379 p1379) p1379) v0))) (node (node (node p1378 p1378) p1378) (node (node (node p1379 p1379) p1379) v0))) p1381))
    · obtain ⟨p1447, p1448, p1449, ea1380, eb1381⟩ := c1_elim hm1379
      have e1382 := (ea1380).symm
      subst e1382
      have e1383 := Tr.node.inj eb1381
      have e1384 := (e1383.1).symm
      subst e1384
      have e1385 := e1383.2
      subst e1385
      rw [op_c1 p1447 p1448 (node (node (node (node (node (node p1378 p1378) p1378) (node (node (node p1379 p1379) p1379) v0)) (node (node (node p1378 p1378) p1378) (node (node (node p1379 p1379) p1379) v0))) (node (node (node p1378 p1378) p1378) (node (node (node p1379 p1379) p1379) v0))) (node (node (node p1447 p1447) p1447) p1448))]
      have hn1386 := ref294 p1378 p1379 v0 p1447 p1448
      have hn1387 := ref295 p1378 p1379 v0 p1447 p1448
      have hn1388 := ref296 p1378 p1379 v0 p1447 p1448
      have hn1389 := ref297 p1378 p1379 v0 p1447 p1448
      rw [op_c5 (node (node (node p1378 p1378) p1378) (node (node (node p1379 p1379) p1379) v0)) p1447 p1448 v0 hn1386 hn1387 hn1388 hn1389]
    have hn1390 := ref313 p1381 v2 p1378 p1379 v0
    by_cases hm1391 : c3 p1381 (node v2 (node (node (node (node (node (node p1378 p1378) p1378) (node (node (node p1379 p1379) p1379) v0)) (node (node (node p1378 p1378) p1378) (node (node (node p1379 p1379) p1379) v0))) (node (node (node p1378 p1378) p1378) (node (node (node p1379 p1379) p1379) v0))) p1381))
    · obtain ⟨p1450, p1451, p1452, p1453, ea1392, eb1393⟩ := c3_elim hm1391
      have e1394 := (ea1392).symm
      subst e1394
      have e1395 := Tr.node.inj eb1393
      have e1396 := e1395.1
      subst e1396
      have e1397 := e1395.2
      subst e1397
      rw [op_c3 p1450 v2 p1452 (node (node (node (node (node (node p1378 p1378) p1378) (node (node (node p1379 p1379) p1379) v0)) (node (node (node p1378 p1378) p1378) (node (node (node p1379 p1379) p1379) v0))) (node (node (node p1378 p1378) p1378) (node (node (node p1379 p1379) p1379) v0))) (node (node (node (node (node (node p1450 p1450) p1450) v2) (node (node (node p1450 p1450) p1450) v2)) (node (node (node p1450 p1450) p1450) v2)) p1452)) hm1379 hn1390]
      have hn1398 := ref302 p1378 p1379 v0 p1450 v2 p1452
      have hn1399 := ref303 p1378 p1379 v0 p1450 v2 p1452
      have hn1400 := ref304 p1378 p1379 v0 p1450 v2 p1452
      have hn1401 := ref305 p1378 p1379 v0 p1450 v2 p1452
      rw [op_c5 (node (node (node p1378 p1378) p1378) (node (node (node p1379 p1379) p1379) v0)) (node (node (node p1450 p1450) p1450) v2) p1452 v0 hn1398 hn1399 hn1400 hn1401]
    by_cases hm1402 : c4 p1381 (node v2 (node (node (node (node (node (node p1378 p1378) p1378) (node (node (node p1379 p1379) p1379) v0)) (node (node (node p1378 p1378) p1378) (node (node (node p1379 p1379) p1379) v0))) (node (node (node p1378 p1378) p1378) (node (node (node p1379 p1379) p1379) v0))) p1381))
    · obtain ⟨p1454, p1455, p1456, ea1403, eb1404⟩ := c4_elim hm1402
      have e1405 := (ea1403).symm
      subst e1405
      have e1406 := Tr.node.inj eb1404
      have e1407 := (e1406.1).symm
      subst e1407
      have e1408 := e1406.2
      subst e1408
      rw [op_c4 p1454 p1455 (node (node (node (node (node (node p1378 p1378) p1378) (node (node (node p1379 p1379) p1379) v0)) (node (node (node p1378 p1378) p1378) (node (node (node p1379 p1379) p1379) v0))) (node (node (node p1378 p1378) p1378) (node (node (node p1379 p1379) p1379) v0))) (node (node (node (node (node p1454 p1454) p1454) (node (node p1454 p1454) p1454)) (node (node p1454 p1454) p1454)) p1455)) hm1379 hn1390 hm1391]
      have hn1409 := ref298 p1378 p1379 v0 p1454 p1455
      have hn1410 := ref299 p1378 p1379 v0 p1454 p1455
      have hn1411 := ref300 p1378 p1379 v0 p1454 p1455
      have hn1412 := ref301 p1378 p1379 v0 p1454 p1455
      rw [op_c5 (node (node (node p1378 p1378) p1378) (node (node (node p1379 p1379) p1379) v0)) (node (node p1454 p1454) p1454) p1455 v0 hn1409 hn1410 hn1411 hn1412]
    have hn1413 := ref314 p1381 v2 p1378 p1379 v0
    rw [op_free hm1379 hn1390 hm1391 hm1402 hn1413]
    have hn1414 := ref315 p1378 p1379 v0 p1381 v2
    have hn1415 := ref316 p1378 p1379 v0 p1381 v2
    rw [op_c3 (node (node (node p1378 p1378) p1378) (node (node (node p1379 p1379) p1379) v0)) p1381 v0 (node v2 (node (node (node (node (node (node p1378 p1378) p1378) (node (node (node p1379 p1379) p1379) v0)) (node (node (node p1378 p1378) p1378) (node (node (node p1379 p1379) p1379) v0))) (node (node (node p1378 p1378) p1378) (node (node (node p1379 p1379) p1379) v0))) p1381)) hn1414 hn1415]
  rw [op_free hm229 hm468 hm705 hm942 hm1179]
  by_cases hm1416 : c1 v2 v1
  · obtain ⟨p1457, p1458, p1459, ea1417, eb1418⟩ := c1_elim hm1416
    have e1419 := (ea1417).symm
    subst e1419
    have e1420 := (eb1418).symm
    subst e1420
    rw [op_c1 p1457 p1458 p1459]
    have hn1421 := ref317 p1457 p1458 p1459 v0
    have hn1422 := ref318 p1457 p1458 p1459 v0 hm17
    by_cases hm1423 : c3 (node (node (node p1457 p1458) p1459) v0) p1458
    · obtain ⟨p1460, p1461, p1462, p1463, ea1424, eb1425⟩ := c3_elim hm1423
      have e1426 := Tr.node.inj ea1424
      have e1427 := Tr.node.inj e1426.1
      have e1428 := Tr.node.inj e1427.1
      have e1429 := (e1428.1).symm
      subst e1429
      have e1430 := (e1428.2).symm
      subst e1430
      have e1431 := (e1427.2).symm
      subst e1431
      have e1432 := e1426.2
      subst e1432
      have e1433 := Tr.node.inj eb1425
      have e1434 := e1433.1
      subst e1434
      have e1435 := e1433.2
      subst e1435
      rw [op_c3 p1460 (node (node p1460 p1460) p1460) v0 (node (node p1460 p1460) p1460) hn1421 hn1422]
      have hn1436 := ref319 p1460 v0
      rw [op_c2 (node (node (node p1460 p1460) p1460) (node (node p1460 p1460) p1460)) v0 hn1436]
    have hn1437 := ref320 p1457 p1458 p1459 v0
    have hn1438 := ref321 p1457 p1458 p1459 v0
    rw [op_free hn1421 hn1422 hm1423 hn1437 hn1438]
    rw [op_c1 (node (node p1457 p1458) p1459) v0 p1458]
  by_cases hm1439 : c2 v2 v1
  · obtain ⟨p1464, p1465, ea1440, eb1441⟩ := c2_elim hm1439
    have e1442 := (ea1440).symm
    subst e1442
    have e1443 := eb1441
    subst e1443
    rw [op_c2 p1464 v1 hm1416]
    by_cases hm1444 : c1 (node v1 v0) v1
    · obtain ⟨p1466, p1467, p1468, ea1445, eb1446⟩ := c1_elim hm1444
      have e1447 := Tr.node.inj ea1445
      have e1448 := (e1447.1).symm
      subst e1448
      have e1449 := e1447.2
      subst e1449
      have e1450 := Tr.node.inj eb1446
      have e1451 := Tr.node.inj e1450.1
      have e1452 := (e1451.2).symm
      subst e1452
      have e1453 := e1450.2
      subst e1453
      rw [op_c1 v0 v0 v0]
      have hn1454 := ref322 v0
      rw [op_c2 v0 v0 hn1454]
    have hn1455 := ref323 v1 v0 hm17
    have hn1456 := ref324 v1 v0
    have hn1457 := ref325 v1 v0
    have hn1458 := ref326 v1 v0
    rw [op_free hm1444 hn1455 hn1456 hn1457 hn1458]
    rw [op_c1 v1 v0 v1]
  by_cases hm1459 : c3 v2 v1
  · obtain ⟨p1469, p1470, p1471, p1472, ea1460, eb1461⟩ := c3_elim hm1459
    have e1462 := (ea1460).symm
    subst e1462
    have e1463 := (eb1461).symm
    subst e1463
    rw [op_c3 p1469 p1470 p1471 p1472 hm1416 hm1439]
    by_cases hm1464 : c1 (node (node p1470 p1472) v0) p1471
    · obtain ⟨p1473, p1474, p1475, ea1465, eb1466⟩ := c1_elim hm1464
      have e1467 := Tr.node.inj ea1465
      have e1468 := Tr.node.inj e1467.1
      have e1469 := (e1468.1).symm
      subst e1469
      have e1470 := e1468.2
      subst e1470
      have e1471 := e1467.2
      subst e1471
      have e1472 := (eb1466).symm
      subst e1472
      rw [op_c1 p1472 v0 p1475]
      have hn1473 := ref26 p1472 v0
      rw [op_c2 p1472 v0 hn1473]
    have hn1474 := ref327 p1470 p1472 v0 p1471 hm17
    by_cases hm1475 : c3 (node (node p1470 p1472) v0) p1471
    · obtain ⟨p1476, p1477, p1478, p1479, ea1476, eb1477⟩ := c3_elim hm1475
      have e1478 := Tr.node.inj ea1476
      have e1479 := Tr.node.inj e1478.1
      have e1480 := (e1479.1).symm
      subst e1480
      have e1481 := (e1479.2).symm
      subst e1481
      have e1482 := e1478.2
      subst e1482
      have e1483 := (eb1477).symm
      subst e1483
      rw [op_c3 p1476 p1477 v0 p1479 hm1464 hn1474]
      have hn1484 := ref328 p1476 p1477 v0
      rw [op_c2 (node (node (node p1476 p1476) p1476) p1477) v0 hn1484]
    have hn1485 := ref329 p1470 p1472 v0 p1471 hm17
    by_cases hm1486 : c5 (node (node p1470 p1472) v0) p1471
    · obtain ⟨p1480, p1481, p1482, p1483, ea1487, eb1488⟩ := c5_elim hm1486
      have e1489 := Tr.node.inj ea1487
      have e1490 := Tr.node.inj e1489.1
      have e1491 := (e1490.1).symm
      subst e1491
      have e1492 := (e1490.2).symm
      subst e1492
      have e1493 := e1489.2
      subst e1493
      have e1494 := eb1488
      subst e1494
      rw [op_c5 p1480 p1481 p1471 v0 hm1464 hn1474 hm1475 hn1485]
      have hn1495 := ref330 p1480 p1481 p1471 v0
      rw [op_c2 (node (node (node p1480 p1480) p1480) (node (node (node p1481 p1481) p1481) p1471)) v0 hn1495]
    rw [op_free hm1464 hn1474 hm1475 hn1485 hm1486]
    rw [op_c1 (node p1470 p1472) v0 p1471]
  by_cases hm1496 : c4 v2 v1
  · obtain ⟨p1484, p1485, p1486, ea1497, eb1498⟩ := c4_elim hm1496
    have e1499 := (ea1497).symm
    subst e1499
    have e1500 := (eb1498).symm
    subst e1500
    rw [op_c4 p1484 p1485 p1486 hm1416 hm1439 hm1459]
    have hn1501 := ref331 p1484 p1485 p1486 v0
    have hn1502 := ref332 p1484 p1485 p1486 v0 hm17
    have hn1503 := ref333 p1484 p1485 p1486 v0
    have hn1504 := ref334 p1484 p1485 p1486 v0
    have hn1505 := ref335 p1484 p1485 p1486 v0
    rw [op_free hn1501 hn1502 hn1503 hn1504 hn1505]
    rw [op_c1 (node (node (node (node (node (node p1484 p1484) p1484) (node (node p1484 p1484) p1484)) (node (node p1484 p1484) p1484)) p1485) p1486) v0 p1485]
  by_cases hm1506 : c5 v2 v1
  · obtain ⟨p1487, p1488, p1489, p1490, ea1507, eb1508⟩ := c5_elim hm1506
    have e1509 := (ea1507).symm
    subst e1509
    have e1510 := eb1508
    subst e1510
    rw [op_c5 p1487 p1488 v1 p1490 hm1416 hm1439 hm1459 hm1496]
    by_cases hm1511 : c1 (node v1 v0) p1490
    · obtain ⟨p1491, p1492, p1493, ea1512, eb1513⟩ := c1_elim hm1511
      have e1514 := Tr.node.inj ea1512
      have e1515 := (e1514.1).symm
      subst e1515
      have e1516 := e1514.2
      subst e1516
      have e1517 := (eb1513).symm
      subst e1517
      rw [op_c1 p1491 v0 p1493]
      have hn1518 := ref26 p1491 v0
      rw [op_c2 p1491 v0 hn1518]
    have hn1519 := ref336 v1 v0 p1490 hm17
    by_cases hm1520 : c3 (node v1 v0) p1490
    · obtain ⟨p1494, p1495, p1496, p1497, ea1521, eb1522⟩ := c3_elim hm1520
      have e1523 := Tr.node.inj ea1521
      have e1524 := (e1523.1).symm
      subst e1524
      have e1525 := e1523.2
      subst e1525
      have e1526 := (eb1522).symm
      subst e1526
      rw [op_c3 p1494 p1495 v0 p1497 hm1511 hn1519]
      have hn1527 := ref328 p1494 p1495 v0
      rw [op_c2 (node (node (node p1494 p1494) p1494) p1495) v0 hn1527]
    have hn1528 := ref337 v1 v0 p1490 hm17
    by_cases hm1529 : c5 (node v1 v0) p1490
    · obtain ⟨p1498, p1499, p1500, p1501, ea1530, eb1531⟩ := c5_elim hm1529
      have e1532 := Tr.node.inj ea1530
      have e1533 := (e1532.1).symm
      subst e1533
      have e1534 := e1532.2
      subst e1534
      have e1535 := eb1531
      subst e1535
      rw [op_c5 p1498 p1499 p1490 v0 hm1511 hn1519 hm1520 hn1528]
      have hn1536 := ref330 p1498 p1499 p1490 v0
      rw [op_c2 (node (node (node p1498 p1498) p1498) (node (node (node p1499 p1499) p1499) p1490)) v0 hn1536]
    rw [op_free hm1511 hn1519 hm1520 hn1528 hm1529]
    rw [op_c1 v1 v0 p1490]
  rw [op_free hm1416 hm1439 hm1459 hm1496 hm1506]
  by_cases hm1537 : c1 (node v1 v0) (node v2 v1)
  · obtain ⟨p1502, p1503, p1504, ea1538, eb1539⟩ := c1_elim hm1537
    have e1540 := Tr.node.inj ea1538
    have e1541 := (e1540.1).symm
    subst e1541
    have e1542 := e1540.2
    subst e1542
    have e1543 := Tr.node.inj eb1539
    have e1544 := (e1543.1).symm
    subst e1544
    have e1545 := e1543.2
    subst e1545
    rw [op_c1 p1502 v0 (node (node p1502 p1502) p1502)]
    have hn1546 := ref26 p1502 v0
    rw [op_c2 p1502 v0 hn1546]
  have hn1547 := ref338 v1 v0 v2 hm17
  by_cases hm1548 : c3 (node v1 v0) (node v2 v1)
  · obtain ⟨p1505, p1506, p1507, p1508, ea1549, eb1550⟩ := c3_elim hm1548
    have e1551 := Tr.node.inj ea1549
    have e1552 := (e1551.1).symm
    subst e1552
    have e1553 := e1551.2
    subst e1553
    have e1554 := Tr.node.inj eb1550
    have e1555 := e1554.1
    subst e1555
    have e1556 := e1554.2
    subst e1556
    rw [op_c3 p1505 v2 v0 (node (node (node (node (node p1505 p1505) p1505) v2) (node (node (node p1505 p1505) p1505) v2)) (node (node (node p1505 p1505) p1505) v2)) hm1537 hn1547]
    have hn1557 := ref328 p1505 v2 v0
    rw [op_c2 (node (node (node p1505 p1505) p1505) v2) v0 hn1557]
  have hn1558 := ref339 v1 v0 v2 hm17
  have hn1559 := ref340 v1 v0 v2
  rw [op_free hm1537 hn1547 hm1548 hn1558 hn1559]
  rw [op_c1 v1 v0 (node v2 v1)]

abbrev M : Type := {t : Tr // NF t}
def mop (a b : M) : M := ⟨op a.1 b.1, op_nf a.2 b.2⟩
theorem law_M (v0 v1 v2 : M) : v0 = (mop (mop (mop (mop v1 v1) v1) v0) (mop (mop v1 v0) (mop v2 v1))) :=
  Subtype.ext (law v0.1 v1.1 v2.1 v0.2 v1.2 v2.2)

/-- the model: an infinite magma (a copy of Nat inside) in which  x = (((y*y)*y)*x)*((y*x)*(z*y))  holds -/
theorem model : ∃ (M : Type) (f : M → M → M) (e : Nat → M), (∀ i j : Nat, e i = e j → i = j) ∧
    ∀ (v0 v1 v2 : M), v0 = (f (f (f (f v1 v1) v1) v0) (f (f v1 v0) (f v2 v1))) :=
  ⟨M, mop, fun i => ⟨leaf i, trivial⟩, fun i j h => Tr.leaf.inj (congrArg Subtype.val h), law_M⟩

end MDLab.TM10.A1cba511d56

#print axioms MDLab.TM10.A1cba511d56.model
