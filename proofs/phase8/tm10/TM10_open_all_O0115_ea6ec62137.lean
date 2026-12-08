/-!
# A term model for  x = ((((y*y)*x)*y)*(x*(z*y)))*y  (3 rules; mode nf; the law itself)

Written by p8/leanmodel10.py from an exact completion (p8/kb9.py).  Carrier: the binary trees in normal form (no subterm is an instance of a left side);
product: the first rule whose left side the pair matches, else the node.  Core Lean 4, no imports.
-/

set_option linter.unusedVariables false

namespace MDLab.TM10.Aea6ec62137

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

/-- rule 1:  (node (node (node (node X0 X0) X1) X0) (node X1 (node X2 X0))) * X0  ->  X1 -/
def c1 (a b : Tr) : Prop := a = (node (node (node (node (l (l (l (l a)))) (l (l (l (l a))))) (r (l (l a)))) (l (l (l (l a))))) (node (r (l (l a))) (node (l (r (r a))) (l (l (l (l a))))))) ∧ b = (l (l (l (l a))))

instance (a b : Tr) : Decidable (c1 a b) := by unfold c1; exact inferInstance

theorem c1_elim {a b : Tr} (h : c1 a b) : ∃ X0 X1 X2, a = (node (node (node (node X0 X0) X1) X0) (node X1 (node X2 X0))) ∧ b = X0 :=
  ⟨(l (l (l (l a)))), (r (l (l a))), (l (r (r a))), h.1, h.2⟩

theorem c1_intro (X0 X1 X2 : Tr) : c1 (node (node (node (node X0 X0) X1) X0) (node X1 (node X2 X0))) X0 := by
  simp [c1, l, r]

/-- rule 2:  (node (node (node (node X0 X0) X1) X0) (node X1 X2)) * X0  ->  X1 -/
def c2 (a b : Tr) : Prop := a = (node (node (node (node (l (l (l (l a)))) (l (l (l (l a))))) (r (l (l a)))) (l (l (l (l a))))) (node (r (l (l a))) (r (r a)))) ∧ b = (l (l (l (l a))))

instance (a b : Tr) : Decidable (c2 a b) := by unfold c2; exact inferInstance

theorem c2_elim {a b : Tr} (h : c2 a b) : ∃ X0 X1 X2, a = (node (node (node (node X0 X0) X1) X0) (node X1 X2)) ∧ b = X0 :=
  ⟨(l (l (l (l a)))), (r (l (l a))), (r (r a)), h.1, h.2⟩

theorem c2_intro (X0 X1 X2 : Tr) : c2 (node (node (node (node X0 X0) X1) X0) (node X1 X2)) X0 := by
  simp [c2, l, r]

/-- rule 3:  (node (node (node (node X0 X0) (node (node (node (node X1 X1) X2) X1) X3)) X0) X2) * X0  ->  (node (node (node (node X1 X1) X2) X1) X3) -/
def c3 (a b : Tr) : Prop := a = (node (node (node (node (l (l (l (l a)))) (l (l (l (l a))))) (node (node (node (node (l (l (l (l (r (l (l a))))))) (l (l (l (l (r (l (l a)))))))) (r (l (l (r (l (l a))))))) (l (l (l (l (r (l (l a)))))))) (r (r (l (l a)))))) (l (l (l (l a))))) (r (l (l (r (l (l a))))))) ∧ b = (l (l (l (l a))))

instance (a b : Tr) : Decidable (c3 a b) := by unfold c3; exact inferInstance

theorem c3_elim {a b : Tr} (h : c3 a b) : ∃ X0 X1 X2 X3, a = (node (node (node (node X0 X0) (node (node (node (node X1 X1) X2) X1) X3)) X0) X2) ∧ b = X0 :=
  ⟨(l (l (l (l a)))), (l (l (l (l (r (l (l a))))))), (r (l (l (r (l (l a)))))), (r (r (l (l a)))), h.1, h.2⟩

theorem c3_intro (X0 X1 X2 X3 : Tr) : c3 (node (node (node (node X0 X0) (node (node (node (node X1 X1) X2) X1) X3)) X0) X2) X0 := by
  simp [c3, l, r]

def op (a b : Tr) : Tr := if c1 a b then (r (l (l a))) else if c2 a b then (r (l (l a))) else if c3 a b then (node (node (node (node (l (l (l (l (r (l (l a))))))) (l (l (l (l (r (l (l a)))))))) (r (l (l (r (l (l a))))))) (l (l (l (l (r (l (l a)))))))) (r (r (l (l a))))) else node a b

theorem op_free {a b : Tr} (h1 : ¬ c1 a b) (h2 : ¬ c2 a b) (h3 : ¬ c3 a b) : op a b = node a b := by
  rw [op, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]

theorem op_c1 (X0 X1 X2 : Tr)  : op (node (node (node (node X0 X0) X1) X0) (node X1 (node X2 X0))) X0 = X1 := by
  rw [op, if_pos (c1_intro X0 X1 X2)] <;> rfl

theorem op_c2 (X0 X1 X2 : Tr) (h1 : ¬ c1 (node (node (node (node X0 X0) X1) X0) (node X1 X2)) X0) : op (node (node (node (node X0 X0) X1) X0) (node X1 X2)) X0 = X1 := by
  rw [op, ite_eq_right h1, if_pos (c2_intro X0 X1 X2)] <;> rfl

theorem op_c3 (X0 X1 X2 X3 : Tr) (h1 : ¬ c1 (node (node (node (node X0 X0) (node (node (node (node X1 X1) X2) X1) X3)) X0) X2) X0) (h2 : ¬ c2 (node (node (node (node X0 X0) (node (node (node (node X1 X1) X2) X1) X3)) X0) X2) X0) : op (node (node (node (node X0 X0) (node (node (node (node X1 X1) X2) X1) X3)) X0) X2) X0 = (node (node (node (node X1 X1) X2) X1) X3) := by
  rw [op, ite_eq_right h1, ite_eq_right h2, if_pos (c3_intro X0 X1 X2 X3)] <;> rfl

/-- normal form: no subterm is an instance of a left side -/
def NF : Tr → Prop
  | leaf _ => True
  | node a b => NF a ∧ NF b ∧ ¬ c1 a b ∧ ¬ c2 a b ∧ ¬ c3 a b

theorem nf_l {a b : Tr} (h : NF (node a b)) : NF a := h.1

theorem nf_r {a b : Tr} (h : NF (node a b)) : NF b := h.2.1

theorem nf_c1 {a b : Tr} (h : NF (node a b)) : ¬ c1 a b := h.2.2.1

theorem nf_c2 {a b : Tr} (h : NF (node a b)) : ¬ c2 a b := h.2.2.2.1

theorem nf_c3 {a b : Tr} (h : NF (node a b)) : ¬ c3 a b := h.2.2.2.2

theorem nf_mk {a b : Tr} (ha : NF a) (hb : NF b) (h1 : ¬ c1 a b) (h2 : ¬ c2 a b) (h3 : ¬ c3 a b) : NF (node a b) := by
  unfold NF; exact ⟨ha, hb, h1, h2, h3⟩

attribute [irreducible] op c1 c2 c3

theorem ref1 (v0 : Tr) : ¬ c1 v0 v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := (ea).symm
  subst e1
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref2 (v0 : Tr) : ¬ c2 v0 v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := (ea).symm
  subst e1
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref3 (v0 : Tr) : ¬ c3 v0 v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := (ea).symm
  subst e1
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref4 (v0 v1 : Tr) : ¬ c1 (node v0 v0) v1 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.r _ _)))

theorem ref5 (v0 v1 : Tr) : ¬ c2 (node v0 v0) v1 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.r _ _)))

theorem ref6 (v0 v1 : Tr) : ¬ c3 (node v0 v0) v1 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.r _ _)))))))

theorem ref7 (v0 v1 : Tr) : ¬ c1 (node (node v0 v0) v1) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := (e2.1).symm
  subst e3
  exact absurd (congrArg sz e2.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref8 (v0 v1 : Tr) : ¬ c2 (node (node v0 v0) v1) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := (e2.1).symm
  subst e3
  exact absurd (congrArg sz e2.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref9 (v0 v1 : Tr) : ¬ c3 (node (node v0 v0) v1) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := (e2.1).symm
  subst e3
  exact absurd (congrArg sz e2.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref10 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node (node v0 v0) (node (node (node (node v1 v1) v2) v1) (node v2 (node v3 v1)))) v0) v2 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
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
  have e8 := Tr.node.inj e7.1
  have e9 := Tr.node.inj e8.1
  have e10 := Tr.node.inj e9.1
  have e11 := Tr.node.inj e10.1
  exact absurd (congrArg sz e11.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref11 (v0 v1 v2 v3 : Tr) : ¬ c2 (node (node (node v0 v0) (node (node (node (node v1 v1) v2) v1) (node v2 (node v3 v1)))) v0) v2 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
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
  have e8 := Tr.node.inj e7.1
  have e9 := Tr.node.inj e8.1
  have e10 := Tr.node.inj e9.1
  have e11 := Tr.node.inj e10.1
  exact absurd (congrArg sz e11.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref12 (v0 v1 v2 v3 : Tr) : ¬ c3 (node (node (node v0 v0) (node (node (node (node v1 v1) v2) v1) (node v2 (node v3 v1)))) v0) v2 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := (e3.1).symm
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := (e5.1).symm
  subst e6
  have e7 := e5.2
  subst e7
  have e8 := Tr.node.inj e2.2
  have e9 := Tr.node.inj e8.1
  have e10 := Tr.node.inj e9.1
  have e11 := e10.1
  subst e11
  have e12 := (e10.2).symm
  subst e12
  have e13 := e9.2
  subst e13
  have e14 := Tr.node.inj e8.2
  exact absurd (congrArg sz e14.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref13 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node (node (node v0 v0) (node (node (node (node v1 v1) v2) v1) (node v2 (node v3 v1)))) v0) v2) v0 := by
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
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.r _ _))))))

theorem ref14 (v0 v1 v2 v3 : Tr) : ¬ c2 (node (node (node (node v0 v0) (node (node (node (node v1 v1) v2) v1) (node v2 (node v3 v1)))) v0) v2) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := e4.1
  subst e5
  have e6 := e3.2
  subst e6
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.r _ _))))))

theorem ref15 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node (node v0 v0) (node (node (node (node v1 v1) v2) v1) (node v2 v3))) v0) v2 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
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
  have e8 := Tr.node.inj e7.1
  have e9 := Tr.node.inj e8.1
  have e10 := Tr.node.inj e9.1
  have e11 := Tr.node.inj e10.1
  exact absurd (congrArg sz e11.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref16 (v0 v1 v2 v3 : Tr) : ¬ c2 (node (node (node v0 v0) (node (node (node (node v1 v1) v2) v1) (node v2 v3))) v0) v2 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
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
  have e8 := Tr.node.inj e7.1
  have e9 := Tr.node.inj e8.1
  have e10 := Tr.node.inj e9.1
  have e11 := Tr.node.inj e10.1
  exact absurd (congrArg sz e11.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref17 (v0 v1 v2 v3 : Tr) : ¬ c3 (node (node (node v0 v0) (node (node (node (node v1 v1) v2) v1) (node v2 v3))) v0) v2 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := (e3.1).symm
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := (e5.1).symm
  subst e6
  have e7 := e5.2
  subst e7
  have e8 := Tr.node.inj e2.2
  have e9 := Tr.node.inj e8.1
  have e10 := Tr.node.inj e9.1
  have e11 := e10.1
  subst e11
  have e12 := (e10.2).symm
  subst e12
  have e13 := e9.2
  subst e13
  have e14 := Tr.node.inj e8.2
  exact absurd (congrArg sz e14.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref18 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node (node (node v0 v0) (node (node (node (node v1 v1) v2) v1) (node v2 v3))) v0) v2) v0 := by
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
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.r _ _))))))

theorem ref19 (v0 v1 v2 v3 : Tr) : ¬ c2 (node (node (node (node v0 v0) (node (node (node (node v1 v1) v2) v1) (node v2 v3))) v0) v2) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := e4.1
  subst e5
  have e6 := e3.2
  subst e6
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.r _ _))))))

theorem ref20 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node (node (node v0 v0) (node (node (node (node v1 v1) (node (node (node (node v2 v2) v3) v2) v4)) v1) v3)) v0) (node (node (node (node v2 v2) v3) v2) v4) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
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
  have e8 := Tr.node.inj e7.1
  have e9 := Tr.node.inj e8.1
  have e10 := Tr.node.inj e9.1
  have e11 := Tr.node.inj e10.1
  exact absurd (congrArg sz e11.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref21 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node (node (node v0 v0) (node (node (node (node v1 v1) (node (node (node (node v2 v2) v3) v2) v4)) v1) v3)) v0) (node (node (node (node v2 v2) v3) v2) v4) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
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
  have e8 := Tr.node.inj e7.1
  have e9 := Tr.node.inj e8.1
  have e10 := Tr.node.inj e9.1
  have e11 := Tr.node.inj e10.1
  exact absurd (congrArg sz e11.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref22 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node (node (node v0 v0) (node (node (node (node v1 v1) (node (node (node (node v2 v2) v3) v2) v4)) v1) v3)) v0) (node (node (node (node v2 v2) v3) v2) v4) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := (e3.1).symm
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := (e5.1).symm
  subst e6
  have e7 := e5.2
  subst e7
  have e8 := Tr.node.inj e2.2
  have e9 := Tr.node.inj e8.1
  have e10 := Tr.node.inj e9.1
  have e11 := e10.1
  subst e11
  have e12 := Tr.node.inj e10.2
  have e13 := e12.1
  subst e13
  have e14 := (e12.2).symm
  subst e14
  have e15 := e9.2
  subst e15
  exact absurd (congrArg sz e8.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.r _ _)))))

theorem ref23 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node (node (node (node v0 v0) (node (node (node (node v1 v1) (node (node (node (node v2 v2) v3) v2) v4)) v1) v3)) v0) (node (node (node (node v2 v2) v3) v2) v4)) v0 := by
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
  have e7 := Tr.node.inj e1.2
  have e8 := Tr.node.inj e7.1
  have e9 := Tr.node.inj e8.1
  have e10 := Tr.node.inj e9.1
  have e11 := (e10.1).symm
  subst e11
  have e12 := Tr.node.inj e10.2
  exact absurd (congrArg sz e12.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref24 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node (node (node (node v0 v0) (node (node (node (node v1 v1) (node (node (node (node v2 v2) v3) v2) v4)) v1) v3)) v0) (node (node (node (node v2 v2) v3) v2) v4)) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := e4.1
  subst e5
  have e6 := e3.2
  subst e6
  have e7 := Tr.node.inj e1.2
  have e8 := Tr.node.inj e7.1
  have e9 := Tr.node.inj e8.1
  have e10 := Tr.node.inj e9.1
  have e11 := (e10.1).symm
  subst e11
  have e12 := Tr.node.inj e10.2
  exact absurd (congrArg sz e12.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref25 (v0 v1 v2 : Tr) : ¬ c1 (node (node (node v0 v0) v1) v0) (node v1 v2) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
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
  exact absurd (congrArg sz e7.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref26 (v0 v1 v2 : Tr) : ¬ c2 (node (node (node v0 v0) v1) v0) (node v1 v2) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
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
  exact absurd (congrArg sz e7.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref27 (v0 v1 v2 : Tr) : ¬ c3 (node (node (node v0 v0) v1) v0) (node v1 v2) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := (e3.1).symm
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := (e5.1).symm
  subst e6
  have e7 := e5.2
  subst e7
  have e8 := (e2.2).symm
  subst e8
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.r _ _)))))

theorem ref28 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 (node (node (node v0 v0) (node (node (node (node (node (node (node (node v1 v1) v2) v1) v3) (node (node (node (node v1 v1) v2) v1) v3)) v4) (node (node (node (node v1 v1) v2) v1) v3)) (node v4 (node v5 (node (node (node (node v1 v1) v2) v1) v3))))) v0) v4 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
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
  have e8 := Tr.node.inj e7.1
  have e9 := Tr.node.inj e8.1
  have e10 := Tr.node.inj e9.1
  have e11 := Tr.node.inj e10.1
  have e12 := Tr.node.inj e11.1
  have e13 := Tr.node.inj e12.1
  have e14 := Tr.node.inj e13.1
  have e15 := Tr.node.inj e14.1
  exact absurd (congrArg sz e15.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref29 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 (node (node (node v0 v0) (node (node (node (node (node (node (node (node v1 v1) v2) v1) v3) (node (node (node (node v1 v1) v2) v1) v3)) v4) (node (node (node (node v1 v1) v2) v1) v3)) (node v4 (node v5 (node (node (node (node v1 v1) v2) v1) v3))))) v0) v4 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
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
  have e8 := Tr.node.inj e7.1
  have e9 := Tr.node.inj e8.1
  have e10 := Tr.node.inj e9.1
  have e11 := Tr.node.inj e10.1
  have e12 := Tr.node.inj e11.1
  have e13 := Tr.node.inj e12.1
  have e14 := Tr.node.inj e13.1
  have e15 := Tr.node.inj e14.1
  exact absurd (congrArg sz e15.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref30 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c3 (node (node (node v0 v0) (node (node (node (node (node (node (node (node v1 v1) v2) v1) v3) (node (node (node (node v1 v1) v2) v1) v3)) v4) (node (node (node (node v1 v1) v2) v1) v3)) (node v4 (node v5 (node (node (node (node v1 v1) v2) v1) v3))))) v0) v4 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := (e3.1).symm
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := (e5.1).symm
  subst e6
  have e7 := e5.2
  subst e7
  have e8 := Tr.node.inj e2.2
  have e9 := Tr.node.inj e8.1
  have e10 := Tr.node.inj e9.1
  have e11 := e10.1
  subst e11
  have e12 := (e10.2).symm
  subst e12
  have e13 := e9.2
  subst e13
  have e14 := Tr.node.inj e8.2
  have e15 := Tr.node.inj e14.1
  have e16 := Tr.node.inj e15.1
  have e17 := Tr.node.inj e16.1
  have e18 := Tr.node.inj e17.1
  exact absurd (congrArg sz e18.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref31 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 (node (node (node (node v0 v0) (node (node (node (node (node (node (node (node v1 v1) v2) v1) v3) (node (node (node (node v1 v1) v2) v1) v3)) v4) (node (node (node (node v1 v1) v2) v1) v3)) (node v4 (node v5 (node (node (node (node v1 v1) v2) v1) v3))))) v0) v4) v0 := by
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
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.r _ _))))))

theorem ref32 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 (node (node (node (node v0 v0) (node (node (node (node (node (node (node (node v1 v1) v2) v1) v3) (node (node (node (node v1 v1) v2) v1) v3)) v4) (node (node (node (node v1 v1) v2) v1) v3)) (node v4 (node v5 (node (node (node (node v1 v1) v2) v1) v3))))) v0) v4) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := e4.1
  subst e5
  have e6 := e3.2
  subst e6
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.r _ _))))))

theorem ref33 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 (node (node (node v0 v0) (node (node (node (node (node (node (node (node v1 v1) v2) v1) v3) (node (node (node (node v1 v1) v2) v1) v3)) v4) (node (node (node (node v1 v1) v2) v1) v3)) (node v4 v5))) v0) v4 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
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
  have e8 := Tr.node.inj e7.1
  have e9 := Tr.node.inj e8.1
  have e10 := Tr.node.inj e9.1
  have e11 := Tr.node.inj e10.1
  have e12 := Tr.node.inj e11.1
  have e13 := Tr.node.inj e12.1
  have e14 := Tr.node.inj e13.1
  have e15 := Tr.node.inj e14.1
  exact absurd (congrArg sz e15.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref34 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 (node (node (node v0 v0) (node (node (node (node (node (node (node (node v1 v1) v2) v1) v3) (node (node (node (node v1 v1) v2) v1) v3)) v4) (node (node (node (node v1 v1) v2) v1) v3)) (node v4 v5))) v0) v4 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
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
  have e8 := Tr.node.inj e7.1
  have e9 := Tr.node.inj e8.1
  have e10 := Tr.node.inj e9.1
  have e11 := Tr.node.inj e10.1
  have e12 := Tr.node.inj e11.1
  have e13 := Tr.node.inj e12.1
  have e14 := Tr.node.inj e13.1
  have e15 := Tr.node.inj e14.1
  exact absurd (congrArg sz e15.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref35 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c3 (node (node (node v0 v0) (node (node (node (node (node (node (node (node v1 v1) v2) v1) v3) (node (node (node (node v1 v1) v2) v1) v3)) v4) (node (node (node (node v1 v1) v2) v1) v3)) (node v4 v5))) v0) v4 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := (e3.1).symm
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := (e5.1).symm
  subst e6
  have e7 := e5.2
  subst e7
  have e8 := Tr.node.inj e2.2
  have e9 := Tr.node.inj e8.1
  have e10 := Tr.node.inj e9.1
  have e11 := e10.1
  subst e11
  have e12 := (e10.2).symm
  subst e12
  have e13 := e9.2
  subst e13
  have e14 := Tr.node.inj e8.2
  have e15 := Tr.node.inj e14.1
  have e16 := Tr.node.inj e15.1
  have e17 := Tr.node.inj e16.1
  have e18 := Tr.node.inj e17.1
  exact absurd (congrArg sz e18.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref36 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 (node (node (node (node v0 v0) (node (node (node (node (node (node (node (node v1 v1) v2) v1) v3) (node (node (node (node v1 v1) v2) v1) v3)) v4) (node (node (node (node v1 v1) v2) v1) v3)) (node v4 v5))) v0) v4) v0 := by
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
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.r _ _))))))

theorem ref37 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 (node (node (node (node v0 v0) (node (node (node (node (node (node (node (node v1 v1) v2) v1) v3) (node (node (node (node v1 v1) v2) v1) v3)) v4) (node (node (node (node v1 v1) v2) v1) v3)) (node v4 v5))) v0) v4) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := e4.1
  subst e5
  have e6 := e3.2
  subst e6
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.r _ _))))))

theorem ref38 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c1 (node (node (node v0 v0) (node (node (node (node (node (node (node (node v1 v1) v2) v1) v3) (node (node (node (node v1 v1) v2) v1) v3)) (node (node (node (node v4 v4) v5) v4) v6)) (node (node (node (node v1 v1) v2) v1) v3)) v5)) v0) (node (node (node (node v4 v4) v5) v4) v6) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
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
  have e8 := Tr.node.inj e7.1
  have e9 := Tr.node.inj e8.1
  have e10 := Tr.node.inj e9.1
  have e11 := Tr.node.inj e10.1
  have e12 := Tr.node.inj e11.1
  have e13 := Tr.node.inj e12.1
  have e14 := Tr.node.inj e13.1
  have e15 := Tr.node.inj e14.1
  exact absurd (congrArg sz e15.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref39 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c2 (node (node (node v0 v0) (node (node (node (node (node (node (node (node v1 v1) v2) v1) v3) (node (node (node (node v1 v1) v2) v1) v3)) (node (node (node (node v4 v4) v5) v4) v6)) (node (node (node (node v1 v1) v2) v1) v3)) v5)) v0) (node (node (node (node v4 v4) v5) v4) v6) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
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
  have e8 := Tr.node.inj e7.1
  have e9 := Tr.node.inj e8.1
  have e10 := Tr.node.inj e9.1
  have e11 := Tr.node.inj e10.1
  have e12 := Tr.node.inj e11.1
  have e13 := Tr.node.inj e12.1
  have e14 := Tr.node.inj e13.1
  have e15 := Tr.node.inj e14.1
  exact absurd (congrArg sz e15.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref40 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c3 (node (node (node v0 v0) (node (node (node (node (node (node (node (node v1 v1) v2) v1) v3) (node (node (node (node v1 v1) v2) v1) v3)) (node (node (node (node v4 v4) v5) v4) v6)) (node (node (node (node v1 v1) v2) v1) v3)) v5)) v0) (node (node (node (node v4 v4) v5) v4) v6) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := (e3.1).symm
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := (e5.1).symm
  subst e6
  have e7 := e5.2
  subst e7
  have e8 := Tr.node.inj e2.2
  have e9 := Tr.node.inj e8.1
  have e10 := Tr.node.inj e9.1
  have e11 := e10.1
  subst e11
  have e12 := Tr.node.inj e10.2
  have e13 := Tr.node.inj e12.1
  have e14 := Tr.node.inj e13.1
  have e15 := Tr.node.inj e14.1
  have e16 := (e15.1).symm
  subst e16
  have e17 := e15.2
  subst e17
  have e18 := (e14.2).symm
  subst e18
  have e19 := e13.2
  subst e19
  have e20 := (e12.2).symm
  subst e20
  have e21 := e9.2
  subst e21
  exact absurd (congrArg sz e8.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref41 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c1 (node (node (node (node v0 v0) (node (node (node (node (node (node (node (node v1 v1) v2) v1) v3) (node (node (node (node v1 v1) v2) v1) v3)) (node (node (node (node v4 v4) v5) v4) v6)) (node (node (node (node v1 v1) v2) v1) v3)) v5)) v0) (node (node (node (node v4 v4) v5) v4) v6)) v0 := by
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
  have e7 := Tr.node.inj e1.2
  have e8 := Tr.node.inj e7.1
  have e9 := Tr.node.inj e8.1
  have e10 := Tr.node.inj e9.1
  have e11 := (e10.1).symm
  subst e11
  have e12 := Tr.node.inj e10.2
  have e13 := Tr.node.inj e12.1
  have e14 := Tr.node.inj e13.1
  have e15 := Tr.node.inj e14.1
  have e16 := Tr.node.inj e15.1
  exact absurd (congrArg sz e16.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref42 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c2 (node (node (node (node v0 v0) (node (node (node (node (node (node (node (node v1 v1) v2) v1) v3) (node (node (node (node v1 v1) v2) v1) v3)) (node (node (node (node v4 v4) v5) v4) v6)) (node (node (node (node v1 v1) v2) v1) v3)) v5)) v0) (node (node (node (node v4 v4) v5) v4) v6)) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := e4.1
  subst e5
  have e6 := e3.2
  subst e6
  have e7 := Tr.node.inj e1.2
  have e8 := Tr.node.inj e7.1
  have e9 := Tr.node.inj e8.1
  have e10 := Tr.node.inj e9.1
  have e11 := (e10.1).symm
  subst e11
  have e12 := Tr.node.inj e10.2
  have e13 := Tr.node.inj e12.1
  have e14 := Tr.node.inj e13.1
  have e15 := Tr.node.inj e14.1
  have e16 := Tr.node.inj e15.1
  exact absurd (congrArg sz e16.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref43 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node (node (node v0 v0) v1) v0) (node v1 (node (node (node (node v2 v2) v3) v2) v4)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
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
  exact absurd (congrArg sz e7.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref44 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node (node (node v0 v0) v1) v0) (node v1 (node (node (node (node v2 v2) v3) v2) v4)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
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
  exact absurd (congrArg sz e7.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref45 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node (node (node v0 v0) v1) v0) (node v1 (node (node (node (node v2 v2) v3) v2) v4)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := (e3.1).symm
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := (e5.1).symm
  subst e6
  have e7 := e5.2
  subst e7
  have e8 := (e2.2).symm
  subst e8
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.r _ _)))))

theorem ref46 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node (node v0 v0) (node (node (node (node (node v1 v0) (node v1 v0)) v2) (node v1 v0)) (node v2 (node v3 (node v1 v0))))) v0) v2 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := (e3.1).symm
  subst e4
  have e5 := e3.2
  subst e5
  exact absurd (congrArg sz e2.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _))))))))

theorem ref47 (v0 v1 v2 v3 : Tr) : ¬ c2 (node (node (node v0 v0) (node (node (node (node (node v1 v0) (node v1 v0)) v2) (node v1 v0)) (node v2 (node v3 (node v1 v0))))) v0) v2 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := (e3.1).symm
  subst e4
  have e5 := e3.2
  subst e5
  exact absurd (congrArg sz e2.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _))))))))

theorem ref48 (v0 v1 v2 v3 : Tr) : ¬ c3 (node (node (node v0 v0) (node (node (node (node (node v1 v0) (node v1 v0)) v2) (node v1 v0)) (node v2 (node v3 (node v1 v0))))) v0) v2 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := (e3.1).symm
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := (e5.1).symm
  subst e6
  have e7 := e5.2
  subst e7
  have e8 := Tr.node.inj e2.2
  have e9 := Tr.node.inj e8.1
  have e10 := Tr.node.inj e9.1
  exact absurd (congrArg sz e10.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))

theorem ref49 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node (node (node v0 v0) (node (node (node (node (node v1 v0) (node v1 v0)) v2) (node v1 v0)) (node v2 (node v3 (node v1 v0))))) v0) v2) v0 := by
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
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.r _ _))))))

theorem ref50 (v0 v1 v2 v3 : Tr) : ¬ c2 (node (node (node (node v0 v0) (node (node (node (node (node v1 v0) (node v1 v0)) v2) (node v1 v0)) (node v2 (node v3 (node v1 v0))))) v0) v2) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := e4.1
  subst e5
  have e6 := e3.2
  subst e6
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.r _ _))))))

theorem ref51 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node (node v0 v0) (node (node (node (node (node v1 v0) (node v1 v0)) v2) (node v1 v0)) (node v2 v3))) v0) v2 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := (e3.1).symm
  subst e4
  have e5 := e3.2
  subst e5
  exact absurd (congrArg sz e2.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _))))))))

theorem ref52 (v0 v1 v2 v3 : Tr) : ¬ c2 (node (node (node v0 v0) (node (node (node (node (node v1 v0) (node v1 v0)) v2) (node v1 v0)) (node v2 v3))) v0) v2 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := (e3.1).symm
  subst e4
  have e5 := e3.2
  subst e5
  exact absurd (congrArg sz e2.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _))))))))

theorem ref53 (v0 v1 v2 v3 : Tr) : ¬ c3 (node (node (node v0 v0) (node (node (node (node (node v1 v0) (node v1 v0)) v2) (node v1 v0)) (node v2 v3))) v0) v2 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := (e3.1).symm
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := (e5.1).symm
  subst e6
  have e7 := e5.2
  subst e7
  have e8 := Tr.node.inj e2.2
  have e9 := Tr.node.inj e8.1
  have e10 := Tr.node.inj e9.1
  exact absurd (congrArg sz e10.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))

theorem ref54 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node (node (node v0 v0) (node (node (node (node (node v1 v0) (node v1 v0)) v2) (node v1 v0)) (node v2 v3))) v0) v2) v0 := by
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
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.r _ _))))))

theorem ref55 (v0 v1 v2 v3 : Tr) : ¬ c2 (node (node (node (node v0 v0) (node (node (node (node (node v1 v0) (node v1 v0)) v2) (node v1 v0)) (node v2 v3))) v0) v2) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := e4.1
  subst e5
  have e6 := e3.2
  subst e6
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.r _ _))))))

theorem ref56 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node (node (node v0 v0) (node (node (node (node (node v1 v0) (node v1 v0)) (node (node (node (node v2 v2) v3) v2) v4)) (node v1 v0)) v3)) v0) (node (node (node (node v2 v2) v3) v2) v4) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := (e3.1).symm
  subst e4
  have e5 := e3.2
  subst e5
  exact absurd (congrArg sz e2.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _))))))))

theorem ref57 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node (node (node v0 v0) (node (node (node (node (node v1 v0) (node v1 v0)) (node (node (node (node v2 v2) v3) v2) v4)) (node v1 v0)) v3)) v0) (node (node (node (node v2 v2) v3) v2) v4) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := (e3.1).symm
  subst e4
  have e5 := e3.2
  subst e5
  exact absurd (congrArg sz e2.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _))))))))

theorem ref58 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node (node (node v0 v0) (node (node (node (node (node v1 v0) (node v1 v0)) (node (node (node (node v2 v2) v3) v2) v4)) (node v1 v0)) v3)) v0) (node (node (node (node v2 v2) v3) v2) v4) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := (e3.1).symm
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := (e5.1).symm
  subst e6
  have e7 := e5.2
  subst e7
  have e8 := Tr.node.inj e2.2
  have e9 := Tr.node.inj e8.1
  have e10 := Tr.node.inj e9.1
  exact absurd (congrArg sz e10.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))

theorem ref59 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node (node (node (node v0 v0) (node (node (node (node (node v1 v0) (node v1 v0)) (node (node (node (node v2 v2) v3) v2) v4)) (node v1 v0)) v3)) v0) (node (node (node (node v2 v2) v3) v2) v4)) v0 := by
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
  have e7 := Tr.node.inj e1.2
  have e8 := Tr.node.inj e7.1
  have e9 := Tr.node.inj e8.1
  have e10 := Tr.node.inj e9.1
  have e11 := (e10.1).symm
  subst e11
  have e12 := Tr.node.inj e10.2
  have e13 := Tr.node.inj e12.1
  exact absurd (congrArg sz e13.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref60 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node (node (node (node v0 v0) (node (node (node (node (node v1 v0) (node v1 v0)) (node (node (node (node v2 v2) v3) v2) v4)) (node v1 v0)) v3)) v0) (node (node (node (node v2 v2) v3) v2) v4)) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := e4.1
  subst e5
  have e6 := e3.2
  subst e6
  have e7 := Tr.node.inj e1.2
  have e8 := Tr.node.inj e7.1
  have e9 := Tr.node.inj e8.1
  have e10 := Tr.node.inj e9.1
  have e11 := (e10.1).symm
  subst e11
  have e12 := Tr.node.inj e10.2
  have e13 := Tr.node.inj e12.1
  exact absurd (congrArg sz e13.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref61 (v0 v1 v2 : Tr) : ¬ c1 (node (node (node v0 v0) v1) v0) (node v1 (node v2 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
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
  exact absurd (congrArg sz e7.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref62 (v0 v1 v2 : Tr) : ¬ c2 (node (node (node v0 v0) v1) v0) (node v1 (node v2 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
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
  exact absurd (congrArg sz e7.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref63 (v0 v1 v2 : Tr) : ¬ c3 (node (node (node v0 v0) v1) v0) (node v1 (node v2 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := (e3.1).symm
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := (e5.1).symm
  subst e6
  have e7 := e5.2
  subst e7
  have e8 := (e2.2).symm
  subst e8
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.r _ _)))))

theorem op_nf {v0 v1 : Tr} (hv0 : NF v0) (hv1 : NF v1) : NF (op v0 v1) := by
  by_cases hc1 : c1 v0 v1
  · obtain ⟨p1001, p1002, p1003, ea, eb⟩ := c1_elim hc1
    have e1 := (ea).symm
    subst e1
    have e2 := eb
    subst e2
    rw [op_c1 v1 p1002 p1003]
    exact (nf_r (nf_l (nf_l hv0)))
  by_cases hc2 : c2 v0 v1
  · obtain ⟨p1004, p1005, p1006, ea, eb⟩ := c2_elim hc2
    have e3 := (ea).symm
    subst e3
    have e4 := eb
    subst e4
    rw [op_c2 v1 p1005 p1006 hc1]
    exact (nf_r (nf_l (nf_l hv0)))
  by_cases hc3 : c3 v0 v1
  · obtain ⟨p1007, p1008, p1009, p1010, ea, eb⟩ := c3_elim hc3
    have e5 := (ea).symm
    subst e5
    have e6 := eb
    subst e6
    rw [op_c3 v1 p1008 p1009 p1010 hc1 hc2]
    exact (nf_mk (nf_mk (nf_mk (nf_mk (nf_l (nf_l (nf_l (nf_l (nf_r (nf_l (nf_l hv0))))))) (nf_l (nf_l (nf_l (nf_l (nf_r (nf_l (nf_l hv0))))))) (nf_c1 (nf_l (nf_l (nf_l (nf_r (nf_l (nf_l hv0))))))) (nf_c2 (nf_l (nf_l (nf_l (nf_r (nf_l (nf_l hv0))))))) (nf_c3 (nf_l (nf_l (nf_l (nf_r (nf_l (nf_l hv0)))))))) (nf_r (nf_l (nf_l (nf_r (nf_l (nf_l hv0)))))) (nf_c1 (nf_l (nf_l (nf_r (nf_l (nf_l hv0)))))) (nf_c2 (nf_l (nf_l (nf_r (nf_l (nf_l hv0)))))) (nf_c3 (nf_l (nf_l (nf_r (nf_l (nf_l hv0))))))) (nf_l (nf_l (nf_l (nf_l (nf_r (nf_l (nf_l hv0))))))) (nf_c1 (nf_l (nf_r (nf_l (nf_l hv0))))) (nf_c2 (nf_l (nf_r (nf_l (nf_l hv0))))) (nf_c3 (nf_l (nf_r (nf_l (nf_l hv0)))))) (nf_r (nf_r (nf_l (nf_l hv0)))) (nf_c1 (nf_r (nf_l (nf_l hv0)))) (nf_c2 (nf_r (nf_l (nf_l hv0)))) (nf_c3 (nf_r (nf_l (nf_l hv0)))))
  rw [op_free hc1 hc2 hc3]
  exact nf_mk hv0 hv1 hc1 hc2 hc3

theorem law (v0 v1 v2 : Tr) (hv0 : NF v0) (hv1 : NF v1) (hv2 : NF v2) : v0 = (op (op (op (op (op v1 v1) v0) v1) (op v0 (op v2 v1))) v1) := by
  have hn7 := ref1 v1
  have hn8 := ref2 v1
  have hn9 := ref3 v1
  rw [op_free hn7 hn8 hn9]
  have hn10 := ref4 v1 v0
  have hn11 := ref5 v1 v0
  have hn12 := ref6 v1 v0
  rw [op_free hn10 hn11 hn12]
  have hn13 := ref7 v1 v0
  have hn14 := ref8 v1 v0
  have hn15 := ref9 v1 v0
  rw [op_free hn13 hn14 hn15]
  by_cases hm16 : c1 v2 v1
  · obtain ⟨p1011, p1012, p1013, ea17, eb18⟩ := c1_elim hm16
    have e19 := (ea17).symm
    subst e19
    have e20 := eb18
    subst e20
    rw [op_c1 v1 p1012 p1013]
    by_cases hm21 : c1 v0 p1012
    · obtain ⟨p1014, p1015, p1016, ea22, eb23⟩ := c1_elim hm21
      have e24 := (ea22).symm
      subst e24
      have e25 := eb23
      subst e25
      rw [op_c1 p1012 p1015 p1016]
      have hn26 := ref10 v1 p1012 p1015 p1016
      have hn27 := ref11 v1 p1012 p1015 p1016
      have hn28 := ref12 v1 p1012 p1015 p1016
      rw [op_free hn26 hn27 hn28]
      have hn29 := ref13 v1 p1012 p1015 p1016
      have hn30 := ref14 v1 p1012 p1015 p1016
      rw [op_c3 v1 p1012 p1015 (node p1015 (node p1016 p1012)) hn29 hn30]
    by_cases hm31 : c2 v0 p1012
    · obtain ⟨p1017, p1018, p1019, ea32, eb33⟩ := c2_elim hm31
      have e34 := (ea32).symm
      subst e34
      have e35 := eb33
      subst e35
      rw [op_c2 p1012 p1018 p1019 hm21]
      have hn36 := ref15 v1 p1012 p1018 p1019
      have hn37 := ref16 v1 p1012 p1018 p1019
      have hn38 := ref17 v1 p1012 p1018 p1019
      rw [op_free hn36 hn37 hn38]
      have hn39 := ref18 v1 p1012 p1018 p1019
      have hn40 := ref19 v1 p1012 p1018 p1019
      rw [op_c3 v1 p1012 p1018 (node p1018 p1019) hn39 hn40]
    by_cases hm41 : c3 v0 p1012
    · obtain ⟨p1020, p1021, p1022, p1023, ea42, eb43⟩ := c3_elim hm41
      have e44 := (ea42).symm
      subst e44
      have e45 := eb43
      subst e45
      rw [op_c3 p1012 p1021 p1022 p1023 hm21 hm31]
      have hn46 := ref20 v1 p1012 p1021 p1022 p1023
      have hn47 := ref21 v1 p1012 p1021 p1022 p1023
      have hn48 := ref22 v1 p1012 p1021 p1022 p1023
      rw [op_free hn46 hn47 hn48]
      have hn49 := ref23 v1 p1012 p1021 p1022 p1023
      have hn50 := ref24 v1 p1012 p1021 p1022 p1023
      rw [op_c3 v1 p1012 (node (node (node (node p1021 p1021) p1022) p1021) p1023) p1022 hn49 hn50]
    rw [op_free hm21 hm31 hm41]
    have hn51 := ref25 v1 v0 p1012
    have hn52 := ref26 v1 v0 p1012
    have hn53 := ref27 v1 v0 p1012
    rw [op_free hn51 hn52 hn53]
    by_cases hm54 : c1 (node (node (node (node v1 v1) v0) v1) (node v0 p1012)) v1
    · obtain ⟨p1024, p1025, p1026, ea55, eb56⟩ := c1_elim hm54
      have e57 := Tr.node.inj ea55
      have e58 := Tr.node.inj e57.1
      have e59 := Tr.node.inj e58.1
      have e60 := Tr.node.inj e59.1
      have e61 := e60.1
      subst e61
      have e62 := e59.2
      subst e62
      have e63 := Tr.node.inj e57.2
      have e64 := (e63.2).symm
      subst e64
      rw [op_c1 v1 v0 p1026]
    rw [op_c2 v1 v0 p1012 hm54]
  by_cases hm65 : c2 v2 v1
  · obtain ⟨p1027, p1028, p1029, ea66, eb67⟩ := c2_elim hm65
    have e68 := (ea66).symm
    subst e68
    have e69 := eb67
    subst e69
    rw [op_c2 v1 p1028 p1029 hm16]
    by_cases hm70 : c1 v0 p1028
    · obtain ⟨p1030, p1031, p1032, ea71, eb72⟩ := c1_elim hm70
      have e73 := (ea71).symm
      subst e73
      have e74 := eb72
      subst e74
      rw [op_c1 p1028 p1031 p1032]
      have hn75 := ref10 v1 p1028 p1031 p1032
      have hn76 := ref11 v1 p1028 p1031 p1032
      have hn77 := ref12 v1 p1028 p1031 p1032
      rw [op_free hn75 hn76 hn77]
      have hn78 := ref13 v1 p1028 p1031 p1032
      have hn79 := ref14 v1 p1028 p1031 p1032
      rw [op_c3 v1 p1028 p1031 (node p1031 (node p1032 p1028)) hn78 hn79]
    by_cases hm80 : c2 v0 p1028
    · obtain ⟨p1033, p1034, p1035, ea81, eb82⟩ := c2_elim hm80
      have e83 := (ea81).symm
      subst e83
      have e84 := eb82
      subst e84
      rw [op_c2 p1028 p1034 p1035 hm70]
      have hn85 := ref15 v1 p1028 p1034 p1035
      have hn86 := ref16 v1 p1028 p1034 p1035
      have hn87 := ref17 v1 p1028 p1034 p1035
      rw [op_free hn85 hn86 hn87]
      have hn88 := ref18 v1 p1028 p1034 p1035
      have hn89 := ref19 v1 p1028 p1034 p1035
      rw [op_c3 v1 p1028 p1034 (node p1034 p1035) hn88 hn89]
    by_cases hm90 : c3 v0 p1028
    · obtain ⟨p1036, p1037, p1038, p1039, ea91, eb92⟩ := c3_elim hm90
      have e93 := (ea91).symm
      subst e93
      have e94 := eb92
      subst e94
      rw [op_c3 p1028 p1037 p1038 p1039 hm70 hm80]
      have hn95 := ref20 v1 p1028 p1037 p1038 p1039
      have hn96 := ref21 v1 p1028 p1037 p1038 p1039
      have hn97 := ref22 v1 p1028 p1037 p1038 p1039
      rw [op_free hn95 hn96 hn97]
      have hn98 := ref23 v1 p1028 p1037 p1038 p1039
      have hn99 := ref24 v1 p1028 p1037 p1038 p1039
      rw [op_c3 v1 p1028 (node (node (node (node p1037 p1037) p1038) p1037) p1039) p1038 hn98 hn99]
    rw [op_free hm70 hm80 hm90]
    have hn100 := ref25 v1 v0 p1028
    have hn101 := ref26 v1 v0 p1028
    have hn102 := ref27 v1 v0 p1028
    rw [op_free hn100 hn101 hn102]
    by_cases hm103 : c1 (node (node (node (node v1 v1) v0) v1) (node v0 p1028)) v1
    · obtain ⟨p1040, p1041, p1042, ea104, eb105⟩ := c1_elim hm103
      have e106 := Tr.node.inj ea104
      have e107 := Tr.node.inj e106.1
      have e108 := Tr.node.inj e107.1
      have e109 := Tr.node.inj e108.1
      have e110 := e109.1
      subst e110
      have e111 := e108.2
      subst e111
      have e112 := Tr.node.inj e106.2
      have e113 := (e112.2).symm
      subst e113
      rw [op_c1 v1 v0 p1042]
    rw [op_c2 v1 v0 p1028 hm103]
  by_cases hm114 : c3 v2 v1
  · obtain ⟨p1043, p1044, p1045, p1046, ea115, eb116⟩ := c3_elim hm114
    have e117 := (ea115).symm
    subst e117
    have e118 := eb116
    subst e118
    rw [op_c3 v1 p1044 p1045 p1046 hm16 hm65]
    by_cases hm119 : c1 v0 (node (node (node (node p1044 p1044) p1045) p1044) p1046)
    · obtain ⟨p1047, p1048, p1049, ea120, eb121⟩ := c1_elim hm119
      have e122 := (ea120).symm
      subst e122
      have e123 := eb121
      subst e123
      rw [op_c1 (node (node (node (node p1044 p1044) p1045) p1044) p1046) p1048 p1049]
      have hn124 := ref28 v1 p1044 p1045 p1046 p1048 p1049
      have hn125 := ref29 v1 p1044 p1045 p1046 p1048 p1049
      have hn126 := ref30 v1 p1044 p1045 p1046 p1048 p1049
      rw [op_free hn124 hn125 hn126]
      have hn127 := ref31 v1 p1044 p1045 p1046 p1048 p1049
      have hn128 := ref32 v1 p1044 p1045 p1046 p1048 p1049
      rw [op_c3 v1 (node (node (node (node p1044 p1044) p1045) p1044) p1046) p1048 (node p1048 (node p1049 (node (node (node (node p1044 p1044) p1045) p1044) p1046))) hn127 hn128]
    by_cases hm129 : c2 v0 (node (node (node (node p1044 p1044) p1045) p1044) p1046)
    · obtain ⟨p1050, p1051, p1052, ea130, eb131⟩ := c2_elim hm129
      have e132 := (ea130).symm
      subst e132
      have e133 := eb131
      subst e133
      rw [op_c2 (node (node (node (node p1044 p1044) p1045) p1044) p1046) p1051 p1052 hm119]
      have hn134 := ref33 v1 p1044 p1045 p1046 p1051 p1052
      have hn135 := ref34 v1 p1044 p1045 p1046 p1051 p1052
      have hn136 := ref35 v1 p1044 p1045 p1046 p1051 p1052
      rw [op_free hn134 hn135 hn136]
      have hn137 := ref36 v1 p1044 p1045 p1046 p1051 p1052
      have hn138 := ref37 v1 p1044 p1045 p1046 p1051 p1052
      rw [op_c3 v1 (node (node (node (node p1044 p1044) p1045) p1044) p1046) p1051 (node p1051 p1052) hn137 hn138]
    by_cases hm139 : c3 v0 (node (node (node (node p1044 p1044) p1045) p1044) p1046)
    · obtain ⟨p1053, p1054, p1055, p1056, ea140, eb141⟩ := c3_elim hm139
      have e142 := (ea140).symm
      subst e142
      have e143 := eb141
      subst e143
      rw [op_c3 (node (node (node (node p1044 p1044) p1045) p1044) p1046) p1054 p1055 p1056 hm119 hm129]
      have hn144 := ref38 v1 p1044 p1045 p1046 p1054 p1055 p1056
      have hn145 := ref39 v1 p1044 p1045 p1046 p1054 p1055 p1056
      have hn146 := ref40 v1 p1044 p1045 p1046 p1054 p1055 p1056
      rw [op_free hn144 hn145 hn146]
      have hn147 := ref41 v1 p1044 p1045 p1046 p1054 p1055 p1056
      have hn148 := ref42 v1 p1044 p1045 p1046 p1054 p1055 p1056
      rw [op_c3 v1 (node (node (node (node p1044 p1044) p1045) p1044) p1046) (node (node (node (node p1054 p1054) p1055) p1054) p1056) p1055 hn147 hn148]
    rw [op_free hm119 hm129 hm139]
    have hn149 := ref43 v1 v0 p1044 p1045 p1046
    have hn150 := ref44 v1 v0 p1044 p1045 p1046
    have hn151 := ref45 v1 v0 p1044 p1045 p1046
    rw [op_free hn149 hn150 hn151]
    by_cases hm152 : c1 (node (node (node (node v1 v1) v0) v1) (node v0 (node (node (node (node p1044 p1044) p1045) p1044) p1046))) v1
    · obtain ⟨p1057, p1058, p1059, ea153, eb154⟩ := c1_elim hm152
      have e155 := Tr.node.inj ea153
      have e156 := Tr.node.inj e155.1
      have e157 := Tr.node.inj e156.1
      have e158 := Tr.node.inj e157.1
      have e159 := e158.1
      subst e159
      have e160 := e157.2
      subst e160
      have e161 := Tr.node.inj e155.2
      have e162 := Tr.node.inj e161.2
      have e163 := e162.1
      subst e163
      have e164 := (e162.2).symm
      subst e164
      rw [op_c1 v1 v0 (node (node (node p1044 p1044) p1045) p1044)]
    rw [op_c2 v1 v0 (node (node (node (node p1044 p1044) p1045) p1044) p1046) hm152]
  rw [op_free hm16 hm65 hm114]
  by_cases hm165 : c1 v0 (node v2 v1)
  · obtain ⟨p1060, p1061, p1062, ea166, eb167⟩ := c1_elim hm165
    have e168 := (ea166).symm
    subst e168
    have e169 := eb167
    subst e169
    rw [op_c1 (node v2 v1) p1061 p1062]
    have hn170 := ref46 v1 v2 p1061 p1062
    have hn171 := ref47 v1 v2 p1061 p1062
    have hn172 := ref48 v1 v2 p1061 p1062
    rw [op_free hn170 hn171 hn172]
    have hn173 := ref49 v1 v2 p1061 p1062
    have hn174 := ref50 v1 v2 p1061 p1062
    rw [op_c3 v1 (node v2 v1) p1061 (node p1061 (node p1062 (node v2 v1))) hn173 hn174]
  by_cases hm175 : c2 v0 (node v2 v1)
  · obtain ⟨p1063, p1064, p1065, ea176, eb177⟩ := c2_elim hm175
    have e178 := (ea176).symm
    subst e178
    have e179 := eb177
    subst e179
    rw [op_c2 (node v2 v1) p1064 p1065 hm165]
    have hn180 := ref51 v1 v2 p1064 p1065
    have hn181 := ref52 v1 v2 p1064 p1065
    have hn182 := ref53 v1 v2 p1064 p1065
    rw [op_free hn180 hn181 hn182]
    have hn183 := ref54 v1 v2 p1064 p1065
    have hn184 := ref55 v1 v2 p1064 p1065
    rw [op_c3 v1 (node v2 v1) p1064 (node p1064 p1065) hn183 hn184]
  by_cases hm185 : c3 v0 (node v2 v1)
  · obtain ⟨p1066, p1067, p1068, p1069, ea186, eb187⟩ := c3_elim hm185
    have e188 := (ea186).symm
    subst e188
    have e189 := eb187
    subst e189
    rw [op_c3 (node v2 v1) p1067 p1068 p1069 hm165 hm175]
    have hn190 := ref56 v1 v2 p1067 p1068 p1069
    have hn191 := ref57 v1 v2 p1067 p1068 p1069
    have hn192 := ref58 v1 v2 p1067 p1068 p1069
    rw [op_free hn190 hn191 hn192]
    have hn193 := ref59 v1 v2 p1067 p1068 p1069
    have hn194 := ref60 v1 v2 p1067 p1068 p1069
    rw [op_c3 v1 (node v2 v1) (node (node (node (node p1067 p1067) p1068) p1067) p1069) p1068 hn193 hn194]
  rw [op_free hm165 hm175 hm185]
  have hn195 := ref61 v1 v0 v2
  have hn196 := ref62 v1 v0 v2
  have hn197 := ref63 v1 v0 v2
  rw [op_free hn195 hn196 hn197]
  rw [op_c1 v1 v0 v2]

abbrev M : Type := {t : Tr // NF t}
def mop (a b : M) : M := ⟨op a.1 b.1, op_nf a.2 b.2⟩
theorem law_M (v0 v1 v2 : M) : v0 = (mop (mop (mop (mop (mop v1 v1) v0) v1) (mop v0 (mop v2 v1))) v1) :=
  Subtype.ext (law v0.1 v1.1 v2.1 v0.2 v1.2 v2.2)

/-- the model: an infinite magma (a copy of Nat inside) in which  x = ((((y*y)*x)*y)*(x*(z*y)))*y  holds -/
theorem model : ∃ (M : Type) (f : M → M → M) (e : Nat → M), (∀ i j : Nat, e i = e j → i = j) ∧
    ∀ (v0 v1 v2 : M), v0 = (f (f (f (f (f v1 v1) v0) v1) (f v0 (f v2 v1))) v1) :=
  ⟨M, mop, fun i => ⟨leaf i, trivial⟩, fun i j h => Tr.leaf.inj (congrArg Subtype.val h), law_M⟩

end MDLab.TM10.Aea6ec62137

#print axioms MDLab.TM10.Aea6ec62137.model
