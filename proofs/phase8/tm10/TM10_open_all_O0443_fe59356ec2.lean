/-!
# A term model for  x = (((y*y)*x)*((y*y)*(x*(z*x))))*y  (3 rules; mode nf; the law itself)

Written by p8/leanmodel10.py from an exact completion (p8/kb9.py).  Carrier: the binary trees in normal form (no subterm is an instance of a left side);
product: the first rule whose left side the pair matches, else the node.  Core Lean 4, no imports.
-/

set_option linter.unusedVariables false

namespace MDLab.TM10.Afe59356ec2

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

/-- rule 1:  (node (node (node X0 X0) X1) (node (node X0 X0) (node X1 (node X2 X1)))) * X0  ->  X1 -/
def c1 (a b : Tr) : Prop := a = (node (node (node (l (l (l a))) (l (l (l a)))) (r (l a))) (node (node (l (l (l a))) (l (l (l a)))) (node (r (l a)) (node (l (r (r (r a)))) (r (l a)))))) ∧ b = (l (l (l a)))

instance (a b : Tr) : Decidable (c1 a b) := by unfold c1; exact inferInstance

theorem c1_elim {a b : Tr} (h : c1 a b) : ∃ X0 X1 X2, a = (node (node (node X0 X0) X1) (node (node X0 X0) (node X1 (node X2 X1)))) ∧ b = X0 :=
  ⟨(l (l (l a))), (r (l a)), (l (r (r (r a)))), h.1, h.2⟩

theorem c1_intro (X0 X1 X2 : Tr) : c1 (node (node (node X0 X0) X1) (node (node X0 X0) (node X1 (node X2 X1)))) X0 := by
  simp [c1, l, r]

/-- rule 2:  (node (node (node X0 X0) X1) (node (node X0 X0) (node X1 X2))) * X0  ->  X1 -/
def c2 (a b : Tr) : Prop := a = (node (node (node (l (l (l a))) (l (l (l a)))) (r (l a))) (node (node (l (l (l a))) (l (l (l a)))) (node (r (l a)) (r (r (r a)))))) ∧ b = (l (l (l a)))

instance (a b : Tr) : Decidable (c2 a b) := by unfold c2; exact inferInstance

theorem c2_elim {a b : Tr} (h : c2 a b) : ∃ X0 X1 X2, a = (node (node (node X0 X0) X1) (node (node X0 X0) (node X1 X2))) ∧ b = X0 :=
  ⟨(l (l (l a))), (r (l a)), (r (r (r a))), h.1, h.2⟩

theorem c2_intro (X0 X1 X2 : Tr) : c2 (node (node (node X0 X0) X1) (node (node X0 X0) (node X1 X2))) X0 := by
  simp [c2, l, r]

/-- rule 3:  (node (node (node X0 X0) (node (node (node X1 X1) X2) (node (node X1 X1) X3))) (node (node X0 X0) X2)) * X0  ->  (node (node (node X1 X1) X2) (node (node X1 X1) X3)) -/
def c3 (a b : Tr) : Prop := a = (node (node (node (l (l (l a))) (l (l (l a)))) (node (node (node (l (l (l (r (l a))))) (l (l (l (r (l a)))))) (r (l (r (l a))))) (node (node (l (l (l (r (l a))))) (l (l (l (r (l a)))))) (r (r (r (l a))))))) (node (node (l (l (l a))) (l (l (l a)))) (r (l (r (l a)))))) ∧ b = (l (l (l a)))

instance (a b : Tr) : Decidable (c3 a b) := by unfold c3; exact inferInstance

theorem c3_elim {a b : Tr} (h : c3 a b) : ∃ X0 X1 X2 X3, a = (node (node (node X0 X0) (node (node (node X1 X1) X2) (node (node X1 X1) X3))) (node (node X0 X0) X2)) ∧ b = X0 :=
  ⟨(l (l (l a))), (l (l (l (r (l a))))), (r (l (r (l a)))), (r (r (r (l a)))), h.1, h.2⟩

theorem c3_intro (X0 X1 X2 X3 : Tr) : c3 (node (node (node X0 X0) (node (node (node X1 X1) X2) (node (node X1 X1) X3))) (node (node X0 X0) X2)) X0 := by
  simp [c3, l, r]

def op (a b : Tr) : Tr := if c1 a b then (r (l a)) else if c2 a b then (r (l a)) else if c3 a b then (node (node (node (l (l (l (r (l a))))) (l (l (l (r (l a)))))) (r (l (r (l a))))) (node (node (l (l (l (r (l a))))) (l (l (l (r (l a)))))) (r (r (r (l a)))))) else node a b

theorem op_free {a b : Tr} (h1 : ¬ c1 a b) (h2 : ¬ c2 a b) (h3 : ¬ c3 a b) : op a b = node a b := by
  rw [op, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]

theorem op_c1 (X0 X1 X2 : Tr)  : op (node (node (node X0 X0) X1) (node (node X0 X0) (node X1 (node X2 X1)))) X0 = X1 := by
  rw [op, if_pos (c1_intro X0 X1 X2)] <;> rfl

theorem op_c2 (X0 X1 X2 : Tr) (h1 : ¬ c1 (node (node (node X0 X0) X1) (node (node X0 X0) (node X1 X2))) X0) : op (node (node (node X0 X0) X1) (node (node X0 X0) (node X1 X2))) X0 = X1 := by
  rw [op, ite_eq_right h1, if_pos (c2_intro X0 X1 X2)] <;> rfl

theorem op_c3 (X0 X1 X2 X3 : Tr) (h1 : ¬ c1 (node (node (node X0 X0) (node (node (node X1 X1) X2) (node (node X1 X1) X3))) (node (node X0 X0) X2)) X0) (h2 : ¬ c2 (node (node (node X0 X0) (node (node (node X1 X1) X2) (node (node X1 X1) X3))) (node (node X0 X0) X2)) X0) : op (node (node (node X0 X0) (node (node (node X1 X1) X2) (node (node X1 X1) X3))) (node (node X0 X0) X2)) X0 = (node (node (node X1 X1) X2) (node (node X1 X1) X3)) := by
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
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref2 (v0 : Tr) : ¬ c2 v0 v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := (ea).symm
  subst e1
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref3 (v0 : Tr) : ¬ c3 v0 v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := (ea).symm
  subst e1
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref4 (v0 v1 : Tr) : ¬ c1 (node v0 v0) v1 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref5 (v0 v1 : Tr) : ¬ c2 (node v0 v0) v1 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref6 (v0 v1 : Tr) : ¬ c3 (node v0 v0) v1 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref7 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node v0 v0) (node (node (node v1 v1) v2) (node (node v1 v1) (node v2 (node v3 v2))))) (node (node v0 v0) v2) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := (e2.1).symm
  subst e3
  have e4 := e2.2
  subst e4
  have e5 := Tr.node.inj e1.2
  have e6 := Tr.node.inj e5.1
  have e7 := e6.1
  subst e7
  have e8 := (e6.2).symm
  subst e8
  have e9 := Tr.node.inj e5.2
  have e10 := Tr.node.inj e9.1
  exact absurd (congrArg sz e10.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref8 (v0 v1 v2 v3 : Tr) : ¬ c2 (node (node v0 v0) (node (node (node v1 v1) v2) (node (node v1 v1) (node v2 (node v3 v2))))) (node (node v0 v0) v2) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := (e2.1).symm
  subst e3
  have e4 := e2.2
  subst e4
  have e5 := Tr.node.inj e1.2
  have e6 := Tr.node.inj e5.1
  have e7 := e6.1
  subst e7
  have e8 := (e6.2).symm
  subst e8
  have e9 := Tr.node.inj e5.2
  have e10 := Tr.node.inj e9.1
  exact absurd (congrArg sz e10.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref9 (v0 v1 v2 v3 : Tr) : ¬ c3 (node (node v0 v0) (node (node (node v1 v1) v2) (node (node v1 v1) (node v2 (node v3 v2))))) (node (node v0 v0) v2) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := (e4.1).symm
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := e6.2
  subst e7
  have e8 := Tr.node.inj e1.2
  have e9 := Tr.node.inj e8.1
  have e10 := Tr.node.inj e9.1
  have e11 := (e10.1).symm
  subst e11
  have e12 := e10.2
  subst e12
  have e13 := (e9.2).symm
  subst e13
  have e14 := Tr.node.inj e8.2
  exact absurd (congrArg sz e14.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref10 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node (node v0 v0) (node (node (node v1 v1) v2) (node (node v1 v1) (node v2 (node v3 v2))))) (node (node v0 v0) v2)) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := e3.1
  subst e4
  have e5 := e2.2
  subst e5
  have e6 := Tr.node.inj e1.2
  exact absurd (congrArg sz e6.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.r _ _)))))

theorem ref11 (v0 v1 v2 v3 : Tr) : ¬ c2 (node (node (node v0 v0) (node (node (node v1 v1) v2) (node (node v1 v1) (node v2 (node v3 v2))))) (node (node v0 v0) v2)) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := e3.1
  subst e4
  have e5 := e2.2
  subst e5
  have e6 := Tr.node.inj e1.2
  exact absurd (congrArg sz e6.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.r _ _)))))

theorem ref12 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node v0 v0) (node (node (node v1 v1) v2) (node (node v1 v1) (node v2 v3)))) (node (node v0 v0) v2) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := (e2.1).symm
  subst e3
  have e4 := e2.2
  subst e4
  have e5 := Tr.node.inj e1.2
  have e6 := Tr.node.inj e5.1
  have e7 := e6.1
  subst e7
  have e8 := (e6.2).symm
  subst e8
  have e9 := Tr.node.inj e5.2
  have e10 := Tr.node.inj e9.1
  exact absurd (congrArg sz e10.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref13 (v0 v1 v2 v3 : Tr) : ¬ c2 (node (node v0 v0) (node (node (node v1 v1) v2) (node (node v1 v1) (node v2 v3)))) (node (node v0 v0) v2) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := (e2.1).symm
  subst e3
  have e4 := e2.2
  subst e4
  have e5 := Tr.node.inj e1.2
  have e6 := Tr.node.inj e5.1
  have e7 := e6.1
  subst e7
  have e8 := (e6.2).symm
  subst e8
  have e9 := Tr.node.inj e5.2
  have e10 := Tr.node.inj e9.1
  exact absurd (congrArg sz e10.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref14 (v0 v1 v2 v3 : Tr) : ¬ c3 (node (node v0 v0) (node (node (node v1 v1) v2) (node (node v1 v1) (node v2 v3)))) (node (node v0 v0) v2) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := (e4.1).symm
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := e6.2
  subst e7
  have e8 := Tr.node.inj e1.2
  have e9 := Tr.node.inj e8.1
  have e10 := Tr.node.inj e9.1
  have e11 := (e10.1).symm
  subst e11
  have e12 := e10.2
  subst e12
  have e13 := (e9.2).symm
  subst e13
  have e14 := Tr.node.inj e8.2
  exact absurd (congrArg sz e14.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref15 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node (node v0 v0) (node (node (node v1 v1) v2) (node (node v1 v1) (node v2 v3)))) (node (node v0 v0) v2)) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := e3.1
  subst e4
  have e5 := e2.2
  subst e5
  have e6 := Tr.node.inj e1.2
  exact absurd (congrArg sz e6.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.r _ _)))))

theorem ref16 (v0 v1 v2 v3 : Tr) : ¬ c2 (node (node (node v0 v0) (node (node (node v1 v1) v2) (node (node v1 v1) (node v2 v3)))) (node (node v0 v0) v2)) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := e3.1
  subst e4
  have e5 := e2.2
  subst e5
  have e6 := Tr.node.inj e1.2
  exact absurd (congrArg sz e6.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.r _ _)))))

theorem ref17 (v0 v1 v2 v3 : Tr) : ¬ c1 (node v0 v0) (node (node (node v1 v1) v2) (node (node v1 v1) v3)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref18 (v0 v1 v2 v3 : Tr) : ¬ c2 (node v0 v0) (node (node (node v1 v1) v2) (node (node v1 v1) v3)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref19 (v0 v1 v2 v3 : Tr) : ¬ c3 (node v0 v0) (node (node (node v1 v1) v2) (node (node v1 v1) v3)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref20 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node (node v0 v0) (node (node (node v1 v1) (node (node (node v2 v2) v3) (node (node v2 v2) v4))) (node (node v1 v1) v3))) (node (node v0 v0) (node (node (node v2 v2) v3) (node (node v2 v2) v4))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := (e2.1).symm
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
  have e10 := Tr.node.inj e8.2
  have e11 := (e10.2).symm
  subst e11
  have e12 := Tr.node.inj e5.2
  have e13 := Tr.node.inj e12.1
  have e14 := Tr.node.inj e13.1
  have e15 := Tr.node.inj e14.1
  exact absurd (congrArg sz e15.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref21 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node (node v0 v0) (node (node (node v1 v1) (node (node (node v2 v2) v3) (node (node v2 v2) v4))) (node (node v1 v1) v3))) (node (node v0 v0) (node (node (node v2 v2) v3) (node (node v2 v2) v4))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := (e2.1).symm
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
  have e10 := Tr.node.inj e8.2
  have e11 := (e10.2).symm
  subst e11
  have e12 := Tr.node.inj e5.2
  have e13 := Tr.node.inj e12.1
  have e14 := Tr.node.inj e13.1
  have e15 := Tr.node.inj e14.1
  exact absurd (congrArg sz e15.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref22 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node (node v0 v0) (node (node (node v1 v1) (node (node (node v2 v2) v3) (node (node v2 v2) v4))) (node (node v1 v1) v3))) (node (node v0 v0) (node (node (node v2 v2) v3) (node (node v2 v2) v4))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := (e4.1).symm
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := e6.2
  subst e7
  have e8 := Tr.node.inj e1.2
  have e9 := Tr.node.inj e8.1
  have e10 := Tr.node.inj e9.1
  have e11 := (e10.1).symm
  subst e11
  have e12 := e10.2
  subst e12
  have e13 := Tr.node.inj e9.2
  have e14 := Tr.node.inj e13.1
  have e15 := e14.1
  subst e15
  have e16 := (e14.2).symm
  subst e16
  have e17 := Tr.node.inj e13.2
  have e18 := (e17.2).symm
  subst e18
  have e19 := Tr.node.inj e8.2
  have e20 := Tr.node.inj e19.1
  exact absurd (congrArg sz e20.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref23 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node (node (node v0 v0) (node (node (node v1 v1) (node (node (node v2 v2) v3) (node (node v2 v2) v4))) (node (node v1 v1) v3))) (node (node v0 v0) (node (node (node v2 v2) v3) (node (node v2 v2) v4)))) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := e3.1
  subst e4
  have e5 := e2.2
  subst e5
  have e6 := Tr.node.inj e1.2
  have e7 := Tr.node.inj e6.2
  have e8 := Tr.node.inj e7.1
  have e9 := Tr.node.inj e8.1
  have e10 := (e9.1).symm
  subst e10
  have e11 := Tr.node.inj e9.2
  exact absurd (congrArg sz e11.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref24 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node (node (node v0 v0) (node (node (node v1 v1) (node (node (node v2 v2) v3) (node (node v2 v2) v4))) (node (node v1 v1) v3))) (node (node v0 v0) (node (node (node v2 v2) v3) (node (node v2 v2) v4)))) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := e3.1
  subst e4
  have e5 := e2.2
  subst e5
  have e6 := Tr.node.inj e1.2
  have e7 := Tr.node.inj e6.2
  have e8 := Tr.node.inj e7.1
  have e9 := Tr.node.inj e8.1
  have e10 := (e9.1).symm
  subst e10
  have e11 := Tr.node.inj e9.2
  exact absurd (congrArg sz e11.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref25 (v0 v1 v2 : Tr) : ¬ c1 (node v0 v0) (node v1 v2) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref26 (v0 v1 v2 : Tr) : ¬ c2 (node v0 v0) (node v1 v2) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref27 (v0 v1 v2 : Tr) : ¬ c3 (node v0 v0) (node v1 v2) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref28 (v0 v1 v2 : Tr) : ¬ c1 (node (node v0 v0) v1) (node (node v0 v0) (node v1 v2)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := (e2.1).symm
  subst e3
  have e4 := e2.2
  subst e4
  have e5 := (e1.2).symm
  subst e5
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref29 (v0 v1 v2 : Tr) : ¬ c2 (node (node v0 v0) v1) (node (node v0 v0) (node v1 v2)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := (e2.1).symm
  subst e3
  have e4 := e2.2
  subst e4
  have e5 := (e1.2).symm
  subst e5
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref30 (v0 v1 v2 : Tr) : ¬ c3 (node (node v0 v0) v1) (node (node v0 v0) (node v1 v2)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := (e4.1).symm
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := e6.2
  subst e7
  have e8 := (e1.2).symm
  subst e8
  have e9 := Tr.node.inj eb
  have e10 := Tr.node.inj e9.1
  exact absurd (congrArg sz e10.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref31 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 (node (node v0 v0) (node (node (node (node (node (node v1 v1) v2) (node (node v1 v1) v3)) (node (node (node v1 v1) v2) (node (node v1 v1) v3))) v4) (node (node (node (node (node v1 v1) v2) (node (node v1 v1) v3)) (node (node (node v1 v1) v2) (node (node v1 v1) v3))) (node v4 (node v5 v4))))) (node (node v0 v0) v4) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := (e2.1).symm
  subst e3
  have e4 := e2.2
  subst e4
  have e5 := Tr.node.inj e1.2
  have e6 := Tr.node.inj e5.1
  have e7 := e6.1
  subst e7
  have e8 := (e6.2).symm
  subst e8
  have e9 := Tr.node.inj e5.2
  have e10 := Tr.node.inj e9.1
  have e11 := Tr.node.inj e10.1
  have e12 := Tr.node.inj e11.1
  have e13 := Tr.node.inj e12.1
  exact absurd (congrArg sz e13.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref32 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 (node (node v0 v0) (node (node (node (node (node (node v1 v1) v2) (node (node v1 v1) v3)) (node (node (node v1 v1) v2) (node (node v1 v1) v3))) v4) (node (node (node (node (node v1 v1) v2) (node (node v1 v1) v3)) (node (node (node v1 v1) v2) (node (node v1 v1) v3))) (node v4 (node v5 v4))))) (node (node v0 v0) v4) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := (e2.1).symm
  subst e3
  have e4 := e2.2
  subst e4
  have e5 := Tr.node.inj e1.2
  have e6 := Tr.node.inj e5.1
  have e7 := e6.1
  subst e7
  have e8 := (e6.2).symm
  subst e8
  have e9 := Tr.node.inj e5.2
  have e10 := Tr.node.inj e9.1
  have e11 := Tr.node.inj e10.1
  have e12 := Tr.node.inj e11.1
  have e13 := Tr.node.inj e12.1
  exact absurd (congrArg sz e13.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref33 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c3 (node (node v0 v0) (node (node (node (node (node (node v1 v1) v2) (node (node v1 v1) v3)) (node (node (node v1 v1) v2) (node (node v1 v1) v3))) v4) (node (node (node (node (node v1 v1) v2) (node (node v1 v1) v3)) (node (node (node v1 v1) v2) (node (node v1 v1) v3))) (node v4 (node v5 v4))))) (node (node v0 v0) v4) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := (e4.1).symm
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := e6.2
  subst e7
  have e8 := Tr.node.inj e1.2
  have e9 := Tr.node.inj e8.1
  have e10 := Tr.node.inj e9.1
  have e11 := Tr.node.inj e10.1
  have e12 := e11.1
  subst e12
  have e13 := Tr.node.inj e11.2
  have e14 := (e13.2).symm
  subst e14
  have e15 := e10.2
  subst e15
  have e16 := (e9.2).symm
  subst e16
  have e17 := Tr.node.inj e8.2
  have e18 := Tr.node.inj e17.1
  have e19 := Tr.node.inj e18.1
  exact absurd (congrArg sz e19.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref34 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 (node (node (node v0 v0) (node (node (node (node (node (node v1 v1) v2) (node (node v1 v1) v3)) (node (node (node v1 v1) v2) (node (node v1 v1) v3))) v4) (node (node (node (node (node v1 v1) v2) (node (node v1 v1) v3)) (node (node (node v1 v1) v2) (node (node v1 v1) v3))) (node v4 (node v5 v4))))) (node (node v0 v0) v4)) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := e3.1
  subst e4
  have e5 := e2.2
  subst e5
  have e6 := Tr.node.inj e1.2
  exact absurd (congrArg sz e6.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.r _ _)))))

theorem ref35 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 (node (node (node v0 v0) (node (node (node (node (node (node v1 v1) v2) (node (node v1 v1) v3)) (node (node (node v1 v1) v2) (node (node v1 v1) v3))) v4) (node (node (node (node (node v1 v1) v2) (node (node v1 v1) v3)) (node (node (node v1 v1) v2) (node (node v1 v1) v3))) (node v4 (node v5 v4))))) (node (node v0 v0) v4)) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := e3.1
  subst e4
  have e5 := e2.2
  subst e5
  have e6 := Tr.node.inj e1.2
  exact absurd (congrArg sz e6.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.r _ _)))))

theorem ref36 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 (node (node v0 v0) (node (node (node (node (node (node v1 v1) v2) (node (node v1 v1) v3)) (node (node (node v1 v1) v2) (node (node v1 v1) v3))) v4) (node (node (node (node (node v1 v1) v2) (node (node v1 v1) v3)) (node (node (node v1 v1) v2) (node (node v1 v1) v3))) (node v4 v5)))) (node (node v0 v0) v4) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := (e2.1).symm
  subst e3
  have e4 := e2.2
  subst e4
  have e5 := Tr.node.inj e1.2
  have e6 := Tr.node.inj e5.1
  have e7 := e6.1
  subst e7
  have e8 := (e6.2).symm
  subst e8
  have e9 := Tr.node.inj e5.2
  have e10 := Tr.node.inj e9.1
  have e11 := Tr.node.inj e10.1
  have e12 := Tr.node.inj e11.1
  have e13 := Tr.node.inj e12.1
  exact absurd (congrArg sz e13.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref37 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 (node (node v0 v0) (node (node (node (node (node (node v1 v1) v2) (node (node v1 v1) v3)) (node (node (node v1 v1) v2) (node (node v1 v1) v3))) v4) (node (node (node (node (node v1 v1) v2) (node (node v1 v1) v3)) (node (node (node v1 v1) v2) (node (node v1 v1) v3))) (node v4 v5)))) (node (node v0 v0) v4) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := (e2.1).symm
  subst e3
  have e4 := e2.2
  subst e4
  have e5 := Tr.node.inj e1.2
  have e6 := Tr.node.inj e5.1
  have e7 := e6.1
  subst e7
  have e8 := (e6.2).symm
  subst e8
  have e9 := Tr.node.inj e5.2
  have e10 := Tr.node.inj e9.1
  have e11 := Tr.node.inj e10.1
  have e12 := Tr.node.inj e11.1
  have e13 := Tr.node.inj e12.1
  exact absurd (congrArg sz e13.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref38 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c3 (node (node v0 v0) (node (node (node (node (node (node v1 v1) v2) (node (node v1 v1) v3)) (node (node (node v1 v1) v2) (node (node v1 v1) v3))) v4) (node (node (node (node (node v1 v1) v2) (node (node v1 v1) v3)) (node (node (node v1 v1) v2) (node (node v1 v1) v3))) (node v4 v5)))) (node (node v0 v0) v4) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := (e4.1).symm
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := e6.2
  subst e7
  have e8 := Tr.node.inj e1.2
  have e9 := Tr.node.inj e8.1
  have e10 := Tr.node.inj e9.1
  have e11 := Tr.node.inj e10.1
  have e12 := e11.1
  subst e12
  have e13 := Tr.node.inj e11.2
  have e14 := (e13.2).symm
  subst e14
  have e15 := e10.2
  subst e15
  have e16 := (e9.2).symm
  subst e16
  have e17 := Tr.node.inj e8.2
  have e18 := Tr.node.inj e17.1
  have e19 := Tr.node.inj e18.1
  exact absurd (congrArg sz e19.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref39 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 (node (node (node v0 v0) (node (node (node (node (node (node v1 v1) v2) (node (node v1 v1) v3)) (node (node (node v1 v1) v2) (node (node v1 v1) v3))) v4) (node (node (node (node (node v1 v1) v2) (node (node v1 v1) v3)) (node (node (node v1 v1) v2) (node (node v1 v1) v3))) (node v4 v5)))) (node (node v0 v0) v4)) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := e3.1
  subst e4
  have e5 := e2.2
  subst e5
  have e6 := Tr.node.inj e1.2
  exact absurd (congrArg sz e6.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.r _ _)))))

theorem ref40 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 (node (node (node v0 v0) (node (node (node (node (node (node v1 v1) v2) (node (node v1 v1) v3)) (node (node (node v1 v1) v2) (node (node v1 v1) v3))) v4) (node (node (node (node (node v1 v1) v2) (node (node v1 v1) v3)) (node (node (node v1 v1) v2) (node (node v1 v1) v3))) (node v4 v5)))) (node (node v0 v0) v4)) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := e3.1
  subst e4
  have e5 := e2.2
  subst e5
  have e6 := Tr.node.inj e1.2
  exact absurd (congrArg sz e6.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.r _ _)))))

theorem ref41 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c1 (node (node v0 v0) (node (node (node (node (node (node v1 v1) v2) (node (node v1 v1) v3)) (node (node (node v1 v1) v2) (node (node v1 v1) v3))) (node (node (node v4 v4) v5) (node (node v4 v4) v6))) (node (node (node (node (node v1 v1) v2) (node (node v1 v1) v3)) (node (node (node v1 v1) v2) (node (node v1 v1) v3))) v5))) (node (node v0 v0) (node (node (node v4 v4) v5) (node (node v4 v4) v6))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := (e2.1).symm
  subst e3
  have e4 := e2.2
  subst e4
  have e5 := Tr.node.inj e1.2
  have e6 := Tr.node.inj e5.1
  have e7 := e6.1
  subst e7
  have e8 := Tr.node.inj e6.2
  have e9 := Tr.node.inj e8.1
  have e10 := Tr.node.inj e9.1
  have e11 := (e10.1).symm
  subst e11
  have e12 := e10.2
  subst e12
  have e13 := (e9.2).symm
  subst e13
  have e14 := Tr.node.inj e8.2
  have e15 := (e14.2).symm
  subst e15
  have e16 := Tr.node.inj e5.2
  have e17 := Tr.node.inj e16.1
  have e18 := Tr.node.inj e17.1
  have e19 := Tr.node.inj e18.1
  have e20 := Tr.node.inj e19.1
  exact absurd (congrArg sz e20.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref42 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c2 (node (node v0 v0) (node (node (node (node (node (node v1 v1) v2) (node (node v1 v1) v3)) (node (node (node v1 v1) v2) (node (node v1 v1) v3))) (node (node (node v4 v4) v5) (node (node v4 v4) v6))) (node (node (node (node (node v1 v1) v2) (node (node v1 v1) v3)) (node (node (node v1 v1) v2) (node (node v1 v1) v3))) v5))) (node (node v0 v0) (node (node (node v4 v4) v5) (node (node v4 v4) v6))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := (e2.1).symm
  subst e3
  have e4 := e2.2
  subst e4
  have e5 := Tr.node.inj e1.2
  have e6 := Tr.node.inj e5.1
  have e7 := e6.1
  subst e7
  have e8 := Tr.node.inj e6.2
  have e9 := Tr.node.inj e8.1
  have e10 := Tr.node.inj e9.1
  have e11 := (e10.1).symm
  subst e11
  have e12 := e10.2
  subst e12
  have e13 := (e9.2).symm
  subst e13
  have e14 := Tr.node.inj e8.2
  have e15 := (e14.2).symm
  subst e15
  have e16 := Tr.node.inj e5.2
  have e17 := Tr.node.inj e16.1
  have e18 := Tr.node.inj e17.1
  have e19 := Tr.node.inj e18.1
  have e20 := Tr.node.inj e19.1
  exact absurd (congrArg sz e20.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref43 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c3 (node (node v0 v0) (node (node (node (node (node (node v1 v1) v2) (node (node v1 v1) v3)) (node (node (node v1 v1) v2) (node (node v1 v1) v3))) (node (node (node v4 v4) v5) (node (node v4 v4) v6))) (node (node (node (node (node v1 v1) v2) (node (node v1 v1) v3)) (node (node (node v1 v1) v2) (node (node v1 v1) v3))) v5))) (node (node v0 v0) (node (node (node v4 v4) v5) (node (node v4 v4) v6))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := (e4.1).symm
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := e6.2
  subst e7
  have e8 := Tr.node.inj e1.2
  have e9 := Tr.node.inj e8.1
  have e10 := Tr.node.inj e9.1
  have e11 := Tr.node.inj e10.1
  have e12 := e11.1
  subst e12
  have e13 := Tr.node.inj e11.2
  have e14 := (e13.2).symm
  subst e14
  have e15 := e10.2
  subst e15
  have e16 := Tr.node.inj e9.2
  have e17 := Tr.node.inj e16.1
  have e18 := Tr.node.inj e17.1
  have e19 := (e18.1).symm
  subst e19
  have e20 := e18.2
  subst e20
  have e21 := (e17.2).symm
  subst e21
  have e22 := Tr.node.inj e16.2
  have e23 := (e22.2).symm
  subst e23
  have e24 := Tr.node.inj e8.2
  have e25 := Tr.node.inj e24.1
  have e26 := Tr.node.inj e25.1
  exact absurd (congrArg sz e26.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref44 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c1 (node (node (node v0 v0) (node (node (node (node (node (node v1 v1) v2) (node (node v1 v1) v3)) (node (node (node v1 v1) v2) (node (node v1 v1) v3))) (node (node (node v4 v4) v5) (node (node v4 v4) v6))) (node (node (node (node (node v1 v1) v2) (node (node v1 v1) v3)) (node (node (node v1 v1) v2) (node (node v1 v1) v3))) v5))) (node (node v0 v0) (node (node (node v4 v4) v5) (node (node v4 v4) v6)))) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := e3.1
  subst e4
  have e5 := e2.2
  subst e5
  have e6 := Tr.node.inj e1.2
  have e7 := Tr.node.inj e6.2
  have e8 := Tr.node.inj e7.1
  have e9 := Tr.node.inj e8.1
  have e10 := (e9.1).symm
  subst e10
  have e11 := Tr.node.inj e9.2
  have e12 := Tr.node.inj e11.1
  have e13 := Tr.node.inj e12.1
  have e14 := Tr.node.inj e13.1
  exact absurd (congrArg sz e14.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref45 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c2 (node (node (node v0 v0) (node (node (node (node (node (node v1 v1) v2) (node (node v1 v1) v3)) (node (node (node v1 v1) v2) (node (node v1 v1) v3))) (node (node (node v4 v4) v5) (node (node v4 v4) v6))) (node (node (node (node (node v1 v1) v2) (node (node v1 v1) v3)) (node (node (node v1 v1) v2) (node (node v1 v1) v3))) v5))) (node (node v0 v0) (node (node (node v4 v4) v5) (node (node v4 v4) v6)))) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := Tr.node.inj e2.1
  have e4 := e3.1
  subst e4
  have e5 := e2.2
  subst e5
  have e6 := Tr.node.inj e1.2
  have e7 := Tr.node.inj e6.2
  have e8 := Tr.node.inj e7.1
  have e9 := Tr.node.inj e8.1
  have e10 := (e9.1).symm
  subst e10
  have e11 := Tr.node.inj e9.2
  have e12 := Tr.node.inj e11.1
  have e13 := Tr.node.inj e12.1
  have e14 := Tr.node.inj e13.1
  exact absurd (congrArg sz e14.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref46 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node v0 v0) (node v1 (node (node (node v2 v2) v3) (node (node v2 v2) v4))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref47 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node v0 v0) (node v1 (node (node (node v2 v2) v3) (node (node v2 v2) v4))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref48 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node v0 v0) (node v1 (node (node (node v2 v2) v3) (node (node v2 v2) v4))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref49 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node (node v0 v0) v1) (node (node v0 v0) (node v1 (node (node (node v2 v2) v3) (node (node v2 v2) v4)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := (e2.1).symm
  subst e3
  have e4 := e2.2
  subst e4
  have e5 := (e1.2).symm
  subst e5
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref50 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node (node v0 v0) v1) (node (node v0 v0) (node v1 (node (node (node v2 v2) v3) (node (node v2 v2) v4)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := (e2.1).symm
  subst e3
  have e4 := e2.2
  subst e4
  have e5 := (e1.2).symm
  subst e5
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref51 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node (node v0 v0) v1) (node (node v0 v0) (node v1 (node (node (node v2 v2) v3) (node (node v2 v2) v4)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := (e4.1).symm
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := e6.2
  subst e7
  have e8 := (e1.2).symm
  subst e8
  have e9 := Tr.node.inj eb
  have e10 := Tr.node.inj e9.1
  exact absurd (congrArg sz e10.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref52 (v0 v1 : Tr) : ¬ c1 v0 (node v1 v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := (ea).symm
  subst e1
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref53 (v0 v1 : Tr) : ¬ c2 v0 (node v1 v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := (ea).symm
  subst e1
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref54 (v0 v1 : Tr) : ¬ c3 v0 (node v1 v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := (ea).symm
  subst e1
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref55 (v0 v1 v2 : Tr) : ¬ c1 (node v0 v0) (node v1 (node v2 v1)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref56 (v0 v1 v2 : Tr) : ¬ c2 (node v0 v0) (node v1 (node v2 v1)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref57 (v0 v1 v2 : Tr) : ¬ c3 (node v0 v0) (node v1 (node v2 v1)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref58 (v0 v1 v2 : Tr) : ¬ c1 (node (node v0 v0) v1) (node (node v0 v0) (node v1 (node v2 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := (e2.1).symm
  subst e3
  have e4 := e2.2
  subst e4
  have e5 := (e1.2).symm
  subst e5
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref59 (v0 v1 v2 : Tr) : ¬ c2 (node (node v0 v0) v1) (node (node v0 v0) (node v1 (node v2 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := (e2.1).symm
  subst e3
  have e4 := e2.2
  subst e4
  have e5 := (e1.2).symm
  subst e5
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref60 (v0 v1 v2 : Tr) : ¬ c3 (node (node v0 v0) v1) (node (node v0 v0) (node v1 (node v2 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := (e4.1).symm
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := e6.2
  subst e7
  have e8 := (e1.2).symm
  subst e8
  have e9 := Tr.node.inj eb
  have e10 := Tr.node.inj e9.1
  exact absurd (congrArg sz e10.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem op_nf {v0 v1 : Tr} (hv0 : NF v0) (hv1 : NF v1) : NF (op v0 v1) := by
  by_cases hc1 : c1 v0 v1
  · obtain ⟨p1001, p1002, p1003, ea, eb⟩ := c1_elim hc1
    have e1 := (ea).symm
    subst e1
    have e2 := eb
    subst e2
    rw [op_c1 v1 p1002 p1003]
    exact (nf_r (nf_l hv0))
  by_cases hc2 : c2 v0 v1
  · obtain ⟨p1004, p1005, p1006, ea, eb⟩ := c2_elim hc2
    have e3 := (ea).symm
    subst e3
    have e4 := eb
    subst e4
    rw [op_c2 v1 p1005 p1006 hc1]
    exact (nf_r (nf_l hv0))
  by_cases hc3 : c3 v0 v1
  · obtain ⟨p1007, p1008, p1009, p1010, ea, eb⟩ := c3_elim hc3
    have e5 := (ea).symm
    subst e5
    have e6 := eb
    subst e6
    rw [op_c3 v1 p1008 p1009 p1010 hc1 hc2]
    exact (nf_mk (nf_mk (nf_mk (nf_l (nf_l (nf_l (nf_r (nf_l hv0))))) (nf_l (nf_l (nf_l (nf_r (nf_l hv0))))) (nf_c1 (nf_l (nf_l (nf_r (nf_l hv0))))) (nf_c2 (nf_l (nf_l (nf_r (nf_l hv0))))) (nf_c3 (nf_l (nf_l (nf_r (nf_l hv0)))))) (nf_r (nf_l (nf_r (nf_l hv0)))) (nf_c1 (nf_l (nf_r (nf_l hv0)))) (nf_c2 (nf_l (nf_r (nf_l hv0)))) (nf_c3 (nf_l (nf_r (nf_l hv0))))) (nf_mk (nf_mk (nf_l (nf_l (nf_l (nf_r (nf_l hv0))))) (nf_l (nf_l (nf_l (nf_r (nf_l hv0))))) (nf_c1 (nf_l (nf_l (nf_r (nf_l hv0))))) (nf_c2 (nf_l (nf_l (nf_r (nf_l hv0))))) (nf_c3 (nf_l (nf_l (nf_r (nf_l hv0)))))) (nf_r (nf_r (nf_r (nf_l hv0)))) (nf_c1 (nf_r (nf_r (nf_l hv0)))) (nf_c2 (nf_r (nf_r (nf_l hv0)))) (nf_c3 (nf_r (nf_r (nf_l hv0))))) (nf_c1 (nf_r (nf_l hv0))) (nf_c2 (nf_r (nf_l hv0))) (nf_c3 (nf_r (nf_l hv0))))
  rw [op_free hc1 hc2 hc3]
  exact nf_mk hv0 hv1 hc1 hc2 hc3

theorem law (v0 v1 v2 : Tr) (hv0 : NF v0) (hv1 : NF v1) (hv2 : NF v2) : v0 = (op (op (op (op v1 v1) v0) (op (op v1 v1) (op v0 (op v2 v0)))) v1) := by
  have hn7 := ref1 v1
  have hn8 := ref2 v1
  have hn9 := ref3 v1
  rw [op_free hn7 hn8 hn9]
  have hn10 := ref4 v1 v0
  have hn11 := ref5 v1 v0
  have hn12 := ref6 v1 v0
  rw [op_free hn10 hn11 hn12]
  by_cases hm13 : c1 v2 v0
  · obtain ⟨p1011, p1012, p1013, ea14, eb15⟩ := c1_elim hm13
    have e16 := (ea14).symm
    subst e16
    have e17 := eb15
    subst e17
    rw [op_c1 v0 p1012 p1013]
    by_cases hm18 : c1 v0 p1012
    · obtain ⟨p1014, p1015, p1016, ea19, eb20⟩ := c1_elim hm18
      have e21 := (ea19).symm
      subst e21
      have e22 := eb20
      subst e22
      rw [op_c1 p1012 p1015 p1016]
      have hn23 := ref4 v1 p1015
      have hn24 := ref5 v1 p1015
      have hn25 := ref6 v1 p1015
      rw [op_free hn23 hn24 hn25]
      have hn26 := ref7 v1 p1012 p1015 p1016
      have hn27 := ref8 v1 p1012 p1015 p1016
      have hn28 := ref9 v1 p1012 p1015 p1016
      rw [op_free hn26 hn27 hn28]
      have hn29 := ref10 v1 p1012 p1015 p1016
      have hn30 := ref11 v1 p1012 p1015 p1016
      rw [op_c3 v1 p1012 p1015 (node p1015 (node p1016 p1015)) hn29 hn30]
    by_cases hm31 : c2 v0 p1012
    · obtain ⟨p1017, p1018, p1019, ea32, eb33⟩ := c2_elim hm31
      have e34 := (ea32).symm
      subst e34
      have e35 := eb33
      subst e35
      rw [op_c2 p1012 p1018 p1019 hm18]
      have hn36 := ref4 v1 p1018
      have hn37 := ref5 v1 p1018
      have hn38 := ref6 v1 p1018
      rw [op_free hn36 hn37 hn38]
      have hn39 := ref12 v1 p1012 p1018 p1019
      have hn40 := ref13 v1 p1012 p1018 p1019
      have hn41 := ref14 v1 p1012 p1018 p1019
      rw [op_free hn39 hn40 hn41]
      have hn42 := ref15 v1 p1012 p1018 p1019
      have hn43 := ref16 v1 p1012 p1018 p1019
      rw [op_c3 v1 p1012 p1018 (node p1018 p1019) hn42 hn43]
    by_cases hm44 : c3 v0 p1012
    · obtain ⟨p1020, p1021, p1022, p1023, ea45, eb46⟩ := c3_elim hm44
      have e47 := (ea45).symm
      subst e47
      have e48 := eb46
      subst e48
      rw [op_c3 p1012 p1021 p1022 p1023 hm18 hm31]
      have hn49 := ref17 v1 p1021 p1022 p1023
      have hn50 := ref18 v1 p1021 p1022 p1023
      have hn51 := ref19 v1 p1021 p1022 p1023
      rw [op_free hn49 hn50 hn51]
      have hn52 := ref20 v1 p1012 p1021 p1022 p1023
      have hn53 := ref21 v1 p1012 p1021 p1022 p1023
      have hn54 := ref22 v1 p1012 p1021 p1022 p1023
      rw [op_free hn52 hn53 hn54]
      have hn55 := ref23 v1 p1012 p1021 p1022 p1023
      have hn56 := ref24 v1 p1012 p1021 p1022 p1023
      rw [op_c3 v1 p1012 (node (node (node p1021 p1021) p1022) (node (node p1021 p1021) p1023)) p1022 hn55 hn56]
    rw [op_free hm18 hm31 hm44]
    have hn57 := ref25 v1 v0 p1012
    have hn58 := ref26 v1 v0 p1012
    have hn59 := ref27 v1 v0 p1012
    rw [op_free hn57 hn58 hn59]
    have hn60 := ref28 v1 v0 p1012
    have hn61 := ref29 v1 v0 p1012
    have hn62 := ref30 v1 v0 p1012
    rw [op_free hn60 hn61 hn62]
    by_cases hm63 : c1 (node (node (node v1 v1) v0) (node (node v1 v1) (node v0 p1012))) v1
    · obtain ⟨p1024, p1025, p1026, ea64, eb65⟩ := c1_elim hm63
      have e66 := Tr.node.inj ea64
      have e67 := Tr.node.inj e66.1
      have e68 := Tr.node.inj e67.1
      have e69 := e68.1
      subst e69
      have e70 := e67.2
      subst e70
      have e71 := Tr.node.inj e66.2
      have e72 := Tr.node.inj e71.2
      have e73 := (e72.2).symm
      subst e73
      rw [op_c1 v1 v0 p1026]
    rw [op_c2 v1 v0 p1012 hm63]
  by_cases hm74 : c2 v2 v0
  · obtain ⟨p1027, p1028, p1029, ea75, eb76⟩ := c2_elim hm74
    have e77 := (ea75).symm
    subst e77
    have e78 := eb76
    subst e78
    rw [op_c2 v0 p1028 p1029 hm13]
    by_cases hm79 : c1 v0 p1028
    · obtain ⟨p1030, p1031, p1032, ea80, eb81⟩ := c1_elim hm79
      have e82 := (ea80).symm
      subst e82
      have e83 := eb81
      subst e83
      rw [op_c1 p1028 p1031 p1032]
      have hn84 := ref4 v1 p1031
      have hn85 := ref5 v1 p1031
      have hn86 := ref6 v1 p1031
      rw [op_free hn84 hn85 hn86]
      have hn87 := ref7 v1 p1028 p1031 p1032
      have hn88 := ref8 v1 p1028 p1031 p1032
      have hn89 := ref9 v1 p1028 p1031 p1032
      rw [op_free hn87 hn88 hn89]
      have hn90 := ref10 v1 p1028 p1031 p1032
      have hn91 := ref11 v1 p1028 p1031 p1032
      rw [op_c3 v1 p1028 p1031 (node p1031 (node p1032 p1031)) hn90 hn91]
    by_cases hm92 : c2 v0 p1028
    · obtain ⟨p1033, p1034, p1035, ea93, eb94⟩ := c2_elim hm92
      have e95 := (ea93).symm
      subst e95
      have e96 := eb94
      subst e96
      rw [op_c2 p1028 p1034 p1035 hm79]
      have hn97 := ref4 v1 p1034
      have hn98 := ref5 v1 p1034
      have hn99 := ref6 v1 p1034
      rw [op_free hn97 hn98 hn99]
      have hn100 := ref12 v1 p1028 p1034 p1035
      have hn101 := ref13 v1 p1028 p1034 p1035
      have hn102 := ref14 v1 p1028 p1034 p1035
      rw [op_free hn100 hn101 hn102]
      have hn103 := ref15 v1 p1028 p1034 p1035
      have hn104 := ref16 v1 p1028 p1034 p1035
      rw [op_c3 v1 p1028 p1034 (node p1034 p1035) hn103 hn104]
    by_cases hm105 : c3 v0 p1028
    · obtain ⟨p1036, p1037, p1038, p1039, ea106, eb107⟩ := c3_elim hm105
      have e108 := (ea106).symm
      subst e108
      have e109 := eb107
      subst e109
      rw [op_c3 p1028 p1037 p1038 p1039 hm79 hm92]
      have hn110 := ref17 v1 p1037 p1038 p1039
      have hn111 := ref18 v1 p1037 p1038 p1039
      have hn112 := ref19 v1 p1037 p1038 p1039
      rw [op_free hn110 hn111 hn112]
      have hn113 := ref20 v1 p1028 p1037 p1038 p1039
      have hn114 := ref21 v1 p1028 p1037 p1038 p1039
      have hn115 := ref22 v1 p1028 p1037 p1038 p1039
      rw [op_free hn113 hn114 hn115]
      have hn116 := ref23 v1 p1028 p1037 p1038 p1039
      have hn117 := ref24 v1 p1028 p1037 p1038 p1039
      rw [op_c3 v1 p1028 (node (node (node p1037 p1037) p1038) (node (node p1037 p1037) p1039)) p1038 hn116 hn117]
    rw [op_free hm79 hm92 hm105]
    have hn118 := ref25 v1 v0 p1028
    have hn119 := ref26 v1 v0 p1028
    have hn120 := ref27 v1 v0 p1028
    rw [op_free hn118 hn119 hn120]
    have hn121 := ref28 v1 v0 p1028
    have hn122 := ref29 v1 v0 p1028
    have hn123 := ref30 v1 v0 p1028
    rw [op_free hn121 hn122 hn123]
    by_cases hm124 : c1 (node (node (node v1 v1) v0) (node (node v1 v1) (node v0 p1028))) v1
    · obtain ⟨p1040, p1041, p1042, ea125, eb126⟩ := c1_elim hm124
      have e127 := Tr.node.inj ea125
      have e128 := Tr.node.inj e127.1
      have e129 := Tr.node.inj e128.1
      have e130 := e129.1
      subst e130
      have e131 := e128.2
      subst e131
      have e132 := Tr.node.inj e127.2
      have e133 := Tr.node.inj e132.2
      have e134 := (e133.2).symm
      subst e134
      rw [op_c1 v1 v0 p1042]
    rw [op_c2 v1 v0 p1028 hm124]
  by_cases hm135 : c3 v2 v0
  · obtain ⟨p1043, p1044, p1045, p1046, ea136, eb137⟩ := c3_elim hm135
    have e138 := (ea136).symm
    subst e138
    have e139 := eb137
    subst e139
    rw [op_c3 v0 p1044 p1045 p1046 hm13 hm74]
    by_cases hm140 : c1 v0 (node (node (node p1044 p1044) p1045) (node (node p1044 p1044) p1046))
    · obtain ⟨p1047, p1048, p1049, ea141, eb142⟩ := c1_elim hm140
      have e143 := (ea141).symm
      subst e143
      have e144 := eb142
      subst e144
      rw [op_c1 (node (node (node p1044 p1044) p1045) (node (node p1044 p1044) p1046)) p1048 p1049]
      have hn145 := ref4 v1 p1048
      have hn146 := ref5 v1 p1048
      have hn147 := ref6 v1 p1048
      rw [op_free hn145 hn146 hn147]
      have hn148 := ref31 v1 p1044 p1045 p1046 p1048 p1049
      have hn149 := ref32 v1 p1044 p1045 p1046 p1048 p1049
      have hn150 := ref33 v1 p1044 p1045 p1046 p1048 p1049
      rw [op_free hn148 hn149 hn150]
      have hn151 := ref34 v1 p1044 p1045 p1046 p1048 p1049
      have hn152 := ref35 v1 p1044 p1045 p1046 p1048 p1049
      rw [op_c3 v1 (node (node (node p1044 p1044) p1045) (node (node p1044 p1044) p1046)) p1048 (node p1048 (node p1049 p1048)) hn151 hn152]
    by_cases hm153 : c2 v0 (node (node (node p1044 p1044) p1045) (node (node p1044 p1044) p1046))
    · obtain ⟨p1050, p1051, p1052, ea154, eb155⟩ := c2_elim hm153
      have e156 := (ea154).symm
      subst e156
      have e157 := eb155
      subst e157
      rw [op_c2 (node (node (node p1044 p1044) p1045) (node (node p1044 p1044) p1046)) p1051 p1052 hm140]
      have hn158 := ref4 v1 p1051
      have hn159 := ref5 v1 p1051
      have hn160 := ref6 v1 p1051
      rw [op_free hn158 hn159 hn160]
      have hn161 := ref36 v1 p1044 p1045 p1046 p1051 p1052
      have hn162 := ref37 v1 p1044 p1045 p1046 p1051 p1052
      have hn163 := ref38 v1 p1044 p1045 p1046 p1051 p1052
      rw [op_free hn161 hn162 hn163]
      have hn164 := ref39 v1 p1044 p1045 p1046 p1051 p1052
      have hn165 := ref40 v1 p1044 p1045 p1046 p1051 p1052
      rw [op_c3 v1 (node (node (node p1044 p1044) p1045) (node (node p1044 p1044) p1046)) p1051 (node p1051 p1052) hn164 hn165]
    by_cases hm166 : c3 v0 (node (node (node p1044 p1044) p1045) (node (node p1044 p1044) p1046))
    · obtain ⟨p1053, p1054, p1055, p1056, ea167, eb168⟩ := c3_elim hm166
      have e169 := (ea167).symm
      subst e169
      have e170 := eb168
      subst e170
      rw [op_c3 (node (node (node p1044 p1044) p1045) (node (node p1044 p1044) p1046)) p1054 p1055 p1056 hm140 hm153]
      have hn171 := ref17 v1 p1054 p1055 p1056
      have hn172 := ref18 v1 p1054 p1055 p1056
      have hn173 := ref19 v1 p1054 p1055 p1056
      rw [op_free hn171 hn172 hn173]
      have hn174 := ref41 v1 p1044 p1045 p1046 p1054 p1055 p1056
      have hn175 := ref42 v1 p1044 p1045 p1046 p1054 p1055 p1056
      have hn176 := ref43 v1 p1044 p1045 p1046 p1054 p1055 p1056
      rw [op_free hn174 hn175 hn176]
      have hn177 := ref44 v1 p1044 p1045 p1046 p1054 p1055 p1056
      have hn178 := ref45 v1 p1044 p1045 p1046 p1054 p1055 p1056
      rw [op_c3 v1 (node (node (node p1044 p1044) p1045) (node (node p1044 p1044) p1046)) (node (node (node p1054 p1054) p1055) (node (node p1054 p1054) p1056)) p1055 hn177 hn178]
    rw [op_free hm140 hm153 hm166]
    have hn179 := ref46 v1 v0 p1044 p1045 p1046
    have hn180 := ref47 v1 v0 p1044 p1045 p1046
    have hn181 := ref48 v1 v0 p1044 p1045 p1046
    rw [op_free hn179 hn180 hn181]
    have hn182 := ref49 v1 v0 p1044 p1045 p1046
    have hn183 := ref50 v1 v0 p1044 p1045 p1046
    have hn184 := ref51 v1 v0 p1044 p1045 p1046
    rw [op_free hn182 hn183 hn184]
    by_cases hm185 : c1 (node (node (node v1 v1) v0) (node (node v1 v1) (node v0 (node (node (node p1044 p1044) p1045) (node (node p1044 p1044) p1046))))) v1
    · obtain ⟨p1057, p1058, p1059, ea186, eb187⟩ := c1_elim hm185
      have e188 := Tr.node.inj ea186
      have e189 := Tr.node.inj e188.1
      have e190 := Tr.node.inj e189.1
      have e191 := e190.1
      subst e191
      have e192 := e189.2
      subst e192
      have e193 := Tr.node.inj e188.2
      have e194 := Tr.node.inj e193.2
      have e195 := Tr.node.inj e194.2
      have e196 := e195.1
      subst e196
      have e197 := e195.2
      subst e197
      rw [op_c1 v1 (node (node p1044 p1044) p1046) (node (node p1044 p1044) p1045)]
    rw [op_c2 v1 v0 (node (node (node p1044 p1044) p1045) (node (node p1044 p1044) p1046)) hm185]
  rw [op_free hm13 hm74 hm135]
  have hn198 := ref52 v0 v2
  have hn199 := ref53 v0 v2
  have hn200 := ref54 v0 v2
  rw [op_free hn198 hn199 hn200]
  have hn201 := ref55 v1 v0 v2
  have hn202 := ref56 v1 v0 v2
  have hn203 := ref57 v1 v0 v2
  rw [op_free hn201 hn202 hn203]
  have hn204 := ref58 v1 v0 v2
  have hn205 := ref59 v1 v0 v2
  have hn206 := ref60 v1 v0 v2
  rw [op_free hn204 hn205 hn206]
  rw [op_c1 v1 v0 v2]

abbrev M : Type := {t : Tr // NF t}
def mop (a b : M) : M := ⟨op a.1 b.1, op_nf a.2 b.2⟩
theorem law_M (v0 v1 v2 : M) : v0 = (mop (mop (mop (mop v1 v1) v0) (mop (mop v1 v1) (mop v0 (mop v2 v0)))) v1) :=
  Subtype.ext (law v0.1 v1.1 v2.1 v0.2 v1.2 v2.2)

/-- the model: an infinite magma (a copy of Nat inside) in which  x = (((y*y)*x)*((y*y)*(x*(z*x))))*y  holds -/
theorem model : ∃ (M : Type) (f : M → M → M) (e : Nat → M), (∀ i j : Nat, e i = e j → i = j) ∧
    ∀ (v0 v1 v2 : M), v0 = (f (f (f (f v1 v1) v0) (f (f v1 v1) (f v0 (f v2 v0)))) v1) :=
  ⟨M, mop, fun i => ⟨leaf i, trivial⟩, fun i j h => Tr.leaf.inj (congrArg Subtype.val h), law_M⟩

end MDLab.TM10.Afe59356ec2

#print axioms MDLab.TM10.Afe59356ec2.model
