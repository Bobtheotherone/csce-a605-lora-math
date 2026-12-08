/-!
# A term model for  x = y*((((z*w)*w)*x)*(y*(x*(y*y))))  (4 rules; mode nf; the law itself)

Written by p8/leanmodel10.py from an exact completion (p8/kb9.py).  Carrier: the binary trees in normal form (no subterm is an instance of a left side);
product: the first rule whose left side the pair matches, else the node.  Core Lean 4, no imports.
-/

set_option linter.unusedVariables false

namespace MDLab.TM10.A49d382b28d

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

/-- rule 1:  X0 * (node (node (node (node X1 X2) X2) X3) (node X0 (node X3 (node X0 X0))))  ->  X3 -/
def c1 (a b : Tr) : Prop := b = (node (node (node (node (l (l (l (l b)))) (r (l (l (l b))))) (r (l (l (l b))))) (r (l b))) (node a (node (r (l b)) (node a a))))

instance (a b : Tr) : Decidable (c1 a b) := by unfold c1; exact inferInstance

theorem c1_elim {a b : Tr} (h : c1 a b) : ∃ X0 X1 X2 X3, a = X0 ∧ b = (node (node (node (node X1 X2) X2) X3) (node X0 (node X3 (node X0 X0)))) :=
  ⟨a, (l (l (l (l b)))), (r (l (l (l b)))), (r (l b)), rfl, h⟩

theorem c1_intro (X0 X1 X2 X3 : Tr) : c1 X0 (node (node (node (node X1 X2) X2) X3) (node X0 (node X3 (node X0 X0)))) := by
  simp [c1, l, r]

/-- rule 2:  X0 * (node X1 (node X0 (node (node X2 (node X3 (node X1 (node X3 X3)))) (node X0 X0))))  ->  (node X2 (node X3 (node X1 (node X3 X3)))) -/
def c2 (a b : Tr) : Prop := b = (node (l b) (node a (node (node (l (l (r (r b)))) (node (l (r (l (r (r b))))) (node (l b) (node (l (r (l (r (r b))))) (l (r (l (r (r b))))))))) (node a a))))

instance (a b : Tr) : Decidable (c2 a b) := by unfold c2; exact inferInstance

theorem c2_elim {a b : Tr} (h : c2 a b) : ∃ X0 X1 X2 X3, a = X0 ∧ b = (node X1 (node X0 (node (node X2 (node X3 (node X1 (node X3 X3)))) (node X0 X0)))) :=
  ⟨a, (l b), (l (l (r (r b)))), (l (r (l (r (r b))))), rfl, h⟩

theorem c2_intro (X0 X1 X2 X3 : Tr) : c2 X0 (node X1 (node X0 (node (node X2 (node X3 (node X1 (node X3 X3)))) (node X0 X0)))) := by
  simp [c2, l, r]

/-- rule 3:  X0 * (node (node (node X1 (node (node (node (node X2 X3) X3) X1) (node X4 (node X1 (node X4 X4))))) X5) (node X0 (node X5 (node X0 X0))))  ->  X5 -/
def c3 (a b : Tr) : Prop := b = (node (node (node (l (l (l b))) (node (node (node (node (l (l (l (l (r (l (l b))))))) (r (l (l (l (r (l (l b)))))))) (r (l (l (l (r (l (l b)))))))) (l (l (l b)))) (node (l (r (r (l (l b))))) (node (l (l (l b))) (node (l (r (r (l (l b))))) (l (r (r (l (l b)))))))))) (r (l b))) (node a (node (r (l b)) (node a a))))

instance (a b : Tr) : Decidable (c3 a b) := by unfold c3; exact inferInstance

theorem c3_elim {a b : Tr} (h : c3 a b) : ∃ X0 X1 X2 X3 X4 X5, a = X0 ∧ b = (node (node (node X1 (node (node (node (node X2 X3) X3) X1) (node X4 (node X1 (node X4 X4))))) X5) (node X0 (node X5 (node X0 X0)))) :=
  ⟨a, (l (l (l b))), (l (l (l (l (r (l (l b))))))), (r (l (l (l (r (l (l b))))))), (l (r (r (l (l b))))), (r (l b)), rfl, h⟩

theorem c3_intro (X0 X1 X2 X3 X4 X5 : Tr) : c3 X0 (node (node (node X1 (node (node (node (node X2 X3) X3) X1) (node X4 (node X1 (node X4 X4))))) X5) (node X0 (node X5 (node X0 X0)))) := by
  simp [c3, l, r]

/-- rule 4:  X0 * (node (node X1 X2) (node X0 (node X2 (node X0 X0))))  ->  X2 -/
def c4 (a b : Tr) : Prop := b = (node (node (l (l b)) (r (l b))) (node a (node (r (l b)) (node a a))))

instance (a b : Tr) : Decidable (c4 a b) := by unfold c4; exact inferInstance

theorem c4_elim {a b : Tr} (h : c4 a b) : ∃ X0 X1 X2, a = X0 ∧ b = (node (node X1 X2) (node X0 (node X2 (node X0 X0)))) :=
  ⟨a, (l (l b)), (r (l b)), rfl, h⟩

theorem c4_intro (X0 X1 X2 : Tr) : c4 X0 (node (node X1 X2) (node X0 (node X2 (node X0 X0)))) := by
  simp [c4, l, r]

def op (a b : Tr) : Tr := if c1 a b then (r (l b)) else if c2 a b then (node (l (l (r (r b)))) (node (l (r (l (r (r b))))) (node (l b) (node (l (r (l (r (r b))))) (l (r (l (r (r b))))))))) else if c3 a b then (r (l b)) else if c4 a b then (r (l b)) else node a b

theorem op_free {a b : Tr} (h1 : ¬ c1 a b) (h2 : ¬ c2 a b) (h3 : ¬ c3 a b) (h4 : ¬ c4 a b) : op a b = node a b := by
  rw [op, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4]

theorem op_c1 (X0 X1 X2 X3 : Tr)  : op X0 (node (node (node (node X1 X2) X2) X3) (node X0 (node X3 (node X0 X0)))) = X3 := by
  rw [op, if_pos (c1_intro X0 X1 X2 X3)] <;> rfl

theorem op_c2 (X0 X1 X2 X3 : Tr) (h1 : ¬ c1 X0 (node X1 (node X0 (node (node X2 (node X3 (node X1 (node X3 X3)))) (node X0 X0))))) : op X0 (node X1 (node X0 (node (node X2 (node X3 (node X1 (node X3 X3)))) (node X0 X0)))) = (node X2 (node X3 (node X1 (node X3 X3)))) := by
  rw [op, ite_eq_right h1, if_pos (c2_intro X0 X1 X2 X3)] <;> rfl

theorem op_c3 (X0 X1 X2 X3 X4 X5 : Tr) (h1 : ¬ c1 X0 (node (node (node X1 (node (node (node (node X2 X3) X3) X1) (node X4 (node X1 (node X4 X4))))) X5) (node X0 (node X5 (node X0 X0))))) (h2 : ¬ c2 X0 (node (node (node X1 (node (node (node (node X2 X3) X3) X1) (node X4 (node X1 (node X4 X4))))) X5) (node X0 (node X5 (node X0 X0))))) : op X0 (node (node (node X1 (node (node (node (node X2 X3) X3) X1) (node X4 (node X1 (node X4 X4))))) X5) (node X0 (node X5 (node X0 X0)))) = X5 := by
  rw [op, ite_eq_right h1, ite_eq_right h2, if_pos (c3_intro X0 X1 X2 X3 X4 X5)] <;> rfl

theorem op_c4 (X0 X1 X2 : Tr) (h1 : ¬ c1 X0 (node (node X1 X2) (node X0 (node X2 (node X0 X0))))) (h2 : ¬ c2 X0 (node (node X1 X2) (node X0 (node X2 (node X0 X0))))) (h3 : ¬ c3 X0 (node (node X1 X2) (node X0 (node X2 (node X0 X0))))) : op X0 (node (node X1 X2) (node X0 (node X2 (node X0 X0)))) = X2 := by
  rw [op, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, if_pos (c4_intro X0 X1 X2)] <;> rfl

/-- normal form: no subterm is an instance of a left side -/
def NF : Tr → Prop
  | leaf _ => True
  | node a b => NF a ∧ NF b ∧ ¬ c1 a b ∧ ¬ c2 a b ∧ ¬ c3 a b ∧ ¬ c4 a b

theorem nf_l {a b : Tr} (h : NF (node a b)) : NF a := h.1

theorem nf_r {a b : Tr} (h : NF (node a b)) : NF b := h.2.1

theorem nf_c1 {a b : Tr} (h : NF (node a b)) : ¬ c1 a b := h.2.2.1

theorem nf_c2 {a b : Tr} (h : NF (node a b)) : ¬ c2 a b := h.2.2.2.1

theorem nf_c3 {a b : Tr} (h : NF (node a b)) : ¬ c3 a b := h.2.2.2.2.1

theorem nf_c4 {a b : Tr} (h : NF (node a b)) : ¬ c4 a b := h.2.2.2.2.2

theorem nf_mk {a b : Tr} (ha : NF a) (hb : NF b) (h1 : ¬ c1 a b) (h2 : ¬ c2 a b) (h3 : ¬ c3 a b) (h4 : ¬ c4 a b) : NF (node a b) := by
  unfold NF; exact ⟨ha, hb, h1, h2, h3, h4⟩

attribute [irreducible] op c1 c2 c3 c4

theorem ref1 (v0 : Tr) : ¬ c1 v0 v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  exact absurd (congrArg sz eb) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref2 (v0 : Tr) : ¬ c2 v0 v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  exact absurd (congrArg sz eb) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref3 (v0 : Tr) : ¬ c3 v0 v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c3_elim h
  have e1 := ea
  subst e1
  exact absurd (congrArg sz eb) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref4 (v0 : Tr) : ¬ c4 v0 v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  exact absurd (congrArg sz eb) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref5 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node (node (node (node v0 v1) v1) v2) (node v3 (node v2 (node v3 v3)))) (node v4 v4) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := (e6.1).symm
  subst e7
  have e8 := (e6.2).symm
  subst e8
  exact absurd (congrArg sz e5.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref6 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node (node (node (node v0 v1) v1) v2) (node v3 (node v2 (node v3 v3)))) (node v4 v4) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  exact absurd (congrArg sz e2.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tr (Psub.tr (Psub.l _ _)))))))

theorem ref7 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node (node (node (node v0 v1) v1) v2) (node v3 (node v2 (node v3 v3)))) (node v4 v4) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c3_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := (e5.1).symm
  subst e6
  have e7 := Tr.node.inj e5.2
  have e8 := e7.1
  subst e8
  have e9 := Tr.node.inj e7.2
  have e10 := (e9.1).symm
  subst e10
  have e11 := Tr.node.inj e9.2
  have e12 := Tr.node.inj e11.1
  have e13 := Tr.node.inj e12.1
  have e14 := Tr.node.inj e13.1
  have e15 := e14.1
  subst e15
  have e16 := e14.2
  subst e16
  exact absurd (congrArg sz e12.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.r _ _)))

theorem ref8 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node (node (node (node v0 v1) v1) v2) (node v3 (node v2 (node v3 v3)))) (node v4 v4) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := (e4.1).symm
  subst e5
  exact absurd (congrArg sz e4.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref9 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 v0 (node (node (node (node (node v1 v2) v2) v3) (node v4 (node v3 (node v4 v4)))) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  have e7 := e5.2
  subst e7
  have e8 := (e4.2).symm
  subst e8
  have e9 := e3.2
  subst e9
  have e10 := Tr.node.inj e2.2
  exact absurd (congrArg sz e10.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref10 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 v0 (node (node (node (node (node v1 v2) v2) v3) (node v4 (node v3 (node v4 v4)))) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref11 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 v0 (node (node (node (node (node v1 v2) v2) v3) (node v4 (node v3 (node v4 v4)))) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c3_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := e4.1
  subst e5
  have e6 := (e4.2).symm
  subst e6
  have e7 := e3.2
  subst e7
  have e8 := Tr.node.inj e2.2
  exact absurd (congrArg sz e8.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref12 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 v0 (node (node (node (node (node v1 v2) v2) v3) (node v4 (node v3 (node v4 v4)))) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := e3.1
  subst e4
  have e5 := e3.2
  subst e5
  have e6 := Tr.node.inj e2.2
  exact absurd (congrArg sz e6.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref13 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 v0 (node v1 (node (node (node (node (node v2 v3) v3) v0) (node v4 (node v0 (node v4 v4)))) (node v1 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref14 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 v0 (node v1 (node (node (node (node (node v2 v3) v3) v0) (node v4 (node v0 (node v4 v4)))) (node v1 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref15 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 v0 (node v1 (node (node (node (node (node v2 v3) v3) v0) (node v4 (node v0 (node v4 v4)))) (node v1 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c3_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref16 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 v0 (node v1 (node (node (node (node (node v2 v3) v3) v0) (node v4 (node v0 (node v4 v4)))) (node v1 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref17 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 v0 (node v1 (node v0 (node (node (node (node (node v2 v3) v3) v1) (node v4 (node v1 (node v4 v4)))) (node v0 v0)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.2
  exact absurd (congrArg sz e5.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.r _ _)))))

theorem ref18 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node v0 (node v1 (node (node v2 (node v3 (node v0 (node v3 v3)))) (node v1 v1)))) (node v4 v4) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  exact absurd (congrArg sz e5.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tr (Psub.tr (Psub.tl (Psub.r _ _))))))))

theorem ref19 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node v0 (node v1 (node (node v2 (node v3 (node v0 (node v3 v3)))) (node v1 v1)))) (node v4 v4) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  exact absurd (congrArg sz e2.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tr (Psub.tr (Psub.l _ _)))))))

theorem ref20 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node v0 (node v1 (node (node v2 (node v3 (node v0 (node v3 v3)))) (node v1 v1)))) (node v4 v4) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c3_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := (e5.1).symm
  subst e6
  have e7 := Tr.node.inj e5.2
  have e8 := e7.1
  subst e8
  have e9 := Tr.node.inj e7.2
  have e10 := (e9.1).symm
  subst e10
  have e11 := Tr.node.inj e9.2
  exact absurd (congrArg sz e11.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.r _ _)))

theorem ref21 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node v0 (node v1 (node (node v2 (node v3 (node v0 (node v3 v3)))) (node v1 v1)))) (node v4 v4) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := (e4.1).symm
  subst e5
  exact absurd (congrArg sz e4.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref22 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 v0 (node (node v1 (node v2 (node (node v3 (node v4 (node v1 (node v4 v4)))) (node v2 v2)))) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := (e3.1).symm
  subst e4
  have e5 := e3.2
  subst e5
  have e6 := Tr.node.inj e2.2
  exact absurd (congrArg sz e6.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref23 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 v0 (node (node v1 (node v2 (node (node v3 (node v4 (node v1 (node v4 v4)))) (node v2 v2)))) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref24 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 v0 (node (node v1 (node v2 (node (node v3 (node v4 (node v1 (node v4 v4)))) (node v2 v2)))) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c3_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := (e3.1).symm
  subst e4
  have e5 := e3.2
  subst e5
  have e6 := Tr.node.inj e2.2
  exact absurd (congrArg sz e6.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref25 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 v0 (node (node v1 (node v2 (node (node v3 (node v4 (node v1 (node v4 v4)))) (node v2 v2)))) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := e3.1
  subst e4
  have e5 := e3.2
  subst e5
  have e6 := Tr.node.inj e2.2
  exact absurd (congrArg sz e6.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref26 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node v0 (node v1 (node v2 (node v1 v1)))) (node v3 (node (node v2 (node v4 (node (node v0 (node v1 (node v2 (node v1 v1)))) (node v4 v4)))) (node v3 v3))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := (e5.1).symm
  subst e6
  have e7 := Tr.node.inj e5.2
  have e8 := (e7.1).symm
  subst e8
  have e9 := Tr.node.inj e7.2
  exact absurd (congrArg sz e9.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref27 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node v0 (node v1 (node v2 (node v1 v1)))) (node v3 (node (node v2 (node v4 (node (node v0 (node v1 (node v2 (node v1 v1)))) (node v4 v4)))) (node v3 v3))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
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
  have e8 := (e7.1).symm
  subst e8
  have e9 := Tr.node.inj e7.2
  exact absurd (congrArg sz e9.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref28 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node v0 (node v1 (node v2 (node v1 v1)))) (node v3 (node (node v2 (node v4 (node (node v0 (node v1 (node v2 (node v1 v1)))) (node v4 v4)))) (node v3 v3))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c3_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := (e5.1).symm
  subst e6
  have e7 := Tr.node.inj e5.2
  have e8 := (e7.1).symm
  subst e8
  have e9 := Tr.node.inj e7.2
  exact absurd (congrArg sz e9.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref29 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node v0 (node v1 (node v2 (node v1 v1)))) (node v3 (node (node v2 (node v4 (node (node v0 (node v1 (node v2 (node v1 v1)))) (node v4 v4)))) (node v3 v3))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := (e5.1).symm
  subst e6
  have e7 := Tr.node.inj e5.2
  have e8 := (e7.1).symm
  subst e8
  have e9 := Tr.node.inj e7.2
  exact absurd (congrArg sz e9.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref30 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 v0 (node (node v1 (node v2 (node v3 (node v2 v2)))) (node v0 (node (node v3 (node v4 (node (node v1 (node v2 (node v3 (node v2 v2)))) (node v4 v4)))) (node v0 v0)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := (e3.1).symm
  subst e4
  have e5 := e3.2
  subst e5
  have e6 := Tr.node.inj e2.2
  have e7 := Tr.node.inj e6.2
  have e8 := Tr.node.inj e7.1
  have e9 := (e8.1).symm
  subst e9
  have e10 := Tr.node.inj e8.2
  have e11 := (e10.1).symm
  subst e11
  have e12 := Tr.node.inj e10.2
  exact absurd (congrArg sz e12.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref31 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c1 (node (node (node v0 (node (node (node (node v1 v2) v2) v0) (node v3 (node v0 (node v3 v3))))) v4) (node v5 (node v4 (node v5 v5)))) (node v6 v6) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := (e6.1).symm
  subst e7
  have e8 := (e6.2).symm
  subst e8
  exact absurd (congrArg sz e5.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref32 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c2 (node (node (node v0 (node (node (node (node v1 v2) v2) v0) (node v3 (node v0 (node v3 v3))))) v4) (node v5 (node v4 (node v5 v5)))) (node v6 v6) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  exact absurd (congrArg sz e2.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tr (Psub.tr (Psub.l _ _)))))))

theorem ref33 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c3 (node (node (node v0 (node (node (node (node v1 v2) v2) v0) (node v3 (node v0 (node v3 v3))))) v4) (node v5 (node v4 (node v5 v5)))) (node v6 v6) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c3_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := (e5.1).symm
  subst e6
  have e7 := Tr.node.inj e5.2
  have e8 := e7.1
  subst e8
  have e9 := Tr.node.inj e7.2
  have e10 := (e9.1).symm
  subst e10
  have e11 := Tr.node.inj e9.2
  have e12 := Tr.node.inj e11.1
  have e13 := Tr.node.inj e12.1
  have e14 := (e13.1).symm
  subst e14
  exact absurd (congrArg sz e13.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.r _ _)))))

theorem ref34 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c4 (node (node (node v0 (node (node (node (node v1 v2) v2) v0) (node v3 (node v0 (node v3 v3))))) v4) (node v5 (node v4 (node v5 v5)))) (node v6 v6) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := (e4.1).symm
  subst e5
  exact absurd (congrArg sz e4.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref35 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c1 v0 (node (node (node (node v1 (node (node (node (node v2 v3) v3) v1) (node v4 (node v1 (node v4 v4))))) v5) (node v6 (node v5 (node v6 v6)))) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  have e7 := e5.2
  subst e7
  have e8 := (e4.2).symm
  subst e8
  have e9 := e3.2
  subst e9
  have e10 := Tr.node.inj e2.2
  exact absurd (congrArg sz e10.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref36 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c2 v0 (node (node (node (node v1 (node (node (node (node v2 v3) v3) v1) (node v4 (node v1 (node v4 v4))))) v5) (node v6 (node v5 (node v6 v6)))) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref37 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c3 v0 (node (node (node (node v1 (node (node (node (node v2 v3) v3) v1) (node v4 (node v1 (node v4 v4))))) v5) (node v6 (node v5 (node v6 v6)))) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c3_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := e4.1
  subst e5
  have e6 := (e4.2).symm
  subst e6
  have e7 := e3.2
  subst e7
  have e8 := Tr.node.inj e2.2
  exact absurd (congrArg sz e8.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref38 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c4 v0 (node (node (node (node v1 (node (node (node (node v2 v3) v3) v1) (node v4 (node v1 (node v4 v4))))) v5) (node v6 (node v5 (node v6 v6)))) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := e3.1
  subst e4
  have e5 := e3.2
  subst e5
  have e6 := Tr.node.inj e2.2
  exact absurd (congrArg sz e6.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref39 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c1 v0 (node v1 (node (node (node (node v2 (node (node (node (node v3 v4) v4) v2) (node v5 (node v2 (node v5 v5))))) v0) (node v6 (node v0 (node v6 v6)))) (node v1 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref40 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c2 v0 (node v1 (node (node (node (node v2 (node (node (node (node v3 v4) v4) v2) (node v5 (node v2 (node v5 v5))))) v0) (node v6 (node v0 (node v6 v6)))) (node v1 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref41 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c3 v0 (node v1 (node (node (node (node v2 (node (node (node (node v3 v4) v4) v2) (node v5 (node v2 (node v5 v5))))) v0) (node v6 (node v0 (node v6 v6)))) (node v1 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c3_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref42 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c4 v0 (node v1 (node (node (node (node v2 (node (node (node (node v3 v4) v4) v2) (node v5 (node v2 (node v5 v5))))) v0) (node v6 (node v0 (node v6 v6)))) (node v1 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref43 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c1 v0 (node v1 (node v0 (node (node (node (node v2 (node (node (node (node v3 v4) v4) v2) (node v5 (node v2 (node v5 v5))))) v1) (node v6 (node v1 (node v6 v6)))) (node v0 v0)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.2
  exact absurd (congrArg sz e5.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.r _ _)))))

theorem ref44 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node v0 v1) (node v2 (node v1 (node v2 v2)))) (node v3 v3) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := (e6.1).symm
  subst e7
  have e8 := (e6.2).symm
  subst e8
  exact absurd (congrArg sz e5.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref45 (v0 v1 v2 v3 : Tr) : ¬ c2 (node (node v0 v1) (node v2 (node v1 (node v2 v2)))) (node v3 v3) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  exact absurd (congrArg sz e2.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tr (Psub.tr (Psub.l _ _)))))))

theorem ref46 (v0 v1 v2 v3 : Tr) : ¬ c3 (node (node v0 v1) (node v2 (node v1 (node v2 v2)))) (node v3 v3) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c3_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := (e5.1).symm
  subst e6
  have e7 := Tr.node.inj e5.2
  have e8 := e7.1
  subst e8
  have e9 := Tr.node.inj e7.2
  have e10 := (e9.1).symm
  subst e10
  have e11 := Tr.node.inj e9.2
  have e12 := Tr.node.inj e11.1
  have e13 := (e12.1).symm
  subst e13
  exact absurd (congrArg sz e12.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.r _ _)))

theorem ref47 (v0 v1 v2 v3 : Tr) : ¬ c4 (node (node v0 v1) (node v2 (node v1 (node v2 v2)))) (node v3 v3) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := (e4.1).symm
  subst e5
  exact absurd (congrArg sz e4.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref48 (v0 v1 v2 v3 : Tr) : ¬ c1 v0 (node (node (node v1 v2) (node v3 (node v2 (node v3 v3)))) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := (e4.1).symm
  subst e5
  have e6 := e4.2
  subst e6
  have e7 := e3.2
  subst e7
  have e8 := Tr.node.inj e2.2
  exact absurd (congrArg sz e8.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref49 (v0 v1 v2 v3 : Tr) : ¬ c2 v0 (node (node (node v1 v2) (node v3 (node v2 (node v3 v3)))) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref50 (v0 v1 v2 v3 : Tr) : ¬ c3 v0 (node (node (node v1 v2) (node v3 (node v2 (node v3 v3)))) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c3_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := e4.1
  subst e5
  have e6 := (e4.2).symm
  subst e6
  have e7 := e3.2
  subst e7
  have e8 := Tr.node.inj e2.2
  exact absurd (congrArg sz e8.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref51 (v0 v1 v2 v3 : Tr) : ¬ c4 v0 (node (node (node v1 v2) (node v3 (node v2 (node v3 v3)))) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := e3.1
  subst e4
  have e5 := e3.2
  subst e5
  have e6 := Tr.node.inj e2.2
  exact absurd (congrArg sz e6.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref52 (v0 v1 v2 v3 : Tr) : ¬ c1 v0 (node v1 (node (node (node v2 v0) (node v3 (node v0 (node v3 v3)))) (node v1 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref53 (v0 v1 v2 v3 : Tr) : ¬ c2 v0 (node v1 (node (node (node v2 v0) (node v3 (node v0 (node v3 v3)))) (node v1 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref54 (v0 v1 v2 v3 : Tr) : ¬ c3 v0 (node v1 (node (node (node v2 v0) (node v3 (node v0 (node v3 v3)))) (node v1 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c3_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref55 (v0 v1 v2 v3 : Tr) : ¬ c4 v0 (node v1 (node (node (node v2 v0) (node v3 (node v0 (node v3 v3)))) (node v1 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref56 (v0 v1 v2 v3 : Tr) : ¬ c1 v0 (node v1 (node v0 (node (node (node v2 v1) (node v3 (node v1 (node v3 v3)))) (node v0 v0)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.2
  exact absurd (congrArg sz e5.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.r _ _)))))

theorem ref57 (v0 v1 : Tr) : ¬ c1 v0 (node v1 v1) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := e4.1
  subst e5
  exact absurd (congrArg sz e4.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref58 (v0 v1 : Tr) : ¬ c2 v0 (node v1 v1) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  exact absurd (congrArg sz e2.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tr (Psub.tr (Psub.l _ _)))))))

theorem ref59 (v0 v1 : Tr) : ¬ c3 v0 (node v1 v1) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c3_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := e4.1
  subst e5
  exact absurd (congrArg sz e4.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref60 (v0 v1 : Tr) : ¬ c4 v0 (node v1 v1) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := (e4.1).symm
  subst e5
  exact absurd (congrArg sz e4.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref61 (v0 v1 : Tr) : ¬ c1 v0 (node v1 (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref62 (v0 v1 : Tr) : ¬ c2 v0 (node v1 (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref63 (v0 v1 : Tr) : ¬ c3 v0 (node v1 (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c3_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref64 (v0 v1 : Tr) : ¬ c4 v0 (node v1 (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref65 (v0 v1 v2 : Tr) : ¬ c1 (node v0 v1) (node v2 (node v1 (node v2 v2))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.r _ _)))

theorem ref66 (v0 v1 v2 : Tr) : ¬ c2 (node v0 v1) (node v2 (node v1 (node v2 v2))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.r _ _)))

theorem ref67 (v0 v1 v2 : Tr) : ¬ c3 (node v0 v1) (node v2 (node v1 (node v2 v2))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c3_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.r _ _)))

theorem ref68 (v0 v1 v2 : Tr) : ¬ c4 (node v0 v1) (node v2 (node v1 (node v2 v2))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.r _ _)))

theorem ref69 (v0 v1 v2 : Tr) : ¬ c2 v0 (node (node v1 v2) (node v0 (node v2 (node v0 v0)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.2
  exact absurd (congrArg sz e5.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.tl (Psub.r _ _))))))

theorem ref70 (v0 v1 v2 v3 : Tr) : ¬ c2 v0 (node (node (node (node v1 v2) v2) v0) (node v3 (node v0 (node v3 v3)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := (e4.1).symm
  subst e5
  have e6 := Tr.node.inj e4.2
  exact absurd (congrArg sz e6.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.tl (Psub.r _ _))))))

theorem ref71 (v0 v1 v2 v3 : Tr) : ¬ c3 v0 (node (node (node (node v1 v2) v2) v0) (node v3 (node v0 (node v3 v3)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c3_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := e4.1
  subst e5
  exact absurd (congrArg sz e4.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.r _ _)))))

theorem ref72 (v0 v1 v2 v3 : Tr) (hn : ¬ c1 v0 (node (node (node (node v1 v2) v2) v0) (node v3 (node v0 (node v3 v3))))) : ¬ c4 v0 (node (node (node (node v1 v2) v2) v0) (node v3 (node v0 (node v3 v3)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := e3.1
  subst e4
  have e5 := e3.2
  subst e5
  have e6 := Tr.node.inj e2.2
  have e7 := (e6.1).symm
  subst e7
  exact hn (c1_intro v0 v1 v2 v0)

theorem ref73 (v0 v1 v2 v3 v4 v5 v6 v7 : Tr) : ¬ c1 (node (node (node (node v0 v1) v1) v2) (node (node v3 (node (node (node (node v4 v5) v5) v3) (node v6 (node v3 (node v6 v6))))) (node v2 (node (node v3 (node (node (node (node v4 v5) v5) v3) (node v6 (node v3 (node v6 v6))))) (node v3 (node (node (node (node v4 v5) v5) v3) (node v6 (node v3 (node v6 v6))))))))) (node v7 v7) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := (e6.1).symm
  subst e7
  have e8 := (e6.2).symm
  subst e8
  exact absurd (congrArg sz e5.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref74 (v0 v1 v2 v3 v4 v5 v6 v7 : Tr) : ¬ c2 (node (node (node (node v0 v1) v1) v2) (node (node v3 (node (node (node (node v4 v5) v5) v3) (node v6 (node v3 (node v6 v6))))) (node v2 (node (node v3 (node (node (node (node v4 v5) v5) v3) (node v6 (node v3 (node v6 v6))))) (node v3 (node (node (node (node v4 v5) v5) v3) (node v6 (node v3 (node v6 v6))))))))) (node v7 v7) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  exact absurd (congrArg sz e2.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tr (Psub.tr (Psub.l _ _)))))))

theorem ref75 (v0 v1 v2 v3 v4 v5 v6 v7 : Tr) : ¬ c3 (node (node (node (node v0 v1) v1) v2) (node (node v3 (node (node (node (node v4 v5) v5) v3) (node v6 (node v3 (node v6 v6))))) (node v2 (node (node v3 (node (node (node (node v4 v5) v5) v3) (node v6 (node v3 (node v6 v6))))) (node v3 (node (node (node (node v4 v5) v5) v3) (node v6 (node v3 (node v6 v6))))))))) (node v7 v7) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c3_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := (e5.1).symm
  subst e6
  have e7 := Tr.node.inj e5.2
  have e8 := Tr.node.inj e7.1
  have e9 := e8.1
  subst e9
  have e10 := Tr.node.inj e8.2
  have e11 := Tr.node.inj e10.1
  have e12 := Tr.node.inj e11.1
  have e13 := (e12.1).symm
  subst e13
  have e14 := e12.2
  subst e14
  have e15 := (e11.2).symm
  subst e15
  have e16 := (e10.2).symm
  subst e16
  have e17 := Tr.node.inj e7.2
  have e18 := (e17.1).symm
  subst e18
  have e19 := Tr.node.inj e17.2
  have e20 := Tr.node.inj e19.1
  have e21 := Tr.node.inj e20.1
  have e22 := Tr.node.inj e21.1
  exact absurd (congrArg sz e22.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.l _ _)))))

theorem ref76 (v0 v1 v2 v3 v4 v5 v6 v7 : Tr) : ¬ c4 (node (node (node (node v0 v1) v1) v2) (node (node v3 (node (node (node (node v4 v5) v5) v3) (node v6 (node v3 (node v6 v6))))) (node v2 (node (node v3 (node (node (node (node v4 v5) v5) v3) (node v6 (node v3 (node v6 v6))))) (node v3 (node (node (node (node v4 v5) v5) v3) (node v6 (node v3 (node v6 v6))))))))) (node v7 v7) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := (e4.1).symm
  subst e5
  exact absurd (congrArg sz e4.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref77 (v0 v1 v2 v3 v4 v5 v6 v7 : Tr) : ¬ c1 v0 (node (node (node (node (node v1 v2) v2) v3) (node (node v4 (node (node (node (node v5 v6) v6) v4) (node v7 (node v4 (node v7 v7))))) (node v3 (node (node v4 (node (node (node (node v5 v6) v6) v4) (node v7 (node v4 (node v7 v7))))) (node v4 (node (node (node (node v5 v6) v6) v4) (node v7 (node v4 (node v7 v7))))))))) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  have e7 := e5.2
  subst e7
  have e8 := (e4.2).symm
  subst e8
  have e9 := e3.2
  subst e9
  have e10 := Tr.node.inj e2.2
  exact absurd (congrArg sz e10.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref78 (v0 v1 v2 v3 v4 v5 v6 v7 : Tr) : ¬ c2 v0 (node (node (node (node (node v1 v2) v2) v3) (node (node v4 (node (node (node (node v5 v6) v6) v4) (node v7 (node v4 (node v7 v7))))) (node v3 (node (node v4 (node (node (node (node v5 v6) v6) v4) (node v7 (node v4 (node v7 v7))))) (node v4 (node (node (node (node v5 v6) v6) v4) (node v7 (node v4 (node v7 v7))))))))) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref79 (v0 v1 v2 v3 v4 v5 v6 v7 : Tr) : ¬ c3 v0 (node (node (node (node (node v1 v2) v2) v3) (node (node v4 (node (node (node (node v5 v6) v6) v4) (node v7 (node v4 (node v7 v7))))) (node v3 (node (node v4 (node (node (node (node v5 v6) v6) v4) (node v7 (node v4 (node v7 v7))))) (node v4 (node (node (node (node v5 v6) v6) v4) (node v7 (node v4 (node v7 v7))))))))) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c3_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := e4.1
  subst e5
  have e6 := (e4.2).symm
  subst e6
  have e7 := e3.2
  subst e7
  have e8 := Tr.node.inj e2.2
  exact absurd (congrArg sz e8.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref80 (v0 v1 v2 v3 v4 v5 v6 v7 : Tr) : ¬ c4 v0 (node (node (node (node (node v1 v2) v2) v3) (node (node v4 (node (node (node (node v5 v6) v6) v4) (node v7 (node v4 (node v7 v7))))) (node v3 (node (node v4 (node (node (node (node v5 v6) v6) v4) (node v7 (node v4 (node v7 v7))))) (node v4 (node (node (node (node v5 v6) v6) v4) (node v7 (node v4 (node v7 v7))))))))) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := e3.1
  subst e4
  have e5 := e3.2
  subst e5
  have e6 := Tr.node.inj e2.2
  exact absurd (congrArg sz e6.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref81 (v0 v1 v2 v3 v4 v5 v6 v7 : Tr) : ¬ c1 v0 (node v1 (node (node (node (node (node v2 v3) v3) v0) (node (node v4 (node (node (node (node v5 v6) v6) v4) (node v7 (node v4 (node v7 v7))))) (node v0 (node (node v4 (node (node (node (node v5 v6) v6) v4) (node v7 (node v4 (node v7 v7))))) (node v4 (node (node (node (node v5 v6) v6) v4) (node v7 (node v4 (node v7 v7))))))))) (node v1 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref82 (v0 v1 v2 v3 v4 v5 v6 v7 : Tr) : ¬ c2 v0 (node v1 (node (node (node (node (node v2 v3) v3) v0) (node (node v4 (node (node (node (node v5 v6) v6) v4) (node v7 (node v4 (node v7 v7))))) (node v0 (node (node v4 (node (node (node (node v5 v6) v6) v4) (node v7 (node v4 (node v7 v7))))) (node v4 (node (node (node (node v5 v6) v6) v4) (node v7 (node v4 (node v7 v7))))))))) (node v1 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref83 (v0 v1 v2 v3 v4 v5 v6 v7 : Tr) : ¬ c3 v0 (node v1 (node (node (node (node (node v2 v3) v3) v0) (node (node v4 (node (node (node (node v5 v6) v6) v4) (node v7 (node v4 (node v7 v7))))) (node v0 (node (node v4 (node (node (node (node v5 v6) v6) v4) (node v7 (node v4 (node v7 v7))))) (node v4 (node (node (node (node v5 v6) v6) v4) (node v7 (node v4 (node v7 v7))))))))) (node v1 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c3_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref84 (v0 v1 v2 v3 v4 v5 v6 v7 : Tr) : ¬ c4 v0 (node v1 (node (node (node (node (node v2 v3) v3) v0) (node (node v4 (node (node (node (node v5 v6) v6) v4) (node v7 (node v4 (node v7 v7))))) (node v0 (node (node v4 (node (node (node (node v5 v6) v6) v4) (node v7 (node v4 (node v7 v7))))) (node v4 (node (node (node (node v5 v6) v6) v4) (node v7 (node v4 (node v7 v7))))))))) (node v1 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref85 (v0 v1 v2 v3 v4 v5 v6 v7 : Tr) : ¬ c1 v0 (node v1 (node v0 (node (node (node (node (node v2 v3) v3) v1) (node (node v4 (node (node (node (node v5 v6) v6) v4) (node v7 (node v4 (node v7 v7))))) (node v1 (node (node v4 (node (node (node (node v5 v6) v6) v4) (node v7 (node v4 (node v7 v7))))) (node v4 (node (node (node (node v5 v6) v6) v4) (node v7 (node v4 (node v7 v7))))))))) (node v0 v0)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.2
  exact absurd (congrArg sz e5.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.r _ _)))))

theorem ref86 (v0 v1 v2 v3 v4 v5 v6 v7 : Tr) : ¬ c1 (node v0 (node (node v1 (node (node (node (node v2 v3) v3) v1) (node v4 (node v1 (node v4 v4))))) (node (node v5 (node v6 (node v0 (node v6 v6)))) (node (node v1 (node (node (node (node v2 v3) v3) v1) (node v4 (node v1 (node v4 v4))))) (node v1 (node (node (node (node v2 v3) v3) v1) (node v4 (node v1 (node v4 v4))))))))) (node v7 v7) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  exact absurd (congrArg sz e5.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tr (Psub.tr (Psub.tl (Psub.r _ _))))))))

theorem ref87 (v0 v1 v2 v3 v4 v5 v6 v7 : Tr) : ¬ c2 (node v0 (node (node v1 (node (node (node (node v2 v3) v3) v1) (node v4 (node v1 (node v4 v4))))) (node (node v5 (node v6 (node v0 (node v6 v6)))) (node (node v1 (node (node (node (node v2 v3) v3) v1) (node v4 (node v1 (node v4 v4))))) (node v1 (node (node (node (node v2 v3) v3) v1) (node v4 (node v1 (node v4 v4))))))))) (node v7 v7) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  exact absurd (congrArg sz e2.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tr (Psub.tr (Psub.l _ _)))))))

theorem ref88 (v0 v1 v2 v3 v4 v5 v6 v7 : Tr) : ¬ c3 (node v0 (node (node v1 (node (node (node (node v2 v3) v3) v1) (node v4 (node v1 (node v4 v4))))) (node (node v5 (node v6 (node v0 (node v6 v6)))) (node (node v1 (node (node (node (node v2 v3) v3) v1) (node v4 (node v1 (node v4 v4))))) (node v1 (node (node (node (node v2 v3) v3) v1) (node v4 (node v1 (node v4 v4))))))))) (node v7 v7) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c3_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := (e5.1).symm
  subst e6
  have e7 := Tr.node.inj e5.2
  have e8 := Tr.node.inj e7.1
  have e9 := e8.1
  subst e9
  have e10 := (e8.2).symm
  subst e10
  have e11 := Tr.node.inj e7.2
  have e12 := (e11.1).symm
  subst e12
  have e13 := Tr.node.inj e11.2
  have e14 := Tr.node.inj e13.1
  have e15 := Tr.node.inj e14.1
  have e16 := Tr.node.inj e15.1
  have e17 := e16.1
  subst e17
  have e18 := e16.2
  subst e18
  exact absurd (congrArg sz e15.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.r _ _)))))

theorem ref89 (v0 v1 v2 v3 v4 v5 v6 v7 : Tr) : ¬ c4 (node v0 (node (node v1 (node (node (node (node v2 v3) v3) v1) (node v4 (node v1 (node v4 v4))))) (node (node v5 (node v6 (node v0 (node v6 v6)))) (node (node v1 (node (node (node (node v2 v3) v3) v1) (node v4 (node v1 (node v4 v4))))) (node v1 (node (node (node (node v2 v3) v3) v1) (node v4 (node v1 (node v4 v4))))))))) (node v7 v7) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := (e4.1).symm
  subst e5
  exact absurd (congrArg sz e4.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref90 (v0 v1 v2 v3 v4 v5 v6 v7 : Tr) : ¬ c1 v0 (node (node v1 (node (node v2 (node (node (node (node v3 v4) v4) v2) (node v5 (node v2 (node v5 v5))))) (node (node v6 (node v7 (node v1 (node v7 v7)))) (node (node v2 (node (node (node (node v3 v4) v4) v2) (node v5 (node v2 (node v5 v5))))) (node v2 (node (node (node (node v3 v4) v4) v2) (node v5 (node v2 (node v5 v5))))))))) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := (e3.1).symm
  subst e4
  have e5 := e3.2
  subst e5
  have e6 := Tr.node.inj e2.2
  exact absurd (congrArg sz e6.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref91 (v0 v1 v2 v3 v4 v5 v6 v7 : Tr) : ¬ c2 v0 (node (node v1 (node (node v2 (node (node (node (node v3 v4) v4) v2) (node v5 (node v2 (node v5 v5))))) (node (node v6 (node v7 (node v1 (node v7 v7)))) (node (node v2 (node (node (node (node v3 v4) v4) v2) (node v5 (node v2 (node v5 v5))))) (node v2 (node (node (node (node v3 v4) v4) v2) (node v5 (node v2 (node v5 v5))))))))) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref92 (v0 v1 v2 v3 v4 v5 v6 v7 : Tr) : ¬ c3 v0 (node (node v1 (node (node v2 (node (node (node (node v3 v4) v4) v2) (node v5 (node v2 (node v5 v5))))) (node (node v6 (node v7 (node v1 (node v7 v7)))) (node (node v2 (node (node (node (node v3 v4) v4) v2) (node v5 (node v2 (node v5 v5))))) (node v2 (node (node (node (node v3 v4) v4) v2) (node v5 (node v2 (node v5 v5))))))))) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c3_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := (e3.1).symm
  subst e4
  have e5 := e3.2
  subst e5
  have e6 := Tr.node.inj e2.2
  exact absurd (congrArg sz e6.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref93 (v0 v1 v2 v3 v4 v5 v6 v7 : Tr) : ¬ c4 v0 (node (node v1 (node (node v2 (node (node (node (node v3 v4) v4) v2) (node v5 (node v2 (node v5 v5))))) (node (node v6 (node v7 (node v1 (node v7 v7)))) (node (node v2 (node (node (node (node v3 v4) v4) v2) (node v5 (node v2 (node v5 v5))))) (node v2 (node (node (node (node v3 v4) v4) v2) (node v5 (node v2 (node v5 v5))))))))) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := e3.1
  subst e4
  have e5 := e3.2
  subst e5
  have e6 := Tr.node.inj e2.2
  exact absurd (congrArg sz e6.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref94 (v0 v1 v2 v3 v4 v5 v6 v7 : Tr) : ¬ c1 (node v0 (node v1 (node v2 (node v1 v1)))) (node v3 (node (node v2 (node (node v4 (node (node (node (node v5 v6) v6) v4) (node v7 (node v4 (node v7 v7))))) (node (node v0 (node v1 (node v2 (node v1 v1)))) (node (node v4 (node (node (node (node v5 v6) v6) v4) (node v7 (node v4 (node v7 v7))))) (node v4 (node (node (node (node v5 v6) v6) v4) (node v7 (node v4 (node v7 v7))))))))) (node v3 v3))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := (e5.1).symm
  subst e6
  have e7 := Tr.node.inj e5.2
  have e8 := e7.1
  subst e8
  have e9 := Tr.node.inj e7.2
  exact absurd (congrArg sz e9.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref95 (v0 v1 v2 v3 v4 v5 v6 v7 : Tr) : ¬ c2 (node v0 (node v1 (node v2 (node v1 v1)))) (node v3 (node (node v2 (node (node v4 (node (node (node (node v5 v6) v6) v4) (node v7 (node v4 (node v7 v7))))) (node (node v0 (node v1 (node v2 (node v1 v1)))) (node (node v4 (node (node (node (node v5 v6) v6) v4) (node v7 (node v4 (node v7 v7))))) (node v4 (node (node (node (node v5 v6) v6) v4) (node v7 (node v4 (node v7 v7))))))))) (node v3 v3))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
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
  have e9 := Tr.node.inj e7.2
  exact absurd (congrArg sz e9.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref96 (v0 v1 v2 v3 v4 v5 v6 v7 : Tr) : ¬ c3 (node v0 (node v1 (node v2 (node v1 v1)))) (node v3 (node (node v2 (node (node v4 (node (node (node (node v5 v6) v6) v4) (node v7 (node v4 (node v7 v7))))) (node (node v0 (node v1 (node v2 (node v1 v1)))) (node (node v4 (node (node (node (node v5 v6) v6) v4) (node v7 (node v4 (node v7 v7))))) (node v4 (node (node (node (node v5 v6) v6) v4) (node v7 (node v4 (node v7 v7))))))))) (node v3 v3))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c3_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := (e5.1).symm
  subst e6
  have e7 := Tr.node.inj e5.2
  have e8 := e7.1
  subst e8
  have e9 := Tr.node.inj e7.2
  exact absurd (congrArg sz e9.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref97 (v0 v1 v2 v3 v4 v5 v6 v7 : Tr) : ¬ c4 (node v0 (node v1 (node v2 (node v1 v1)))) (node v3 (node (node v2 (node (node v4 (node (node (node (node v5 v6) v6) v4) (node v7 (node v4 (node v7 v7))))) (node (node v0 (node v1 (node v2 (node v1 v1)))) (node (node v4 (node (node (node (node v5 v6) v6) v4) (node v7 (node v4 (node v7 v7))))) (node v4 (node (node (node (node v5 v6) v6) v4) (node v7 (node v4 (node v7 v7))))))))) (node v3 v3))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := (e5.1).symm
  subst e6
  have e7 := Tr.node.inj e5.2
  have e8 := e7.1
  subst e8
  have e9 := Tr.node.inj e7.2
  exact absurd (congrArg sz e9.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref98 (v0 v1 v2 v3 v4 v5 v6 v7 : Tr) : ¬ c1 v0 (node (node v1 (node v2 (node v3 (node v2 v2)))) (node v0 (node (node v3 (node (node v4 (node (node (node (node v5 v6) v6) v4) (node v7 (node v4 (node v7 v7))))) (node (node v1 (node v2 (node v3 (node v2 v2)))) (node (node v4 (node (node (node (node v5 v6) v6) v4) (node v7 (node v4 (node v7 v7))))) (node v4 (node (node (node (node v5 v6) v6) v4) (node v7 (node v4 (node v7 v7))))))))) (node v0 v0)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := (e3.1).symm
  subst e4
  have e5 := e3.2
  subst e5
  have e6 := Tr.node.inj e2.2
  have e7 := Tr.node.inj e6.2
  have e8 := Tr.node.inj e7.1
  have e9 := (e8.1).symm
  subst e9
  have e10 := Tr.node.inj e8.2
  have e11 := e10.1
  subst e11
  have e12 := Tr.node.inj e10.2
  have e13 := Tr.node.inj e12.1
  have e14 := e13.1
  subst e14
  have e15 := Tr.node.inj e13.2
  have e16 := Tr.node.inj e15.1
  have e17 := Tr.node.inj e16.1
  have e18 := Tr.node.inj e17.1
  have e19 := (e18.1).symm
  subst e19
  have e20 := (e18.2).symm
  subst e20
  have e21 := Tr.node.inj e16.2
  have e22 := Tr.node.inj e21.1
  exact absurd (congrArg sz e22.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref99 (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 : Tr) : ¬ c1 (node (node (node v0 (node (node (node (node v1 v2) v2) v0) (node v3 (node v0 (node v3 v3))))) v4) (node (node v5 (node (node (node (node v6 v7) v7) v5) (node v8 (node v5 (node v8 v8))))) (node v4 (node (node v5 (node (node (node (node v6 v7) v7) v5) (node v8 (node v5 (node v8 v8))))) (node v5 (node (node (node (node v6 v7) v7) v5) (node v8 (node v5 (node v8 v8))))))))) (node v9 v9) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := (e6.1).symm
  subst e7
  have e8 := (e6.2).symm
  subst e8
  exact absurd (congrArg sz e5.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref100 (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 : Tr) : ¬ c2 (node (node (node v0 (node (node (node (node v1 v2) v2) v0) (node v3 (node v0 (node v3 v3))))) v4) (node (node v5 (node (node (node (node v6 v7) v7) v5) (node v8 (node v5 (node v8 v8))))) (node v4 (node (node v5 (node (node (node (node v6 v7) v7) v5) (node v8 (node v5 (node v8 v8))))) (node v5 (node (node (node (node v6 v7) v7) v5) (node v8 (node v5 (node v8 v8))))))))) (node v9 v9) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  exact absurd (congrArg sz e2.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tr (Psub.tr (Psub.l _ _)))))))

theorem ref101 (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 : Tr) : ¬ c3 (node (node (node v0 (node (node (node (node v1 v2) v2) v0) (node v3 (node v0 (node v3 v3))))) v4) (node (node v5 (node (node (node (node v6 v7) v7) v5) (node v8 (node v5 (node v8 v8))))) (node v4 (node (node v5 (node (node (node (node v6 v7) v7) v5) (node v8 (node v5 (node v8 v8))))) (node v5 (node (node (node (node v6 v7) v7) v5) (node v8 (node v5 (node v8 v8))))))))) (node v9 v9) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c3_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := (e5.1).symm
  subst e6
  have e7 := Tr.node.inj e5.2
  have e8 := Tr.node.inj e7.1
  have e9 := e8.1
  subst e9
  have e10 := Tr.node.inj e8.2
  have e11 := Tr.node.inj e10.1
  have e12 := (e11.1).symm
  subst e12
  have e13 := Tr.node.inj e11.2
  have e14 := Tr.node.inj e13.1
  have e15 := e14.1
  subst e15
  have e16 := e14.2
  subst e16
  have e17 := Tr.node.inj e13.2
  have e18 := (e17.1).symm
  subst e18
  exact absurd (congrArg sz e17.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.r _ _)))))

theorem ref102 (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 : Tr) : ¬ c4 (node (node (node v0 (node (node (node (node v1 v2) v2) v0) (node v3 (node v0 (node v3 v3))))) v4) (node (node v5 (node (node (node (node v6 v7) v7) v5) (node v8 (node v5 (node v8 v8))))) (node v4 (node (node v5 (node (node (node (node v6 v7) v7) v5) (node v8 (node v5 (node v8 v8))))) (node v5 (node (node (node (node v6 v7) v7) v5) (node v8 (node v5 (node v8 v8))))))))) (node v9 v9) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := (e4.1).symm
  subst e5
  exact absurd (congrArg sz e4.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref103 (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 : Tr) : ¬ c1 v0 (node (node (node (node v1 (node (node (node (node v2 v3) v3) v1) (node v4 (node v1 (node v4 v4))))) v5) (node (node v6 (node (node (node (node v7 v8) v8) v6) (node v9 (node v6 (node v9 v9))))) (node v5 (node (node v6 (node (node (node (node v7 v8) v8) v6) (node v9 (node v6 (node v9 v9))))) (node v6 (node (node (node (node v7 v8) v8) v6) (node v9 (node v6 (node v9 v9))))))))) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  have e7 := e5.2
  subst e7
  have e8 := (e4.2).symm
  subst e8
  have e9 := e3.2
  subst e9
  have e10 := Tr.node.inj e2.2
  exact absurd (congrArg sz e10.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref104 (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 : Tr) : ¬ c2 v0 (node (node (node (node v1 (node (node (node (node v2 v3) v3) v1) (node v4 (node v1 (node v4 v4))))) v5) (node (node v6 (node (node (node (node v7 v8) v8) v6) (node v9 (node v6 (node v9 v9))))) (node v5 (node (node v6 (node (node (node (node v7 v8) v8) v6) (node v9 (node v6 (node v9 v9))))) (node v6 (node (node (node (node v7 v8) v8) v6) (node v9 (node v6 (node v9 v9))))))))) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref105 (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 : Tr) : ¬ c3 v0 (node (node (node (node v1 (node (node (node (node v2 v3) v3) v1) (node v4 (node v1 (node v4 v4))))) v5) (node (node v6 (node (node (node (node v7 v8) v8) v6) (node v9 (node v6 (node v9 v9))))) (node v5 (node (node v6 (node (node (node (node v7 v8) v8) v6) (node v9 (node v6 (node v9 v9))))) (node v6 (node (node (node (node v7 v8) v8) v6) (node v9 (node v6 (node v9 v9))))))))) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c3_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := e4.1
  subst e5
  have e6 := (e4.2).symm
  subst e6
  have e7 := e3.2
  subst e7
  have e8 := Tr.node.inj e2.2
  exact absurd (congrArg sz e8.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref106 (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 : Tr) : ¬ c4 v0 (node (node (node (node v1 (node (node (node (node v2 v3) v3) v1) (node v4 (node v1 (node v4 v4))))) v5) (node (node v6 (node (node (node (node v7 v8) v8) v6) (node v9 (node v6 (node v9 v9))))) (node v5 (node (node v6 (node (node (node (node v7 v8) v8) v6) (node v9 (node v6 (node v9 v9))))) (node v6 (node (node (node (node v7 v8) v8) v6) (node v9 (node v6 (node v9 v9))))))))) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := e3.1
  subst e4
  have e5 := e3.2
  subst e5
  have e6 := Tr.node.inj e2.2
  exact absurd (congrArg sz e6.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref107 (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 : Tr) : ¬ c1 v0 (node v1 (node (node (node (node v2 (node (node (node (node v3 v4) v4) v2) (node v5 (node v2 (node v5 v5))))) v0) (node (node v6 (node (node (node (node v7 v8) v8) v6) (node v9 (node v6 (node v9 v9))))) (node v0 (node (node v6 (node (node (node (node v7 v8) v8) v6) (node v9 (node v6 (node v9 v9))))) (node v6 (node (node (node (node v7 v8) v8) v6) (node v9 (node v6 (node v9 v9))))))))) (node v1 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref108 (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 : Tr) : ¬ c2 v0 (node v1 (node (node (node (node v2 (node (node (node (node v3 v4) v4) v2) (node v5 (node v2 (node v5 v5))))) v0) (node (node v6 (node (node (node (node v7 v8) v8) v6) (node v9 (node v6 (node v9 v9))))) (node v0 (node (node v6 (node (node (node (node v7 v8) v8) v6) (node v9 (node v6 (node v9 v9))))) (node v6 (node (node (node (node v7 v8) v8) v6) (node v9 (node v6 (node v9 v9))))))))) (node v1 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref109 (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 : Tr) : ¬ c3 v0 (node v1 (node (node (node (node v2 (node (node (node (node v3 v4) v4) v2) (node v5 (node v2 (node v5 v5))))) v0) (node (node v6 (node (node (node (node v7 v8) v8) v6) (node v9 (node v6 (node v9 v9))))) (node v0 (node (node v6 (node (node (node (node v7 v8) v8) v6) (node v9 (node v6 (node v9 v9))))) (node v6 (node (node (node (node v7 v8) v8) v6) (node v9 (node v6 (node v9 v9))))))))) (node v1 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c3_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref110 (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 : Tr) : ¬ c4 v0 (node v1 (node (node (node (node v2 (node (node (node (node v3 v4) v4) v2) (node v5 (node v2 (node v5 v5))))) v0) (node (node v6 (node (node (node (node v7 v8) v8) v6) (node v9 (node v6 (node v9 v9))))) (node v0 (node (node v6 (node (node (node (node v7 v8) v8) v6) (node v9 (node v6 (node v9 v9))))) (node v6 (node (node (node (node v7 v8) v8) v6) (node v9 (node v6 (node v9 v9))))))))) (node v1 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref111 (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 : Tr) : ¬ c1 v0 (node v1 (node v0 (node (node (node (node v2 (node (node (node (node v3 v4) v4) v2) (node v5 (node v2 (node v5 v5))))) v1) (node (node v6 (node (node (node (node v7 v8) v8) v6) (node v9 (node v6 (node v9 v9))))) (node v1 (node (node v6 (node (node (node (node v7 v8) v8) v6) (node v9 (node v6 (node v9 v9))))) (node v6 (node (node (node (node v7 v8) v8) v6) (node v9 (node v6 (node v9 v9))))))))) (node v0 v0)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.2
  exact absurd (congrArg sz e5.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.r _ _)))))

theorem ref112 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c1 (node (node v0 v1) (node (node v2 (node (node (node (node v3 v4) v4) v2) (node v5 (node v2 (node v5 v5))))) (node v1 (node (node v2 (node (node (node (node v3 v4) v4) v2) (node v5 (node v2 (node v5 v5))))) (node v2 (node (node (node (node v3 v4) v4) v2) (node v5 (node v2 (node v5 v5))))))))) (node v6 v6) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := (e6.1).symm
  subst e7
  have e8 := (e6.2).symm
  subst e8
  exact absurd (congrArg sz e5.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref113 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c2 (node (node v0 v1) (node (node v2 (node (node (node (node v3 v4) v4) v2) (node v5 (node v2 (node v5 v5))))) (node v1 (node (node v2 (node (node (node (node v3 v4) v4) v2) (node v5 (node v2 (node v5 v5))))) (node v2 (node (node (node (node v3 v4) v4) v2) (node v5 (node v2 (node v5 v5))))))))) (node v6 v6) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  exact absurd (congrArg sz e2.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tr (Psub.tr (Psub.l _ _)))))))

theorem ref114 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c3 (node (node v0 v1) (node (node v2 (node (node (node (node v3 v4) v4) v2) (node v5 (node v2 (node v5 v5))))) (node v1 (node (node v2 (node (node (node (node v3 v4) v4) v2) (node v5 (node v2 (node v5 v5))))) (node v2 (node (node (node (node v3 v4) v4) v2) (node v5 (node v2 (node v5 v5))))))))) (node v6 v6) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c3_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := (e5.1).symm
  subst e6
  have e7 := Tr.node.inj e5.2
  have e8 := Tr.node.inj e7.1
  have e9 := e8.1
  subst e9
  have e10 := Tr.node.inj e8.2
  have e11 := (e10.1).symm
  subst e11
  have e12 := (e10.2).symm
  subst e12
  have e13 := Tr.node.inj e7.2
  have e14 := (e13.1).symm
  subst e14
  have e15 := Tr.node.inj e13.2
  have e16 := Tr.node.inj e15.1
  have e17 := Tr.node.inj e16.1
  have e18 := Tr.node.inj e17.1
  have e19 := e18.1
  subst e19
  have e20 := e18.2
  subst e20
  exact absurd (congrArg sz e17.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.r _ _)))))

theorem ref115 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c4 (node (node v0 v1) (node (node v2 (node (node (node (node v3 v4) v4) v2) (node v5 (node v2 (node v5 v5))))) (node v1 (node (node v2 (node (node (node (node v3 v4) v4) v2) (node v5 (node v2 (node v5 v5))))) (node v2 (node (node (node (node v3 v4) v4) v2) (node v5 (node v2 (node v5 v5))))))))) (node v6 v6) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := (e4.1).symm
  subst e5
  exact absurd (congrArg sz e4.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref116 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c1 v0 (node (node (node v1 v2) (node (node v3 (node (node (node (node v4 v5) v5) v3) (node v6 (node v3 (node v6 v6))))) (node v2 (node (node v3 (node (node (node (node v4 v5) v5) v3) (node v6 (node v3 (node v6 v6))))) (node v3 (node (node (node (node v4 v5) v5) v3) (node v6 (node v3 (node v6 v6))))))))) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := (e4.1).symm
  subst e5
  have e6 := e4.2
  subst e6
  have e7 := e3.2
  subst e7
  have e8 := Tr.node.inj e2.2
  exact absurd (congrArg sz e8.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref117 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c2 v0 (node (node (node v1 v2) (node (node v3 (node (node (node (node v4 v5) v5) v3) (node v6 (node v3 (node v6 v6))))) (node v2 (node (node v3 (node (node (node (node v4 v5) v5) v3) (node v6 (node v3 (node v6 v6))))) (node v3 (node (node (node (node v4 v5) v5) v3) (node v6 (node v3 (node v6 v6))))))))) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref118 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c3 v0 (node (node (node v1 v2) (node (node v3 (node (node (node (node v4 v5) v5) v3) (node v6 (node v3 (node v6 v6))))) (node v2 (node (node v3 (node (node (node (node v4 v5) v5) v3) (node v6 (node v3 (node v6 v6))))) (node v3 (node (node (node (node v4 v5) v5) v3) (node v6 (node v3 (node v6 v6))))))))) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c3_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := e4.1
  subst e5
  have e6 := (e4.2).symm
  subst e6
  have e7 := e3.2
  subst e7
  have e8 := Tr.node.inj e2.2
  exact absurd (congrArg sz e8.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref119 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c4 v0 (node (node (node v1 v2) (node (node v3 (node (node (node (node v4 v5) v5) v3) (node v6 (node v3 (node v6 v6))))) (node v2 (node (node v3 (node (node (node (node v4 v5) v5) v3) (node v6 (node v3 (node v6 v6))))) (node v3 (node (node (node (node v4 v5) v5) v3) (node v6 (node v3 (node v6 v6))))))))) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := e3.1
  subst e4
  have e5 := e3.2
  subst e5
  have e6 := Tr.node.inj e2.2
  exact absurd (congrArg sz e6.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref120 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c1 v0 (node v1 (node (node (node v2 v0) (node (node v3 (node (node (node (node v4 v5) v5) v3) (node v6 (node v3 (node v6 v6))))) (node v0 (node (node v3 (node (node (node (node v4 v5) v5) v3) (node v6 (node v3 (node v6 v6))))) (node v3 (node (node (node (node v4 v5) v5) v3) (node v6 (node v3 (node v6 v6))))))))) (node v1 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref121 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c2 v0 (node v1 (node (node (node v2 v0) (node (node v3 (node (node (node (node v4 v5) v5) v3) (node v6 (node v3 (node v6 v6))))) (node v0 (node (node v3 (node (node (node (node v4 v5) v5) v3) (node v6 (node v3 (node v6 v6))))) (node v3 (node (node (node (node v4 v5) v5) v3) (node v6 (node v3 (node v6 v6))))))))) (node v1 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref122 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c3 v0 (node v1 (node (node (node v2 v0) (node (node v3 (node (node (node (node v4 v5) v5) v3) (node v6 (node v3 (node v6 v6))))) (node v0 (node (node v3 (node (node (node (node v4 v5) v5) v3) (node v6 (node v3 (node v6 v6))))) (node v3 (node (node (node (node v4 v5) v5) v3) (node v6 (node v3 (node v6 v6))))))))) (node v1 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c3_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref123 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c4 v0 (node v1 (node (node (node v2 v0) (node (node v3 (node (node (node (node v4 v5) v5) v3) (node v6 (node v3 (node v6 v6))))) (node v0 (node (node v3 (node (node (node (node v4 v5) v5) v3) (node v6 (node v3 (node v6 v6))))) (node v3 (node (node (node (node v4 v5) v5) v3) (node v6 (node v3 (node v6 v6))))))))) (node v1 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref124 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c1 v0 (node v1 (node v0 (node (node (node v2 v1) (node (node v3 (node (node (node (node v4 v5) v5) v3) (node v6 (node v3 (node v6 v6))))) (node v1 (node (node v3 (node (node (node (node v4 v5) v5) v3) (node v6 (node v3 (node v6 v6))))) (node v3 (node (node (node (node v4 v5) v5) v3) (node v6 (node v3 (node v6 v6))))))))) (node v0 v0)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.2
  exact absurd (congrArg sz e5.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.r _ _)))))

theorem ref125 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 (node (node v0 (node (node (node (node v1 v2) v2) v0) (node v3 (node v0 (node v3 v3))))) v4) (node v5 (node v4 (node v5 v5))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.r _ _)))

theorem ref126 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 (node (node v0 (node (node (node (node v1 v2) v2) v0) (node v3 (node v0 (node v3 v3))))) v4) (node v5 (node v4 (node v5 v5))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.r _ _)))

theorem ref127 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c3 (node (node v0 (node (node (node (node v1 v2) v2) v0) (node v3 (node v0 (node v3 v3))))) v4) (node v5 (node v4 (node v5 v5))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c3_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.r _ _)))

theorem ref128 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c4 (node (node v0 (node (node (node (node v1 v2) v2) v0) (node v3 (node v0 (node v3 v3))))) v4) (node v5 (node v4 (node v5 v5))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.r _ _)))

theorem ref129 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 v0 (node (node (node v1 (node (node (node (node v2 v3) v3) v1) (node v4 (node v1 (node v4 v4))))) v5) (node v0 (node v5 (node v0 v0)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := (e4.1).symm
  subst e5
  exact absurd (congrArg sz e4.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.r _ _)))))

theorem ref130 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 v0 (node (node (node v1 (node (node (node (node v2 v3) v3) v1) (node v4 (node v1 (node v4 v4))))) v5) (node v0 (node v5 (node v0 v0)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.2
  exact absurd (congrArg sz e5.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.tl (Psub.r _ _))))))

theorem ref131 (v0 v1 v2 v3 : Tr) : ¬ c1 (node v0 (node v1 (node v2 (node v1 v1)))) (node v2 (node v3 (node (node v0 (node v1 (node v2 (node v1 v1)))) (node v3 v3)))) := by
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
  exact absurd (congrArg sz e6.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.tl (Psub.r _ _))))))

theorem ref132 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c1 (node (node (node (node v0 v1) v1) v2) (node (node v3 (node v4 (node v5 (node v4 v4)))) (node v2 (node (node v3 (node v4 (node v5 (node v4 v4)))) (node v3 (node v4 (node v5 (node v4 v4)))))))) (node v6 v6) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := (e6.1).symm
  subst e7
  have e8 := (e6.2).symm
  subst e8
  exact absurd (congrArg sz e5.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref133 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c2 (node (node (node (node v0 v1) v1) v2) (node (node v3 (node v4 (node v5 (node v4 v4)))) (node v2 (node (node v3 (node v4 (node v5 (node v4 v4)))) (node v3 (node v4 (node v5 (node v4 v4)))))))) (node v6 v6) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  exact absurd (congrArg sz e2.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tr (Psub.tr (Psub.l _ _)))))))

theorem ref134 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c3 (node (node (node (node v0 v1) v1) v2) (node (node v3 (node v4 (node v5 (node v4 v4)))) (node v2 (node (node v3 (node v4 (node v5 (node v4 v4)))) (node v3 (node v4 (node v5 (node v4 v4)))))))) (node v6 v6) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c3_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := (e5.1).symm
  subst e6
  have e7 := Tr.node.inj e5.2
  have e8 := Tr.node.inj e7.1
  have e9 := e8.1
  subst e9
  have e10 := Tr.node.inj e8.2
  have e11 := e10.1
  subst e11
  have e12 := (e10.2).symm
  subst e12
  have e13 := Tr.node.inj e7.2
  have e14 := (e13.1).symm
  subst e14
  have e15 := Tr.node.inj e13.2
  have e16 := Tr.node.inj e15.1
  have e17 := Tr.node.inj e16.1
  have e18 := Tr.node.inj e17.1
  have e19 := e18.1
  subst e19
  have e20 := e18.2
  subst e20
  have e21 := Tr.node.inj e16.2
  have e22 := (e21.1).symm
  subst e22
  have e23 := Tr.node.inj e21.2
  have e24 := Tr.node.inj e23.2
  have e25 := Tr.node.inj e24.1
  exact absurd (congrArg sz e25.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref135 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c4 (node (node (node (node v0 v1) v1) v2) (node (node v3 (node v4 (node v5 (node v4 v4)))) (node v2 (node (node v3 (node v4 (node v5 (node v4 v4)))) (node v3 (node v4 (node v5 (node v4 v4)))))))) (node v6 v6) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := (e4.1).symm
  subst e5
  exact absurd (congrArg sz e4.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref136 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c1 v0 (node (node (node (node (node v1 v2) v2) v3) (node (node v4 (node v5 (node v6 (node v5 v5)))) (node v3 (node (node v4 (node v5 (node v6 (node v5 v5)))) (node v4 (node v5 (node v6 (node v5 v5)))))))) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  have e7 := e5.2
  subst e7
  have e8 := (e4.2).symm
  subst e8
  have e9 := e3.2
  subst e9
  have e10 := Tr.node.inj e2.2
  exact absurd (congrArg sz e10.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref137 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c2 v0 (node (node (node (node (node v1 v2) v2) v3) (node (node v4 (node v5 (node v6 (node v5 v5)))) (node v3 (node (node v4 (node v5 (node v6 (node v5 v5)))) (node v4 (node v5 (node v6 (node v5 v5)))))))) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref138 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c3 v0 (node (node (node (node (node v1 v2) v2) v3) (node (node v4 (node v5 (node v6 (node v5 v5)))) (node v3 (node (node v4 (node v5 (node v6 (node v5 v5)))) (node v4 (node v5 (node v6 (node v5 v5)))))))) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c3_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := e4.1
  subst e5
  have e6 := (e4.2).symm
  subst e6
  have e7 := e3.2
  subst e7
  have e8 := Tr.node.inj e2.2
  exact absurd (congrArg sz e8.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref139 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c4 v0 (node (node (node (node (node v1 v2) v2) v3) (node (node v4 (node v5 (node v6 (node v5 v5)))) (node v3 (node (node v4 (node v5 (node v6 (node v5 v5)))) (node v4 (node v5 (node v6 (node v5 v5)))))))) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := e3.1
  subst e4
  have e5 := e3.2
  subst e5
  have e6 := Tr.node.inj e2.2
  exact absurd (congrArg sz e6.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref140 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c1 v0 (node v1 (node (node (node (node (node v2 v3) v3) v0) (node (node v4 (node v5 (node v6 (node v5 v5)))) (node v0 (node (node v4 (node v5 (node v6 (node v5 v5)))) (node v4 (node v5 (node v6 (node v5 v5)))))))) (node v1 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref141 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c2 v0 (node v1 (node (node (node (node (node v2 v3) v3) v0) (node (node v4 (node v5 (node v6 (node v5 v5)))) (node v0 (node (node v4 (node v5 (node v6 (node v5 v5)))) (node v4 (node v5 (node v6 (node v5 v5)))))))) (node v1 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref142 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c3 v0 (node v1 (node (node (node (node (node v2 v3) v3) v0) (node (node v4 (node v5 (node v6 (node v5 v5)))) (node v0 (node (node v4 (node v5 (node v6 (node v5 v5)))) (node v4 (node v5 (node v6 (node v5 v5)))))))) (node v1 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c3_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref143 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c4 v0 (node v1 (node (node (node (node (node v2 v3) v3) v0) (node (node v4 (node v5 (node v6 (node v5 v5)))) (node v0 (node (node v4 (node v5 (node v6 (node v5 v5)))) (node v4 (node v5 (node v6 (node v5 v5)))))))) (node v1 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref144 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c1 v0 (node v1 (node v0 (node (node (node (node (node v2 v3) v3) v1) (node (node v4 (node v5 (node v6 (node v5 v5)))) (node v1 (node (node v4 (node v5 (node v6 (node v5 v5)))) (node v4 (node v5 (node v6 (node v5 v5)))))))) (node v0 v0)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.2
  exact absurd (congrArg sz e5.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.r _ _)))))

theorem ref145 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c1 (node v0 (node (node v1 (node v2 (node v3 (node v2 v2)))) (node (node v4 (node v5 (node v0 (node v5 v5)))) (node (node v1 (node v2 (node v3 (node v2 v2)))) (node v1 (node v2 (node v3 (node v2 v2)))))))) (node v6 v6) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  exact absurd (congrArg sz e5.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tr (Psub.tr (Psub.tl (Psub.r _ _))))))))

theorem ref146 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c2 (node v0 (node (node v1 (node v2 (node v3 (node v2 v2)))) (node (node v4 (node v5 (node v0 (node v5 v5)))) (node (node v1 (node v2 (node v3 (node v2 v2)))) (node v1 (node v2 (node v3 (node v2 v2)))))))) (node v6 v6) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  exact absurd (congrArg sz e2.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tr (Psub.tr (Psub.l _ _)))))))

theorem ref147 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c3 (node v0 (node (node v1 (node v2 (node v3 (node v2 v2)))) (node (node v4 (node v5 (node v0 (node v5 v5)))) (node (node v1 (node v2 (node v3 (node v2 v2)))) (node v1 (node v2 (node v3 (node v2 v2)))))))) (node v6 v6) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c3_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := (e5.1).symm
  subst e6
  have e7 := Tr.node.inj e5.2
  have e8 := Tr.node.inj e7.1
  have e9 := e8.1
  subst e9
  have e10 := (e8.2).symm
  subst e10
  have e11 := Tr.node.inj e7.2
  have e12 := (e11.1).symm
  subst e12
  have e13 := Tr.node.inj e11.2
  have e14 := Tr.node.inj e13.1
  have e15 := (e14.1).symm
  subst e15
  have e16 := Tr.node.inj e14.2
  have e17 := (e16.1).symm
  subst e17
  have e18 := Tr.node.inj e16.2
  have e19 := Tr.node.inj e18.2
  have e20 := Tr.node.inj e19.1
  exact absurd (congrArg sz e20.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref148 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c4 (node v0 (node (node v1 (node v2 (node v3 (node v2 v2)))) (node (node v4 (node v5 (node v0 (node v5 v5)))) (node (node v1 (node v2 (node v3 (node v2 v2)))) (node v1 (node v2 (node v3 (node v2 v2)))))))) (node v6 v6) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := (e4.1).symm
  subst e5
  exact absurd (congrArg sz e4.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref149 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c1 v0 (node (node v1 (node (node v2 (node v3 (node v4 (node v3 v3)))) (node (node v5 (node v6 (node v1 (node v6 v6)))) (node (node v2 (node v3 (node v4 (node v3 v3)))) (node v2 (node v3 (node v4 (node v3 v3)))))))) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := (e3.1).symm
  subst e4
  have e5 := e3.2
  subst e5
  have e6 := Tr.node.inj e2.2
  exact absurd (congrArg sz e6.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref150 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c2 v0 (node (node v1 (node (node v2 (node v3 (node v4 (node v3 v3)))) (node (node v5 (node v6 (node v1 (node v6 v6)))) (node (node v2 (node v3 (node v4 (node v3 v3)))) (node v2 (node v3 (node v4 (node v3 v3)))))))) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref151 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c3 v0 (node (node v1 (node (node v2 (node v3 (node v4 (node v3 v3)))) (node (node v5 (node v6 (node v1 (node v6 v6)))) (node (node v2 (node v3 (node v4 (node v3 v3)))) (node v2 (node v3 (node v4 (node v3 v3)))))))) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c3_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := (e3.1).symm
  subst e4
  have e5 := e3.2
  subst e5
  have e6 := Tr.node.inj e2.2
  exact absurd (congrArg sz e6.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref152 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c4 v0 (node (node v1 (node (node v2 (node v3 (node v4 (node v3 v3)))) (node (node v5 (node v6 (node v1 (node v6 v6)))) (node (node v2 (node v3 (node v4 (node v3 v3)))) (node v2 (node v3 (node v4 (node v3 v3)))))))) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := e3.1
  subst e4
  have e5 := e3.2
  subst e5
  have e6 := Tr.node.inj e2.2
  exact absurd (congrArg sz e6.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref153 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c1 (node v0 (node v1 (node v2 (node v1 v1)))) (node v3 (node (node v2 (node (node v4 (node v5 (node v6 (node v5 v5)))) (node (node v0 (node v1 (node v2 (node v1 v1)))) (node (node v4 (node v5 (node v6 (node v5 v5)))) (node v4 (node v5 (node v6 (node v5 v5)))))))) (node v3 v3))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := (e5.1).symm
  subst e6
  have e7 := Tr.node.inj e5.2
  have e8 := e7.1
  subst e8
  have e9 := Tr.node.inj e7.2
  exact absurd (congrArg sz e9.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref154 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c2 (node v0 (node v1 (node v2 (node v1 v1)))) (node v3 (node (node v2 (node (node v4 (node v5 (node v6 (node v5 v5)))) (node (node v0 (node v1 (node v2 (node v1 v1)))) (node (node v4 (node v5 (node v6 (node v5 v5)))) (node v4 (node v5 (node v6 (node v5 v5)))))))) (node v3 v3))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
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
  have e9 := Tr.node.inj e7.2
  exact absurd (congrArg sz e9.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref155 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c3 (node v0 (node v1 (node v2 (node v1 v1)))) (node v3 (node (node v2 (node (node v4 (node v5 (node v6 (node v5 v5)))) (node (node v0 (node v1 (node v2 (node v1 v1)))) (node (node v4 (node v5 (node v6 (node v5 v5)))) (node v4 (node v5 (node v6 (node v5 v5)))))))) (node v3 v3))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c3_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := (e5.1).symm
  subst e6
  have e7 := Tr.node.inj e5.2
  have e8 := e7.1
  subst e8
  have e9 := Tr.node.inj e7.2
  exact absurd (congrArg sz e9.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref156 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c4 (node v0 (node v1 (node v2 (node v1 v1)))) (node v3 (node (node v2 (node (node v4 (node v5 (node v6 (node v5 v5)))) (node (node v0 (node v1 (node v2 (node v1 v1)))) (node (node v4 (node v5 (node v6 (node v5 v5)))) (node v4 (node v5 (node v6 (node v5 v5)))))))) (node v3 v3))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := (e5.1).symm
  subst e6
  have e7 := Tr.node.inj e5.2
  have e8 := e7.1
  subst e8
  have e9 := Tr.node.inj e7.2
  exact absurd (congrArg sz e9.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref157 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c1 v0 (node (node v1 (node v2 (node v3 (node v2 v2)))) (node v0 (node (node v3 (node (node v4 (node v5 (node v6 (node v5 v5)))) (node (node v1 (node v2 (node v3 (node v2 v2)))) (node (node v4 (node v5 (node v6 (node v5 v5)))) (node v4 (node v5 (node v6 (node v5 v5)))))))) (node v0 v0)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := (e3.1).symm
  subst e4
  have e5 := e3.2
  subst e5
  have e6 := Tr.node.inj e2.2
  have e7 := Tr.node.inj e6.2
  have e8 := Tr.node.inj e7.1
  have e9 := (e8.1).symm
  subst e9
  have e10 := Tr.node.inj e8.2
  have e11 := e10.1
  subst e11
  have e12 := Tr.node.inj e10.2
  have e13 := Tr.node.inj e12.1
  have e14 := e13.1
  subst e14
  have e15 := Tr.node.inj e13.2
  exact absurd (congrArg sz e15.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref158 (v0 v1 v2 v3 v4 v5 v6 v7 v8 : Tr) : ¬ c1 (node (node (node v0 (node (node (node (node v1 v2) v2) v0) (node v3 (node v0 (node v3 v3))))) v4) (node (node v5 (node v6 (node v7 (node v6 v6)))) (node v4 (node (node v5 (node v6 (node v7 (node v6 v6)))) (node v5 (node v6 (node v7 (node v6 v6)))))))) (node v8 v8) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := (e6.1).symm
  subst e7
  have e8 := (e6.2).symm
  subst e8
  exact absurd (congrArg sz e5.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref159 (v0 v1 v2 v3 v4 v5 v6 v7 v8 : Tr) : ¬ c2 (node (node (node v0 (node (node (node (node v1 v2) v2) v0) (node v3 (node v0 (node v3 v3))))) v4) (node (node v5 (node v6 (node v7 (node v6 v6)))) (node v4 (node (node v5 (node v6 (node v7 (node v6 v6)))) (node v5 (node v6 (node v7 (node v6 v6)))))))) (node v8 v8) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  exact absurd (congrArg sz e2.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tr (Psub.tr (Psub.l _ _)))))))

theorem ref160 (v0 v1 v2 v3 v4 v5 v6 v7 v8 : Tr) : ¬ c3 (node (node (node v0 (node (node (node (node v1 v2) v2) v0) (node v3 (node v0 (node v3 v3))))) v4) (node (node v5 (node v6 (node v7 (node v6 v6)))) (node v4 (node (node v5 (node v6 (node v7 (node v6 v6)))) (node v5 (node v6 (node v7 (node v6 v6)))))))) (node v8 v8) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c3_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := (e5.1).symm
  subst e6
  have e7 := Tr.node.inj e5.2
  have e8 := Tr.node.inj e7.1
  have e9 := e8.1
  subst e9
  have e10 := Tr.node.inj e8.2
  have e11 := e10.1
  subst e11
  have e12 := (e10.2).symm
  subst e12
  have e13 := Tr.node.inj e7.2
  have e14 := (e13.1).symm
  subst e14
  have e15 := Tr.node.inj e13.2
  have e16 := Tr.node.inj e15.1
  have e17 := Tr.node.inj e16.1
  have e18 := (e17.1).symm
  subst e18
  exact absurd (congrArg sz e17.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.r _ _)))))

theorem ref161 (v0 v1 v2 v3 v4 v5 v6 v7 v8 : Tr) : ¬ c4 (node (node (node v0 (node (node (node (node v1 v2) v2) v0) (node v3 (node v0 (node v3 v3))))) v4) (node (node v5 (node v6 (node v7 (node v6 v6)))) (node v4 (node (node v5 (node v6 (node v7 (node v6 v6)))) (node v5 (node v6 (node v7 (node v6 v6)))))))) (node v8 v8) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := (e4.1).symm
  subst e5
  exact absurd (congrArg sz e4.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref162 (v0 v1 v2 v3 v4 v5 v6 v7 v8 : Tr) : ¬ c1 v0 (node (node (node (node v1 (node (node (node (node v2 v3) v3) v1) (node v4 (node v1 (node v4 v4))))) v5) (node (node v6 (node v7 (node v8 (node v7 v7)))) (node v5 (node (node v6 (node v7 (node v8 (node v7 v7)))) (node v6 (node v7 (node v8 (node v7 v7)))))))) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  have e7 := e5.2
  subst e7
  have e8 := (e4.2).symm
  subst e8
  have e9 := e3.2
  subst e9
  have e10 := Tr.node.inj e2.2
  exact absurd (congrArg sz e10.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref163 (v0 v1 v2 v3 v4 v5 v6 v7 v8 : Tr) : ¬ c2 v0 (node (node (node (node v1 (node (node (node (node v2 v3) v3) v1) (node v4 (node v1 (node v4 v4))))) v5) (node (node v6 (node v7 (node v8 (node v7 v7)))) (node v5 (node (node v6 (node v7 (node v8 (node v7 v7)))) (node v6 (node v7 (node v8 (node v7 v7)))))))) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref164 (v0 v1 v2 v3 v4 v5 v6 v7 v8 : Tr) : ¬ c3 v0 (node (node (node (node v1 (node (node (node (node v2 v3) v3) v1) (node v4 (node v1 (node v4 v4))))) v5) (node (node v6 (node v7 (node v8 (node v7 v7)))) (node v5 (node (node v6 (node v7 (node v8 (node v7 v7)))) (node v6 (node v7 (node v8 (node v7 v7)))))))) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c3_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := e4.1
  subst e5
  have e6 := (e4.2).symm
  subst e6
  have e7 := e3.2
  subst e7
  have e8 := Tr.node.inj e2.2
  exact absurd (congrArg sz e8.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref165 (v0 v1 v2 v3 v4 v5 v6 v7 v8 : Tr) : ¬ c4 v0 (node (node (node (node v1 (node (node (node (node v2 v3) v3) v1) (node v4 (node v1 (node v4 v4))))) v5) (node (node v6 (node v7 (node v8 (node v7 v7)))) (node v5 (node (node v6 (node v7 (node v8 (node v7 v7)))) (node v6 (node v7 (node v8 (node v7 v7)))))))) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := e3.1
  subst e4
  have e5 := e3.2
  subst e5
  have e6 := Tr.node.inj e2.2
  exact absurd (congrArg sz e6.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref166 (v0 v1 v2 v3 v4 v5 v6 v7 v8 : Tr) : ¬ c1 v0 (node v1 (node (node (node (node v2 (node (node (node (node v3 v4) v4) v2) (node v5 (node v2 (node v5 v5))))) v0) (node (node v6 (node v7 (node v8 (node v7 v7)))) (node v0 (node (node v6 (node v7 (node v8 (node v7 v7)))) (node v6 (node v7 (node v8 (node v7 v7)))))))) (node v1 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref167 (v0 v1 v2 v3 v4 v5 v6 v7 v8 : Tr) : ¬ c2 v0 (node v1 (node (node (node (node v2 (node (node (node (node v3 v4) v4) v2) (node v5 (node v2 (node v5 v5))))) v0) (node (node v6 (node v7 (node v8 (node v7 v7)))) (node v0 (node (node v6 (node v7 (node v8 (node v7 v7)))) (node v6 (node v7 (node v8 (node v7 v7)))))))) (node v1 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref168 (v0 v1 v2 v3 v4 v5 v6 v7 v8 : Tr) : ¬ c3 v0 (node v1 (node (node (node (node v2 (node (node (node (node v3 v4) v4) v2) (node v5 (node v2 (node v5 v5))))) v0) (node (node v6 (node v7 (node v8 (node v7 v7)))) (node v0 (node (node v6 (node v7 (node v8 (node v7 v7)))) (node v6 (node v7 (node v8 (node v7 v7)))))))) (node v1 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c3_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref169 (v0 v1 v2 v3 v4 v5 v6 v7 v8 : Tr) : ¬ c4 v0 (node v1 (node (node (node (node v2 (node (node (node (node v3 v4) v4) v2) (node v5 (node v2 (node v5 v5))))) v0) (node (node v6 (node v7 (node v8 (node v7 v7)))) (node v0 (node (node v6 (node v7 (node v8 (node v7 v7)))) (node v6 (node v7 (node v8 (node v7 v7)))))))) (node v1 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref170 (v0 v1 v2 v3 v4 v5 v6 v7 v8 : Tr) : ¬ c1 v0 (node v1 (node v0 (node (node (node (node v2 (node (node (node (node v3 v4) v4) v2) (node v5 (node v2 (node v5 v5))))) v1) (node (node v6 (node v7 (node v8 (node v7 v7)))) (node v1 (node (node v6 (node v7 (node v8 (node v7 v7)))) (node v6 (node v7 (node v8 (node v7 v7)))))))) (node v0 v0)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.2
  exact absurd (congrArg sz e5.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.r _ _)))))

theorem ref171 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 (node (node v0 v1) (node (node v2 (node v3 (node v4 (node v3 v3)))) (node v1 (node (node v2 (node v3 (node v4 (node v3 v3)))) (node v2 (node v3 (node v4 (node v3 v3)))))))) (node v5 v5) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := (e6.1).symm
  subst e7
  have e8 := (e6.2).symm
  subst e8
  exact absurd (congrArg sz e5.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref172 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 (node (node v0 v1) (node (node v2 (node v3 (node v4 (node v3 v3)))) (node v1 (node (node v2 (node v3 (node v4 (node v3 v3)))) (node v2 (node v3 (node v4 (node v3 v3)))))))) (node v5 v5) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  exact absurd (congrArg sz e2.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tr (Psub.tr (Psub.l _ _)))))))

theorem ref173 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c3 (node (node v0 v1) (node (node v2 (node v3 (node v4 (node v3 v3)))) (node v1 (node (node v2 (node v3 (node v4 (node v3 v3)))) (node v2 (node v3 (node v4 (node v3 v3)))))))) (node v5 v5) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c3_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := (e5.1).symm
  subst e6
  have e7 := Tr.node.inj e5.2
  have e8 := Tr.node.inj e7.1
  have e9 := e8.1
  subst e9
  have e10 := Tr.node.inj e8.2
  have e11 := e10.1
  subst e11
  have e12 := (e10.2).symm
  subst e12
  have e13 := Tr.node.inj e7.2
  have e14 := (e13.1).symm
  subst e14
  have e15 := Tr.node.inj e13.2
  have e16 := Tr.node.inj e15.1
  have e17 := (e16.1).symm
  subst e17
  have e18 := Tr.node.inj e16.2
  have e19 := (e18.1).symm
  subst e19
  have e20 := Tr.node.inj e18.2
  have e21 := Tr.node.inj e20.2
  have e22 := Tr.node.inj e21.1
  exact absurd (congrArg sz e22.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref174 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c4 (node (node v0 v1) (node (node v2 (node v3 (node v4 (node v3 v3)))) (node v1 (node (node v2 (node v3 (node v4 (node v3 v3)))) (node v2 (node v3 (node v4 (node v3 v3)))))))) (node v5 v5) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := (e4.1).symm
  subst e5
  exact absurd (congrArg sz e4.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref175 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 v0 (node (node (node v1 v2) (node (node v3 (node v4 (node v5 (node v4 v4)))) (node v2 (node (node v3 (node v4 (node v5 (node v4 v4)))) (node v3 (node v4 (node v5 (node v4 v4)))))))) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := (e4.1).symm
  subst e5
  have e6 := e4.2
  subst e6
  have e7 := e3.2
  subst e7
  have e8 := Tr.node.inj e2.2
  exact absurd (congrArg sz e8.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref176 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 v0 (node (node (node v1 v2) (node (node v3 (node v4 (node v5 (node v4 v4)))) (node v2 (node (node v3 (node v4 (node v5 (node v4 v4)))) (node v3 (node v4 (node v5 (node v4 v4)))))))) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref177 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c3 v0 (node (node (node v1 v2) (node (node v3 (node v4 (node v5 (node v4 v4)))) (node v2 (node (node v3 (node v4 (node v5 (node v4 v4)))) (node v3 (node v4 (node v5 (node v4 v4)))))))) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c3_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := e4.1
  subst e5
  have e6 := (e4.2).symm
  subst e6
  have e7 := e3.2
  subst e7
  have e8 := Tr.node.inj e2.2
  exact absurd (congrArg sz e8.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref178 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c4 v0 (node (node (node v1 v2) (node (node v3 (node v4 (node v5 (node v4 v4)))) (node v2 (node (node v3 (node v4 (node v5 (node v4 v4)))) (node v3 (node v4 (node v5 (node v4 v4)))))))) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := e3.1
  subst e4
  have e5 := e3.2
  subst e5
  have e6 := Tr.node.inj e2.2
  exact absurd (congrArg sz e6.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref179 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 v0 (node v1 (node (node (node v2 v0) (node (node v3 (node v4 (node v5 (node v4 v4)))) (node v0 (node (node v3 (node v4 (node v5 (node v4 v4)))) (node v3 (node v4 (node v5 (node v4 v4)))))))) (node v1 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref180 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 v0 (node v1 (node (node (node v2 v0) (node (node v3 (node v4 (node v5 (node v4 v4)))) (node v0 (node (node v3 (node v4 (node v5 (node v4 v4)))) (node v3 (node v4 (node v5 (node v4 v4)))))))) (node v1 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref181 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c3 v0 (node v1 (node (node (node v2 v0) (node (node v3 (node v4 (node v5 (node v4 v4)))) (node v0 (node (node v3 (node v4 (node v5 (node v4 v4)))) (node v3 (node v4 (node v5 (node v4 v4)))))))) (node v1 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c3_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref182 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c4 v0 (node v1 (node (node (node v2 v0) (node (node v3 (node v4 (node v5 (node v4 v4)))) (node v0 (node (node v3 (node v4 (node v5 (node v4 v4)))) (node v3 (node v4 (node v5 (node v4 v4)))))))) (node v1 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref183 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 v0 (node v1 (node v0 (node (node (node v2 v1) (node (node v3 (node v4 (node v5 (node v4 v4)))) (node v1 (node (node v3 (node v4 (node v5 (node v4 v4)))) (node v3 (node v4 (node v5 (node v4 v4)))))))) (node v0 v0)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.2
  exact absurd (congrArg sz e5.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.r _ _)))))

theorem ref184 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node (node v0 (node v1 (node v2 (node v1 v1)))) v3) (node v4 (node v3 (node v4 v4))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.r _ _)))

theorem ref185 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node (node v0 (node v1 (node v2 (node v1 v1)))) v3) (node v4 (node v3 (node v4 v4))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.r _ _)))

theorem ref186 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node (node v0 (node v1 (node v2 (node v1 v1)))) v3) (node v4 (node v3 (node v4 v4))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c3_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.r _ _)))

theorem ref187 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node (node v0 (node v1 (node v2 (node v1 v1)))) v3) (node v4 (node v3 (node v4 v4))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.r _ _)))

theorem ref188 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 v0 (node (node (node v1 (node v2 (node v3 (node v2 v2)))) v4) (node v0 (node v4 (node v0 v0)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.2
  exact absurd (congrArg sz e5.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.tl (Psub.r _ _))))))

theorem ref189 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 v0 (node (node (node v1 (node v2 (node v3 (node v2 v2)))) v4) (node v0 (node v4 (node v0 v0)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c3_elim h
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
  have e8 := Tr.node.inj e6.2
  have e9 := e8.1
  subst e9
  have e10 := Tr.node.inj e8.2
  exact absurd (congrArg sz e10.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.r _ _)))

theorem ref190 (v0 v1 v2 v3 : Tr) : ¬ c3 (node v0 (node v1 (node v2 (node v1 v1)))) (node v2 (node v3 (node (node v0 (node v1 (node v2 (node v1 v1)))) (node v3 v3)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c3_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := (e4.1).symm
  subst e5
  have e6 := Tr.node.inj e4.2
  exact absurd (congrArg sz e6.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.tl (Psub.r _ _))))))

theorem ref191 (v0 v1 v2 v3 : Tr) : ¬ c4 (node v0 (node v1 (node v2 (node v1 v1)))) (node v2 (node v3 (node (node v0 (node v1 (node v2 (node v1 v1)))) (node v3 v3)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := (e4.1).symm
  subst e5
  have e6 := Tr.node.inj e4.2
  exact absurd (congrArg sz e6.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.tl (Psub.r _ _))))))

theorem ref192 (v0 v1 v2 v3 v4 v5 v6 v7 : Tr) : ¬ c1 (node (node (node (node v0 v1) v1) v2) (node (node (node v3 (node v4 (node v5 (node v4 v4)))) (node v5 (node v6 (node (node v3 (node v4 (node v5 (node v4 v4)))) (node v6 v6))))) (node v2 (node (node (node v3 (node v4 (node v5 (node v4 v4)))) (node v5 (node v6 (node (node v3 (node v4 (node v5 (node v4 v4)))) (node v6 v6))))) (node (node v3 (node v4 (node v5 (node v4 v4)))) (node v5 (node v6 (node (node v3 (node v4 (node v5 (node v4 v4)))) (node v6 v6))))))))) (node v7 v7) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := (e6.1).symm
  subst e7
  have e8 := (e6.2).symm
  subst e8
  exact absurd (congrArg sz e5.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref193 (v0 v1 v2 v3 v4 v5 v6 v7 : Tr) : ¬ c2 (node (node (node (node v0 v1) v1) v2) (node (node (node v3 (node v4 (node v5 (node v4 v4)))) (node v5 (node v6 (node (node v3 (node v4 (node v5 (node v4 v4)))) (node v6 v6))))) (node v2 (node (node (node v3 (node v4 (node v5 (node v4 v4)))) (node v5 (node v6 (node (node v3 (node v4 (node v5 (node v4 v4)))) (node v6 v6))))) (node (node v3 (node v4 (node v5 (node v4 v4)))) (node v5 (node v6 (node (node v3 (node v4 (node v5 (node v4 v4)))) (node v6 v6))))))))) (node v7 v7) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  exact absurd (congrArg sz e2.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tr (Psub.tr (Psub.l _ _)))))))

theorem ref194 (v0 v1 v2 v3 v4 v5 v6 v7 : Tr) : ¬ c3 (node (node (node (node v0 v1) v1) v2) (node (node (node v3 (node v4 (node v5 (node v4 v4)))) (node v5 (node v6 (node (node v3 (node v4 (node v5 (node v4 v4)))) (node v6 v6))))) (node v2 (node (node (node v3 (node v4 (node v5 (node v4 v4)))) (node v5 (node v6 (node (node v3 (node v4 (node v5 (node v4 v4)))) (node v6 v6))))) (node (node v3 (node v4 (node v5 (node v4 v4)))) (node v5 (node v6 (node (node v3 (node v4 (node v5 (node v4 v4)))) (node v6 v6))))))))) (node v7 v7) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c3_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := (e5.1).symm
  subst e6
  have e7 := Tr.node.inj e5.2
  have e8 := Tr.node.inj e7.1
  have e9 := Tr.node.inj e8.1
  have e10 := e9.1
  subst e10
  have e11 := (e9.2).symm
  subst e11
  have e12 := Tr.node.inj e8.2
  have e13 := e12.1
  subst e13
  have e14 := (e12.2).symm
  subst e14
  have e15 := Tr.node.inj e7.2
  have e16 := (e15.1).symm
  subst e16
  have e17 := Tr.node.inj e15.2
  have e18 := Tr.node.inj e17.1
  have e19 := Tr.node.inj e18.1
  have e20 := Tr.node.inj e19.1
  have e21 := e20.1
  subst e21
  exact absurd (congrArg sz e20.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.r _ _))))))

theorem ref195 (v0 v1 v2 v3 v4 v5 v6 v7 : Tr) : ¬ c4 (node (node (node (node v0 v1) v1) v2) (node (node (node v3 (node v4 (node v5 (node v4 v4)))) (node v5 (node v6 (node (node v3 (node v4 (node v5 (node v4 v4)))) (node v6 v6))))) (node v2 (node (node (node v3 (node v4 (node v5 (node v4 v4)))) (node v5 (node v6 (node (node v3 (node v4 (node v5 (node v4 v4)))) (node v6 v6))))) (node (node v3 (node v4 (node v5 (node v4 v4)))) (node v5 (node v6 (node (node v3 (node v4 (node v5 (node v4 v4)))) (node v6 v6))))))))) (node v7 v7) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := (e4.1).symm
  subst e5
  exact absurd (congrArg sz e4.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref196 (v0 v1 v2 v3 v4 v5 v6 v7 : Tr) : ¬ c1 v0 (node (node (node (node (node v1 v2) v2) v3) (node (node (node v4 (node v5 (node v6 (node v5 v5)))) (node v6 (node v7 (node (node v4 (node v5 (node v6 (node v5 v5)))) (node v7 v7))))) (node v3 (node (node (node v4 (node v5 (node v6 (node v5 v5)))) (node v6 (node v7 (node (node v4 (node v5 (node v6 (node v5 v5)))) (node v7 v7))))) (node (node v4 (node v5 (node v6 (node v5 v5)))) (node v6 (node v7 (node (node v4 (node v5 (node v6 (node v5 v5)))) (node v7 v7))))))))) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  have e7 := e5.2
  subst e7
  have e8 := (e4.2).symm
  subst e8
  have e9 := e3.2
  subst e9
  have e10 := Tr.node.inj e2.2
  exact absurd (congrArg sz e10.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref197 (v0 v1 v2 v3 v4 v5 v6 v7 : Tr) : ¬ c2 v0 (node (node (node (node (node v1 v2) v2) v3) (node (node (node v4 (node v5 (node v6 (node v5 v5)))) (node v6 (node v7 (node (node v4 (node v5 (node v6 (node v5 v5)))) (node v7 v7))))) (node v3 (node (node (node v4 (node v5 (node v6 (node v5 v5)))) (node v6 (node v7 (node (node v4 (node v5 (node v6 (node v5 v5)))) (node v7 v7))))) (node (node v4 (node v5 (node v6 (node v5 v5)))) (node v6 (node v7 (node (node v4 (node v5 (node v6 (node v5 v5)))) (node v7 v7))))))))) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref198 (v0 v1 v2 v3 v4 v5 v6 v7 : Tr) : ¬ c3 v0 (node (node (node (node (node v1 v2) v2) v3) (node (node (node v4 (node v5 (node v6 (node v5 v5)))) (node v6 (node v7 (node (node v4 (node v5 (node v6 (node v5 v5)))) (node v7 v7))))) (node v3 (node (node (node v4 (node v5 (node v6 (node v5 v5)))) (node v6 (node v7 (node (node v4 (node v5 (node v6 (node v5 v5)))) (node v7 v7))))) (node (node v4 (node v5 (node v6 (node v5 v5)))) (node v6 (node v7 (node (node v4 (node v5 (node v6 (node v5 v5)))) (node v7 v7))))))))) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c3_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := e4.1
  subst e5
  have e6 := (e4.2).symm
  subst e6
  have e7 := e3.2
  subst e7
  have e8 := Tr.node.inj e2.2
  exact absurd (congrArg sz e8.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref199 (v0 v1 v2 v3 v4 v5 v6 v7 : Tr) : ¬ c4 v0 (node (node (node (node (node v1 v2) v2) v3) (node (node (node v4 (node v5 (node v6 (node v5 v5)))) (node v6 (node v7 (node (node v4 (node v5 (node v6 (node v5 v5)))) (node v7 v7))))) (node v3 (node (node (node v4 (node v5 (node v6 (node v5 v5)))) (node v6 (node v7 (node (node v4 (node v5 (node v6 (node v5 v5)))) (node v7 v7))))) (node (node v4 (node v5 (node v6 (node v5 v5)))) (node v6 (node v7 (node (node v4 (node v5 (node v6 (node v5 v5)))) (node v7 v7))))))))) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := e3.1
  subst e4
  have e5 := e3.2
  subst e5
  have e6 := Tr.node.inj e2.2
  exact absurd (congrArg sz e6.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref200 (v0 v1 v2 v3 v4 v5 v6 v7 : Tr) : ¬ c1 v0 (node v1 (node (node (node (node (node v2 v3) v3) v0) (node (node (node v4 (node v5 (node v6 (node v5 v5)))) (node v6 (node v7 (node (node v4 (node v5 (node v6 (node v5 v5)))) (node v7 v7))))) (node v0 (node (node (node v4 (node v5 (node v6 (node v5 v5)))) (node v6 (node v7 (node (node v4 (node v5 (node v6 (node v5 v5)))) (node v7 v7))))) (node (node v4 (node v5 (node v6 (node v5 v5)))) (node v6 (node v7 (node (node v4 (node v5 (node v6 (node v5 v5)))) (node v7 v7))))))))) (node v1 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref201 (v0 v1 v2 v3 v4 v5 v6 v7 : Tr) : ¬ c2 v0 (node v1 (node (node (node (node (node v2 v3) v3) v0) (node (node (node v4 (node v5 (node v6 (node v5 v5)))) (node v6 (node v7 (node (node v4 (node v5 (node v6 (node v5 v5)))) (node v7 v7))))) (node v0 (node (node (node v4 (node v5 (node v6 (node v5 v5)))) (node v6 (node v7 (node (node v4 (node v5 (node v6 (node v5 v5)))) (node v7 v7))))) (node (node v4 (node v5 (node v6 (node v5 v5)))) (node v6 (node v7 (node (node v4 (node v5 (node v6 (node v5 v5)))) (node v7 v7))))))))) (node v1 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref202 (v0 v1 v2 v3 v4 v5 v6 v7 : Tr) : ¬ c3 v0 (node v1 (node (node (node (node (node v2 v3) v3) v0) (node (node (node v4 (node v5 (node v6 (node v5 v5)))) (node v6 (node v7 (node (node v4 (node v5 (node v6 (node v5 v5)))) (node v7 v7))))) (node v0 (node (node (node v4 (node v5 (node v6 (node v5 v5)))) (node v6 (node v7 (node (node v4 (node v5 (node v6 (node v5 v5)))) (node v7 v7))))) (node (node v4 (node v5 (node v6 (node v5 v5)))) (node v6 (node v7 (node (node v4 (node v5 (node v6 (node v5 v5)))) (node v7 v7))))))))) (node v1 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c3_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref203 (v0 v1 v2 v3 v4 v5 v6 v7 : Tr) : ¬ c4 v0 (node v1 (node (node (node (node (node v2 v3) v3) v0) (node (node (node v4 (node v5 (node v6 (node v5 v5)))) (node v6 (node v7 (node (node v4 (node v5 (node v6 (node v5 v5)))) (node v7 v7))))) (node v0 (node (node (node v4 (node v5 (node v6 (node v5 v5)))) (node v6 (node v7 (node (node v4 (node v5 (node v6 (node v5 v5)))) (node v7 v7))))) (node (node v4 (node v5 (node v6 (node v5 v5)))) (node v6 (node v7 (node (node v4 (node v5 (node v6 (node v5 v5)))) (node v7 v7))))))))) (node v1 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref204 (v0 v1 v2 v3 v4 v5 v6 v7 : Tr) : ¬ c1 v0 (node v1 (node v0 (node (node (node (node (node v2 v3) v3) v1) (node (node (node v4 (node v5 (node v6 (node v5 v5)))) (node v6 (node v7 (node (node v4 (node v5 (node v6 (node v5 v5)))) (node v7 v7))))) (node v1 (node (node (node v4 (node v5 (node v6 (node v5 v5)))) (node v6 (node v7 (node (node v4 (node v5 (node v6 (node v5 v5)))) (node v7 v7))))) (node (node v4 (node v5 (node v6 (node v5 v5)))) (node v6 (node v7 (node (node v4 (node v5 (node v6 (node v5 v5)))) (node v7 v7))))))))) (node v0 v0)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.2
  exact absurd (congrArg sz e5.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.r _ _)))))

theorem ref205 (v0 v1 v2 v3 v4 v5 v6 v7 : Tr) : ¬ c1 (node v0 (node (node (node v1 (node v2 (node v3 (node v2 v2)))) (node v3 (node v4 (node (node v1 (node v2 (node v3 (node v2 v2)))) (node v4 v4))))) (node (node v5 (node v6 (node v0 (node v6 v6)))) (node (node (node v1 (node v2 (node v3 (node v2 v2)))) (node v3 (node v4 (node (node v1 (node v2 (node v3 (node v2 v2)))) (node v4 v4))))) (node (node v1 (node v2 (node v3 (node v2 v2)))) (node v3 (node v4 (node (node v1 (node v2 (node v3 (node v2 v2)))) (node v4 v4))))))))) (node v7 v7) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  exact absurd (congrArg sz e5.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tr (Psub.tr (Psub.tl (Psub.r _ _))))))))

theorem ref206 (v0 v1 v2 v3 v4 v5 v6 v7 : Tr) : ¬ c2 (node v0 (node (node (node v1 (node v2 (node v3 (node v2 v2)))) (node v3 (node v4 (node (node v1 (node v2 (node v3 (node v2 v2)))) (node v4 v4))))) (node (node v5 (node v6 (node v0 (node v6 v6)))) (node (node (node v1 (node v2 (node v3 (node v2 v2)))) (node v3 (node v4 (node (node v1 (node v2 (node v3 (node v2 v2)))) (node v4 v4))))) (node (node v1 (node v2 (node v3 (node v2 v2)))) (node v3 (node v4 (node (node v1 (node v2 (node v3 (node v2 v2)))) (node v4 v4))))))))) (node v7 v7) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  exact absurd (congrArg sz e2.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tr (Psub.tr (Psub.l _ _)))))))

theorem ref207 (v0 v1 v2 v3 v4 v5 v6 v7 : Tr) : ¬ c3 (node v0 (node (node (node v1 (node v2 (node v3 (node v2 v2)))) (node v3 (node v4 (node (node v1 (node v2 (node v3 (node v2 v2)))) (node v4 v4))))) (node (node v5 (node v6 (node v0 (node v6 v6)))) (node (node (node v1 (node v2 (node v3 (node v2 v2)))) (node v3 (node v4 (node (node v1 (node v2 (node v3 (node v2 v2)))) (node v4 v4))))) (node (node v1 (node v2 (node v3 (node v2 v2)))) (node v3 (node v4 (node (node v1 (node v2 (node v3 (node v2 v2)))) (node v4 v4))))))))) (node v7 v7) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c3_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := (e5.1).symm
  subst e6
  have e7 := Tr.node.inj e5.2
  have e8 := Tr.node.inj e7.1
  have e9 := Tr.node.inj e8.1
  have e10 := e9.1
  subst e10
  have e11 := (e9.2).symm
  subst e11
  have e12 := (e8.2).symm
  subst e12
  have e13 := Tr.node.inj e7.2
  have e14 := (e13.1).symm
  subst e14
  have e15 := Tr.node.inj e13.2
  have e16 := Tr.node.inj e15.1
  exact absurd (congrArg sz e16.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tr (Psub.l _ _))))))

theorem ref208 (v0 v1 v2 v3 v4 v5 v6 v7 : Tr) : ¬ c4 (node v0 (node (node (node v1 (node v2 (node v3 (node v2 v2)))) (node v3 (node v4 (node (node v1 (node v2 (node v3 (node v2 v2)))) (node v4 v4))))) (node (node v5 (node v6 (node v0 (node v6 v6)))) (node (node (node v1 (node v2 (node v3 (node v2 v2)))) (node v3 (node v4 (node (node v1 (node v2 (node v3 (node v2 v2)))) (node v4 v4))))) (node (node v1 (node v2 (node v3 (node v2 v2)))) (node v3 (node v4 (node (node v1 (node v2 (node v3 (node v2 v2)))) (node v4 v4))))))))) (node v7 v7) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := (e4.1).symm
  subst e5
  exact absurd (congrArg sz e4.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref209 (v0 v1 v2 v3 v4 v5 v6 v7 : Tr) : ¬ c1 v0 (node (node v1 (node (node (node v2 (node v3 (node v4 (node v3 v3)))) (node v4 (node v5 (node (node v2 (node v3 (node v4 (node v3 v3)))) (node v5 v5))))) (node (node v6 (node v7 (node v1 (node v7 v7)))) (node (node (node v2 (node v3 (node v4 (node v3 v3)))) (node v4 (node v5 (node (node v2 (node v3 (node v4 (node v3 v3)))) (node v5 v5))))) (node (node v2 (node v3 (node v4 (node v3 v3)))) (node v4 (node v5 (node (node v2 (node v3 (node v4 (node v3 v3)))) (node v5 v5))))))))) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := (e3.1).symm
  subst e4
  have e5 := e3.2
  subst e5
  have e6 := Tr.node.inj e2.2
  exact absurd (congrArg sz e6.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref210 (v0 v1 v2 v3 v4 v5 v6 v7 : Tr) : ¬ c2 v0 (node (node v1 (node (node (node v2 (node v3 (node v4 (node v3 v3)))) (node v4 (node v5 (node (node v2 (node v3 (node v4 (node v3 v3)))) (node v5 v5))))) (node (node v6 (node v7 (node v1 (node v7 v7)))) (node (node (node v2 (node v3 (node v4 (node v3 v3)))) (node v4 (node v5 (node (node v2 (node v3 (node v4 (node v3 v3)))) (node v5 v5))))) (node (node v2 (node v3 (node v4 (node v3 v3)))) (node v4 (node v5 (node (node v2 (node v3 (node v4 (node v3 v3)))) (node v5 v5))))))))) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref211 (v0 v1 v2 v3 v4 v5 v6 v7 : Tr) : ¬ c3 v0 (node (node v1 (node (node (node v2 (node v3 (node v4 (node v3 v3)))) (node v4 (node v5 (node (node v2 (node v3 (node v4 (node v3 v3)))) (node v5 v5))))) (node (node v6 (node v7 (node v1 (node v7 v7)))) (node (node (node v2 (node v3 (node v4 (node v3 v3)))) (node v4 (node v5 (node (node v2 (node v3 (node v4 (node v3 v3)))) (node v5 v5))))) (node (node v2 (node v3 (node v4 (node v3 v3)))) (node v4 (node v5 (node (node v2 (node v3 (node v4 (node v3 v3)))) (node v5 v5))))))))) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c3_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := (e3.1).symm
  subst e4
  have e5 := e3.2
  subst e5
  have e6 := Tr.node.inj e2.2
  exact absurd (congrArg sz e6.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref212 (v0 v1 v2 v3 v4 v5 v6 v7 : Tr) : ¬ c4 v0 (node (node v1 (node (node (node v2 (node v3 (node v4 (node v3 v3)))) (node v4 (node v5 (node (node v2 (node v3 (node v4 (node v3 v3)))) (node v5 v5))))) (node (node v6 (node v7 (node v1 (node v7 v7)))) (node (node (node v2 (node v3 (node v4 (node v3 v3)))) (node v4 (node v5 (node (node v2 (node v3 (node v4 (node v3 v3)))) (node v5 v5))))) (node (node v2 (node v3 (node v4 (node v3 v3)))) (node v4 (node v5 (node (node v2 (node v3 (node v4 (node v3 v3)))) (node v5 v5))))))))) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := e3.1
  subst e4
  have e5 := e3.2
  subst e5
  have e6 := Tr.node.inj e2.2
  exact absurd (congrArg sz e6.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref213 (v0 v1 v2 v3 v4 v5 v6 v7 : Tr) : ¬ c1 (node v0 (node v1 (node v2 (node v1 v1)))) (node v3 (node (node v2 (node (node (node v4 (node v5 (node v6 (node v5 v5)))) (node v6 (node v7 (node (node v4 (node v5 (node v6 (node v5 v5)))) (node v7 v7))))) (node (node v0 (node v1 (node v2 (node v1 v1)))) (node (node (node v4 (node v5 (node v6 (node v5 v5)))) (node v6 (node v7 (node (node v4 (node v5 (node v6 (node v5 v5)))) (node v7 v7))))) (node (node v4 (node v5 (node v6 (node v5 v5)))) (node v6 (node v7 (node (node v4 (node v5 (node v6 (node v5 v5)))) (node v7 v7))))))))) (node v3 v3))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := (e5.1).symm
  subst e6
  have e7 := Tr.node.inj e5.2
  have e8 := e7.1
  subst e8
  have e9 := Tr.node.inj e7.2
  exact absurd (congrArg sz e9.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref214 (v0 v1 v2 v3 v4 v5 v6 v7 : Tr) : ¬ c2 (node v0 (node v1 (node v2 (node v1 v1)))) (node v3 (node (node v2 (node (node (node v4 (node v5 (node v6 (node v5 v5)))) (node v6 (node v7 (node (node v4 (node v5 (node v6 (node v5 v5)))) (node v7 v7))))) (node (node v0 (node v1 (node v2 (node v1 v1)))) (node (node (node v4 (node v5 (node v6 (node v5 v5)))) (node v6 (node v7 (node (node v4 (node v5 (node v6 (node v5 v5)))) (node v7 v7))))) (node (node v4 (node v5 (node v6 (node v5 v5)))) (node v6 (node v7 (node (node v4 (node v5 (node v6 (node v5 v5)))) (node v7 v7))))))))) (node v3 v3))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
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
  have e9 := Tr.node.inj e7.2
  exact absurd (congrArg sz e9.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref215 (v0 v1 v2 v3 v4 v5 v6 v7 : Tr) : ¬ c3 (node v0 (node v1 (node v2 (node v1 v1)))) (node v3 (node (node v2 (node (node (node v4 (node v5 (node v6 (node v5 v5)))) (node v6 (node v7 (node (node v4 (node v5 (node v6 (node v5 v5)))) (node v7 v7))))) (node (node v0 (node v1 (node v2 (node v1 v1)))) (node (node (node v4 (node v5 (node v6 (node v5 v5)))) (node v6 (node v7 (node (node v4 (node v5 (node v6 (node v5 v5)))) (node v7 v7))))) (node (node v4 (node v5 (node v6 (node v5 v5)))) (node v6 (node v7 (node (node v4 (node v5 (node v6 (node v5 v5)))) (node v7 v7))))))))) (node v3 v3))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c3_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := (e5.1).symm
  subst e6
  have e7 := Tr.node.inj e5.2
  have e8 := e7.1
  subst e8
  have e9 := Tr.node.inj e7.2
  exact absurd (congrArg sz e9.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref216 (v0 v1 v2 v3 v4 v5 v6 v7 : Tr) : ¬ c4 (node v0 (node v1 (node v2 (node v1 v1)))) (node v3 (node (node v2 (node (node (node v4 (node v5 (node v6 (node v5 v5)))) (node v6 (node v7 (node (node v4 (node v5 (node v6 (node v5 v5)))) (node v7 v7))))) (node (node v0 (node v1 (node v2 (node v1 v1)))) (node (node (node v4 (node v5 (node v6 (node v5 v5)))) (node v6 (node v7 (node (node v4 (node v5 (node v6 (node v5 v5)))) (node v7 v7))))) (node (node v4 (node v5 (node v6 (node v5 v5)))) (node v6 (node v7 (node (node v4 (node v5 (node v6 (node v5 v5)))) (node v7 v7))))))))) (node v3 v3))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := (e5.1).symm
  subst e6
  have e7 := Tr.node.inj e5.2
  have e8 := e7.1
  subst e8
  have e9 := Tr.node.inj e7.2
  exact absurd (congrArg sz e9.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref217 (v0 v1 v2 v3 v4 v5 v6 v7 : Tr) : ¬ c1 v0 (node (node v1 (node v2 (node v3 (node v2 v2)))) (node v0 (node (node v3 (node (node (node v4 (node v5 (node v6 (node v5 v5)))) (node v6 (node v7 (node (node v4 (node v5 (node v6 (node v5 v5)))) (node v7 v7))))) (node (node v1 (node v2 (node v3 (node v2 v2)))) (node (node (node v4 (node v5 (node v6 (node v5 v5)))) (node v6 (node v7 (node (node v4 (node v5 (node v6 (node v5 v5)))) (node v7 v7))))) (node (node v4 (node v5 (node v6 (node v5 v5)))) (node v6 (node v7 (node (node v4 (node v5 (node v6 (node v5 v5)))) (node v7 v7))))))))) (node v0 v0)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := (e3.1).symm
  subst e4
  have e5 := e3.2
  subst e5
  have e6 := Tr.node.inj e2.2
  have e7 := Tr.node.inj e6.2
  have e8 := Tr.node.inj e7.1
  have e9 := (e8.1).symm
  subst e9
  have e10 := Tr.node.inj e8.2
  have e11 := e10.1
  subst e11
  have e12 := Tr.node.inj e10.2
  have e13 := Tr.node.inj e12.1
  have e14 := Tr.node.inj e13.1
  have e15 := e14.1
  subst e15
  have e16 := (e14.2).symm
  subst e16
  have e17 := Tr.node.inj e13.2
  exact absurd (congrArg sz e17.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.tr (Psub.l _ _)))))))

theorem ref218 (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 : Tr) : ¬ c1 (node (node (node v0 (node (node (node (node v1 v2) v2) v0) (node v3 (node v0 (node v3 v3))))) v4) (node (node (node v5 (node v6 (node v7 (node v6 v6)))) (node v7 (node v8 (node (node v5 (node v6 (node v7 (node v6 v6)))) (node v8 v8))))) (node v4 (node (node (node v5 (node v6 (node v7 (node v6 v6)))) (node v7 (node v8 (node (node v5 (node v6 (node v7 (node v6 v6)))) (node v8 v8))))) (node (node v5 (node v6 (node v7 (node v6 v6)))) (node v7 (node v8 (node (node v5 (node v6 (node v7 (node v6 v6)))) (node v8 v8))))))))) (node v9 v9) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := (e6.1).symm
  subst e7
  have e8 := (e6.2).symm
  subst e8
  exact absurd (congrArg sz e5.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref219 (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 : Tr) : ¬ c2 (node (node (node v0 (node (node (node (node v1 v2) v2) v0) (node v3 (node v0 (node v3 v3))))) v4) (node (node (node v5 (node v6 (node v7 (node v6 v6)))) (node v7 (node v8 (node (node v5 (node v6 (node v7 (node v6 v6)))) (node v8 v8))))) (node v4 (node (node (node v5 (node v6 (node v7 (node v6 v6)))) (node v7 (node v8 (node (node v5 (node v6 (node v7 (node v6 v6)))) (node v8 v8))))) (node (node v5 (node v6 (node v7 (node v6 v6)))) (node v7 (node v8 (node (node v5 (node v6 (node v7 (node v6 v6)))) (node v8 v8))))))))) (node v9 v9) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  exact absurd (congrArg sz e2.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tr (Psub.tr (Psub.l _ _)))))))

theorem ref220 (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 : Tr) : ¬ c3 (node (node (node v0 (node (node (node (node v1 v2) v2) v0) (node v3 (node v0 (node v3 v3))))) v4) (node (node (node v5 (node v6 (node v7 (node v6 v6)))) (node v7 (node v8 (node (node v5 (node v6 (node v7 (node v6 v6)))) (node v8 v8))))) (node v4 (node (node (node v5 (node v6 (node v7 (node v6 v6)))) (node v7 (node v8 (node (node v5 (node v6 (node v7 (node v6 v6)))) (node v8 v8))))) (node (node v5 (node v6 (node v7 (node v6 v6)))) (node v7 (node v8 (node (node v5 (node v6 (node v7 (node v6 v6)))) (node v8 v8))))))))) (node v9 v9) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c3_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := (e5.1).symm
  subst e6
  have e7 := Tr.node.inj e5.2
  have e8 := Tr.node.inj e7.1
  have e9 := Tr.node.inj e8.1
  have e10 := e9.1
  subst e10
  have e11 := (e9.2).symm
  subst e11
  have e12 := Tr.node.inj e8.2
  have e13 := e12.1
  subst e13
  have e14 := (e12.2).symm
  subst e14
  have e15 := Tr.node.inj e7.2
  have e16 := (e15.1).symm
  subst e16
  have e17 := Tr.node.inj e15.2
  have e18 := Tr.node.inj e17.1
  have e19 := Tr.node.inj e18.1
  exact absurd (congrArg sz e19.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref221 (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 : Tr) : ¬ c4 (node (node (node v0 (node (node (node (node v1 v2) v2) v0) (node v3 (node v0 (node v3 v3))))) v4) (node (node (node v5 (node v6 (node v7 (node v6 v6)))) (node v7 (node v8 (node (node v5 (node v6 (node v7 (node v6 v6)))) (node v8 v8))))) (node v4 (node (node (node v5 (node v6 (node v7 (node v6 v6)))) (node v7 (node v8 (node (node v5 (node v6 (node v7 (node v6 v6)))) (node v8 v8))))) (node (node v5 (node v6 (node v7 (node v6 v6)))) (node v7 (node v8 (node (node v5 (node v6 (node v7 (node v6 v6)))) (node v8 v8))))))))) (node v9 v9) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := (e4.1).symm
  subst e5
  exact absurd (congrArg sz e4.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref222 (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 : Tr) : ¬ c1 v0 (node (node (node (node v1 (node (node (node (node v2 v3) v3) v1) (node v4 (node v1 (node v4 v4))))) v5) (node (node (node v6 (node v7 (node v8 (node v7 v7)))) (node v8 (node v9 (node (node v6 (node v7 (node v8 (node v7 v7)))) (node v9 v9))))) (node v5 (node (node (node v6 (node v7 (node v8 (node v7 v7)))) (node v8 (node v9 (node (node v6 (node v7 (node v8 (node v7 v7)))) (node v9 v9))))) (node (node v6 (node v7 (node v8 (node v7 v7)))) (node v8 (node v9 (node (node v6 (node v7 (node v8 (node v7 v7)))) (node v9 v9))))))))) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  have e7 := e5.2
  subst e7
  have e8 := (e4.2).symm
  subst e8
  have e9 := e3.2
  subst e9
  have e10 := Tr.node.inj e2.2
  exact absurd (congrArg sz e10.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref223 (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 : Tr) : ¬ c2 v0 (node (node (node (node v1 (node (node (node (node v2 v3) v3) v1) (node v4 (node v1 (node v4 v4))))) v5) (node (node (node v6 (node v7 (node v8 (node v7 v7)))) (node v8 (node v9 (node (node v6 (node v7 (node v8 (node v7 v7)))) (node v9 v9))))) (node v5 (node (node (node v6 (node v7 (node v8 (node v7 v7)))) (node v8 (node v9 (node (node v6 (node v7 (node v8 (node v7 v7)))) (node v9 v9))))) (node (node v6 (node v7 (node v8 (node v7 v7)))) (node v8 (node v9 (node (node v6 (node v7 (node v8 (node v7 v7)))) (node v9 v9))))))))) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref224 (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 : Tr) : ¬ c3 v0 (node (node (node (node v1 (node (node (node (node v2 v3) v3) v1) (node v4 (node v1 (node v4 v4))))) v5) (node (node (node v6 (node v7 (node v8 (node v7 v7)))) (node v8 (node v9 (node (node v6 (node v7 (node v8 (node v7 v7)))) (node v9 v9))))) (node v5 (node (node (node v6 (node v7 (node v8 (node v7 v7)))) (node v8 (node v9 (node (node v6 (node v7 (node v8 (node v7 v7)))) (node v9 v9))))) (node (node v6 (node v7 (node v8 (node v7 v7)))) (node v8 (node v9 (node (node v6 (node v7 (node v8 (node v7 v7)))) (node v9 v9))))))))) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c3_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := e4.1
  subst e5
  have e6 := (e4.2).symm
  subst e6
  have e7 := e3.2
  subst e7
  have e8 := Tr.node.inj e2.2
  exact absurd (congrArg sz e8.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref225 (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 : Tr) : ¬ c4 v0 (node (node (node (node v1 (node (node (node (node v2 v3) v3) v1) (node v4 (node v1 (node v4 v4))))) v5) (node (node (node v6 (node v7 (node v8 (node v7 v7)))) (node v8 (node v9 (node (node v6 (node v7 (node v8 (node v7 v7)))) (node v9 v9))))) (node v5 (node (node (node v6 (node v7 (node v8 (node v7 v7)))) (node v8 (node v9 (node (node v6 (node v7 (node v8 (node v7 v7)))) (node v9 v9))))) (node (node v6 (node v7 (node v8 (node v7 v7)))) (node v8 (node v9 (node (node v6 (node v7 (node v8 (node v7 v7)))) (node v9 v9))))))))) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := e3.1
  subst e4
  have e5 := e3.2
  subst e5
  have e6 := Tr.node.inj e2.2
  exact absurd (congrArg sz e6.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref226 (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 : Tr) : ¬ c1 v0 (node v1 (node (node (node (node v2 (node (node (node (node v3 v4) v4) v2) (node v5 (node v2 (node v5 v5))))) v0) (node (node (node v6 (node v7 (node v8 (node v7 v7)))) (node v8 (node v9 (node (node v6 (node v7 (node v8 (node v7 v7)))) (node v9 v9))))) (node v0 (node (node (node v6 (node v7 (node v8 (node v7 v7)))) (node v8 (node v9 (node (node v6 (node v7 (node v8 (node v7 v7)))) (node v9 v9))))) (node (node v6 (node v7 (node v8 (node v7 v7)))) (node v8 (node v9 (node (node v6 (node v7 (node v8 (node v7 v7)))) (node v9 v9))))))))) (node v1 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref227 (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 : Tr) : ¬ c2 v0 (node v1 (node (node (node (node v2 (node (node (node (node v3 v4) v4) v2) (node v5 (node v2 (node v5 v5))))) v0) (node (node (node v6 (node v7 (node v8 (node v7 v7)))) (node v8 (node v9 (node (node v6 (node v7 (node v8 (node v7 v7)))) (node v9 v9))))) (node v0 (node (node (node v6 (node v7 (node v8 (node v7 v7)))) (node v8 (node v9 (node (node v6 (node v7 (node v8 (node v7 v7)))) (node v9 v9))))) (node (node v6 (node v7 (node v8 (node v7 v7)))) (node v8 (node v9 (node (node v6 (node v7 (node v8 (node v7 v7)))) (node v9 v9))))))))) (node v1 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref228 (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 : Tr) : ¬ c3 v0 (node v1 (node (node (node (node v2 (node (node (node (node v3 v4) v4) v2) (node v5 (node v2 (node v5 v5))))) v0) (node (node (node v6 (node v7 (node v8 (node v7 v7)))) (node v8 (node v9 (node (node v6 (node v7 (node v8 (node v7 v7)))) (node v9 v9))))) (node v0 (node (node (node v6 (node v7 (node v8 (node v7 v7)))) (node v8 (node v9 (node (node v6 (node v7 (node v8 (node v7 v7)))) (node v9 v9))))) (node (node v6 (node v7 (node v8 (node v7 v7)))) (node v8 (node v9 (node (node v6 (node v7 (node v8 (node v7 v7)))) (node v9 v9))))))))) (node v1 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c3_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref229 (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 : Tr) : ¬ c4 v0 (node v1 (node (node (node (node v2 (node (node (node (node v3 v4) v4) v2) (node v5 (node v2 (node v5 v5))))) v0) (node (node (node v6 (node v7 (node v8 (node v7 v7)))) (node v8 (node v9 (node (node v6 (node v7 (node v8 (node v7 v7)))) (node v9 v9))))) (node v0 (node (node (node v6 (node v7 (node v8 (node v7 v7)))) (node v8 (node v9 (node (node v6 (node v7 (node v8 (node v7 v7)))) (node v9 v9))))) (node (node v6 (node v7 (node v8 (node v7 v7)))) (node v8 (node v9 (node (node v6 (node v7 (node v8 (node v7 v7)))) (node v9 v9))))))))) (node v1 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref230 (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 : Tr) : ¬ c1 v0 (node v1 (node v0 (node (node (node (node v2 (node (node (node (node v3 v4) v4) v2) (node v5 (node v2 (node v5 v5))))) v1) (node (node (node v6 (node v7 (node v8 (node v7 v7)))) (node v8 (node v9 (node (node v6 (node v7 (node v8 (node v7 v7)))) (node v9 v9))))) (node v1 (node (node (node v6 (node v7 (node v8 (node v7 v7)))) (node v8 (node v9 (node (node v6 (node v7 (node v8 (node v7 v7)))) (node v9 v9))))) (node (node v6 (node v7 (node v8 (node v7 v7)))) (node v8 (node v9 (node (node v6 (node v7 (node v8 (node v7 v7)))) (node v9 v9))))))))) (node v0 v0)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.2
  exact absurd (congrArg sz e5.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.r _ _)))))

theorem ref231 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c1 (node (node v0 v1) (node (node (node v2 (node v3 (node v4 (node v3 v3)))) (node v4 (node v5 (node (node v2 (node v3 (node v4 (node v3 v3)))) (node v5 v5))))) (node v1 (node (node (node v2 (node v3 (node v4 (node v3 v3)))) (node v4 (node v5 (node (node v2 (node v3 (node v4 (node v3 v3)))) (node v5 v5))))) (node (node v2 (node v3 (node v4 (node v3 v3)))) (node v4 (node v5 (node (node v2 (node v3 (node v4 (node v3 v3)))) (node v5 v5))))))))) (node v6 v6) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := (e6.1).symm
  subst e7
  have e8 := (e6.2).symm
  subst e8
  exact absurd (congrArg sz e5.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref232 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c2 (node (node v0 v1) (node (node (node v2 (node v3 (node v4 (node v3 v3)))) (node v4 (node v5 (node (node v2 (node v3 (node v4 (node v3 v3)))) (node v5 v5))))) (node v1 (node (node (node v2 (node v3 (node v4 (node v3 v3)))) (node v4 (node v5 (node (node v2 (node v3 (node v4 (node v3 v3)))) (node v5 v5))))) (node (node v2 (node v3 (node v4 (node v3 v3)))) (node v4 (node v5 (node (node v2 (node v3 (node v4 (node v3 v3)))) (node v5 v5))))))))) (node v6 v6) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  exact absurd (congrArg sz e2.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tr (Psub.tr (Psub.l _ _)))))))

theorem ref233 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c3 (node (node v0 v1) (node (node (node v2 (node v3 (node v4 (node v3 v3)))) (node v4 (node v5 (node (node v2 (node v3 (node v4 (node v3 v3)))) (node v5 v5))))) (node v1 (node (node (node v2 (node v3 (node v4 (node v3 v3)))) (node v4 (node v5 (node (node v2 (node v3 (node v4 (node v3 v3)))) (node v5 v5))))) (node (node v2 (node v3 (node v4 (node v3 v3)))) (node v4 (node v5 (node (node v2 (node v3 (node v4 (node v3 v3)))) (node v5 v5))))))))) (node v6 v6) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c3_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := (e5.1).symm
  subst e6
  have e7 := Tr.node.inj e5.2
  have e8 := Tr.node.inj e7.1
  have e9 := Tr.node.inj e8.1
  have e10 := e9.1
  subst e10
  have e11 := (e9.2).symm
  subst e11
  have e12 := Tr.node.inj e8.2
  have e13 := e12.1
  subst e13
  have e14 := (e12.2).symm
  subst e14
  have e15 := Tr.node.inj e7.2
  have e16 := (e15.1).symm
  subst e16
  have e17 := Tr.node.inj e15.2
  have e18 := Tr.node.inj e17.1
  exact absurd (congrArg sz e18.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tr (Psub.l _ _))))))

theorem ref234 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c4 (node (node v0 v1) (node (node (node v2 (node v3 (node v4 (node v3 v3)))) (node v4 (node v5 (node (node v2 (node v3 (node v4 (node v3 v3)))) (node v5 v5))))) (node v1 (node (node (node v2 (node v3 (node v4 (node v3 v3)))) (node v4 (node v5 (node (node v2 (node v3 (node v4 (node v3 v3)))) (node v5 v5))))) (node (node v2 (node v3 (node v4 (node v3 v3)))) (node v4 (node v5 (node (node v2 (node v3 (node v4 (node v3 v3)))) (node v5 v5))))))))) (node v6 v6) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := (e4.1).symm
  subst e5
  exact absurd (congrArg sz e4.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref235 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c1 v0 (node (node (node v1 v2) (node (node (node v3 (node v4 (node v5 (node v4 v4)))) (node v5 (node v6 (node (node v3 (node v4 (node v5 (node v4 v4)))) (node v6 v6))))) (node v2 (node (node (node v3 (node v4 (node v5 (node v4 v4)))) (node v5 (node v6 (node (node v3 (node v4 (node v5 (node v4 v4)))) (node v6 v6))))) (node (node v3 (node v4 (node v5 (node v4 v4)))) (node v5 (node v6 (node (node v3 (node v4 (node v5 (node v4 v4)))) (node v6 v6))))))))) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := (e4.1).symm
  subst e5
  have e6 := e4.2
  subst e6
  have e7 := e3.2
  subst e7
  have e8 := Tr.node.inj e2.2
  exact absurd (congrArg sz e8.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref236 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c2 v0 (node (node (node v1 v2) (node (node (node v3 (node v4 (node v5 (node v4 v4)))) (node v5 (node v6 (node (node v3 (node v4 (node v5 (node v4 v4)))) (node v6 v6))))) (node v2 (node (node (node v3 (node v4 (node v5 (node v4 v4)))) (node v5 (node v6 (node (node v3 (node v4 (node v5 (node v4 v4)))) (node v6 v6))))) (node (node v3 (node v4 (node v5 (node v4 v4)))) (node v5 (node v6 (node (node v3 (node v4 (node v5 (node v4 v4)))) (node v6 v6))))))))) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref237 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c3 v0 (node (node (node v1 v2) (node (node (node v3 (node v4 (node v5 (node v4 v4)))) (node v5 (node v6 (node (node v3 (node v4 (node v5 (node v4 v4)))) (node v6 v6))))) (node v2 (node (node (node v3 (node v4 (node v5 (node v4 v4)))) (node v5 (node v6 (node (node v3 (node v4 (node v5 (node v4 v4)))) (node v6 v6))))) (node (node v3 (node v4 (node v5 (node v4 v4)))) (node v5 (node v6 (node (node v3 (node v4 (node v5 (node v4 v4)))) (node v6 v6))))))))) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c3_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := e4.1
  subst e5
  have e6 := (e4.2).symm
  subst e6
  have e7 := e3.2
  subst e7
  have e8 := Tr.node.inj e2.2
  exact absurd (congrArg sz e8.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref238 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c4 v0 (node (node (node v1 v2) (node (node (node v3 (node v4 (node v5 (node v4 v4)))) (node v5 (node v6 (node (node v3 (node v4 (node v5 (node v4 v4)))) (node v6 v6))))) (node v2 (node (node (node v3 (node v4 (node v5 (node v4 v4)))) (node v5 (node v6 (node (node v3 (node v4 (node v5 (node v4 v4)))) (node v6 v6))))) (node (node v3 (node v4 (node v5 (node v4 v4)))) (node v5 (node v6 (node (node v3 (node v4 (node v5 (node v4 v4)))) (node v6 v6))))))))) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := e3.1
  subst e4
  have e5 := e3.2
  subst e5
  have e6 := Tr.node.inj e2.2
  exact absurd (congrArg sz e6.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref239 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c1 v0 (node v1 (node (node (node v2 v0) (node (node (node v3 (node v4 (node v5 (node v4 v4)))) (node v5 (node v6 (node (node v3 (node v4 (node v5 (node v4 v4)))) (node v6 v6))))) (node v0 (node (node (node v3 (node v4 (node v5 (node v4 v4)))) (node v5 (node v6 (node (node v3 (node v4 (node v5 (node v4 v4)))) (node v6 v6))))) (node (node v3 (node v4 (node v5 (node v4 v4)))) (node v5 (node v6 (node (node v3 (node v4 (node v5 (node v4 v4)))) (node v6 v6))))))))) (node v1 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref240 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c2 v0 (node v1 (node (node (node v2 v0) (node (node (node v3 (node v4 (node v5 (node v4 v4)))) (node v5 (node v6 (node (node v3 (node v4 (node v5 (node v4 v4)))) (node v6 v6))))) (node v0 (node (node (node v3 (node v4 (node v5 (node v4 v4)))) (node v5 (node v6 (node (node v3 (node v4 (node v5 (node v4 v4)))) (node v6 v6))))) (node (node v3 (node v4 (node v5 (node v4 v4)))) (node v5 (node v6 (node (node v3 (node v4 (node v5 (node v4 v4)))) (node v6 v6))))))))) (node v1 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref241 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c3 v0 (node v1 (node (node (node v2 v0) (node (node (node v3 (node v4 (node v5 (node v4 v4)))) (node v5 (node v6 (node (node v3 (node v4 (node v5 (node v4 v4)))) (node v6 v6))))) (node v0 (node (node (node v3 (node v4 (node v5 (node v4 v4)))) (node v5 (node v6 (node (node v3 (node v4 (node v5 (node v4 v4)))) (node v6 v6))))) (node (node v3 (node v4 (node v5 (node v4 v4)))) (node v5 (node v6 (node (node v3 (node v4 (node v5 (node v4 v4)))) (node v6 v6))))))))) (node v1 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c3_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref242 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c4 v0 (node v1 (node (node (node v2 v0) (node (node (node v3 (node v4 (node v5 (node v4 v4)))) (node v5 (node v6 (node (node v3 (node v4 (node v5 (node v4 v4)))) (node v6 v6))))) (node v0 (node (node (node v3 (node v4 (node v5 (node v4 v4)))) (node v5 (node v6 (node (node v3 (node v4 (node v5 (node v4 v4)))) (node v6 v6))))) (node (node v3 (node v4 (node v5 (node v4 v4)))) (node v5 (node v6 (node (node v3 (node v4 (node v5 (node v4 v4)))) (node v6 v6))))))))) (node v1 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref243 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c1 v0 (node v1 (node v0 (node (node (node v2 v1) (node (node (node v3 (node v4 (node v5 (node v4 v4)))) (node v5 (node v6 (node (node v3 (node v4 (node v5 (node v4 v4)))) (node v6 v6))))) (node v1 (node (node (node v3 (node v4 (node v5 (node v4 v4)))) (node v5 (node v6 (node (node v3 (node v4 (node v5 (node v4 v4)))) (node v6 v6))))) (node (node v3 (node v4 (node v5 (node v4 v4)))) (node v5 (node v6 (node (node v3 (node v4 (node v5 (node v4 v4)))) (node v6 v6))))))))) (node v0 v0)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.2
  exact absurd (congrArg sz e5.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.r _ _)))))

theorem ref244 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 (node (node (node v0 (node v1 (node v2 (node v1 v1)))) (node v2 (node v3 (node (node v0 (node v1 (node v2 (node v1 v1)))) (node v3 v3))))) v4) (node v5 (node v4 (node v5 v5))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.r _ _)))

theorem ref245 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 (node (node (node v0 (node v1 (node v2 (node v1 v1)))) (node v2 (node v3 (node (node v0 (node v1 (node v2 (node v1 v1)))) (node v3 v3))))) v4) (node v5 (node v4 (node v5 v5))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.r _ _)))

theorem ref246 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c3 (node (node (node v0 (node v1 (node v2 (node v1 v1)))) (node v2 (node v3 (node (node v0 (node v1 (node v2 (node v1 v1)))) (node v3 v3))))) v4) (node v5 (node v4 (node v5 v5))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c3_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.r _ _)))

theorem ref247 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c4 (node (node (node v0 (node v1 (node v2 (node v1 v1)))) (node v2 (node v3 (node (node v0 (node v1 (node v2 (node v1 v1)))) (node v3 v3))))) v4) (node v5 (node v4 (node v5 v5))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.r _ _)))

theorem ref248 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 v0 (node (node (node (node v1 (node v2 (node v3 (node v2 v2)))) (node v3 (node v4 (node (node v1 (node v2 (node v3 (node v2 v2)))) (node v4 v4))))) v5) (node v0 (node v5 (node v0 v0)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  have e7 := e5.2
  subst e7
  have e8 := Tr.node.inj e4.2
  have e9 := (e8.1).symm
  subst e9
  have e10 := Tr.node.inj e8.2
  have e11 := (e10.1).symm
  subst e11
  have e12 := Tr.node.inj e10.2
  exact absurd (congrArg sz e12.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref249 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 v0 (node (node (node (node v1 (node v2 (node v3 (node v2 v2)))) (node v3 (node v4 (node (node v1 (node v2 (node v3 (node v2 v2)))) (node v4 v4))))) v5) (node v0 (node v5 (node v0 v0)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.2
  exact absurd (congrArg sz e5.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.tl (Psub.r _ _))))))

theorem ref250 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c3 v0 (node (node (node (node v1 (node v2 (node v3 (node v2 v2)))) (node v3 (node v4 (node (node v1 (node v2 (node v3 (node v2 v2)))) (node v4 v4))))) v5) (node v0 (node v5 (node v0 v0)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c3_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  exact absurd (congrArg sz e6.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.tr (Psub.l _ _))))))

theorem ref251 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 v0 (node (node (node v1 (node (node (node (node v2 v3) v3) v1) (node v4 (node v1 (node v4 v4))))) v0) (node v5 (node v0 (node v5 v5)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := (e4.1).symm
  subst e5
  exact absurd (congrArg sz e4.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.r _ _)))))

theorem ref252 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 v0 (node (node (node v1 (node (node (node (node v2 v3) v3) v1) (node v4 (node v1 (node v4 v4))))) v0) (node v5 (node v0 (node v5 v5)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := (e4.1).symm
  subst e5
  have e6 := Tr.node.inj e4.2
  exact absurd (congrArg sz e6.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.tl (Psub.r _ _))))))

theorem ref253 (v0 v1 v2 v3 v4 v5 : Tr) (hn : ¬ c3 v0 (node (node (node v1 (node (node (node (node v2 v3) v3) v1) (node v4 (node v1 (node v4 v4))))) v0) (node v5 (node v0 (node v5 v5))))) : ¬ c4 v0 (node (node (node v1 (node (node (node (node v2 v3) v3) v1) (node v4 (node v1 (node v4 v4))))) v0) (node v5 (node v0 (node v5 v5)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := e3.1
  subst e4
  have e5 := e3.2
  subst e5
  have e6 := Tr.node.inj e2.2
  have e7 := (e6.1).symm
  subst e7
  exact hn (c3_intro v0 v1 v2 v3 v4 v0)

theorem ref254 (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 : Tr) : ¬ c1 (node (node (node (node v0 v1) v1) v2) (node (node v3 (node (node (node v4 (node (node (node (node v5 v6) v6) v4) (node v7 (node v4 (node v7 v7))))) v3) (node v8 (node v3 (node v8 v8))))) (node v2 (node (node v3 (node (node (node v4 (node (node (node (node v5 v6) v6) v4) (node v7 (node v4 (node v7 v7))))) v3) (node v8 (node v3 (node v8 v8))))) (node v3 (node (node (node v4 (node (node (node (node v5 v6) v6) v4) (node v7 (node v4 (node v7 v7))))) v3) (node v8 (node v3 (node v8 v8))))))))) (node v9 v9) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := (e6.1).symm
  subst e7
  have e8 := (e6.2).symm
  subst e8
  exact absurd (congrArg sz e5.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref255 (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 : Tr) : ¬ c2 (node (node (node (node v0 v1) v1) v2) (node (node v3 (node (node (node v4 (node (node (node (node v5 v6) v6) v4) (node v7 (node v4 (node v7 v7))))) v3) (node v8 (node v3 (node v8 v8))))) (node v2 (node (node v3 (node (node (node v4 (node (node (node (node v5 v6) v6) v4) (node v7 (node v4 (node v7 v7))))) v3) (node v8 (node v3 (node v8 v8))))) (node v3 (node (node (node v4 (node (node (node (node v5 v6) v6) v4) (node v7 (node v4 (node v7 v7))))) v3) (node v8 (node v3 (node v8 v8))))))))) (node v9 v9) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  exact absurd (congrArg sz e2.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tr (Psub.tr (Psub.l _ _)))))))

theorem ref256 (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 : Tr) : ¬ c3 (node (node (node (node v0 v1) v1) v2) (node (node v3 (node (node (node v4 (node (node (node (node v5 v6) v6) v4) (node v7 (node v4 (node v7 v7))))) v3) (node v8 (node v3 (node v8 v8))))) (node v2 (node (node v3 (node (node (node v4 (node (node (node (node v5 v6) v6) v4) (node v7 (node v4 (node v7 v7))))) v3) (node v8 (node v3 (node v8 v8))))) (node v3 (node (node (node v4 (node (node (node (node v5 v6) v6) v4) (node v7 (node v4 (node v7 v7))))) v3) (node v8 (node v3 (node v8 v8))))))))) (node v9 v9) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c3_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := (e5.1).symm
  subst e6
  have e7 := Tr.node.inj e5.2
  have e8 := Tr.node.inj e7.1
  have e9 := e8.1
  subst e9
  have e10 := Tr.node.inj e8.2
  have e11 := Tr.node.inj e10.1
  have e12 := Tr.node.inj e11.1
  have e13 := e12.1
  subst e13
  have e14 := (e12.2).symm
  subst e14
  have e15 := Tr.node.inj e11.2
  have e16 := Tr.node.inj e15.1
  have e17 := e16.1
  subst e17
  have e18 := e16.2
  subst e18
  exact absurd (congrArg sz e15.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref257 (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 : Tr) : ¬ c4 (node (node (node (node v0 v1) v1) v2) (node (node v3 (node (node (node v4 (node (node (node (node v5 v6) v6) v4) (node v7 (node v4 (node v7 v7))))) v3) (node v8 (node v3 (node v8 v8))))) (node v2 (node (node v3 (node (node (node v4 (node (node (node (node v5 v6) v6) v4) (node v7 (node v4 (node v7 v7))))) v3) (node v8 (node v3 (node v8 v8))))) (node v3 (node (node (node v4 (node (node (node (node v5 v6) v6) v4) (node v7 (node v4 (node v7 v7))))) v3) (node v8 (node v3 (node v8 v8))))))))) (node v9 v9) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := (e4.1).symm
  subst e5
  exact absurd (congrArg sz e4.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref258 (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 : Tr) : ¬ c1 v0 (node (node (node (node (node v1 v2) v2) v3) (node (node v4 (node (node (node v5 (node (node (node (node v6 v7) v7) v5) (node v8 (node v5 (node v8 v8))))) v4) (node v9 (node v4 (node v9 v9))))) (node v3 (node (node v4 (node (node (node v5 (node (node (node (node v6 v7) v7) v5) (node v8 (node v5 (node v8 v8))))) v4) (node v9 (node v4 (node v9 v9))))) (node v4 (node (node (node v5 (node (node (node (node v6 v7) v7) v5) (node v8 (node v5 (node v8 v8))))) v4) (node v9 (node v4 (node v9 v9))))))))) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  have e7 := e5.2
  subst e7
  have e8 := (e4.2).symm
  subst e8
  have e9 := e3.2
  subst e9
  have e10 := Tr.node.inj e2.2
  exact absurd (congrArg sz e10.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref259 (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 : Tr) : ¬ c2 v0 (node (node (node (node (node v1 v2) v2) v3) (node (node v4 (node (node (node v5 (node (node (node (node v6 v7) v7) v5) (node v8 (node v5 (node v8 v8))))) v4) (node v9 (node v4 (node v9 v9))))) (node v3 (node (node v4 (node (node (node v5 (node (node (node (node v6 v7) v7) v5) (node v8 (node v5 (node v8 v8))))) v4) (node v9 (node v4 (node v9 v9))))) (node v4 (node (node (node v5 (node (node (node (node v6 v7) v7) v5) (node v8 (node v5 (node v8 v8))))) v4) (node v9 (node v4 (node v9 v9))))))))) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref260 (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 : Tr) : ¬ c3 v0 (node (node (node (node (node v1 v2) v2) v3) (node (node v4 (node (node (node v5 (node (node (node (node v6 v7) v7) v5) (node v8 (node v5 (node v8 v8))))) v4) (node v9 (node v4 (node v9 v9))))) (node v3 (node (node v4 (node (node (node v5 (node (node (node (node v6 v7) v7) v5) (node v8 (node v5 (node v8 v8))))) v4) (node v9 (node v4 (node v9 v9))))) (node v4 (node (node (node v5 (node (node (node (node v6 v7) v7) v5) (node v8 (node v5 (node v8 v8))))) v4) (node v9 (node v4 (node v9 v9))))))))) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c3_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := e4.1
  subst e5
  have e6 := (e4.2).symm
  subst e6
  have e7 := e3.2
  subst e7
  have e8 := Tr.node.inj e2.2
  exact absurd (congrArg sz e8.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref261 (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 : Tr) : ¬ c4 v0 (node (node (node (node (node v1 v2) v2) v3) (node (node v4 (node (node (node v5 (node (node (node (node v6 v7) v7) v5) (node v8 (node v5 (node v8 v8))))) v4) (node v9 (node v4 (node v9 v9))))) (node v3 (node (node v4 (node (node (node v5 (node (node (node (node v6 v7) v7) v5) (node v8 (node v5 (node v8 v8))))) v4) (node v9 (node v4 (node v9 v9))))) (node v4 (node (node (node v5 (node (node (node (node v6 v7) v7) v5) (node v8 (node v5 (node v8 v8))))) v4) (node v9 (node v4 (node v9 v9))))))))) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := e3.1
  subst e4
  have e5 := e3.2
  subst e5
  have e6 := Tr.node.inj e2.2
  exact absurd (congrArg sz e6.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref262 (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 : Tr) : ¬ c1 v0 (node v1 (node (node (node (node (node v2 v3) v3) v0) (node (node v4 (node (node (node v5 (node (node (node (node v6 v7) v7) v5) (node v8 (node v5 (node v8 v8))))) v4) (node v9 (node v4 (node v9 v9))))) (node v0 (node (node v4 (node (node (node v5 (node (node (node (node v6 v7) v7) v5) (node v8 (node v5 (node v8 v8))))) v4) (node v9 (node v4 (node v9 v9))))) (node v4 (node (node (node v5 (node (node (node (node v6 v7) v7) v5) (node v8 (node v5 (node v8 v8))))) v4) (node v9 (node v4 (node v9 v9))))))))) (node v1 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref263 (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 : Tr) : ¬ c2 v0 (node v1 (node (node (node (node (node v2 v3) v3) v0) (node (node v4 (node (node (node v5 (node (node (node (node v6 v7) v7) v5) (node v8 (node v5 (node v8 v8))))) v4) (node v9 (node v4 (node v9 v9))))) (node v0 (node (node v4 (node (node (node v5 (node (node (node (node v6 v7) v7) v5) (node v8 (node v5 (node v8 v8))))) v4) (node v9 (node v4 (node v9 v9))))) (node v4 (node (node (node v5 (node (node (node (node v6 v7) v7) v5) (node v8 (node v5 (node v8 v8))))) v4) (node v9 (node v4 (node v9 v9))))))))) (node v1 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref264 (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 : Tr) : ¬ c3 v0 (node v1 (node (node (node (node (node v2 v3) v3) v0) (node (node v4 (node (node (node v5 (node (node (node (node v6 v7) v7) v5) (node v8 (node v5 (node v8 v8))))) v4) (node v9 (node v4 (node v9 v9))))) (node v0 (node (node v4 (node (node (node v5 (node (node (node (node v6 v7) v7) v5) (node v8 (node v5 (node v8 v8))))) v4) (node v9 (node v4 (node v9 v9))))) (node v4 (node (node (node v5 (node (node (node (node v6 v7) v7) v5) (node v8 (node v5 (node v8 v8))))) v4) (node v9 (node v4 (node v9 v9))))))))) (node v1 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c3_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref265 (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 : Tr) : ¬ c4 v0 (node v1 (node (node (node (node (node v2 v3) v3) v0) (node (node v4 (node (node (node v5 (node (node (node (node v6 v7) v7) v5) (node v8 (node v5 (node v8 v8))))) v4) (node v9 (node v4 (node v9 v9))))) (node v0 (node (node v4 (node (node (node v5 (node (node (node (node v6 v7) v7) v5) (node v8 (node v5 (node v8 v8))))) v4) (node v9 (node v4 (node v9 v9))))) (node v4 (node (node (node v5 (node (node (node (node v6 v7) v7) v5) (node v8 (node v5 (node v8 v8))))) v4) (node v9 (node v4 (node v9 v9))))))))) (node v1 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref266 (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 : Tr) : ¬ c1 v0 (node v1 (node v0 (node (node (node (node (node v2 v3) v3) v1) (node (node v4 (node (node (node v5 (node (node (node (node v6 v7) v7) v5) (node v8 (node v5 (node v8 v8))))) v4) (node v9 (node v4 (node v9 v9))))) (node v1 (node (node v4 (node (node (node v5 (node (node (node (node v6 v7) v7) v5) (node v8 (node v5 (node v8 v8))))) v4) (node v9 (node v4 (node v9 v9))))) (node v4 (node (node (node v5 (node (node (node (node v6 v7) v7) v5) (node v8 (node v5 (node v8 v8))))) v4) (node v9 (node v4 (node v9 v9))))))))) (node v0 v0)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.2
  exact absurd (congrArg sz e5.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.r _ _)))))

theorem ref267 (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 : Tr) : ¬ c1 (node v0 (node (node v1 (node (node (node v2 (node (node (node (node v3 v4) v4) v2) (node v5 (node v2 (node v5 v5))))) v1) (node v6 (node v1 (node v6 v6))))) (node (node v7 (node v8 (node v0 (node v8 v8)))) (node (node v1 (node (node (node v2 (node (node (node (node v3 v4) v4) v2) (node v5 (node v2 (node v5 v5))))) v1) (node v6 (node v1 (node v6 v6))))) (node v1 (node (node (node v2 (node (node (node (node v3 v4) v4) v2) (node v5 (node v2 (node v5 v5))))) v1) (node v6 (node v1 (node v6 v6))))))))) (node v9 v9) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  exact absurd (congrArg sz e5.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tr (Psub.tr (Psub.tl (Psub.r _ _))))))))

theorem ref268 (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 : Tr) : ¬ c2 (node v0 (node (node v1 (node (node (node v2 (node (node (node (node v3 v4) v4) v2) (node v5 (node v2 (node v5 v5))))) v1) (node v6 (node v1 (node v6 v6))))) (node (node v7 (node v8 (node v0 (node v8 v8)))) (node (node v1 (node (node (node v2 (node (node (node (node v3 v4) v4) v2) (node v5 (node v2 (node v5 v5))))) v1) (node v6 (node v1 (node v6 v6))))) (node v1 (node (node (node v2 (node (node (node (node v3 v4) v4) v2) (node v5 (node v2 (node v5 v5))))) v1) (node v6 (node v1 (node v6 v6))))))))) (node v9 v9) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  exact absurd (congrArg sz e2.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tr (Psub.tr (Psub.l _ _)))))))

theorem ref269 (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 : Tr) : ¬ c3 (node v0 (node (node v1 (node (node (node v2 (node (node (node (node v3 v4) v4) v2) (node v5 (node v2 (node v5 v5))))) v1) (node v6 (node v1 (node v6 v6))))) (node (node v7 (node v8 (node v0 (node v8 v8)))) (node (node v1 (node (node (node v2 (node (node (node (node v3 v4) v4) v2) (node v5 (node v2 (node v5 v5))))) v1) (node v6 (node v1 (node v6 v6))))) (node v1 (node (node (node v2 (node (node (node (node v3 v4) v4) v2) (node v5 (node v2 (node v5 v5))))) v1) (node v6 (node v1 (node v6 v6))))))))) (node v9 v9) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c3_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := (e5.1).symm
  subst e6
  have e7 := Tr.node.inj e5.2
  have e8 := Tr.node.inj e7.1
  have e9 := e8.1
  subst e9
  have e10 := (e8.2).symm
  subst e10
  have e11 := Tr.node.inj e7.2
  have e12 := (e11.1).symm
  subst e12
  have e13 := Tr.node.inj e11.2
  have e14 := Tr.node.inj e13.1
  have e15 := Tr.node.inj e14.1
  have e16 := Tr.node.inj e15.1
  have e17 := e16.1
  subst e17
  have e18 := e16.2
  subst e18
  have e19 := Tr.node.inj e15.2
  have e20 := Tr.node.inj e19.1
  have e21 := (e20.1).symm
  subst e21
  have e22 := Tr.node.inj e20.2
  have e23 := Tr.node.inj e22.1
  exact absurd (congrArg sz e23.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref270 (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 : Tr) : ¬ c4 (node v0 (node (node v1 (node (node (node v2 (node (node (node (node v3 v4) v4) v2) (node v5 (node v2 (node v5 v5))))) v1) (node v6 (node v1 (node v6 v6))))) (node (node v7 (node v8 (node v0 (node v8 v8)))) (node (node v1 (node (node (node v2 (node (node (node (node v3 v4) v4) v2) (node v5 (node v2 (node v5 v5))))) v1) (node v6 (node v1 (node v6 v6))))) (node v1 (node (node (node v2 (node (node (node (node v3 v4) v4) v2) (node v5 (node v2 (node v5 v5))))) v1) (node v6 (node v1 (node v6 v6))))))))) (node v9 v9) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := (e4.1).symm
  subst e5
  exact absurd (congrArg sz e4.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref271 (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 : Tr) : ¬ c1 v0 (node (node v1 (node (node v2 (node (node (node v3 (node (node (node (node v4 v5) v5) v3) (node v6 (node v3 (node v6 v6))))) v2) (node v7 (node v2 (node v7 v7))))) (node (node v8 (node v9 (node v1 (node v9 v9)))) (node (node v2 (node (node (node v3 (node (node (node (node v4 v5) v5) v3) (node v6 (node v3 (node v6 v6))))) v2) (node v7 (node v2 (node v7 v7))))) (node v2 (node (node (node v3 (node (node (node (node v4 v5) v5) v3) (node v6 (node v3 (node v6 v6))))) v2) (node v7 (node v2 (node v7 v7))))))))) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := (e3.1).symm
  subst e4
  have e5 := e3.2
  subst e5
  have e6 := Tr.node.inj e2.2
  exact absurd (congrArg sz e6.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref272 (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 : Tr) : ¬ c2 v0 (node (node v1 (node (node v2 (node (node (node v3 (node (node (node (node v4 v5) v5) v3) (node v6 (node v3 (node v6 v6))))) v2) (node v7 (node v2 (node v7 v7))))) (node (node v8 (node v9 (node v1 (node v9 v9)))) (node (node v2 (node (node (node v3 (node (node (node (node v4 v5) v5) v3) (node v6 (node v3 (node v6 v6))))) v2) (node v7 (node v2 (node v7 v7))))) (node v2 (node (node (node v3 (node (node (node (node v4 v5) v5) v3) (node v6 (node v3 (node v6 v6))))) v2) (node v7 (node v2 (node v7 v7))))))))) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref273 (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 : Tr) : ¬ c3 v0 (node (node v1 (node (node v2 (node (node (node v3 (node (node (node (node v4 v5) v5) v3) (node v6 (node v3 (node v6 v6))))) v2) (node v7 (node v2 (node v7 v7))))) (node (node v8 (node v9 (node v1 (node v9 v9)))) (node (node v2 (node (node (node v3 (node (node (node (node v4 v5) v5) v3) (node v6 (node v3 (node v6 v6))))) v2) (node v7 (node v2 (node v7 v7))))) (node v2 (node (node (node v3 (node (node (node (node v4 v5) v5) v3) (node v6 (node v3 (node v6 v6))))) v2) (node v7 (node v2 (node v7 v7))))))))) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c3_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := (e3.1).symm
  subst e4
  have e5 := e3.2
  subst e5
  have e6 := Tr.node.inj e2.2
  exact absurd (congrArg sz e6.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref274 (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 : Tr) : ¬ c4 v0 (node (node v1 (node (node v2 (node (node (node v3 (node (node (node (node v4 v5) v5) v3) (node v6 (node v3 (node v6 v6))))) v2) (node v7 (node v2 (node v7 v7))))) (node (node v8 (node v9 (node v1 (node v9 v9)))) (node (node v2 (node (node (node v3 (node (node (node (node v4 v5) v5) v3) (node v6 (node v3 (node v6 v6))))) v2) (node v7 (node v2 (node v7 v7))))) (node v2 (node (node (node v3 (node (node (node (node v4 v5) v5) v3) (node v6 (node v3 (node v6 v6))))) v2) (node v7 (node v2 (node v7 v7))))))))) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := e3.1
  subst e4
  have e5 := e3.2
  subst e5
  have e6 := Tr.node.inj e2.2
  exact absurd (congrArg sz e6.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref275 (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 : Tr) : ¬ c1 (node v0 (node v1 (node v2 (node v1 v1)))) (node v3 (node (node v2 (node (node v4 (node (node (node v5 (node (node (node (node v6 v7) v7) v5) (node v8 (node v5 (node v8 v8))))) v4) (node v9 (node v4 (node v9 v9))))) (node (node v0 (node v1 (node v2 (node v1 v1)))) (node (node v4 (node (node (node v5 (node (node (node (node v6 v7) v7) v5) (node v8 (node v5 (node v8 v8))))) v4) (node v9 (node v4 (node v9 v9))))) (node v4 (node (node (node v5 (node (node (node (node v6 v7) v7) v5) (node v8 (node v5 (node v8 v8))))) v4) (node v9 (node v4 (node v9 v9))))))))) (node v3 v3))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := (e5.1).symm
  subst e6
  have e7 := Tr.node.inj e5.2
  have e8 := e7.1
  subst e8
  have e9 := Tr.node.inj e7.2
  exact absurd (congrArg sz e9.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref276 (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 : Tr) : ¬ c2 (node v0 (node v1 (node v2 (node v1 v1)))) (node v3 (node (node v2 (node (node v4 (node (node (node v5 (node (node (node (node v6 v7) v7) v5) (node v8 (node v5 (node v8 v8))))) v4) (node v9 (node v4 (node v9 v9))))) (node (node v0 (node v1 (node v2 (node v1 v1)))) (node (node v4 (node (node (node v5 (node (node (node (node v6 v7) v7) v5) (node v8 (node v5 (node v8 v8))))) v4) (node v9 (node v4 (node v9 v9))))) (node v4 (node (node (node v5 (node (node (node (node v6 v7) v7) v5) (node v8 (node v5 (node v8 v8))))) v4) (node v9 (node v4 (node v9 v9))))))))) (node v3 v3))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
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
  have e9 := Tr.node.inj e7.2
  exact absurd (congrArg sz e9.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref277 (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 : Tr) : ¬ c3 (node v0 (node v1 (node v2 (node v1 v1)))) (node v3 (node (node v2 (node (node v4 (node (node (node v5 (node (node (node (node v6 v7) v7) v5) (node v8 (node v5 (node v8 v8))))) v4) (node v9 (node v4 (node v9 v9))))) (node (node v0 (node v1 (node v2 (node v1 v1)))) (node (node v4 (node (node (node v5 (node (node (node (node v6 v7) v7) v5) (node v8 (node v5 (node v8 v8))))) v4) (node v9 (node v4 (node v9 v9))))) (node v4 (node (node (node v5 (node (node (node (node v6 v7) v7) v5) (node v8 (node v5 (node v8 v8))))) v4) (node v9 (node v4 (node v9 v9))))))))) (node v3 v3))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c3_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := (e5.1).symm
  subst e6
  have e7 := Tr.node.inj e5.2
  have e8 := e7.1
  subst e8
  have e9 := Tr.node.inj e7.2
  exact absurd (congrArg sz e9.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref278 (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 : Tr) : ¬ c4 (node v0 (node v1 (node v2 (node v1 v1)))) (node v3 (node (node v2 (node (node v4 (node (node (node v5 (node (node (node (node v6 v7) v7) v5) (node v8 (node v5 (node v8 v8))))) v4) (node v9 (node v4 (node v9 v9))))) (node (node v0 (node v1 (node v2 (node v1 v1)))) (node (node v4 (node (node (node v5 (node (node (node (node v6 v7) v7) v5) (node v8 (node v5 (node v8 v8))))) v4) (node v9 (node v4 (node v9 v9))))) (node v4 (node (node (node v5 (node (node (node (node v6 v7) v7) v5) (node v8 (node v5 (node v8 v8))))) v4) (node v9 (node v4 (node v9 v9))))))))) (node v3 v3))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := (e5.1).symm
  subst e6
  have e7 := Tr.node.inj e5.2
  have e8 := e7.1
  subst e8
  have e9 := Tr.node.inj e7.2
  exact absurd (congrArg sz e9.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref279 (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 : Tr) : ¬ c1 v0 (node (node v1 (node v2 (node v3 (node v2 v2)))) (node v0 (node (node v3 (node (node v4 (node (node (node v5 (node (node (node (node v6 v7) v7) v5) (node v8 (node v5 (node v8 v8))))) v4) (node v9 (node v4 (node v9 v9))))) (node (node v1 (node v2 (node v3 (node v2 v2)))) (node (node v4 (node (node (node v5 (node (node (node (node v6 v7) v7) v5) (node v8 (node v5 (node v8 v8))))) v4) (node v9 (node v4 (node v9 v9))))) (node v4 (node (node (node v5 (node (node (node (node v6 v7) v7) v5) (node v8 (node v5 (node v8 v8))))) v4) (node v9 (node v4 (node v9 v9))))))))) (node v0 v0)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := (e3.1).symm
  subst e4
  have e5 := e3.2
  subst e5
  have e6 := Tr.node.inj e2.2
  have e7 := Tr.node.inj e6.2
  have e8 := Tr.node.inj e7.1
  have e9 := (e8.1).symm
  subst e9
  have e10 := Tr.node.inj e8.2
  have e11 := e10.1
  subst e11
  have e12 := Tr.node.inj e10.2
  have e13 := Tr.node.inj e12.1
  have e14 := e13.1
  subst e14
  have e15 := Tr.node.inj e13.2
  have e16 := Tr.node.inj e15.1
  have e17 := Tr.node.inj e16.1
  have e18 := e17.1
  subst e18
  exact absurd (congrArg sz e17.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.r _ _)))))

theorem ref280 (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 : Tr) : ¬ c1 (node (node (node v0 (node (node (node (node v1 v2) v2) v0) (node v3 (node v0 (node v3 v3))))) v4) (node (node v5 (node (node (node v6 (node (node (node (node v7 v8) v8) v6) (node v9 (node v6 (node v9 v9))))) v5) (node v10 (node v5 (node v10 v10))))) (node v4 (node (node v5 (node (node (node v6 (node (node (node (node v7 v8) v8) v6) (node v9 (node v6 (node v9 v9))))) v5) (node v10 (node v5 (node v10 v10))))) (node v5 (node (node (node v6 (node (node (node (node v7 v8) v8) v6) (node v9 (node v6 (node v9 v9))))) v5) (node v10 (node v5 (node v10 v10))))))))) (node v11 v11) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := (e6.1).symm
  subst e7
  have e8 := (e6.2).symm
  subst e8
  exact absurd (congrArg sz e5.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref281 (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 : Tr) : ¬ c2 (node (node (node v0 (node (node (node (node v1 v2) v2) v0) (node v3 (node v0 (node v3 v3))))) v4) (node (node v5 (node (node (node v6 (node (node (node (node v7 v8) v8) v6) (node v9 (node v6 (node v9 v9))))) v5) (node v10 (node v5 (node v10 v10))))) (node v4 (node (node v5 (node (node (node v6 (node (node (node (node v7 v8) v8) v6) (node v9 (node v6 (node v9 v9))))) v5) (node v10 (node v5 (node v10 v10))))) (node v5 (node (node (node v6 (node (node (node (node v7 v8) v8) v6) (node v9 (node v6 (node v9 v9))))) v5) (node v10 (node v5 (node v10 v10))))))))) (node v11 v11) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  exact absurd (congrArg sz e2.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tr (Psub.tr (Psub.l _ _)))))))

theorem ref282 (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 : Tr) : ¬ c3 (node (node (node v0 (node (node (node (node v1 v2) v2) v0) (node v3 (node v0 (node v3 v3))))) v4) (node (node v5 (node (node (node v6 (node (node (node (node v7 v8) v8) v6) (node v9 (node v6 (node v9 v9))))) v5) (node v10 (node v5 (node v10 v10))))) (node v4 (node (node v5 (node (node (node v6 (node (node (node (node v7 v8) v8) v6) (node v9 (node v6 (node v9 v9))))) v5) (node v10 (node v5 (node v10 v10))))) (node v5 (node (node (node v6 (node (node (node (node v7 v8) v8) v6) (node v9 (node v6 (node v9 v9))))) v5) (node v10 (node v5 (node v10 v10))))))))) (node v11 v11) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c3_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := (e5.1).symm
  subst e6
  have e7 := Tr.node.inj e5.2
  have e8 := Tr.node.inj e7.1
  have e9 := e8.1
  subst e9
  have e10 := Tr.node.inj e8.2
  have e11 := Tr.node.inj e10.1
  have e12 := (e11.1).symm
  subst e12
  have e13 := Tr.node.inj e11.2
  have e14 := Tr.node.inj e13.1
  have e15 := e14.1
  subst e15
  have e16 := e14.2
  subst e16
  have e17 := Tr.node.inj e13.2
  have e18 := e17.1
  subst e18
  have e19 := Tr.node.inj e17.2
  have e20 := Tr.node.inj e19.1
  have e21 := (e20.1).symm
  subst e21
  have e22 := Tr.node.inj e20.2
  have e23 := Tr.node.inj e22.1
  exact absurd (congrArg sz e23.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref283 (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 : Tr) : ¬ c4 (node (node (node v0 (node (node (node (node v1 v2) v2) v0) (node v3 (node v0 (node v3 v3))))) v4) (node (node v5 (node (node (node v6 (node (node (node (node v7 v8) v8) v6) (node v9 (node v6 (node v9 v9))))) v5) (node v10 (node v5 (node v10 v10))))) (node v4 (node (node v5 (node (node (node v6 (node (node (node (node v7 v8) v8) v6) (node v9 (node v6 (node v9 v9))))) v5) (node v10 (node v5 (node v10 v10))))) (node v5 (node (node (node v6 (node (node (node (node v7 v8) v8) v6) (node v9 (node v6 (node v9 v9))))) v5) (node v10 (node v5 (node v10 v10))))))))) (node v11 v11) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := (e4.1).symm
  subst e5
  exact absurd (congrArg sz e4.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref284 (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 : Tr) : ¬ c1 v0 (node (node (node (node v1 (node (node (node (node v2 v3) v3) v1) (node v4 (node v1 (node v4 v4))))) v5) (node (node v6 (node (node (node v7 (node (node (node (node v8 v9) v9) v7) (node v10 (node v7 (node v10 v10))))) v6) (node v11 (node v6 (node v11 v11))))) (node v5 (node (node v6 (node (node (node v7 (node (node (node (node v8 v9) v9) v7) (node v10 (node v7 (node v10 v10))))) v6) (node v11 (node v6 (node v11 v11))))) (node v6 (node (node (node v7 (node (node (node (node v8 v9) v9) v7) (node v10 (node v7 (node v10 v10))))) v6) (node v11 (node v6 (node v11 v11))))))))) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  have e7 := e5.2
  subst e7
  have e8 := (e4.2).symm
  subst e8
  have e9 := e3.2
  subst e9
  have e10 := Tr.node.inj e2.2
  exact absurd (congrArg sz e10.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref285 (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 : Tr) : ¬ c2 v0 (node (node (node (node v1 (node (node (node (node v2 v3) v3) v1) (node v4 (node v1 (node v4 v4))))) v5) (node (node v6 (node (node (node v7 (node (node (node (node v8 v9) v9) v7) (node v10 (node v7 (node v10 v10))))) v6) (node v11 (node v6 (node v11 v11))))) (node v5 (node (node v6 (node (node (node v7 (node (node (node (node v8 v9) v9) v7) (node v10 (node v7 (node v10 v10))))) v6) (node v11 (node v6 (node v11 v11))))) (node v6 (node (node (node v7 (node (node (node (node v8 v9) v9) v7) (node v10 (node v7 (node v10 v10))))) v6) (node v11 (node v6 (node v11 v11))))))))) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref286 (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 : Tr) : ¬ c3 v0 (node (node (node (node v1 (node (node (node (node v2 v3) v3) v1) (node v4 (node v1 (node v4 v4))))) v5) (node (node v6 (node (node (node v7 (node (node (node (node v8 v9) v9) v7) (node v10 (node v7 (node v10 v10))))) v6) (node v11 (node v6 (node v11 v11))))) (node v5 (node (node v6 (node (node (node v7 (node (node (node (node v8 v9) v9) v7) (node v10 (node v7 (node v10 v10))))) v6) (node v11 (node v6 (node v11 v11))))) (node v6 (node (node (node v7 (node (node (node (node v8 v9) v9) v7) (node v10 (node v7 (node v10 v10))))) v6) (node v11 (node v6 (node v11 v11))))))))) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c3_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := e4.1
  subst e5
  have e6 := (e4.2).symm
  subst e6
  have e7 := e3.2
  subst e7
  have e8 := Tr.node.inj e2.2
  exact absurd (congrArg sz e8.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref287 (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 : Tr) : ¬ c4 v0 (node (node (node (node v1 (node (node (node (node v2 v3) v3) v1) (node v4 (node v1 (node v4 v4))))) v5) (node (node v6 (node (node (node v7 (node (node (node (node v8 v9) v9) v7) (node v10 (node v7 (node v10 v10))))) v6) (node v11 (node v6 (node v11 v11))))) (node v5 (node (node v6 (node (node (node v7 (node (node (node (node v8 v9) v9) v7) (node v10 (node v7 (node v10 v10))))) v6) (node v11 (node v6 (node v11 v11))))) (node v6 (node (node (node v7 (node (node (node (node v8 v9) v9) v7) (node v10 (node v7 (node v10 v10))))) v6) (node v11 (node v6 (node v11 v11))))))))) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := e3.1
  subst e4
  have e5 := e3.2
  subst e5
  have e6 := Tr.node.inj e2.2
  exact absurd (congrArg sz e6.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref288 (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 : Tr) : ¬ c1 v0 (node v1 (node (node (node (node v2 (node (node (node (node v3 v4) v4) v2) (node v5 (node v2 (node v5 v5))))) v0) (node (node v6 (node (node (node v7 (node (node (node (node v8 v9) v9) v7) (node v10 (node v7 (node v10 v10))))) v6) (node v11 (node v6 (node v11 v11))))) (node v0 (node (node v6 (node (node (node v7 (node (node (node (node v8 v9) v9) v7) (node v10 (node v7 (node v10 v10))))) v6) (node v11 (node v6 (node v11 v11))))) (node v6 (node (node (node v7 (node (node (node (node v8 v9) v9) v7) (node v10 (node v7 (node v10 v10))))) v6) (node v11 (node v6 (node v11 v11))))))))) (node v1 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref289 (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 : Tr) : ¬ c2 v0 (node v1 (node (node (node (node v2 (node (node (node (node v3 v4) v4) v2) (node v5 (node v2 (node v5 v5))))) v0) (node (node v6 (node (node (node v7 (node (node (node (node v8 v9) v9) v7) (node v10 (node v7 (node v10 v10))))) v6) (node v11 (node v6 (node v11 v11))))) (node v0 (node (node v6 (node (node (node v7 (node (node (node (node v8 v9) v9) v7) (node v10 (node v7 (node v10 v10))))) v6) (node v11 (node v6 (node v11 v11))))) (node v6 (node (node (node v7 (node (node (node (node v8 v9) v9) v7) (node v10 (node v7 (node v10 v10))))) v6) (node v11 (node v6 (node v11 v11))))))))) (node v1 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref290 (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 : Tr) : ¬ c3 v0 (node v1 (node (node (node (node v2 (node (node (node (node v3 v4) v4) v2) (node v5 (node v2 (node v5 v5))))) v0) (node (node v6 (node (node (node v7 (node (node (node (node v8 v9) v9) v7) (node v10 (node v7 (node v10 v10))))) v6) (node v11 (node v6 (node v11 v11))))) (node v0 (node (node v6 (node (node (node v7 (node (node (node (node v8 v9) v9) v7) (node v10 (node v7 (node v10 v10))))) v6) (node v11 (node v6 (node v11 v11))))) (node v6 (node (node (node v7 (node (node (node (node v8 v9) v9) v7) (node v10 (node v7 (node v10 v10))))) v6) (node v11 (node v6 (node v11 v11))))))))) (node v1 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c3_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref291 (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 : Tr) : ¬ c4 v0 (node v1 (node (node (node (node v2 (node (node (node (node v3 v4) v4) v2) (node v5 (node v2 (node v5 v5))))) v0) (node (node v6 (node (node (node v7 (node (node (node (node v8 v9) v9) v7) (node v10 (node v7 (node v10 v10))))) v6) (node v11 (node v6 (node v11 v11))))) (node v0 (node (node v6 (node (node (node v7 (node (node (node (node v8 v9) v9) v7) (node v10 (node v7 (node v10 v10))))) v6) (node v11 (node v6 (node v11 v11))))) (node v6 (node (node (node v7 (node (node (node (node v8 v9) v9) v7) (node v10 (node v7 (node v10 v10))))) v6) (node v11 (node v6 (node v11 v11))))))))) (node v1 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref292 (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 : Tr) : ¬ c1 v0 (node v1 (node v0 (node (node (node (node v2 (node (node (node (node v3 v4) v4) v2) (node v5 (node v2 (node v5 v5))))) v1) (node (node v6 (node (node (node v7 (node (node (node (node v8 v9) v9) v7) (node v10 (node v7 (node v10 v10))))) v6) (node v11 (node v6 (node v11 v11))))) (node v1 (node (node v6 (node (node (node v7 (node (node (node (node v8 v9) v9) v7) (node v10 (node v7 (node v10 v10))))) v6) (node v11 (node v6 (node v11 v11))))) (node v6 (node (node (node v7 (node (node (node (node v8 v9) v9) v7) (node v10 (node v7 (node v10 v10))))) v6) (node v11 (node v6 (node v11 v11))))))))) (node v0 v0)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.2
  exact absurd (congrArg sz e5.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.r _ _)))))

theorem ref293 (v0 v1 v2 v3 v4 v5 v6 v7 v8 : Tr) : ¬ c1 (node (node v0 v1) (node (node v2 (node (node (node v3 (node (node (node (node v4 v5) v5) v3) (node v6 (node v3 (node v6 v6))))) v2) (node v7 (node v2 (node v7 v7))))) (node v1 (node (node v2 (node (node (node v3 (node (node (node (node v4 v5) v5) v3) (node v6 (node v3 (node v6 v6))))) v2) (node v7 (node v2 (node v7 v7))))) (node v2 (node (node (node v3 (node (node (node (node v4 v5) v5) v3) (node v6 (node v3 (node v6 v6))))) v2) (node v7 (node v2 (node v7 v7))))))))) (node v8 v8) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := (e6.1).symm
  subst e7
  have e8 := (e6.2).symm
  subst e8
  exact absurd (congrArg sz e5.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref294 (v0 v1 v2 v3 v4 v5 v6 v7 v8 : Tr) : ¬ c2 (node (node v0 v1) (node (node v2 (node (node (node v3 (node (node (node (node v4 v5) v5) v3) (node v6 (node v3 (node v6 v6))))) v2) (node v7 (node v2 (node v7 v7))))) (node v1 (node (node v2 (node (node (node v3 (node (node (node (node v4 v5) v5) v3) (node v6 (node v3 (node v6 v6))))) v2) (node v7 (node v2 (node v7 v7))))) (node v2 (node (node (node v3 (node (node (node (node v4 v5) v5) v3) (node v6 (node v3 (node v6 v6))))) v2) (node v7 (node v2 (node v7 v7))))))))) (node v8 v8) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  exact absurd (congrArg sz e2.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tr (Psub.tr (Psub.l _ _)))))))

theorem ref295 (v0 v1 v2 v3 v4 v5 v6 v7 v8 : Tr) : ¬ c3 (node (node v0 v1) (node (node v2 (node (node (node v3 (node (node (node (node v4 v5) v5) v3) (node v6 (node v3 (node v6 v6))))) v2) (node v7 (node v2 (node v7 v7))))) (node v1 (node (node v2 (node (node (node v3 (node (node (node (node v4 v5) v5) v3) (node v6 (node v3 (node v6 v6))))) v2) (node v7 (node v2 (node v7 v7))))) (node v2 (node (node (node v3 (node (node (node (node v4 v5) v5) v3) (node v6 (node v3 (node v6 v6))))) v2) (node v7 (node v2 (node v7 v7))))))))) (node v8 v8) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c3_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := (e5.1).symm
  subst e6
  have e7 := Tr.node.inj e5.2
  have e8 := Tr.node.inj e7.1
  have e9 := e8.1
  subst e9
  have e10 := Tr.node.inj e8.2
  have e11 := (e10.1).symm
  subst e11
  have e12 := (e10.2).symm
  subst e12
  have e13 := Tr.node.inj e7.2
  have e14 := (e13.1).symm
  subst e14
  have e15 := Tr.node.inj e13.2
  have e16 := Tr.node.inj e15.1
  have e17 := Tr.node.inj e16.1
  have e18 := Tr.node.inj e17.1
  have e19 := e18.1
  subst e19
  have e20 := e18.2
  subst e20
  have e21 := Tr.node.inj e17.2
  have e22 := Tr.node.inj e21.1
  have e23 := (e22.1).symm
  subst e23
  have e24 := Tr.node.inj e22.2
  have e25 := Tr.node.inj e24.1
  exact absurd (congrArg sz e25.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref296 (v0 v1 v2 v3 v4 v5 v6 v7 v8 : Tr) : ¬ c4 (node (node v0 v1) (node (node v2 (node (node (node v3 (node (node (node (node v4 v5) v5) v3) (node v6 (node v3 (node v6 v6))))) v2) (node v7 (node v2 (node v7 v7))))) (node v1 (node (node v2 (node (node (node v3 (node (node (node (node v4 v5) v5) v3) (node v6 (node v3 (node v6 v6))))) v2) (node v7 (node v2 (node v7 v7))))) (node v2 (node (node (node v3 (node (node (node (node v4 v5) v5) v3) (node v6 (node v3 (node v6 v6))))) v2) (node v7 (node v2 (node v7 v7))))))))) (node v8 v8) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := (e4.1).symm
  subst e5
  exact absurd (congrArg sz e4.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref297 (v0 v1 v2 v3 v4 v5 v6 v7 v8 : Tr) : ¬ c1 v0 (node (node (node v1 v2) (node (node v3 (node (node (node v4 (node (node (node (node v5 v6) v6) v4) (node v7 (node v4 (node v7 v7))))) v3) (node v8 (node v3 (node v8 v8))))) (node v2 (node (node v3 (node (node (node v4 (node (node (node (node v5 v6) v6) v4) (node v7 (node v4 (node v7 v7))))) v3) (node v8 (node v3 (node v8 v8))))) (node v3 (node (node (node v4 (node (node (node (node v5 v6) v6) v4) (node v7 (node v4 (node v7 v7))))) v3) (node v8 (node v3 (node v8 v8))))))))) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := (e4.1).symm
  subst e5
  have e6 := e4.2
  subst e6
  have e7 := e3.2
  subst e7
  have e8 := Tr.node.inj e2.2
  exact absurd (congrArg sz e8.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref298 (v0 v1 v2 v3 v4 v5 v6 v7 v8 : Tr) : ¬ c2 v0 (node (node (node v1 v2) (node (node v3 (node (node (node v4 (node (node (node (node v5 v6) v6) v4) (node v7 (node v4 (node v7 v7))))) v3) (node v8 (node v3 (node v8 v8))))) (node v2 (node (node v3 (node (node (node v4 (node (node (node (node v5 v6) v6) v4) (node v7 (node v4 (node v7 v7))))) v3) (node v8 (node v3 (node v8 v8))))) (node v3 (node (node (node v4 (node (node (node (node v5 v6) v6) v4) (node v7 (node v4 (node v7 v7))))) v3) (node v8 (node v3 (node v8 v8))))))))) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref299 (v0 v1 v2 v3 v4 v5 v6 v7 v8 : Tr) : ¬ c3 v0 (node (node (node v1 v2) (node (node v3 (node (node (node v4 (node (node (node (node v5 v6) v6) v4) (node v7 (node v4 (node v7 v7))))) v3) (node v8 (node v3 (node v8 v8))))) (node v2 (node (node v3 (node (node (node v4 (node (node (node (node v5 v6) v6) v4) (node v7 (node v4 (node v7 v7))))) v3) (node v8 (node v3 (node v8 v8))))) (node v3 (node (node (node v4 (node (node (node (node v5 v6) v6) v4) (node v7 (node v4 (node v7 v7))))) v3) (node v8 (node v3 (node v8 v8))))))))) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c3_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := e4.1
  subst e5
  have e6 := (e4.2).symm
  subst e6
  have e7 := e3.2
  subst e7
  have e8 := Tr.node.inj e2.2
  exact absurd (congrArg sz e8.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref300 (v0 v1 v2 v3 v4 v5 v6 v7 v8 : Tr) : ¬ c4 v0 (node (node (node v1 v2) (node (node v3 (node (node (node v4 (node (node (node (node v5 v6) v6) v4) (node v7 (node v4 (node v7 v7))))) v3) (node v8 (node v3 (node v8 v8))))) (node v2 (node (node v3 (node (node (node v4 (node (node (node (node v5 v6) v6) v4) (node v7 (node v4 (node v7 v7))))) v3) (node v8 (node v3 (node v8 v8))))) (node v3 (node (node (node v4 (node (node (node (node v5 v6) v6) v4) (node v7 (node v4 (node v7 v7))))) v3) (node v8 (node v3 (node v8 v8))))))))) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := e3.1
  subst e4
  have e5 := e3.2
  subst e5
  have e6 := Tr.node.inj e2.2
  exact absurd (congrArg sz e6.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref301 (v0 v1 v2 v3 v4 v5 v6 v7 v8 : Tr) : ¬ c1 v0 (node v1 (node (node (node v2 v0) (node (node v3 (node (node (node v4 (node (node (node (node v5 v6) v6) v4) (node v7 (node v4 (node v7 v7))))) v3) (node v8 (node v3 (node v8 v8))))) (node v0 (node (node v3 (node (node (node v4 (node (node (node (node v5 v6) v6) v4) (node v7 (node v4 (node v7 v7))))) v3) (node v8 (node v3 (node v8 v8))))) (node v3 (node (node (node v4 (node (node (node (node v5 v6) v6) v4) (node v7 (node v4 (node v7 v7))))) v3) (node v8 (node v3 (node v8 v8))))))))) (node v1 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref302 (v0 v1 v2 v3 v4 v5 v6 v7 v8 : Tr) : ¬ c2 v0 (node v1 (node (node (node v2 v0) (node (node v3 (node (node (node v4 (node (node (node (node v5 v6) v6) v4) (node v7 (node v4 (node v7 v7))))) v3) (node v8 (node v3 (node v8 v8))))) (node v0 (node (node v3 (node (node (node v4 (node (node (node (node v5 v6) v6) v4) (node v7 (node v4 (node v7 v7))))) v3) (node v8 (node v3 (node v8 v8))))) (node v3 (node (node (node v4 (node (node (node (node v5 v6) v6) v4) (node v7 (node v4 (node v7 v7))))) v3) (node v8 (node v3 (node v8 v8))))))))) (node v1 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref303 (v0 v1 v2 v3 v4 v5 v6 v7 v8 : Tr) : ¬ c3 v0 (node v1 (node (node (node v2 v0) (node (node v3 (node (node (node v4 (node (node (node (node v5 v6) v6) v4) (node v7 (node v4 (node v7 v7))))) v3) (node v8 (node v3 (node v8 v8))))) (node v0 (node (node v3 (node (node (node v4 (node (node (node (node v5 v6) v6) v4) (node v7 (node v4 (node v7 v7))))) v3) (node v8 (node v3 (node v8 v8))))) (node v3 (node (node (node v4 (node (node (node (node v5 v6) v6) v4) (node v7 (node v4 (node v7 v7))))) v3) (node v8 (node v3 (node v8 v8))))))))) (node v1 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c3_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref304 (v0 v1 v2 v3 v4 v5 v6 v7 v8 : Tr) : ¬ c4 v0 (node v1 (node (node (node v2 v0) (node (node v3 (node (node (node v4 (node (node (node (node v5 v6) v6) v4) (node v7 (node v4 (node v7 v7))))) v3) (node v8 (node v3 (node v8 v8))))) (node v0 (node (node v3 (node (node (node v4 (node (node (node (node v5 v6) v6) v4) (node v7 (node v4 (node v7 v7))))) v3) (node v8 (node v3 (node v8 v8))))) (node v3 (node (node (node v4 (node (node (node (node v5 v6) v6) v4) (node v7 (node v4 (node v7 v7))))) v3) (node v8 (node v3 (node v8 v8))))))))) (node v1 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref305 (v0 v1 v2 v3 v4 v5 v6 v7 v8 : Tr) : ¬ c1 v0 (node v1 (node v0 (node (node (node v2 v1) (node (node v3 (node (node (node v4 (node (node (node (node v5 v6) v6) v4) (node v7 (node v4 (node v7 v7))))) v3) (node v8 (node v3 (node v8 v8))))) (node v1 (node (node v3 (node (node (node v4 (node (node (node (node v5 v6) v6) v4) (node v7 (node v4 (node v7 v7))))) v3) (node v8 (node v3 (node v8 v8))))) (node v3 (node (node (node v4 (node (node (node (node v5 v6) v6) v4) (node v7 (node v4 (node v7 v7))))) v3) (node v8 (node v3 (node v8 v8))))))))) (node v0 v0)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.2
  exact absurd (congrArg sz e5.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.r _ _)))))

theorem ref306 (v0 v1 v2 v3 v4 v5 v6 v7 : Tr) : ¬ c1 (node (node v0 (node (node (node v1 (node (node (node (node v2 v3) v3) v1) (node v4 (node v1 (node v4 v4))))) v0) (node v5 (node v0 (node v5 v5))))) v6) (node v7 (node v6 (node v7 v7))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.r _ _)))

theorem ref307 (v0 v1 v2 v3 v4 v5 v6 v7 : Tr) : ¬ c2 (node (node v0 (node (node (node v1 (node (node (node (node v2 v3) v3) v1) (node v4 (node v1 (node v4 v4))))) v0) (node v5 (node v0 (node v5 v5))))) v6) (node v7 (node v6 (node v7 v7))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.r _ _)))

theorem ref308 (v0 v1 v2 v3 v4 v5 v6 v7 : Tr) : ¬ c3 (node (node v0 (node (node (node v1 (node (node (node (node v2 v3) v3) v1) (node v4 (node v1 (node v4 v4))))) v0) (node v5 (node v0 (node v5 v5))))) v6) (node v7 (node v6 (node v7 v7))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c3_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.r _ _)))

theorem ref309 (v0 v1 v2 v3 v4 v5 v6 v7 : Tr) : ¬ c4 (node (node v0 (node (node (node v1 (node (node (node (node v2 v3) v3) v1) (node v4 (node v1 (node v4 v4))))) v0) (node v5 (node v0 (node v5 v5))))) v6) (node v7 (node v6 (node v7 v7))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.r _ _)))

theorem ref310 (v0 v1 v2 v3 v4 v5 v6 v7 : Tr) : ¬ c1 v0 (node (node (node v1 (node (node (node v2 (node (node (node (node v3 v4) v4) v2) (node v5 (node v2 (node v5 v5))))) v1) (node v6 (node v1 (node v6 v6))))) v7) (node v0 (node v7 (node v0 v0)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := (e4.1).symm
  subst e5
  exact absurd (congrArg sz e4.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.r _ _)))))

theorem ref311 (v0 v1 v2 v3 v4 v5 v6 v7 : Tr) : ¬ c2 v0 (node (node (node v1 (node (node (node v2 (node (node (node (node v3 v4) v4) v2) (node v5 (node v2 (node v5 v5))))) v1) (node v6 (node v1 (node v6 v6))))) v7) (node v0 (node v7 (node v0 v0)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.2
  exact absurd (congrArg sz e5.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.tl (Psub.r _ _))))))

theorem ref312 (v0 v1 v2 v3 v4 v5 v6 v7 : Tr) : ¬ c3 v0 (node (node (node v1 (node (node (node v2 (node (node (node (node v3 v4) v4) v2) (node v5 (node v2 (node v5 v5))))) v1) (node v6 (node v1 (node v6 v6))))) v7) (node v0 (node v7 (node v0 v0)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c3_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := Tr.node.inj e6.1
  have e8 := Tr.node.inj e7.1
  have e9 := (e8.1).symm
  subst e9
  exact absurd (congrArg sz e8.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.r _ _)))))

theorem ref313 (v0 v1 v2 : Tr) (hn : ¬ c1 v2 (node (node v1 v0) (node v2 (node v0 (node v2 v2))))) : ¬ c1 v0 (node (node v1 v0) (node v2 (node v0 (node v2 v2)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := (e3.1).symm
  subst e4
  have e5 := e3.2
  subst e5
  have e6 := Tr.node.inj e2.2
  have e7 := (e6.1).symm
  subst e7
  exact hn (c1_intro v0 p1502 p1503 v0)

theorem ref314 (v0 v1 v2 : Tr) : ¬ c2 v0 (node (node v1 v0) (node v2 (node v0 (node v2 v2)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := (e4.1).symm
  subst e5
  have e6 := Tr.node.inj e4.2
  exact absurd (congrArg sz e6.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.tl (Psub.r _ _))))))

theorem ref315 (v0 v1 v2 : Tr) (hn : ¬ c3 v2 (node (node v1 v0) (node v2 (node v0 (node v2 v2))))) : ¬ c3 v0 (node (node v1 v0) (node v2 (node v0 (node v2 v2)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c3_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := (e3.1).symm
  subst e4
  have e5 := e3.2
  subst e5
  have e6 := Tr.node.inj e2.2
  have e7 := (e6.1).symm
  subst e7
  exact hn (c3_intro v0 p1502 p1503 p1504 p1505 v0)

theorem ref316 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c1 (node (node (node (node v0 v1) v1) v2) (node (node v3 (node (node v4 v3) (node v5 (node v3 (node v5 v5))))) (node v2 (node (node v3 (node (node v4 v3) (node v5 (node v3 (node v5 v5))))) (node v3 (node (node v4 v3) (node v5 (node v3 (node v5 v5))))))))) (node v6 v6) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := (e6.1).symm
  subst e7
  have e8 := (e6.2).symm
  subst e8
  exact absurd (congrArg sz e5.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref317 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c2 (node (node (node (node v0 v1) v1) v2) (node (node v3 (node (node v4 v3) (node v5 (node v3 (node v5 v5))))) (node v2 (node (node v3 (node (node v4 v3) (node v5 (node v3 (node v5 v5))))) (node v3 (node (node v4 v3) (node v5 (node v3 (node v5 v5))))))))) (node v6 v6) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  exact absurd (congrArg sz e2.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tr (Psub.tr (Psub.l _ _)))))))

theorem ref318 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c3 (node (node (node (node v0 v1) v1) v2) (node (node v3 (node (node v4 v3) (node v5 (node v3 (node v5 v5))))) (node v2 (node (node v3 (node (node v4 v3) (node v5 (node v3 (node v5 v5))))) (node v3 (node (node v4 v3) (node v5 (node v3 (node v5 v5))))))))) (node v6 v6) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c3_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := (e5.1).symm
  subst e6
  have e7 := Tr.node.inj e5.2
  have e8 := Tr.node.inj e7.1
  have e9 := e8.1
  subst e9
  have e10 := Tr.node.inj e8.2
  have e11 := Tr.node.inj e10.1
  have e12 := e11.1
  subst e12
  have e13 := (e11.2).symm
  subst e13
  have e14 := (e10.2).symm
  subst e14
  have e15 := Tr.node.inj e7.2
  have e16 := (e15.1).symm
  subst e16
  have e17 := Tr.node.inj e15.2
  have e18 := Tr.node.inj e17.1
  have e19 := Tr.node.inj e18.1
  have e20 := Tr.node.inj e19.1
  have e21 := e20.1
  subst e21
  exact absurd (congrArg sz e20.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref319 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c4 (node (node (node (node v0 v1) v1) v2) (node (node v3 (node (node v4 v3) (node v5 (node v3 (node v5 v5))))) (node v2 (node (node v3 (node (node v4 v3) (node v5 (node v3 (node v5 v5))))) (node v3 (node (node v4 v3) (node v5 (node v3 (node v5 v5))))))))) (node v6 v6) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := (e4.1).symm
  subst e5
  exact absurd (congrArg sz e4.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref320 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c1 v0 (node (node (node (node (node v1 v2) v2) v3) (node (node v4 (node (node v5 v4) (node v6 (node v4 (node v6 v6))))) (node v3 (node (node v4 (node (node v5 v4) (node v6 (node v4 (node v6 v6))))) (node v4 (node (node v5 v4) (node v6 (node v4 (node v6 v6))))))))) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  have e7 := e5.2
  subst e7
  have e8 := (e4.2).symm
  subst e8
  have e9 := e3.2
  subst e9
  have e10 := Tr.node.inj e2.2
  exact absurd (congrArg sz e10.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref321 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c2 v0 (node (node (node (node (node v1 v2) v2) v3) (node (node v4 (node (node v5 v4) (node v6 (node v4 (node v6 v6))))) (node v3 (node (node v4 (node (node v5 v4) (node v6 (node v4 (node v6 v6))))) (node v4 (node (node v5 v4) (node v6 (node v4 (node v6 v6))))))))) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref322 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c3 v0 (node (node (node (node (node v1 v2) v2) v3) (node (node v4 (node (node v5 v4) (node v6 (node v4 (node v6 v6))))) (node v3 (node (node v4 (node (node v5 v4) (node v6 (node v4 (node v6 v6))))) (node v4 (node (node v5 v4) (node v6 (node v4 (node v6 v6))))))))) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c3_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := e4.1
  subst e5
  have e6 := (e4.2).symm
  subst e6
  have e7 := e3.2
  subst e7
  have e8 := Tr.node.inj e2.2
  exact absurd (congrArg sz e8.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref323 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c4 v0 (node (node (node (node (node v1 v2) v2) v3) (node (node v4 (node (node v5 v4) (node v6 (node v4 (node v6 v6))))) (node v3 (node (node v4 (node (node v5 v4) (node v6 (node v4 (node v6 v6))))) (node v4 (node (node v5 v4) (node v6 (node v4 (node v6 v6))))))))) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := e3.1
  subst e4
  have e5 := e3.2
  subst e5
  have e6 := Tr.node.inj e2.2
  exact absurd (congrArg sz e6.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref324 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c1 v0 (node v1 (node (node (node (node (node v2 v3) v3) v0) (node (node v4 (node (node v5 v4) (node v6 (node v4 (node v6 v6))))) (node v0 (node (node v4 (node (node v5 v4) (node v6 (node v4 (node v6 v6))))) (node v4 (node (node v5 v4) (node v6 (node v4 (node v6 v6))))))))) (node v1 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref325 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c2 v0 (node v1 (node (node (node (node (node v2 v3) v3) v0) (node (node v4 (node (node v5 v4) (node v6 (node v4 (node v6 v6))))) (node v0 (node (node v4 (node (node v5 v4) (node v6 (node v4 (node v6 v6))))) (node v4 (node (node v5 v4) (node v6 (node v4 (node v6 v6))))))))) (node v1 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref326 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c3 v0 (node v1 (node (node (node (node (node v2 v3) v3) v0) (node (node v4 (node (node v5 v4) (node v6 (node v4 (node v6 v6))))) (node v0 (node (node v4 (node (node v5 v4) (node v6 (node v4 (node v6 v6))))) (node v4 (node (node v5 v4) (node v6 (node v4 (node v6 v6))))))))) (node v1 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c3_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref327 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c4 v0 (node v1 (node (node (node (node (node v2 v3) v3) v0) (node (node v4 (node (node v5 v4) (node v6 (node v4 (node v6 v6))))) (node v0 (node (node v4 (node (node v5 v4) (node v6 (node v4 (node v6 v6))))) (node v4 (node (node v5 v4) (node v6 (node v4 (node v6 v6))))))))) (node v1 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref328 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c1 v0 (node v1 (node v0 (node (node (node (node (node v2 v3) v3) v1) (node (node v4 (node (node v5 v4) (node v6 (node v4 (node v6 v6))))) (node v1 (node (node v4 (node (node v5 v4) (node v6 (node v4 (node v6 v6))))) (node v4 (node (node v5 v4) (node v6 (node v4 (node v6 v6))))))))) (node v0 v0)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.2
  exact absurd (congrArg sz e5.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.r _ _)))))

theorem ref329 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c1 (node v0 (node (node v1 (node (node v2 v1) (node v3 (node v1 (node v3 v3))))) (node (node v4 (node v5 (node v0 (node v5 v5)))) (node (node v1 (node (node v2 v1) (node v3 (node v1 (node v3 v3))))) (node v1 (node (node v2 v1) (node v3 (node v1 (node v3 v3))))))))) (node v6 v6) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  exact absurd (congrArg sz e5.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tr (Psub.tr (Psub.tl (Psub.r _ _))))))))

theorem ref330 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c2 (node v0 (node (node v1 (node (node v2 v1) (node v3 (node v1 (node v3 v3))))) (node (node v4 (node v5 (node v0 (node v5 v5)))) (node (node v1 (node (node v2 v1) (node v3 (node v1 (node v3 v3))))) (node v1 (node (node v2 v1) (node v3 (node v1 (node v3 v3))))))))) (node v6 v6) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  exact absurd (congrArg sz e2.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tr (Psub.tr (Psub.l _ _)))))))

theorem ref331 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c3 (node v0 (node (node v1 (node (node v2 v1) (node v3 (node v1 (node v3 v3))))) (node (node v4 (node v5 (node v0 (node v5 v5)))) (node (node v1 (node (node v2 v1) (node v3 (node v1 (node v3 v3))))) (node v1 (node (node v2 v1) (node v3 (node v1 (node v3 v3))))))))) (node v6 v6) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c3_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := (e5.1).symm
  subst e6
  have e7 := Tr.node.inj e5.2
  have e8 := Tr.node.inj e7.1
  have e9 := e8.1
  subst e9
  have e10 := (e8.2).symm
  subst e10
  have e11 := Tr.node.inj e7.2
  have e12 := (e11.1).symm
  subst e12
  have e13 := Tr.node.inj e11.2
  have e14 := Tr.node.inj e13.1
  have e15 := Tr.node.inj e14.1
  have e16 := (e15.1).symm
  subst e16
  exact absurd (congrArg sz e15.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref332 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c4 (node v0 (node (node v1 (node (node v2 v1) (node v3 (node v1 (node v3 v3))))) (node (node v4 (node v5 (node v0 (node v5 v5)))) (node (node v1 (node (node v2 v1) (node v3 (node v1 (node v3 v3))))) (node v1 (node (node v2 v1) (node v3 (node v1 (node v3 v3))))))))) (node v6 v6) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := (e4.1).symm
  subst e5
  exact absurd (congrArg sz e4.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref333 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c1 v0 (node (node v1 (node (node v2 (node (node v3 v2) (node v4 (node v2 (node v4 v4))))) (node (node v5 (node v6 (node v1 (node v6 v6)))) (node (node v2 (node (node v3 v2) (node v4 (node v2 (node v4 v4))))) (node v2 (node (node v3 v2) (node v4 (node v2 (node v4 v4))))))))) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := (e3.1).symm
  subst e4
  have e5 := e3.2
  subst e5
  have e6 := Tr.node.inj e2.2
  exact absurd (congrArg sz e6.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref334 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c2 v0 (node (node v1 (node (node v2 (node (node v3 v2) (node v4 (node v2 (node v4 v4))))) (node (node v5 (node v6 (node v1 (node v6 v6)))) (node (node v2 (node (node v3 v2) (node v4 (node v2 (node v4 v4))))) (node v2 (node (node v3 v2) (node v4 (node v2 (node v4 v4))))))))) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref335 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c3 v0 (node (node v1 (node (node v2 (node (node v3 v2) (node v4 (node v2 (node v4 v4))))) (node (node v5 (node v6 (node v1 (node v6 v6)))) (node (node v2 (node (node v3 v2) (node v4 (node v2 (node v4 v4))))) (node v2 (node (node v3 v2) (node v4 (node v2 (node v4 v4))))))))) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c3_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := (e3.1).symm
  subst e4
  have e5 := e3.2
  subst e5
  have e6 := Tr.node.inj e2.2
  exact absurd (congrArg sz e6.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref336 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c4 v0 (node (node v1 (node (node v2 (node (node v3 v2) (node v4 (node v2 (node v4 v4))))) (node (node v5 (node v6 (node v1 (node v6 v6)))) (node (node v2 (node (node v3 v2) (node v4 (node v2 (node v4 v4))))) (node v2 (node (node v3 v2) (node v4 (node v2 (node v4 v4))))))))) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := e3.1
  subst e4
  have e5 := e3.2
  subst e5
  have e6 := Tr.node.inj e2.2
  exact absurd (congrArg sz e6.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref337 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c1 (node v0 (node v1 (node v2 (node v1 v1)))) (node v3 (node (node v2 (node (node v4 (node (node v5 v4) (node v6 (node v4 (node v6 v6))))) (node (node v0 (node v1 (node v2 (node v1 v1)))) (node (node v4 (node (node v5 v4) (node v6 (node v4 (node v6 v6))))) (node v4 (node (node v5 v4) (node v6 (node v4 (node v6 v6))))))))) (node v3 v3))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := (e5.1).symm
  subst e6
  have e7 := Tr.node.inj e5.2
  have e8 := e7.1
  subst e8
  have e9 := Tr.node.inj e7.2
  exact absurd (congrArg sz e9.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref338 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c2 (node v0 (node v1 (node v2 (node v1 v1)))) (node v3 (node (node v2 (node (node v4 (node (node v5 v4) (node v6 (node v4 (node v6 v6))))) (node (node v0 (node v1 (node v2 (node v1 v1)))) (node (node v4 (node (node v5 v4) (node v6 (node v4 (node v6 v6))))) (node v4 (node (node v5 v4) (node v6 (node v4 (node v6 v6))))))))) (node v3 v3))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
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
  have e9 := Tr.node.inj e7.2
  exact absurd (congrArg sz e9.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref339 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c3 (node v0 (node v1 (node v2 (node v1 v1)))) (node v3 (node (node v2 (node (node v4 (node (node v5 v4) (node v6 (node v4 (node v6 v6))))) (node (node v0 (node v1 (node v2 (node v1 v1)))) (node (node v4 (node (node v5 v4) (node v6 (node v4 (node v6 v6))))) (node v4 (node (node v5 v4) (node v6 (node v4 (node v6 v6))))))))) (node v3 v3))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c3_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := (e5.1).symm
  subst e6
  have e7 := Tr.node.inj e5.2
  have e8 := e7.1
  subst e8
  have e9 := Tr.node.inj e7.2
  exact absurd (congrArg sz e9.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref340 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c4 (node v0 (node v1 (node v2 (node v1 v1)))) (node v3 (node (node v2 (node (node v4 (node (node v5 v4) (node v6 (node v4 (node v6 v6))))) (node (node v0 (node v1 (node v2 (node v1 v1)))) (node (node v4 (node (node v5 v4) (node v6 (node v4 (node v6 v6))))) (node v4 (node (node v5 v4) (node v6 (node v4 (node v6 v6))))))))) (node v3 v3))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := (e5.1).symm
  subst e6
  have e7 := Tr.node.inj e5.2
  have e8 := e7.1
  subst e8
  have e9 := Tr.node.inj e7.2
  exact absurd (congrArg sz e9.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref341 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c1 v0 (node (node v1 (node v2 (node v3 (node v2 v2)))) (node v0 (node (node v3 (node (node v4 (node (node v5 v4) (node v6 (node v4 (node v6 v6))))) (node (node v1 (node v2 (node v3 (node v2 v2)))) (node (node v4 (node (node v5 v4) (node v6 (node v4 (node v6 v6))))) (node v4 (node (node v5 v4) (node v6 (node v4 (node v6 v6))))))))) (node v0 v0)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := (e3.1).symm
  subst e4
  have e5 := e3.2
  subst e5
  have e6 := Tr.node.inj e2.2
  have e7 := Tr.node.inj e6.2
  have e8 := Tr.node.inj e7.1
  have e9 := (e8.1).symm
  subst e9
  have e10 := Tr.node.inj e8.2
  have e11 := e10.1
  subst e11
  have e12 := Tr.node.inj e10.2
  have e13 := Tr.node.inj e12.1
  have e14 := e13.1
  subst e14
  have e15 := Tr.node.inj e13.2
  have e16 := Tr.node.inj e15.1
  have e17 := e16.1
  subst e17
  have e18 := Tr.node.inj e16.2
  have e19 := Tr.node.inj e18.1
  exact absurd (congrArg sz e19.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref342 (v0 v1 v2 v3 v4 v5 v6 v7 v8 : Tr) : ¬ c1 (node (node (node v0 (node (node (node (node v1 v2) v2) v0) (node v3 (node v0 (node v3 v3))))) v4) (node (node v5 (node (node v6 v5) (node v7 (node v5 (node v7 v7))))) (node v4 (node (node v5 (node (node v6 v5) (node v7 (node v5 (node v7 v7))))) (node v5 (node (node v6 v5) (node v7 (node v5 (node v7 v7))))))))) (node v8 v8) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := (e6.1).symm
  subst e7
  have e8 := (e6.2).symm
  subst e8
  exact absurd (congrArg sz e5.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref343 (v0 v1 v2 v3 v4 v5 v6 v7 v8 : Tr) : ¬ c2 (node (node (node v0 (node (node (node (node v1 v2) v2) v0) (node v3 (node v0 (node v3 v3))))) v4) (node (node v5 (node (node v6 v5) (node v7 (node v5 (node v7 v7))))) (node v4 (node (node v5 (node (node v6 v5) (node v7 (node v5 (node v7 v7))))) (node v5 (node (node v6 v5) (node v7 (node v5 (node v7 v7))))))))) (node v8 v8) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  exact absurd (congrArg sz e2.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tr (Psub.tr (Psub.l _ _)))))))

theorem ref344 (v0 v1 v2 v3 v4 v5 v6 v7 v8 : Tr) : ¬ c3 (node (node (node v0 (node (node (node (node v1 v2) v2) v0) (node v3 (node v0 (node v3 v3))))) v4) (node (node v5 (node (node v6 v5) (node v7 (node v5 (node v7 v7))))) (node v4 (node (node v5 (node (node v6 v5) (node v7 (node v5 (node v7 v7))))) (node v5 (node (node v6 v5) (node v7 (node v5 (node v7 v7))))))))) (node v8 v8) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c3_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := (e5.1).symm
  subst e6
  have e7 := Tr.node.inj e5.2
  have e8 := Tr.node.inj e7.1
  have e9 := e8.1
  subst e9
  have e10 := Tr.node.inj e8.2
  have e11 := Tr.node.inj e10.1
  have e12 := e11.1
  subst e12
  have e13 := Tr.node.inj e11.2
  have e14 := Tr.node.inj e13.1
  have e15 := e14.1
  subst e15
  have e16 := e14.2
  subst e16
  exact absurd (congrArg sz e13.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref345 (v0 v1 v2 v3 v4 v5 v6 v7 v8 : Tr) : ¬ c4 (node (node (node v0 (node (node (node (node v1 v2) v2) v0) (node v3 (node v0 (node v3 v3))))) v4) (node (node v5 (node (node v6 v5) (node v7 (node v5 (node v7 v7))))) (node v4 (node (node v5 (node (node v6 v5) (node v7 (node v5 (node v7 v7))))) (node v5 (node (node v6 v5) (node v7 (node v5 (node v7 v7))))))))) (node v8 v8) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := (e4.1).symm
  subst e5
  exact absurd (congrArg sz e4.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref346 (v0 v1 v2 v3 v4 v5 v6 v7 v8 : Tr) : ¬ c1 v0 (node (node (node (node v1 (node (node (node (node v2 v3) v3) v1) (node v4 (node v1 (node v4 v4))))) v5) (node (node v6 (node (node v7 v6) (node v8 (node v6 (node v8 v8))))) (node v5 (node (node v6 (node (node v7 v6) (node v8 (node v6 (node v8 v8))))) (node v6 (node (node v7 v6) (node v8 (node v6 (node v8 v8))))))))) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  have e7 := e5.2
  subst e7
  have e8 := (e4.2).symm
  subst e8
  have e9 := e3.2
  subst e9
  have e10 := Tr.node.inj e2.2
  exact absurd (congrArg sz e10.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref347 (v0 v1 v2 v3 v4 v5 v6 v7 v8 : Tr) : ¬ c2 v0 (node (node (node (node v1 (node (node (node (node v2 v3) v3) v1) (node v4 (node v1 (node v4 v4))))) v5) (node (node v6 (node (node v7 v6) (node v8 (node v6 (node v8 v8))))) (node v5 (node (node v6 (node (node v7 v6) (node v8 (node v6 (node v8 v8))))) (node v6 (node (node v7 v6) (node v8 (node v6 (node v8 v8))))))))) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref348 (v0 v1 v2 v3 v4 v5 v6 v7 v8 : Tr) : ¬ c3 v0 (node (node (node (node v1 (node (node (node (node v2 v3) v3) v1) (node v4 (node v1 (node v4 v4))))) v5) (node (node v6 (node (node v7 v6) (node v8 (node v6 (node v8 v8))))) (node v5 (node (node v6 (node (node v7 v6) (node v8 (node v6 (node v8 v8))))) (node v6 (node (node v7 v6) (node v8 (node v6 (node v8 v8))))))))) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c3_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := e4.1
  subst e5
  have e6 := (e4.2).symm
  subst e6
  have e7 := e3.2
  subst e7
  have e8 := Tr.node.inj e2.2
  exact absurd (congrArg sz e8.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref349 (v0 v1 v2 v3 v4 v5 v6 v7 v8 : Tr) : ¬ c4 v0 (node (node (node (node v1 (node (node (node (node v2 v3) v3) v1) (node v4 (node v1 (node v4 v4))))) v5) (node (node v6 (node (node v7 v6) (node v8 (node v6 (node v8 v8))))) (node v5 (node (node v6 (node (node v7 v6) (node v8 (node v6 (node v8 v8))))) (node v6 (node (node v7 v6) (node v8 (node v6 (node v8 v8))))))))) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := e3.1
  subst e4
  have e5 := e3.2
  subst e5
  have e6 := Tr.node.inj e2.2
  exact absurd (congrArg sz e6.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref350 (v0 v1 v2 v3 v4 v5 v6 v7 v8 : Tr) : ¬ c1 v0 (node v1 (node (node (node (node v2 (node (node (node (node v3 v4) v4) v2) (node v5 (node v2 (node v5 v5))))) v0) (node (node v6 (node (node v7 v6) (node v8 (node v6 (node v8 v8))))) (node v0 (node (node v6 (node (node v7 v6) (node v8 (node v6 (node v8 v8))))) (node v6 (node (node v7 v6) (node v8 (node v6 (node v8 v8))))))))) (node v1 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref351 (v0 v1 v2 v3 v4 v5 v6 v7 v8 : Tr) : ¬ c2 v0 (node v1 (node (node (node (node v2 (node (node (node (node v3 v4) v4) v2) (node v5 (node v2 (node v5 v5))))) v0) (node (node v6 (node (node v7 v6) (node v8 (node v6 (node v8 v8))))) (node v0 (node (node v6 (node (node v7 v6) (node v8 (node v6 (node v8 v8))))) (node v6 (node (node v7 v6) (node v8 (node v6 (node v8 v8))))))))) (node v1 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref352 (v0 v1 v2 v3 v4 v5 v6 v7 v8 : Tr) : ¬ c3 v0 (node v1 (node (node (node (node v2 (node (node (node (node v3 v4) v4) v2) (node v5 (node v2 (node v5 v5))))) v0) (node (node v6 (node (node v7 v6) (node v8 (node v6 (node v8 v8))))) (node v0 (node (node v6 (node (node v7 v6) (node v8 (node v6 (node v8 v8))))) (node v6 (node (node v7 v6) (node v8 (node v6 (node v8 v8))))))))) (node v1 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c3_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref353 (v0 v1 v2 v3 v4 v5 v6 v7 v8 : Tr) : ¬ c4 v0 (node v1 (node (node (node (node v2 (node (node (node (node v3 v4) v4) v2) (node v5 (node v2 (node v5 v5))))) v0) (node (node v6 (node (node v7 v6) (node v8 (node v6 (node v8 v8))))) (node v0 (node (node v6 (node (node v7 v6) (node v8 (node v6 (node v8 v8))))) (node v6 (node (node v7 v6) (node v8 (node v6 (node v8 v8))))))))) (node v1 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref354 (v0 v1 v2 v3 v4 v5 v6 v7 v8 : Tr) : ¬ c1 v0 (node v1 (node v0 (node (node (node (node v2 (node (node (node (node v3 v4) v4) v2) (node v5 (node v2 (node v5 v5))))) v1) (node (node v6 (node (node v7 v6) (node v8 (node v6 (node v8 v8))))) (node v1 (node (node v6 (node (node v7 v6) (node v8 (node v6 (node v8 v8))))) (node v6 (node (node v7 v6) (node v8 (node v6 (node v8 v8))))))))) (node v0 v0)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.2
  exact absurd (congrArg sz e5.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.r _ _)))))

theorem ref355 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 (node (node v0 v1) (node (node v2 (node (node v3 v2) (node v4 (node v2 (node v4 v4))))) (node v1 (node (node v2 (node (node v3 v2) (node v4 (node v2 (node v4 v4))))) (node v2 (node (node v3 v2) (node v4 (node v2 (node v4 v4))))))))) (node v5 v5) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := (e6.1).symm
  subst e7
  have e8 := (e6.2).symm
  subst e8
  exact absurd (congrArg sz e5.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref356 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 (node (node v0 v1) (node (node v2 (node (node v3 v2) (node v4 (node v2 (node v4 v4))))) (node v1 (node (node v2 (node (node v3 v2) (node v4 (node v2 (node v4 v4))))) (node v2 (node (node v3 v2) (node v4 (node v2 (node v4 v4))))))))) (node v5 v5) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  exact absurd (congrArg sz e2.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tr (Psub.tr (Psub.l _ _)))))))

theorem ref357 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c3 (node (node v0 v1) (node (node v2 (node (node v3 v2) (node v4 (node v2 (node v4 v4))))) (node v1 (node (node v2 (node (node v3 v2) (node v4 (node v2 (node v4 v4))))) (node v2 (node (node v3 v2) (node v4 (node v2 (node v4 v4))))))))) (node v5 v5) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c3_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := (e5.1).symm
  subst e6
  have e7 := Tr.node.inj e5.2
  have e8 := Tr.node.inj e7.1
  have e9 := e8.1
  subst e9
  have e10 := Tr.node.inj e8.2
  have e11 := (e10.1).symm
  subst e11
  have e12 := (e10.2).symm
  subst e12
  have e13 := Tr.node.inj e7.2
  have e14 := (e13.1).symm
  subst e14
  have e15 := Tr.node.inj e13.2
  have e16 := Tr.node.inj e15.1
  have e17 := Tr.node.inj e16.1
  have e18 := (e17.1).symm
  subst e18
  exact absurd (congrArg sz e17.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref358 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c4 (node (node v0 v1) (node (node v2 (node (node v3 v2) (node v4 (node v2 (node v4 v4))))) (node v1 (node (node v2 (node (node v3 v2) (node v4 (node v2 (node v4 v4))))) (node v2 (node (node v3 v2) (node v4 (node v2 (node v4 v4))))))))) (node v5 v5) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := (e4.1).symm
  subst e5
  exact absurd (congrArg sz e4.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref359 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 v0 (node (node (node v1 v2) (node (node v3 (node (node v4 v3) (node v5 (node v3 (node v5 v5))))) (node v2 (node (node v3 (node (node v4 v3) (node v5 (node v3 (node v5 v5))))) (node v3 (node (node v4 v3) (node v5 (node v3 (node v5 v5))))))))) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := (e4.1).symm
  subst e5
  have e6 := e4.2
  subst e6
  have e7 := e3.2
  subst e7
  have e8 := Tr.node.inj e2.2
  exact absurd (congrArg sz e8.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref360 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 v0 (node (node (node v1 v2) (node (node v3 (node (node v4 v3) (node v5 (node v3 (node v5 v5))))) (node v2 (node (node v3 (node (node v4 v3) (node v5 (node v3 (node v5 v5))))) (node v3 (node (node v4 v3) (node v5 (node v3 (node v5 v5))))))))) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref361 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c3 v0 (node (node (node v1 v2) (node (node v3 (node (node v4 v3) (node v5 (node v3 (node v5 v5))))) (node v2 (node (node v3 (node (node v4 v3) (node v5 (node v3 (node v5 v5))))) (node v3 (node (node v4 v3) (node v5 (node v3 (node v5 v5))))))))) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c3_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := e4.1
  subst e5
  have e6 := (e4.2).symm
  subst e6
  have e7 := e3.2
  subst e7
  have e8 := Tr.node.inj e2.2
  exact absurd (congrArg sz e8.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref362 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c4 v0 (node (node (node v1 v2) (node (node v3 (node (node v4 v3) (node v5 (node v3 (node v5 v5))))) (node v2 (node (node v3 (node (node v4 v3) (node v5 (node v3 (node v5 v5))))) (node v3 (node (node v4 v3) (node v5 (node v3 (node v5 v5))))))))) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := e3.1
  subst e4
  have e5 := e3.2
  subst e5
  have e6 := Tr.node.inj e2.2
  exact absurd (congrArg sz e6.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref363 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 v0 (node v1 (node (node (node v2 v0) (node (node v3 (node (node v4 v3) (node v5 (node v3 (node v5 v5))))) (node v0 (node (node v3 (node (node v4 v3) (node v5 (node v3 (node v5 v5))))) (node v3 (node (node v4 v3) (node v5 (node v3 (node v5 v5))))))))) (node v1 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref364 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 v0 (node v1 (node (node (node v2 v0) (node (node v3 (node (node v4 v3) (node v5 (node v3 (node v5 v5))))) (node v0 (node (node v3 (node (node v4 v3) (node v5 (node v3 (node v5 v5))))) (node v3 (node (node v4 v3) (node v5 (node v3 (node v5 v5))))))))) (node v1 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref365 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c3 v0 (node v1 (node (node (node v2 v0) (node (node v3 (node (node v4 v3) (node v5 (node v3 (node v5 v5))))) (node v0 (node (node v3 (node (node v4 v3) (node v5 (node v3 (node v5 v5))))) (node v3 (node (node v4 v3) (node v5 (node v3 (node v5 v5))))))))) (node v1 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c3_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref366 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c4 v0 (node v1 (node (node (node v2 v0) (node (node v3 (node (node v4 v3) (node v5 (node v3 (node v5 v5))))) (node v0 (node (node v3 (node (node v4 v3) (node v5 (node v3 (node v5 v5))))) (node v3 (node (node v4 v3) (node v5 (node v3 (node v5 v5))))))))) (node v1 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref367 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 v0 (node v1 (node v0 (node (node (node v2 v1) (node (node v3 (node (node v4 v3) (node v5 (node v3 (node v5 v5))))) (node v1 (node (node v3 (node (node v4 v3) (node v5 (node v3 (node v5 v5))))) (node v3 (node (node v4 v3) (node v5 (node v3 (node v5 v5))))))))) (node v0 v0)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.2
  exact absurd (congrArg sz e5.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.r _ _)))))

theorem ref368 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node (node v0 (node (node v1 v0) (node v2 (node v0 (node v2 v2))))) v3) (node v4 (node v3 (node v4 v4))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.r _ _)))

theorem ref369 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node (node v0 (node (node v1 v0) (node v2 (node v0 (node v2 v2))))) v3) (node v4 (node v3 (node v4 v4))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.r _ _)))

theorem ref370 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node (node v0 (node (node v1 v0) (node v2 (node v0 (node v2 v2))))) v3) (node v4 (node v3 (node v4 v4))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c3_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.r _ _)))

theorem ref371 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node (node v0 (node (node v1 v0) (node v2 (node v0 (node v2 v2))))) v3) (node v4 (node v3 (node v4 v4))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.r _ _)))

theorem ref372 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 v0 (node (node (node v1 (node (node v2 v1) (node v3 (node v1 (node v3 v3))))) v4) (node v0 (node v4 (node v0 v0)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := (e4.1).symm
  subst e5
  exact absurd (congrArg sz e4.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.r _ _)))))

theorem ref373 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 v0 (node (node (node v1 (node (node v2 v1) (node v3 (node v1 (node v3 v3))))) v4) (node v0 (node v4 (node v0 v0)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.2
  exact absurd (congrArg sz e5.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.tl (Psub.r _ _))))))

theorem ref374 (v0 v1 v2 v3 v4 : Tr) (hn : ¬ c1 v3 (node (node v2 v1) (node v3 (node v1 (node v3 v3))))) : ¬ c3 v0 (node (node (node v1 (node (node v2 v1) (node v3 (node v1 (node v3 v3))))) v4) (node v0 (node v4 (node v0 v0)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c3_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := Tr.node.inj e6.1
  have e8 := (e7.1).symm
  subst e8
  have e9 := Tr.node.inj e6.2
  have e10 := e9.1
  subst e10
  have e11 := e3.2
  subst e11
  exact hn (c1_intro v3 p1503 p1504 v1)

theorem ref375 (v0 v1 : Tr) : ¬ c1 (node v0 v1) v1 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  exact absurd (congrArg sz eb) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.r _ _)))))

theorem ref376 (v0 v1 : Tr) : ¬ c2 (node v0 v1) v1 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  exact absurd (congrArg sz eb) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.r _ _)))))

theorem ref377 (v0 v1 : Tr) : ¬ c3 (node v0 v1) v1 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c3_elim h
  have e1 := ea
  subst e1
  exact absurd (congrArg sz eb) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.r _ _)))))

theorem ref378 (v0 v1 : Tr) : ¬ c4 (node v0 v1) v1 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  exact absurd (congrArg sz eb) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.r _ _)))))

theorem ref379 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 (node (node (node (node v0 v1) v1) v2) (node (node (node v3 v4) v4) (node v2 (node (node (node v3 v4) v4) (node (node v3 v4) v4))))) (node v5 v5) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := (e6.1).symm
  subst e7
  have e8 := (e6.2).symm
  subst e8
  exact absurd (congrArg sz e5.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref380 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 (node (node (node (node v0 v1) v1) v2) (node (node (node v3 v4) v4) (node v2 (node (node (node v3 v4) v4) (node (node v3 v4) v4))))) (node v5 v5) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  exact absurd (congrArg sz e2.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tr (Psub.tr (Psub.l _ _)))))))

theorem ref381 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c3 (node (node (node (node v0 v1) v1) v2) (node (node (node v3 v4) v4) (node v2 (node (node (node v3 v4) v4) (node (node v3 v4) v4))))) (node v5 v5) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c3_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := (e5.1).symm
  subst e6
  have e7 := Tr.node.inj e5.2
  have e8 := Tr.node.inj e7.1
  have e9 := Tr.node.inj e8.1
  have e10 := e9.1
  subst e10
  have e11 := (e9.2).symm
  subst e11
  have e12 := e8.2
  subst e12
  have e13 := Tr.node.inj e7.2
  have e14 := (e13.1).symm
  subst e14
  have e15 := Tr.node.inj e13.2
  have e16 := Tr.node.inj e15.1
  have e17 := Tr.node.inj e16.1
  have e18 := Tr.node.inj e17.1
  have e19 := e18.1
  subst e19
  exact absurd (congrArg sz e18.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.r _ _)))))

theorem ref382 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c4 (node (node (node (node v0 v1) v1) v2) (node (node (node v3 v4) v4) (node v2 (node (node (node v3 v4) v4) (node (node v3 v4) v4))))) (node v5 v5) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := (e4.1).symm
  subst e5
  exact absurd (congrArg sz e4.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref383 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 v0 (node (node (node (node (node v1 v2) v2) v3) (node (node (node v4 v5) v5) (node v3 (node (node (node v4 v5) v5) (node (node v4 v5) v5))))) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  have e7 := e5.2
  subst e7
  have e8 := (e4.2).symm
  subst e8
  have e9 := e3.2
  subst e9
  have e10 := Tr.node.inj e2.2
  exact absurd (congrArg sz e10.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref384 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 v0 (node (node (node (node (node v1 v2) v2) v3) (node (node (node v4 v5) v5) (node v3 (node (node (node v4 v5) v5) (node (node v4 v5) v5))))) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref385 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c3 v0 (node (node (node (node (node v1 v2) v2) v3) (node (node (node v4 v5) v5) (node v3 (node (node (node v4 v5) v5) (node (node v4 v5) v5))))) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c3_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := e4.1
  subst e5
  have e6 := (e4.2).symm
  subst e6
  have e7 := e3.2
  subst e7
  have e8 := Tr.node.inj e2.2
  exact absurd (congrArg sz e8.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref386 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c4 v0 (node (node (node (node (node v1 v2) v2) v3) (node (node (node v4 v5) v5) (node v3 (node (node (node v4 v5) v5) (node (node v4 v5) v5))))) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := e3.1
  subst e4
  have e5 := e3.2
  subst e5
  have e6 := Tr.node.inj e2.2
  exact absurd (congrArg sz e6.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref387 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 v0 (node v1 (node (node (node (node (node v2 v3) v3) v0) (node (node (node v4 v5) v5) (node v0 (node (node (node v4 v5) v5) (node (node v4 v5) v5))))) (node v1 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref388 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 v0 (node v1 (node (node (node (node (node v2 v3) v3) v0) (node (node (node v4 v5) v5) (node v0 (node (node (node v4 v5) v5) (node (node v4 v5) v5))))) (node v1 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref389 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c3 v0 (node v1 (node (node (node (node (node v2 v3) v3) v0) (node (node (node v4 v5) v5) (node v0 (node (node (node v4 v5) v5) (node (node v4 v5) v5))))) (node v1 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c3_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref390 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c4 v0 (node v1 (node (node (node (node (node v2 v3) v3) v0) (node (node (node v4 v5) v5) (node v0 (node (node (node v4 v5) v5) (node (node v4 v5) v5))))) (node v1 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref391 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 v0 (node v1 (node v0 (node (node (node (node (node v2 v3) v3) v1) (node (node (node v4 v5) v5) (node v1 (node (node (node v4 v5) v5) (node (node v4 v5) v5))))) (node v0 v0)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.2
  exact absurd (congrArg sz e5.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.r _ _)))))

theorem ref392 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 (node v0 (node (node (node v1 v2) v2) (node (node v3 (node v4 (node v0 (node v4 v4)))) (node (node (node v1 v2) v2) (node (node v1 v2) v2))))) (node v5 v5) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  exact absurd (congrArg sz e5.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tr (Psub.tr (Psub.tl (Psub.r _ _))))))))

theorem ref393 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 (node v0 (node (node (node v1 v2) v2) (node (node v3 (node v4 (node v0 (node v4 v4)))) (node (node (node v1 v2) v2) (node (node v1 v2) v2))))) (node v5 v5) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  exact absurd (congrArg sz e2.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tr (Psub.tr (Psub.l _ _)))))))

theorem ref394 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c3 (node v0 (node (node (node v1 v2) v2) (node (node v3 (node v4 (node v0 (node v4 v4)))) (node (node (node v1 v2) v2) (node (node v1 v2) v2))))) (node v5 v5) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c3_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := (e5.1).symm
  subst e6
  have e7 := Tr.node.inj e5.2
  have e8 := Tr.node.inj e7.1
  have e9 := Tr.node.inj e8.1
  have e10 := e9.1
  subst e10
  have e11 := (e9.2).symm
  subst e11
  have e12 := e8.2
  subst e12
  have e13 := Tr.node.inj e7.2
  have e14 := (e13.1).symm
  subst e14
  have e15 := Tr.node.inj e13.2
  exact absurd (congrArg sz e15.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.r _ _)))))

theorem ref395 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c4 (node v0 (node (node (node v1 v2) v2) (node (node v3 (node v4 (node v0 (node v4 v4)))) (node (node (node v1 v2) v2) (node (node v1 v2) v2))))) (node v5 v5) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := (e4.1).symm
  subst e5
  exact absurd (congrArg sz e4.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref396 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 v0 (node (node v1 (node (node (node v2 v3) v3) (node (node v4 (node v5 (node v1 (node v5 v5)))) (node (node (node v2 v3) v3) (node (node v2 v3) v3))))) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := (e3.1).symm
  subst e4
  have e5 := e3.2
  subst e5
  have e6 := Tr.node.inj e2.2
  exact absurd (congrArg sz e6.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref397 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 v0 (node (node v1 (node (node (node v2 v3) v3) (node (node v4 (node v5 (node v1 (node v5 v5)))) (node (node (node v2 v3) v3) (node (node v2 v3) v3))))) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref398 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c3 v0 (node (node v1 (node (node (node v2 v3) v3) (node (node v4 (node v5 (node v1 (node v5 v5)))) (node (node (node v2 v3) v3) (node (node v2 v3) v3))))) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c3_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := (e3.1).symm
  subst e4
  have e5 := e3.2
  subst e5
  have e6 := Tr.node.inj e2.2
  exact absurd (congrArg sz e6.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref399 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c4 v0 (node (node v1 (node (node (node v2 v3) v3) (node (node v4 (node v5 (node v1 (node v5 v5)))) (node (node (node v2 v3) v3) (node (node v2 v3) v3))))) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := e3.1
  subst e4
  have e5 := e3.2
  subst e5
  have e6 := Tr.node.inj e2.2
  exact absurd (congrArg sz e6.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref400 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 (node v0 (node v1 (node v2 (node v1 v1)))) (node v3 (node (node v2 (node (node (node v4 v5) v5) (node (node v0 (node v1 (node v2 (node v1 v1)))) (node (node (node v4 v5) v5) (node (node v4 v5) v5))))) (node v3 v3))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := (e5.1).symm
  subst e6
  have e7 := Tr.node.inj e5.2
  have e8 := e7.1
  subst e8
  have e9 := Tr.node.inj e7.2
  exact absurd (congrArg sz e9.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref401 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 (node v0 (node v1 (node v2 (node v1 v1)))) (node v3 (node (node v2 (node (node (node v4 v5) v5) (node (node v0 (node v1 (node v2 (node v1 v1)))) (node (node (node v4 v5) v5) (node (node v4 v5) v5))))) (node v3 v3))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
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
  have e9 := Tr.node.inj e7.2
  exact absurd (congrArg sz e9.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref402 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c3 (node v0 (node v1 (node v2 (node v1 v1)))) (node v3 (node (node v2 (node (node (node v4 v5) v5) (node (node v0 (node v1 (node v2 (node v1 v1)))) (node (node (node v4 v5) v5) (node (node v4 v5) v5))))) (node v3 v3))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c3_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := (e5.1).symm
  subst e6
  have e7 := Tr.node.inj e5.2
  have e8 := e7.1
  subst e8
  have e9 := Tr.node.inj e7.2
  exact absurd (congrArg sz e9.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref403 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c4 (node v0 (node v1 (node v2 (node v1 v1)))) (node v3 (node (node v2 (node (node (node v4 v5) v5) (node (node v0 (node v1 (node v2 (node v1 v1)))) (node (node (node v4 v5) v5) (node (node v4 v5) v5))))) (node v3 v3))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := (e5.1).symm
  subst e6
  have e7 := Tr.node.inj e5.2
  have e8 := e7.1
  subst e8
  have e9 := Tr.node.inj e7.2
  exact absurd (congrArg sz e9.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref404 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 v0 (node (node v1 (node v2 (node v3 (node v2 v2)))) (node v0 (node (node v3 (node (node (node v4 v5) v5) (node (node v1 (node v2 (node v3 (node v2 v2)))) (node (node (node v4 v5) v5) (node (node v4 v5) v5))))) (node v0 v0)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := (e3.1).symm
  subst e4
  have e5 := e3.2
  subst e5
  have e6 := Tr.node.inj e2.2
  have e7 := Tr.node.inj e6.2
  have e8 := Tr.node.inj e7.1
  have e9 := (e8.1).symm
  subst e9
  have e10 := Tr.node.inj e8.2
  have e11 := e10.1
  subst e11
  have e12 := Tr.node.inj e10.2
  have e13 := Tr.node.inj e12.1
  have e14 := Tr.node.inj e13.1
  have e15 := e14.1
  subst e15
  have e16 := (e14.2).symm
  subst e16
  exact absurd (congrArg sz e13.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.r _ _))))))

theorem ref405 (v0 v1 v2 v3 v4 v5 v6 v7 : Tr) : ¬ c1 (node (node (node v0 (node (node (node (node v1 v2) v2) v0) (node v3 (node v0 (node v3 v3))))) v4) (node (node (node v5 v6) v6) (node v4 (node (node (node v5 v6) v6) (node (node v5 v6) v6))))) (node v7 v7) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := (e6.1).symm
  subst e7
  have e8 := (e6.2).symm
  subst e8
  exact absurd (congrArg sz e5.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref406 (v0 v1 v2 v3 v4 v5 v6 v7 : Tr) : ¬ c2 (node (node (node v0 (node (node (node (node v1 v2) v2) v0) (node v3 (node v0 (node v3 v3))))) v4) (node (node (node v5 v6) v6) (node v4 (node (node (node v5 v6) v6) (node (node v5 v6) v6))))) (node v7 v7) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  exact absurd (congrArg sz e2.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tr (Psub.tr (Psub.l _ _)))))))

theorem ref407 (v0 v1 v2 v3 v4 v5 v6 v7 : Tr) : ¬ c3 (node (node (node v0 (node (node (node (node v1 v2) v2) v0) (node v3 (node v0 (node v3 v3))))) v4) (node (node (node v5 v6) v6) (node v4 (node (node (node v5 v6) v6) (node (node v5 v6) v6))))) (node v7 v7) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c3_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := (e5.1).symm
  subst e6
  have e7 := Tr.node.inj e5.2
  have e8 := Tr.node.inj e7.1
  have e9 := Tr.node.inj e8.1
  have e10 := e9.1
  subst e10
  have e11 := (e9.2).symm
  subst e11
  have e12 := e8.2
  subst e12
  have e13 := Tr.node.inj e7.2
  have e14 := (e13.1).symm
  subst e14
  have e15 := Tr.node.inj e13.2
  have e16 := Tr.node.inj e15.1
  have e17 := Tr.node.inj e16.1
  exact absurd (congrArg sz e17.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.l _ _)))))

theorem ref408 (v0 v1 v2 v3 v4 v5 v6 v7 : Tr) : ¬ c4 (node (node (node v0 (node (node (node (node v1 v2) v2) v0) (node v3 (node v0 (node v3 v3))))) v4) (node (node (node v5 v6) v6) (node v4 (node (node (node v5 v6) v6) (node (node v5 v6) v6))))) (node v7 v7) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := (e4.1).symm
  subst e5
  exact absurd (congrArg sz e4.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref409 (v0 v1 v2 v3 v4 v5 v6 v7 : Tr) : ¬ c1 v0 (node (node (node (node v1 (node (node (node (node v2 v3) v3) v1) (node v4 (node v1 (node v4 v4))))) v5) (node (node (node v6 v7) v7) (node v5 (node (node (node v6 v7) v7) (node (node v6 v7) v7))))) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  have e7 := e5.2
  subst e7
  have e8 := (e4.2).symm
  subst e8
  have e9 := e3.2
  subst e9
  have e10 := Tr.node.inj e2.2
  exact absurd (congrArg sz e10.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref410 (v0 v1 v2 v3 v4 v5 v6 v7 : Tr) : ¬ c2 v0 (node (node (node (node v1 (node (node (node (node v2 v3) v3) v1) (node v4 (node v1 (node v4 v4))))) v5) (node (node (node v6 v7) v7) (node v5 (node (node (node v6 v7) v7) (node (node v6 v7) v7))))) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref411 (v0 v1 v2 v3 v4 v5 v6 v7 : Tr) : ¬ c3 v0 (node (node (node (node v1 (node (node (node (node v2 v3) v3) v1) (node v4 (node v1 (node v4 v4))))) v5) (node (node (node v6 v7) v7) (node v5 (node (node (node v6 v7) v7) (node (node v6 v7) v7))))) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c3_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := e4.1
  subst e5
  have e6 := (e4.2).symm
  subst e6
  have e7 := e3.2
  subst e7
  have e8 := Tr.node.inj e2.2
  exact absurd (congrArg sz e8.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref412 (v0 v1 v2 v3 v4 v5 v6 v7 : Tr) : ¬ c4 v0 (node (node (node (node v1 (node (node (node (node v2 v3) v3) v1) (node v4 (node v1 (node v4 v4))))) v5) (node (node (node v6 v7) v7) (node v5 (node (node (node v6 v7) v7) (node (node v6 v7) v7))))) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := e3.1
  subst e4
  have e5 := e3.2
  subst e5
  have e6 := Tr.node.inj e2.2
  exact absurd (congrArg sz e6.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref413 (v0 v1 v2 v3 v4 v5 v6 v7 : Tr) : ¬ c1 v0 (node v1 (node (node (node (node v2 (node (node (node (node v3 v4) v4) v2) (node v5 (node v2 (node v5 v5))))) v0) (node (node (node v6 v7) v7) (node v0 (node (node (node v6 v7) v7) (node (node v6 v7) v7))))) (node v1 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref414 (v0 v1 v2 v3 v4 v5 v6 v7 : Tr) : ¬ c2 v0 (node v1 (node (node (node (node v2 (node (node (node (node v3 v4) v4) v2) (node v5 (node v2 (node v5 v5))))) v0) (node (node (node v6 v7) v7) (node v0 (node (node (node v6 v7) v7) (node (node v6 v7) v7))))) (node v1 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref415 (v0 v1 v2 v3 v4 v5 v6 v7 : Tr) : ¬ c3 v0 (node v1 (node (node (node (node v2 (node (node (node (node v3 v4) v4) v2) (node v5 (node v2 (node v5 v5))))) v0) (node (node (node v6 v7) v7) (node v0 (node (node (node v6 v7) v7) (node (node v6 v7) v7))))) (node v1 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c3_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref416 (v0 v1 v2 v3 v4 v5 v6 v7 : Tr) : ¬ c4 v0 (node v1 (node (node (node (node v2 (node (node (node (node v3 v4) v4) v2) (node v5 (node v2 (node v5 v5))))) v0) (node (node (node v6 v7) v7) (node v0 (node (node (node v6 v7) v7) (node (node v6 v7) v7))))) (node v1 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref417 (v0 v1 v2 v3 v4 v5 v6 v7 : Tr) : ¬ c1 v0 (node v1 (node v0 (node (node (node (node v2 (node (node (node (node v3 v4) v4) v2) (node v5 (node v2 (node v5 v5))))) v1) (node (node (node v6 v7) v7) (node v1 (node (node (node v6 v7) v7) (node (node v6 v7) v7))))) (node v0 v0)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.2
  exact absurd (congrArg sz e5.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.r _ _)))))

theorem ref418 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node (node v0 v1) (node (node (node v2 v3) v3) (node v1 (node (node (node v2 v3) v3) (node (node v2 v3) v3))))) (node v4 v4) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := (e6.1).symm
  subst e7
  have e8 := (e6.2).symm
  subst e8
  exact absurd (congrArg sz e5.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref419 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node (node v0 v1) (node (node (node v2 v3) v3) (node v1 (node (node (node v2 v3) v3) (node (node v2 v3) v3))))) (node v4 v4) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  exact absurd (congrArg sz e2.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tr (Psub.tr (Psub.l _ _)))))))

theorem ref420 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node (node v0 v1) (node (node (node v2 v3) v3) (node v1 (node (node (node v2 v3) v3) (node (node v2 v3) v3))))) (node v4 v4) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c3_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := (e5.1).symm
  subst e6
  have e7 := Tr.node.inj e5.2
  have e8 := Tr.node.inj e7.1
  have e9 := Tr.node.inj e8.1
  have e10 := e9.1
  subst e10
  have e11 := (e9.2).symm
  subst e11
  have e12 := e8.2
  subst e12
  have e13 := Tr.node.inj e7.2
  have e14 := (e13.1).symm
  subst e14
  have e15 := Tr.node.inj e13.2
  have e16 := Tr.node.inj e15.1
  exact absurd (congrArg sz e16.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.l _ _)))))

theorem ref421 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node (node v0 v1) (node (node (node v2 v3) v3) (node v1 (node (node (node v2 v3) v3) (node (node v2 v3) v3))))) (node v4 v4) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := (e4.1).symm
  subst e5
  exact absurd (congrArg sz e4.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref422 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 v0 (node (node (node v1 v2) (node (node (node v3 v4) v4) (node v2 (node (node (node v3 v4) v4) (node (node v3 v4) v4))))) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := (e4.1).symm
  subst e5
  have e6 := e4.2
  subst e6
  have e7 := e3.2
  subst e7
  have e8 := Tr.node.inj e2.2
  exact absurd (congrArg sz e8.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref423 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 v0 (node (node (node v1 v2) (node (node (node v3 v4) v4) (node v2 (node (node (node v3 v4) v4) (node (node v3 v4) v4))))) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref424 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 v0 (node (node (node v1 v2) (node (node (node v3 v4) v4) (node v2 (node (node (node v3 v4) v4) (node (node v3 v4) v4))))) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c3_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := e4.1
  subst e5
  have e6 := (e4.2).symm
  subst e6
  have e7 := e3.2
  subst e7
  have e8 := Tr.node.inj e2.2
  exact absurd (congrArg sz e8.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref425 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 v0 (node (node (node v1 v2) (node (node (node v3 v4) v4) (node v2 (node (node (node v3 v4) v4) (node (node v3 v4) v4))))) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := e3.1
  subst e4
  have e5 := e3.2
  subst e5
  have e6 := Tr.node.inj e2.2
  exact absurd (congrArg sz e6.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref426 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 v0 (node v1 (node (node (node v2 v0) (node (node (node v3 v4) v4) (node v0 (node (node (node v3 v4) v4) (node (node v3 v4) v4))))) (node v1 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref427 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 v0 (node v1 (node (node (node v2 v0) (node (node (node v3 v4) v4) (node v0 (node (node (node v3 v4) v4) (node (node v3 v4) v4))))) (node v1 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref428 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 v0 (node v1 (node (node (node v2 v0) (node (node (node v3 v4) v4) (node v0 (node (node (node v3 v4) v4) (node (node v3 v4) v4))))) (node v1 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c3_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref429 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 v0 (node v1 (node (node (node v2 v0) (node (node (node v3 v4) v4) (node v0 (node (node (node v3 v4) v4) (node (node v3 v4) v4))))) (node v1 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref430 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 v0 (node v1 (node v0 (node (node (node v2 v1) (node (node (node v3 v4) v4) (node v1 (node (node (node v3 v4) v4) (node (node v3 v4) v4))))) (node v0 v0)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.2
  exact absurd (congrArg sz e5.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.r _ _)))))

theorem ref431 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node (node v0 v1) v1) v2) (node v3 (node v2 (node v3 v3))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.r _ _)))

theorem ref432 (v0 v1 v2 v3 : Tr) : ¬ c2 (node (node (node v0 v1) v1) v2) (node v3 (node v2 (node v3 v3))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.r _ _)))

theorem ref433 (v0 v1 v2 v3 : Tr) : ¬ c3 (node (node (node v0 v1) v1) v2) (node v3 (node v2 (node v3 v3))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, p1506, ea, eb⟩ := c3_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.r _ _)))

theorem ref434 (v0 v1 v2 v3 : Tr) : ¬ c4 (node (node (node v0 v1) v1) v2) (node v3 (node v2 (node v3 v3))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.r _ _)))

theorem op_nf {v0 v1 : Tr} (hv0 : NF v0) (hv1 : NF v1) : NF (op v0 v1) := by
  by_cases hc1 : c1 v0 v1
  · obtain ⟨p1001, p1002, p1003, p1004, ea, eb⟩ := c1_elim hc1
    have e1 := ea
    subst e1
    have e2 := (eb).symm
    subst e2
    rw [op_c1 v0 p1002 p1003 p1004]
    exact (nf_r (nf_l hv1))
  by_cases hc2 : c2 v0 v1
  · obtain ⟨p1005, p1006, p1007, p1008, ea, eb⟩ := c2_elim hc2
    have e3 := ea
    subst e3
    have e4 := (eb).symm
    subst e4
    rw [op_c2 v0 p1006 p1007 p1008 hc1]
    exact (nf_mk (nf_l (nf_l (nf_r (nf_r hv1)))) (nf_mk (nf_l (nf_r (nf_l (nf_r (nf_r hv1))))) (nf_mk (nf_l hv1) (nf_mk (nf_l (nf_r (nf_l (nf_r (nf_r hv1))))) (nf_l (nf_r (nf_l (nf_r (nf_r hv1))))) (nf_c1 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r hv1))))))) (nf_c2 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r hv1))))))) (nf_c3 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r hv1))))))) (nf_c4 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r hv1)))))))) (nf_c1 (nf_r (nf_r (nf_l (nf_r (nf_r hv1)))))) (nf_c2 (nf_r (nf_r (nf_l (nf_r (nf_r hv1)))))) (nf_c3 (nf_r (nf_r (nf_l (nf_r (nf_r hv1)))))) (nf_c4 (nf_r (nf_r (nf_l (nf_r (nf_r hv1))))))) (nf_c1 (nf_r (nf_l (nf_r (nf_r hv1))))) (nf_c2 (nf_r (nf_l (nf_r (nf_r hv1))))) (nf_c3 (nf_r (nf_l (nf_r (nf_r hv1))))) (nf_c4 (nf_r (nf_l (nf_r (nf_r hv1)))))) (nf_c1 (nf_l (nf_r (nf_r hv1)))) (nf_c2 (nf_l (nf_r (nf_r hv1)))) (nf_c3 (nf_l (nf_r (nf_r hv1)))) (nf_c4 (nf_l (nf_r (nf_r hv1)))))
  by_cases hc3 : c3 v0 v1
  · obtain ⟨p1009, p1010, p1011, p1012, p1013, p1014, ea, eb⟩ := c3_elim hc3
    have e5 := ea
    subst e5
    have e6 := (eb).symm
    subst e6
    rw [op_c3 v0 p1010 p1011 p1012 p1013 p1014 hc1 hc2]
    exact (nf_r (nf_l hv1))
  by_cases hc4 : c4 v0 v1
  · obtain ⟨p1015, p1016, p1017, ea, eb⟩ := c4_elim hc4
    have e7 := ea
    subst e7
    have e8 := (eb).symm
    subst e8
    rw [op_c4 v0 p1016 p1017 hc1 hc2 hc3]
    exact (nf_r (nf_l hv1))
  rw [op_free hc1 hc2 hc3 hc4]
  exact nf_mk hv0 hv1 hc1 hc2 hc3 hc4

theorem law (v0 v1 v2 v3 : Tr) (hv0 : NF v0) (hv1 : NF v1) (hv2 : NF v2) (hv3 : NF v3) : v0 = (op v1 (op (op (op (op v2 v3) v3) v0) (op v1 (op v0 (op v1 v1))))) := by
  by_cases hm9 : c1 v2 v3
  · obtain ⟨p1018, p1019, p1020, p1021, ea10, eb11⟩ := c1_elim hm9
    have e12 := ea10
    subst e12
    have e13 := (eb11).symm
    subst e13
    rw [op_c1 v2 p1019 p1020 p1021]
    by_cases hm14 : c1 p1021 (node (node (node (node p1019 p1020) p1020) p1021) (node v2 (node p1021 (node v2 v2))))
    · obtain ⟨p1022, p1023, p1024, p1025, ea15, eb16⟩ := c1_elim hm14
      have e17 := ea15
      subst e17
      have e18 := Tr.node.inj eb16
      have e19 := Tr.node.inj e18.1
      have e20 := Tr.node.inj e19.1
      have e21 := Tr.node.inj e20.1
      have e22 := e21.1
      subst e22
      have e23 := e21.2
      subst e23
      have e24 := e19.2
      subst e24
      have e25 := Tr.node.inj e18.2
      have e26 := e25.1
      subst e26
      rw [op_c1 v2 p1019 p1020 v2]
      by_cases hm27 : c1 v2 v0
      · obtain ⟨p1026, p1027, p1028, p1029, ea28, eb29⟩ := c1_elim hm27
        have e30 := ea28
        subst e30
        have e31 := (eb29).symm
        subst e31
        rw [op_c1 v2 p1027 p1028 p1029]
        have hn32 := ref1 v1
        have hn33 := ref2 v1
        have hn34 := ref3 v1
        have hn35 := ref4 v1
        rw [op_free hn32 hn33 hn34 hn35]
        have hn36 := ref5 p1027 p1028 p1029 v2 v1
        have hn37 := ref6 p1027 p1028 p1029 v2 v1
        have hn38 := ref7 p1027 p1028 p1029 v2 v1
        have hn39 := ref8 p1027 p1028 p1029 v2 v1
        rw [op_free hn36 hn37 hn38 hn39]
        have hn40 := ref9 v1 p1027 p1028 p1029 v2
        have hn41 := ref10 v1 p1027 p1028 p1029 v2
        have hn42 := ref11 v1 p1027 p1028 p1029 v2
        have hn43 := ref12 v1 p1027 p1028 p1029 v2
        rw [op_free hn40 hn41 hn42 hn43]
        have hn44 := ref13 p1029 v1 p1027 p1028 v2
        have hn45 := ref14 p1029 v1 p1027 p1028 v2
        have hn46 := ref15 p1029 v1 p1027 p1028 v2
        have hn47 := ref16 p1029 v1 p1027 p1028 v2
        rw [op_free hn44 hn45 hn46 hn47]
        have hn48 := ref17 v1 p1029 p1027 p1028 v2
        rw [op_c2 v1 p1029 (node (node (node p1027 p1028) p1028) p1029) v2 hn48]
      by_cases hm49 : c2 v2 v0
      · obtain ⟨p1030, p1031, p1032, p1033, ea50, eb51⟩ := c2_elim hm49
        have e52 := ea50
        subst e52
        have e53 := (eb51).symm
        subst e53
        rw [op_c2 v2 p1031 p1032 p1033 hm27]
        have hn54 := ref1 v1
        have hn55 := ref2 v1
        have hn56 := ref3 v1
        have hn57 := ref4 v1
        rw [op_free hn54 hn55 hn56 hn57]
        have hn58 := ref18 p1031 v2 p1032 p1033 v1
        have hn59 := ref19 p1031 v2 p1032 p1033 v1
        have hn60 := ref20 p1031 v2 p1032 p1033 v1
        have hn61 := ref21 p1031 v2 p1032 p1033 v1
        rw [op_free hn58 hn59 hn60 hn61]
        have hn62 := ref22 v1 p1031 v2 p1032 p1033
        have hn63 := ref23 v1 p1031 v2 p1032 p1033
        have hn64 := ref24 v1 p1031 v2 p1032 p1033
        have hn65 := ref25 v1 p1031 v2 p1032 p1033
        rw [op_free hn62 hn63 hn64 hn65]
        have hn66 := ref26 p1032 p1033 p1031 v1 v2
        have hn67 := ref27 p1032 p1033 p1031 v1 v2
        have hn68 := ref28 p1032 p1033 p1031 v1 v2
        have hn69 := ref29 p1032 p1033 p1031 v1 v2
        rw [op_free hn66 hn67 hn68 hn69]
        have hn70 := ref30 v1 p1032 p1033 p1031 v2
        rw [op_c2 v1 (node p1032 (node p1033 (node p1031 (node p1033 p1033)))) p1031 v2 hn70]
      by_cases hm71 : c3 v2 v0
      · obtain ⟨p1034, p1035, p1036, p1037, p1038, p1039, ea72, eb73⟩ := c3_elim hm71
        have e74 := ea72
        subst e74
        have e75 := (eb73).symm
        subst e75
        rw [op_c3 v2 p1035 p1036 p1037 p1038 p1039 hm27 hm49]
        have hn76 := ref1 v1
        have hn77 := ref2 v1
        have hn78 := ref3 v1
        have hn79 := ref4 v1
        rw [op_free hn76 hn77 hn78 hn79]
        have hn80 := ref31 p1035 p1036 p1037 p1038 p1039 v2 v1
        have hn81 := ref32 p1035 p1036 p1037 p1038 p1039 v2 v1
        have hn82 := ref33 p1035 p1036 p1037 p1038 p1039 v2 v1
        have hn83 := ref34 p1035 p1036 p1037 p1038 p1039 v2 v1
        rw [op_free hn80 hn81 hn82 hn83]
        have hn84 := ref35 v1 p1035 p1036 p1037 p1038 p1039 v2
        have hn85 := ref36 v1 p1035 p1036 p1037 p1038 p1039 v2
        have hn86 := ref37 v1 p1035 p1036 p1037 p1038 p1039 v2
        have hn87 := ref38 v1 p1035 p1036 p1037 p1038 p1039 v2
        rw [op_free hn84 hn85 hn86 hn87]
        have hn88 := ref39 p1039 v1 p1035 p1036 p1037 p1038 v2
        have hn89 := ref40 p1039 v1 p1035 p1036 p1037 p1038 v2
        have hn90 := ref41 p1039 v1 p1035 p1036 p1037 p1038 v2
        have hn91 := ref42 p1039 v1 p1035 p1036 p1037 p1038 v2
        rw [op_free hn88 hn89 hn90 hn91]
        have hn92 := ref43 v1 p1039 p1035 p1036 p1037 p1038 v2
        rw [op_c2 v1 p1039 (node (node p1035 (node (node (node (node p1036 p1037) p1037) p1035) (node p1038 (node p1035 (node p1038 p1038))))) p1039) v2 hn92]
      by_cases hm93 : c4 v2 v0
      · obtain ⟨p1040, p1041, p1042, ea94, eb95⟩ := c4_elim hm93
        have e96 := ea94
        subst e96
        have e97 := (eb95).symm
        subst e97
        rw [op_c4 v2 p1041 p1042 hm27 hm49 hm71]
        have hn98 := ref1 v1
        have hn99 := ref2 v1
        have hn100 := ref3 v1
        have hn101 := ref4 v1
        rw [op_free hn98 hn99 hn100 hn101]
        have hn102 := ref44 p1041 p1042 v2 v1
        have hn103 := ref45 p1041 p1042 v2 v1
        have hn104 := ref46 p1041 p1042 v2 v1
        have hn105 := ref47 p1041 p1042 v2 v1
        rw [op_free hn102 hn103 hn104 hn105]
        have hn106 := ref48 v1 p1041 p1042 v2
        have hn107 := ref49 v1 p1041 p1042 v2
        have hn108 := ref50 v1 p1041 p1042 v2
        have hn109 := ref51 v1 p1041 p1042 v2
        rw [op_free hn106 hn107 hn108 hn109]
        have hn110 := ref52 p1042 v1 p1041 v2
        have hn111 := ref53 p1042 v1 p1041 v2
        have hn112 := ref54 p1042 v1 p1041 v2
        have hn113 := ref55 p1042 v1 p1041 v2
        rw [op_free hn110 hn111 hn112 hn113]
        have hn114 := ref56 v1 p1042 p1041 v2
        rw [op_c2 v1 p1042 (node p1041 p1042) v2 hn114]
      rw [op_free hm27 hm49 hm71 hm93]
      have hn115 := ref1 v1
      have hn116 := ref2 v1
      have hn117 := ref3 v1
      have hn118 := ref4 v1
      rw [op_free hn115 hn116 hn117 hn118]
      have hn119 := ref57 v0 v1
      have hn120 := ref58 v0 v1
      have hn121 := ref59 v0 v1
      have hn122 := ref60 v0 v1
      rw [op_free hn119 hn120 hn121 hn122]
      have hn123 := ref61 v1 v0
      have hn124 := ref62 v1 v0
      have hn125 := ref63 v1 v0
      have hn126 := ref64 v1 v0
      rw [op_free hn123 hn124 hn125 hn126]
      have hn127 := ref65 v2 v0 v1
      have hn128 := ref66 v2 v0 v1
      have hn129 := ref67 v2 v0 v1
      have hn130 := ref68 v2 v0 v1
      rw [op_free hn127 hn128 hn129 hn130]
      by_cases hm131 : c1 v1 (node (node v2 v0) (node v1 (node v0 (node v1 v1))))
      · obtain ⟨p1043, p1044, p1045, p1046, ea132, eb133⟩ := c1_elim hm131
        have e134 := ea132
        subst e134
        have e135 := Tr.node.inj eb133
        have e136 := Tr.node.inj e135.1
        have e137 := (e136.1).symm
        subst e137
        have e138 := e136.2
        subst e138
        rw [op_c1 v1 p1044 p1045 v0]
      have hn139 := ref69 v1 v2 v0
      by_cases hm140 : c3 v1 (node (node v2 v0) (node v1 (node v0 (node v1 v1))))
      · obtain ⟨p1047, p1048, p1049, p1050, p1051, p1052, ea141, eb142⟩ := c3_elim hm140
        have e143 := ea141
        subst e143
        have e144 := Tr.node.inj eb142
        have e145 := Tr.node.inj e144.1
        have e146 := (e145.1).symm
        subst e146
        have e147 := e145.2
        subst e147
        rw [op_c3 v1 p1048 p1049 p1050 p1051 v0 hm131 hn139]
      rw [op_c4 v1 v2 v0 hm131 hn139 hm140]
    have hn148 := ref70 p1021 p1019 p1020 v2
    have hn149 := ref71 p1021 p1019 p1020 v2
    have hn150 := ref72 p1021 p1019 p1020 v2 hm14
    rw [op_free hm14 hn148 hn149 hn150]
    by_cases hm151 : c1 (node p1021 (node (node (node (node p1019 p1020) p1020) p1021) (node v2 (node p1021 (node v2 v2))))) v0
    · obtain ⟨p1053, p1054, p1055, p1056, ea152, eb153⟩ := c1_elim hm151
      have e154 := ea152
      subst e154
      have e155 := (eb153).symm
      subst e155
      rw [op_c1 (node p1021 (node (node (node (node p1019 p1020) p1020) p1021) (node v2 (node p1021 (node v2 v2))))) p1054 p1055 p1056]
      have hn156 := ref1 v1
      have hn157 := ref2 v1
      have hn158 := ref3 v1
      have hn159 := ref4 v1
      rw [op_free hn156 hn157 hn158 hn159]
      have hn160 := ref73 p1054 p1055 p1056 p1021 p1019 p1020 v2 v1
      have hn161 := ref74 p1054 p1055 p1056 p1021 p1019 p1020 v2 v1
      have hn162 := ref75 p1054 p1055 p1056 p1021 p1019 p1020 v2 v1
      have hn163 := ref76 p1054 p1055 p1056 p1021 p1019 p1020 v2 v1
      rw [op_free hn160 hn161 hn162 hn163]
      have hn164 := ref77 v1 p1054 p1055 p1056 p1021 p1019 p1020 v2
      have hn165 := ref78 v1 p1054 p1055 p1056 p1021 p1019 p1020 v2
      have hn166 := ref79 v1 p1054 p1055 p1056 p1021 p1019 p1020 v2
      have hn167 := ref80 v1 p1054 p1055 p1056 p1021 p1019 p1020 v2
      rw [op_free hn164 hn165 hn166 hn167]
      have hn168 := ref81 p1056 v1 p1054 p1055 p1021 p1019 p1020 v2
      have hn169 := ref82 p1056 v1 p1054 p1055 p1021 p1019 p1020 v2
      have hn170 := ref83 p1056 v1 p1054 p1055 p1021 p1019 p1020 v2
      have hn171 := ref84 p1056 v1 p1054 p1055 p1021 p1019 p1020 v2
      rw [op_free hn168 hn169 hn170 hn171]
      have hn172 := ref85 v1 p1056 p1054 p1055 p1021 p1019 p1020 v2
      rw [op_c2 v1 p1056 (node (node (node p1054 p1055) p1055) p1056) (node p1021 (node (node (node (node p1019 p1020) p1020) p1021) (node v2 (node p1021 (node v2 v2))))) hn172]
    by_cases hm173 : c2 (node p1021 (node (node (node (node p1019 p1020) p1020) p1021) (node v2 (node p1021 (node v2 v2))))) v0
    · obtain ⟨p1057, p1058, p1059, p1060, ea174, eb175⟩ := c2_elim hm173
      have e176 := ea174
      subst e176
      have e177 := (eb175).symm
      subst e177
      rw [op_c2 (node p1021 (node (node (node (node p1019 p1020) p1020) p1021) (node v2 (node p1021 (node v2 v2))))) p1058 p1059 p1060 hm151]
      have hn178 := ref1 v1
      have hn179 := ref2 v1
      have hn180 := ref3 v1
      have hn181 := ref4 v1
      rw [op_free hn178 hn179 hn180 hn181]
      have hn182 := ref86 p1058 p1021 p1019 p1020 v2 p1059 p1060 v1
      have hn183 := ref87 p1058 p1021 p1019 p1020 v2 p1059 p1060 v1
      have hn184 := ref88 p1058 p1021 p1019 p1020 v2 p1059 p1060 v1
      have hn185 := ref89 p1058 p1021 p1019 p1020 v2 p1059 p1060 v1
      rw [op_free hn182 hn183 hn184 hn185]
      have hn186 := ref90 v1 p1058 p1021 p1019 p1020 v2 p1059 p1060
      have hn187 := ref91 v1 p1058 p1021 p1019 p1020 v2 p1059 p1060
      have hn188 := ref92 v1 p1058 p1021 p1019 p1020 v2 p1059 p1060
      have hn189 := ref93 v1 p1058 p1021 p1019 p1020 v2 p1059 p1060
      rw [op_free hn186 hn187 hn188 hn189]
      have hn190 := ref94 p1059 p1060 p1058 v1 p1021 p1019 p1020 v2
      have hn191 := ref95 p1059 p1060 p1058 v1 p1021 p1019 p1020 v2
      have hn192 := ref96 p1059 p1060 p1058 v1 p1021 p1019 p1020 v2
      have hn193 := ref97 p1059 p1060 p1058 v1 p1021 p1019 p1020 v2
      rw [op_free hn190 hn191 hn192 hn193]
      have hn194 := ref98 v1 p1059 p1060 p1058 p1021 p1019 p1020 v2
      rw [op_c2 v1 (node p1059 (node p1060 (node p1058 (node p1060 p1060)))) p1058 (node p1021 (node (node (node (node p1019 p1020) p1020) p1021) (node v2 (node p1021 (node v2 v2))))) hn194]
    by_cases hm195 : c3 (node p1021 (node (node (node (node p1019 p1020) p1020) p1021) (node v2 (node p1021 (node v2 v2))))) v0
    · obtain ⟨p1061, p1062, p1063, p1064, p1065, p1066, ea196, eb197⟩ := c3_elim hm195
      have e198 := ea196
      subst e198
      have e199 := (eb197).symm
      subst e199
      rw [op_c3 (node p1021 (node (node (node (node p1019 p1020) p1020) p1021) (node v2 (node p1021 (node v2 v2))))) p1062 p1063 p1064 p1065 p1066 hm151 hm173]
      have hn200 := ref1 v1
      have hn201 := ref2 v1
      have hn202 := ref3 v1
      have hn203 := ref4 v1
      rw [op_free hn200 hn201 hn202 hn203]
      have hn204 := ref99 p1062 p1063 p1064 p1065 p1066 p1021 p1019 p1020 v2 v1
      have hn205 := ref100 p1062 p1063 p1064 p1065 p1066 p1021 p1019 p1020 v2 v1
      have hn206 := ref101 p1062 p1063 p1064 p1065 p1066 p1021 p1019 p1020 v2 v1
      have hn207 := ref102 p1062 p1063 p1064 p1065 p1066 p1021 p1019 p1020 v2 v1
      rw [op_free hn204 hn205 hn206 hn207]
      have hn208 := ref103 v1 p1062 p1063 p1064 p1065 p1066 p1021 p1019 p1020 v2
      have hn209 := ref104 v1 p1062 p1063 p1064 p1065 p1066 p1021 p1019 p1020 v2
      have hn210 := ref105 v1 p1062 p1063 p1064 p1065 p1066 p1021 p1019 p1020 v2
      have hn211 := ref106 v1 p1062 p1063 p1064 p1065 p1066 p1021 p1019 p1020 v2
      rw [op_free hn208 hn209 hn210 hn211]
      have hn212 := ref107 p1066 v1 p1062 p1063 p1064 p1065 p1021 p1019 p1020 v2
      have hn213 := ref108 p1066 v1 p1062 p1063 p1064 p1065 p1021 p1019 p1020 v2
      have hn214 := ref109 p1066 v1 p1062 p1063 p1064 p1065 p1021 p1019 p1020 v2
      have hn215 := ref110 p1066 v1 p1062 p1063 p1064 p1065 p1021 p1019 p1020 v2
      rw [op_free hn212 hn213 hn214 hn215]
      have hn216 := ref111 v1 p1066 p1062 p1063 p1064 p1065 p1021 p1019 p1020 v2
      rw [op_c2 v1 p1066 (node (node p1062 (node (node (node (node p1063 p1064) p1064) p1062) (node p1065 (node p1062 (node p1065 p1065))))) p1066) (node p1021 (node (node (node (node p1019 p1020) p1020) p1021) (node v2 (node p1021 (node v2 v2))))) hn216]
    by_cases hm217 : c4 (node p1021 (node (node (node (node p1019 p1020) p1020) p1021) (node v2 (node p1021 (node v2 v2))))) v0
    · obtain ⟨p1067, p1068, p1069, ea218, eb219⟩ := c4_elim hm217
      have e220 := ea218
      subst e220
      have e221 := (eb219).symm
      subst e221
      rw [op_c4 (node p1021 (node (node (node (node p1019 p1020) p1020) p1021) (node v2 (node p1021 (node v2 v2))))) p1068 p1069 hm151 hm173 hm195]
      have hn222 := ref1 v1
      have hn223 := ref2 v1
      have hn224 := ref3 v1
      have hn225 := ref4 v1
      rw [op_free hn222 hn223 hn224 hn225]
      have hn226 := ref112 p1068 p1069 p1021 p1019 p1020 v2 v1
      have hn227 := ref113 p1068 p1069 p1021 p1019 p1020 v2 v1
      have hn228 := ref114 p1068 p1069 p1021 p1019 p1020 v2 v1
      have hn229 := ref115 p1068 p1069 p1021 p1019 p1020 v2 v1
      rw [op_free hn226 hn227 hn228 hn229]
      have hn230 := ref116 v1 p1068 p1069 p1021 p1019 p1020 v2
      have hn231 := ref117 v1 p1068 p1069 p1021 p1019 p1020 v2
      have hn232 := ref118 v1 p1068 p1069 p1021 p1019 p1020 v2
      have hn233 := ref119 v1 p1068 p1069 p1021 p1019 p1020 v2
      rw [op_free hn230 hn231 hn232 hn233]
      have hn234 := ref120 p1069 v1 p1068 p1021 p1019 p1020 v2
      have hn235 := ref121 p1069 v1 p1068 p1021 p1019 p1020 v2
      have hn236 := ref122 p1069 v1 p1068 p1021 p1019 p1020 v2
      have hn237 := ref123 p1069 v1 p1068 p1021 p1019 p1020 v2
      rw [op_free hn234 hn235 hn236 hn237]
      have hn238 := ref124 v1 p1069 p1068 p1021 p1019 p1020 v2
      rw [op_c2 v1 p1069 (node p1068 p1069) (node p1021 (node (node (node (node p1019 p1020) p1020) p1021) (node v2 (node p1021 (node v2 v2))))) hn238]
    rw [op_free hm151 hm173 hm195 hm217]
    have hn239 := ref1 v1
    have hn240 := ref2 v1
    have hn241 := ref3 v1
    have hn242 := ref4 v1
    rw [op_free hn239 hn240 hn241 hn242]
    have hn243 := ref57 v0 v1
    have hn244 := ref58 v0 v1
    have hn245 := ref59 v0 v1
    have hn246 := ref60 v0 v1
    rw [op_free hn243 hn244 hn245 hn246]
    have hn247 := ref61 v1 v0
    have hn248 := ref62 v1 v0
    have hn249 := ref63 v1 v0
    have hn250 := ref64 v1 v0
    rw [op_free hn247 hn248 hn249 hn250]
    have hn251 := ref125 p1021 p1019 p1020 v2 v0 v1
    have hn252 := ref126 p1021 p1019 p1020 v2 v0 v1
    have hn253 := ref127 p1021 p1019 p1020 v2 v0 v1
    have hn254 := ref128 p1021 p1019 p1020 v2 v0 v1
    rw [op_free hn251 hn252 hn253 hn254]
    have hn255 := ref129 v1 p1021 p1019 p1020 v2 v0
    have hn256 := ref130 v1 p1021 p1019 p1020 v2 v0
    rw [op_c3 v1 p1021 p1019 p1020 v2 v0 hn255 hn256]
  by_cases hm257 : c2 v2 v3
  · obtain ⟨p1070, p1071, p1072, p1073, ea258, eb259⟩ := c2_elim hm257
    have e260 := ea258
    subst e260
    have e261 := (eb259).symm
    subst e261
    rw [op_c2 v2 p1071 p1072 p1073 hm9]
    have hn262 := ref131 p1072 p1073 p1071 v2
    by_cases hm263 : c2 (node p1072 (node p1073 (node p1071 (node p1073 p1073)))) (node p1071 (node v2 (node (node p1072 (node p1073 (node p1071 (node p1073 p1073)))) (node v2 v2))))
    · obtain ⟨p1074, p1075, p1076, p1077, ea264, eb265⟩ := c2_elim hm263
      have e266 := ea264
      subst e266
      have e267 := Tr.node.inj eb265
      have e268 := e267.1
      subst e268
      have e269 := Tr.node.inj e267.2
      have e270 := (e269.1).symm
      subst e270
      have e271 := Tr.node.inj e269.2
      have e272 := Tr.node.inj e271.1
      have e273 := e272.1
      subst e273
      have e274 := Tr.node.inj e272.2
      have e275 := e274.1
      subst e275
      rw [op_c2 (node p1072 (node p1073 (node p1071 (node p1073 p1073)))) p1071 p1072 p1073 hn262]
      by_cases hm276 : c1 (node p1072 (node p1073 (node p1071 (node p1073 p1073)))) v0
      · obtain ⟨p1078, p1079, p1080, p1081, ea277, eb278⟩ := c1_elim hm276
        have e279 := ea277
        subst e279
        have e280 := (eb278).symm
        subst e280
        rw [op_c1 (node p1072 (node p1073 (node p1071 (node p1073 p1073)))) p1079 p1080 p1081]
        have hn281 := ref1 v1
        have hn282 := ref2 v1
        have hn283 := ref3 v1
        have hn284 := ref4 v1
        rw [op_free hn281 hn282 hn283 hn284]
        have hn285 := ref132 p1079 p1080 p1081 p1072 p1073 p1071 v1
        have hn286 := ref133 p1079 p1080 p1081 p1072 p1073 p1071 v1
        have hn287 := ref134 p1079 p1080 p1081 p1072 p1073 p1071 v1
        have hn288 := ref135 p1079 p1080 p1081 p1072 p1073 p1071 v1
        rw [op_free hn285 hn286 hn287 hn288]
        have hn289 := ref136 v1 p1079 p1080 p1081 p1072 p1073 p1071
        have hn290 := ref137 v1 p1079 p1080 p1081 p1072 p1073 p1071
        have hn291 := ref138 v1 p1079 p1080 p1081 p1072 p1073 p1071
        have hn292 := ref139 v1 p1079 p1080 p1081 p1072 p1073 p1071
        rw [op_free hn289 hn290 hn291 hn292]
        have hn293 := ref140 p1081 v1 p1079 p1080 p1072 p1073 p1071
        have hn294 := ref141 p1081 v1 p1079 p1080 p1072 p1073 p1071
        have hn295 := ref142 p1081 v1 p1079 p1080 p1072 p1073 p1071
        have hn296 := ref143 p1081 v1 p1079 p1080 p1072 p1073 p1071
        rw [op_free hn293 hn294 hn295 hn296]
        have hn297 := ref144 v1 p1081 p1079 p1080 p1072 p1073 p1071
        rw [op_c2 v1 p1081 (node (node (node p1079 p1080) p1080) p1081) (node p1072 (node p1073 (node p1071 (node p1073 p1073)))) hn297]
      by_cases hm298 : c2 (node p1072 (node p1073 (node p1071 (node p1073 p1073)))) v0
      · obtain ⟨p1082, p1083, p1084, p1085, ea299, eb300⟩ := c2_elim hm298
        have e301 := ea299
        subst e301
        have e302 := (eb300).symm
        subst e302
        rw [op_c2 (node p1072 (node p1073 (node p1071 (node p1073 p1073)))) p1083 p1084 p1085 hm276]
        have hn303 := ref1 v1
        have hn304 := ref2 v1
        have hn305 := ref3 v1
        have hn306 := ref4 v1
        rw [op_free hn303 hn304 hn305 hn306]
        have hn307 := ref145 p1083 p1072 p1073 p1071 p1084 p1085 v1
        have hn308 := ref146 p1083 p1072 p1073 p1071 p1084 p1085 v1
        have hn309 := ref147 p1083 p1072 p1073 p1071 p1084 p1085 v1
        have hn310 := ref148 p1083 p1072 p1073 p1071 p1084 p1085 v1
        rw [op_free hn307 hn308 hn309 hn310]
        have hn311 := ref149 v1 p1083 p1072 p1073 p1071 p1084 p1085
        have hn312 := ref150 v1 p1083 p1072 p1073 p1071 p1084 p1085
        have hn313 := ref151 v1 p1083 p1072 p1073 p1071 p1084 p1085
        have hn314 := ref152 v1 p1083 p1072 p1073 p1071 p1084 p1085
        rw [op_free hn311 hn312 hn313 hn314]
        have hn315 := ref153 p1084 p1085 p1083 v1 p1072 p1073 p1071
        have hn316 := ref154 p1084 p1085 p1083 v1 p1072 p1073 p1071
        have hn317 := ref155 p1084 p1085 p1083 v1 p1072 p1073 p1071
        have hn318 := ref156 p1084 p1085 p1083 v1 p1072 p1073 p1071
        rw [op_free hn315 hn316 hn317 hn318]
        have hn319 := ref157 v1 p1084 p1085 p1083 p1072 p1073 p1071
        rw [op_c2 v1 (node p1084 (node p1085 (node p1083 (node p1085 p1085)))) p1083 (node p1072 (node p1073 (node p1071 (node p1073 p1073)))) hn319]
      by_cases hm320 : c3 (node p1072 (node p1073 (node p1071 (node p1073 p1073)))) v0
      · obtain ⟨p1086, p1087, p1088, p1089, p1090, p1091, ea321, eb322⟩ := c3_elim hm320
        have e323 := ea321
        subst e323
        have e324 := (eb322).symm
        subst e324
        rw [op_c3 (node p1072 (node p1073 (node p1071 (node p1073 p1073)))) p1087 p1088 p1089 p1090 p1091 hm276 hm298]
        have hn325 := ref1 v1
        have hn326 := ref2 v1
        have hn327 := ref3 v1
        have hn328 := ref4 v1
        rw [op_free hn325 hn326 hn327 hn328]
        have hn329 := ref158 p1087 p1088 p1089 p1090 p1091 p1072 p1073 p1071 v1
        have hn330 := ref159 p1087 p1088 p1089 p1090 p1091 p1072 p1073 p1071 v1
        have hn331 := ref160 p1087 p1088 p1089 p1090 p1091 p1072 p1073 p1071 v1
        have hn332 := ref161 p1087 p1088 p1089 p1090 p1091 p1072 p1073 p1071 v1
        rw [op_free hn329 hn330 hn331 hn332]
        have hn333 := ref162 v1 p1087 p1088 p1089 p1090 p1091 p1072 p1073 p1071
        have hn334 := ref163 v1 p1087 p1088 p1089 p1090 p1091 p1072 p1073 p1071
        have hn335 := ref164 v1 p1087 p1088 p1089 p1090 p1091 p1072 p1073 p1071
        have hn336 := ref165 v1 p1087 p1088 p1089 p1090 p1091 p1072 p1073 p1071
        rw [op_free hn333 hn334 hn335 hn336]
        have hn337 := ref166 p1091 v1 p1087 p1088 p1089 p1090 p1072 p1073 p1071
        have hn338 := ref167 p1091 v1 p1087 p1088 p1089 p1090 p1072 p1073 p1071
        have hn339 := ref168 p1091 v1 p1087 p1088 p1089 p1090 p1072 p1073 p1071
        have hn340 := ref169 p1091 v1 p1087 p1088 p1089 p1090 p1072 p1073 p1071
        rw [op_free hn337 hn338 hn339 hn340]
        have hn341 := ref170 v1 p1091 p1087 p1088 p1089 p1090 p1072 p1073 p1071
        rw [op_c2 v1 p1091 (node (node p1087 (node (node (node (node p1088 p1089) p1089) p1087) (node p1090 (node p1087 (node p1090 p1090))))) p1091) (node p1072 (node p1073 (node p1071 (node p1073 p1073)))) hn341]
      by_cases hm342 : c4 (node p1072 (node p1073 (node p1071 (node p1073 p1073)))) v0
      · obtain ⟨p1092, p1093, p1094, ea343, eb344⟩ := c4_elim hm342
        have e345 := ea343
        subst e345
        have e346 := (eb344).symm
        subst e346
        rw [op_c4 (node p1072 (node p1073 (node p1071 (node p1073 p1073)))) p1093 p1094 hm276 hm298 hm320]
        have hn347 := ref1 v1
        have hn348 := ref2 v1
        have hn349 := ref3 v1
        have hn350 := ref4 v1
        rw [op_free hn347 hn348 hn349 hn350]
        have hn351 := ref171 p1093 p1094 p1072 p1073 p1071 v1
        have hn352 := ref172 p1093 p1094 p1072 p1073 p1071 v1
        have hn353 := ref173 p1093 p1094 p1072 p1073 p1071 v1
        have hn354 := ref174 p1093 p1094 p1072 p1073 p1071 v1
        rw [op_free hn351 hn352 hn353 hn354]
        have hn355 := ref175 v1 p1093 p1094 p1072 p1073 p1071
        have hn356 := ref176 v1 p1093 p1094 p1072 p1073 p1071
        have hn357 := ref177 v1 p1093 p1094 p1072 p1073 p1071
        have hn358 := ref178 v1 p1093 p1094 p1072 p1073 p1071
        rw [op_free hn355 hn356 hn357 hn358]
        have hn359 := ref179 p1094 v1 p1093 p1072 p1073 p1071
        have hn360 := ref180 p1094 v1 p1093 p1072 p1073 p1071
        have hn361 := ref181 p1094 v1 p1093 p1072 p1073 p1071
        have hn362 := ref182 p1094 v1 p1093 p1072 p1073 p1071
        rw [op_free hn359 hn360 hn361 hn362]
        have hn363 := ref183 v1 p1094 p1093 p1072 p1073 p1071
        rw [op_c2 v1 p1094 (node p1093 p1094) (node p1072 (node p1073 (node p1071 (node p1073 p1073)))) hn363]
      rw [op_free hm276 hm298 hm320 hm342]
      have hn364 := ref1 v1
      have hn365 := ref2 v1
      have hn366 := ref3 v1
      have hn367 := ref4 v1
      rw [op_free hn364 hn365 hn366 hn367]
      have hn368 := ref57 v0 v1
      have hn369 := ref58 v0 v1
      have hn370 := ref59 v0 v1
      have hn371 := ref60 v0 v1
      rw [op_free hn368 hn369 hn370 hn371]
      have hn372 := ref61 v1 v0
      have hn373 := ref62 v1 v0
      have hn374 := ref63 v1 v0
      have hn375 := ref64 v1 v0
      rw [op_free hn372 hn373 hn374 hn375]
      have hn376 := ref184 p1072 p1073 p1071 v0 v1
      have hn377 := ref185 p1072 p1073 p1071 v0 v1
      have hn378 := ref186 p1072 p1073 p1071 v0 v1
      have hn379 := ref187 p1072 p1073 p1071 v0 v1
      rw [op_free hn376 hn377 hn378 hn379]
      by_cases hm380 : c1 v1 (node (node (node p1072 (node p1073 (node p1071 (node p1073 p1073)))) v0) (node v1 (node v0 (node v1 v1))))
      · obtain ⟨p1095, p1096, p1097, p1098, ea381, eb382⟩ := c1_elim hm380
        have e383 := ea381
        subst e383
        have e384 := Tr.node.inj eb382
        have e385 := Tr.node.inj e384.1
        have e386 := Tr.node.inj e385.1
        have e387 := (e386.1).symm
        subst e387
        have e388 := e386.2
        subst e388
        have e389 := e385.2
        subst e389
        rw [op_c1 v1 p1096 (node p1073 (node p1071 (node p1073 p1073))) v0]
      have hn390 := ref188 v1 p1072 p1073 p1071 v0
      have hn391 := ref189 v1 p1072 p1073 p1071 v0
      rw [op_c4 v1 (node p1072 (node p1073 (node p1071 (node p1073 p1073)))) v0 hm380 hn390 hn391]
    have hn392 := ref190 p1072 p1073 p1071 v2
    have hn393 := ref191 p1072 p1073 p1071 v2
    rw [op_free hn262 hm263 hn392 hn393]
    by_cases hm394 : c1 (node (node p1072 (node p1073 (node p1071 (node p1073 p1073)))) (node p1071 (node v2 (node (node p1072 (node p1073 (node p1071 (node p1073 p1073)))) (node v2 v2))))) v0
    · obtain ⟨p1099, p1100, p1101, p1102, ea395, eb396⟩ := c1_elim hm394
      have e397 := ea395
      subst e397
      have e398 := (eb396).symm
      subst e398
      rw [op_c1 (node (node p1072 (node p1073 (node p1071 (node p1073 p1073)))) (node p1071 (node v2 (node (node p1072 (node p1073 (node p1071 (node p1073 p1073)))) (node v2 v2))))) p1100 p1101 p1102]
      have hn399 := ref1 v1
      have hn400 := ref2 v1
      have hn401 := ref3 v1
      have hn402 := ref4 v1
      rw [op_free hn399 hn400 hn401 hn402]
      have hn403 := ref192 p1100 p1101 p1102 p1072 p1073 p1071 v2 v1
      have hn404 := ref193 p1100 p1101 p1102 p1072 p1073 p1071 v2 v1
      have hn405 := ref194 p1100 p1101 p1102 p1072 p1073 p1071 v2 v1
      have hn406 := ref195 p1100 p1101 p1102 p1072 p1073 p1071 v2 v1
      rw [op_free hn403 hn404 hn405 hn406]
      have hn407 := ref196 v1 p1100 p1101 p1102 p1072 p1073 p1071 v2
      have hn408 := ref197 v1 p1100 p1101 p1102 p1072 p1073 p1071 v2
      have hn409 := ref198 v1 p1100 p1101 p1102 p1072 p1073 p1071 v2
      have hn410 := ref199 v1 p1100 p1101 p1102 p1072 p1073 p1071 v2
      rw [op_free hn407 hn408 hn409 hn410]
      have hn411 := ref200 p1102 v1 p1100 p1101 p1072 p1073 p1071 v2
      have hn412 := ref201 p1102 v1 p1100 p1101 p1072 p1073 p1071 v2
      have hn413 := ref202 p1102 v1 p1100 p1101 p1072 p1073 p1071 v2
      have hn414 := ref203 p1102 v1 p1100 p1101 p1072 p1073 p1071 v2
      rw [op_free hn411 hn412 hn413 hn414]
      have hn415 := ref204 v1 p1102 p1100 p1101 p1072 p1073 p1071 v2
      rw [op_c2 v1 p1102 (node (node (node p1100 p1101) p1101) p1102) (node (node p1072 (node p1073 (node p1071 (node p1073 p1073)))) (node p1071 (node v2 (node (node p1072 (node p1073 (node p1071 (node p1073 p1073)))) (node v2 v2))))) hn415]
    by_cases hm416 : c2 (node (node p1072 (node p1073 (node p1071 (node p1073 p1073)))) (node p1071 (node v2 (node (node p1072 (node p1073 (node p1071 (node p1073 p1073)))) (node v2 v2))))) v0
    · obtain ⟨p1103, p1104, p1105, p1106, ea417, eb418⟩ := c2_elim hm416
      have e419 := ea417
      subst e419
      have e420 := (eb418).symm
      subst e420
      rw [op_c2 (node (node p1072 (node p1073 (node p1071 (node p1073 p1073)))) (node p1071 (node v2 (node (node p1072 (node p1073 (node p1071 (node p1073 p1073)))) (node v2 v2))))) p1104 p1105 p1106 hm394]
      have hn421 := ref1 v1
      have hn422 := ref2 v1
      have hn423 := ref3 v1
      have hn424 := ref4 v1
      rw [op_free hn421 hn422 hn423 hn424]
      have hn425 := ref205 p1104 p1072 p1073 p1071 v2 p1105 p1106 v1
      have hn426 := ref206 p1104 p1072 p1073 p1071 v2 p1105 p1106 v1
      have hn427 := ref207 p1104 p1072 p1073 p1071 v2 p1105 p1106 v1
      have hn428 := ref208 p1104 p1072 p1073 p1071 v2 p1105 p1106 v1
      rw [op_free hn425 hn426 hn427 hn428]
      have hn429 := ref209 v1 p1104 p1072 p1073 p1071 v2 p1105 p1106
      have hn430 := ref210 v1 p1104 p1072 p1073 p1071 v2 p1105 p1106
      have hn431 := ref211 v1 p1104 p1072 p1073 p1071 v2 p1105 p1106
      have hn432 := ref212 v1 p1104 p1072 p1073 p1071 v2 p1105 p1106
      rw [op_free hn429 hn430 hn431 hn432]
      have hn433 := ref213 p1105 p1106 p1104 v1 p1072 p1073 p1071 v2
      have hn434 := ref214 p1105 p1106 p1104 v1 p1072 p1073 p1071 v2
      have hn435 := ref215 p1105 p1106 p1104 v1 p1072 p1073 p1071 v2
      have hn436 := ref216 p1105 p1106 p1104 v1 p1072 p1073 p1071 v2
      rw [op_free hn433 hn434 hn435 hn436]
      have hn437 := ref217 v1 p1105 p1106 p1104 p1072 p1073 p1071 v2
      rw [op_c2 v1 (node p1105 (node p1106 (node p1104 (node p1106 p1106)))) p1104 (node (node p1072 (node p1073 (node p1071 (node p1073 p1073)))) (node p1071 (node v2 (node (node p1072 (node p1073 (node p1071 (node p1073 p1073)))) (node v2 v2))))) hn437]
    by_cases hm438 : c3 (node (node p1072 (node p1073 (node p1071 (node p1073 p1073)))) (node p1071 (node v2 (node (node p1072 (node p1073 (node p1071 (node p1073 p1073)))) (node v2 v2))))) v0
    · obtain ⟨p1107, p1108, p1109, p1110, p1111, p1112, ea439, eb440⟩ := c3_elim hm438
      have e441 := ea439
      subst e441
      have e442 := (eb440).symm
      subst e442
      rw [op_c3 (node (node p1072 (node p1073 (node p1071 (node p1073 p1073)))) (node p1071 (node v2 (node (node p1072 (node p1073 (node p1071 (node p1073 p1073)))) (node v2 v2))))) p1108 p1109 p1110 p1111 p1112 hm394 hm416]
      have hn443 := ref1 v1
      have hn444 := ref2 v1
      have hn445 := ref3 v1
      have hn446 := ref4 v1
      rw [op_free hn443 hn444 hn445 hn446]
      have hn447 := ref218 p1108 p1109 p1110 p1111 p1112 p1072 p1073 p1071 v2 v1
      have hn448 := ref219 p1108 p1109 p1110 p1111 p1112 p1072 p1073 p1071 v2 v1
      have hn449 := ref220 p1108 p1109 p1110 p1111 p1112 p1072 p1073 p1071 v2 v1
      have hn450 := ref221 p1108 p1109 p1110 p1111 p1112 p1072 p1073 p1071 v2 v1
      rw [op_free hn447 hn448 hn449 hn450]
      have hn451 := ref222 v1 p1108 p1109 p1110 p1111 p1112 p1072 p1073 p1071 v2
      have hn452 := ref223 v1 p1108 p1109 p1110 p1111 p1112 p1072 p1073 p1071 v2
      have hn453 := ref224 v1 p1108 p1109 p1110 p1111 p1112 p1072 p1073 p1071 v2
      have hn454 := ref225 v1 p1108 p1109 p1110 p1111 p1112 p1072 p1073 p1071 v2
      rw [op_free hn451 hn452 hn453 hn454]
      have hn455 := ref226 p1112 v1 p1108 p1109 p1110 p1111 p1072 p1073 p1071 v2
      have hn456 := ref227 p1112 v1 p1108 p1109 p1110 p1111 p1072 p1073 p1071 v2
      have hn457 := ref228 p1112 v1 p1108 p1109 p1110 p1111 p1072 p1073 p1071 v2
      have hn458 := ref229 p1112 v1 p1108 p1109 p1110 p1111 p1072 p1073 p1071 v2
      rw [op_free hn455 hn456 hn457 hn458]
      have hn459 := ref230 v1 p1112 p1108 p1109 p1110 p1111 p1072 p1073 p1071 v2
      rw [op_c2 v1 p1112 (node (node p1108 (node (node (node (node p1109 p1110) p1110) p1108) (node p1111 (node p1108 (node p1111 p1111))))) p1112) (node (node p1072 (node p1073 (node p1071 (node p1073 p1073)))) (node p1071 (node v2 (node (node p1072 (node p1073 (node p1071 (node p1073 p1073)))) (node v2 v2))))) hn459]
    by_cases hm460 : c4 (node (node p1072 (node p1073 (node p1071 (node p1073 p1073)))) (node p1071 (node v2 (node (node p1072 (node p1073 (node p1071 (node p1073 p1073)))) (node v2 v2))))) v0
    · obtain ⟨p1113, p1114, p1115, ea461, eb462⟩ := c4_elim hm460
      have e463 := ea461
      subst e463
      have e464 := (eb462).symm
      subst e464
      rw [op_c4 (node (node p1072 (node p1073 (node p1071 (node p1073 p1073)))) (node p1071 (node v2 (node (node p1072 (node p1073 (node p1071 (node p1073 p1073)))) (node v2 v2))))) p1114 p1115 hm394 hm416 hm438]
      have hn465 := ref1 v1
      have hn466 := ref2 v1
      have hn467 := ref3 v1
      have hn468 := ref4 v1
      rw [op_free hn465 hn466 hn467 hn468]
      have hn469 := ref231 p1114 p1115 p1072 p1073 p1071 v2 v1
      have hn470 := ref232 p1114 p1115 p1072 p1073 p1071 v2 v1
      have hn471 := ref233 p1114 p1115 p1072 p1073 p1071 v2 v1
      have hn472 := ref234 p1114 p1115 p1072 p1073 p1071 v2 v1
      rw [op_free hn469 hn470 hn471 hn472]
      have hn473 := ref235 v1 p1114 p1115 p1072 p1073 p1071 v2
      have hn474 := ref236 v1 p1114 p1115 p1072 p1073 p1071 v2
      have hn475 := ref237 v1 p1114 p1115 p1072 p1073 p1071 v2
      have hn476 := ref238 v1 p1114 p1115 p1072 p1073 p1071 v2
      rw [op_free hn473 hn474 hn475 hn476]
      have hn477 := ref239 p1115 v1 p1114 p1072 p1073 p1071 v2
      have hn478 := ref240 p1115 v1 p1114 p1072 p1073 p1071 v2
      have hn479 := ref241 p1115 v1 p1114 p1072 p1073 p1071 v2
      have hn480 := ref242 p1115 v1 p1114 p1072 p1073 p1071 v2
      rw [op_free hn477 hn478 hn479 hn480]
      have hn481 := ref243 v1 p1115 p1114 p1072 p1073 p1071 v2
      rw [op_c2 v1 p1115 (node p1114 p1115) (node (node p1072 (node p1073 (node p1071 (node p1073 p1073)))) (node p1071 (node v2 (node (node p1072 (node p1073 (node p1071 (node p1073 p1073)))) (node v2 v2))))) hn481]
    rw [op_free hm394 hm416 hm438 hm460]
    have hn482 := ref1 v1
    have hn483 := ref2 v1
    have hn484 := ref3 v1
    have hn485 := ref4 v1
    rw [op_free hn482 hn483 hn484 hn485]
    have hn486 := ref57 v0 v1
    have hn487 := ref58 v0 v1
    have hn488 := ref59 v0 v1
    have hn489 := ref60 v0 v1
    rw [op_free hn486 hn487 hn488 hn489]
    have hn490 := ref61 v1 v0
    have hn491 := ref62 v1 v0
    have hn492 := ref63 v1 v0
    have hn493 := ref64 v1 v0
    rw [op_free hn490 hn491 hn492 hn493]
    have hn494 := ref244 p1072 p1073 p1071 v2 v0 v1
    have hn495 := ref245 p1072 p1073 p1071 v2 v0 v1
    have hn496 := ref246 p1072 p1073 p1071 v2 v0 v1
    have hn497 := ref247 p1072 p1073 p1071 v2 v0 v1
    rw [op_free hn494 hn495 hn496 hn497]
    have hn498 := ref248 v1 p1072 p1073 p1071 v2 v0
    have hn499 := ref249 v1 p1072 p1073 p1071 v2 v0
    have hn500 := ref250 v1 p1072 p1073 p1071 v2 v0
    rw [op_c4 v1 (node (node p1072 (node p1073 (node p1071 (node p1073 p1073)))) (node p1071 (node v2 (node (node p1072 (node p1073 (node p1071 (node p1073 p1073)))) (node v2 v2))))) v0 hn498 hn499 hn500]
  by_cases hm501 : c3 v2 v3
  · obtain ⟨p1116, p1117, p1118, p1119, p1120, p1121, ea502, eb503⟩ := c3_elim hm501
    have e504 := ea502
    subst e504
    have e505 := (eb503).symm
    subst e505
    rw [op_c3 v2 p1117 p1118 p1119 p1120 p1121 hm9 hm257]
    have hn506 := ref251 p1121 p1117 p1118 p1119 p1120 v2
    have hn507 := ref252 p1121 p1117 p1118 p1119 p1120 v2
    by_cases hm508 : c3 p1121 (node (node (node p1117 (node (node (node (node p1118 p1119) p1119) p1117) (node p1120 (node p1117 (node p1120 p1120))))) p1121) (node v2 (node p1121 (node v2 v2))))
    · obtain ⟨p1122, p1123, p1124, p1125, p1126, p1127, ea509, eb510⟩ := c3_elim hm508
      have e511 := ea509
      subst e511
      have e512 := Tr.node.inj eb510
      have e513 := Tr.node.inj e512.1
      have e514 := Tr.node.inj e513.1
      have e515 := e514.1
      subst e515
      have e516 := Tr.node.inj e514.2
      have e517 := Tr.node.inj e516.1
      have e518 := Tr.node.inj e517.1
      have e519 := Tr.node.inj e518.1
      have e520 := e519.1
      subst e520
      have e521 := e519.2
      subst e521
      have e522 := Tr.node.inj e516.2
      have e523 := e522.1
      subst e523
      have e524 := e513.2
      subst e524
      have e525 := Tr.node.inj e512.2
      have e526 := e525.1
      subst e526
      rw [op_c3 v2 p1117 p1118 p1119 p1120 v2 hn506 hn507]
      by_cases hm527 : c1 v2 v0
      · obtain ⟨p1128, p1129, p1130, p1131, ea528, eb529⟩ := c1_elim hm527
        have e530 := ea528
        subst e530
        have e531 := (eb529).symm
        subst e531
        rw [op_c1 v2 p1129 p1130 p1131]
        have hn532 := ref1 v1
        have hn533 := ref2 v1
        have hn534 := ref3 v1
        have hn535 := ref4 v1
        rw [op_free hn532 hn533 hn534 hn535]
        have hn536 := ref5 p1129 p1130 p1131 v2 v1
        have hn537 := ref6 p1129 p1130 p1131 v2 v1
        have hn538 := ref7 p1129 p1130 p1131 v2 v1
        have hn539 := ref8 p1129 p1130 p1131 v2 v1
        rw [op_free hn536 hn537 hn538 hn539]
        have hn540 := ref9 v1 p1129 p1130 p1131 v2
        have hn541 := ref10 v1 p1129 p1130 p1131 v2
        have hn542 := ref11 v1 p1129 p1130 p1131 v2
        have hn543 := ref12 v1 p1129 p1130 p1131 v2
        rw [op_free hn540 hn541 hn542 hn543]
        have hn544 := ref13 p1131 v1 p1129 p1130 v2
        have hn545 := ref14 p1131 v1 p1129 p1130 v2
        have hn546 := ref15 p1131 v1 p1129 p1130 v2
        have hn547 := ref16 p1131 v1 p1129 p1130 v2
        rw [op_free hn544 hn545 hn546 hn547]
        have hn548 := ref17 v1 p1131 p1129 p1130 v2
        rw [op_c2 v1 p1131 (node (node (node p1129 p1130) p1130) p1131) v2 hn548]
      by_cases hm549 : c2 v2 v0
      · obtain ⟨p1132, p1133, p1134, p1135, ea550, eb551⟩ := c2_elim hm549
        have e552 := ea550
        subst e552
        have e553 := (eb551).symm
        subst e553
        rw [op_c2 v2 p1133 p1134 p1135 hm527]
        have hn554 := ref1 v1
        have hn555 := ref2 v1
        have hn556 := ref3 v1
        have hn557 := ref4 v1
        rw [op_free hn554 hn555 hn556 hn557]
        have hn558 := ref18 p1133 v2 p1134 p1135 v1
        have hn559 := ref19 p1133 v2 p1134 p1135 v1
        have hn560 := ref20 p1133 v2 p1134 p1135 v1
        have hn561 := ref21 p1133 v2 p1134 p1135 v1
        rw [op_free hn558 hn559 hn560 hn561]
        have hn562 := ref22 v1 p1133 v2 p1134 p1135
        have hn563 := ref23 v1 p1133 v2 p1134 p1135
        have hn564 := ref24 v1 p1133 v2 p1134 p1135
        have hn565 := ref25 v1 p1133 v2 p1134 p1135
        rw [op_free hn562 hn563 hn564 hn565]
        have hn566 := ref26 p1134 p1135 p1133 v1 v2
        have hn567 := ref27 p1134 p1135 p1133 v1 v2
        have hn568 := ref28 p1134 p1135 p1133 v1 v2
        have hn569 := ref29 p1134 p1135 p1133 v1 v2
        rw [op_free hn566 hn567 hn568 hn569]
        have hn570 := ref30 v1 p1134 p1135 p1133 v2
        rw [op_c2 v1 (node p1134 (node p1135 (node p1133 (node p1135 p1135)))) p1133 v2 hn570]
      by_cases hm571 : c3 v2 v0
      · obtain ⟨p1136, p1137, p1138, p1139, p1140, p1141, ea572, eb573⟩ := c3_elim hm571
        have e574 := ea572
        subst e574
        have e575 := (eb573).symm
        subst e575
        rw [op_c3 v2 p1137 p1138 p1139 p1140 p1141 hm527 hm549]
        have hn576 := ref1 v1
        have hn577 := ref2 v1
        have hn578 := ref3 v1
        have hn579 := ref4 v1
        rw [op_free hn576 hn577 hn578 hn579]
        have hn580 := ref31 p1137 p1138 p1139 p1140 p1141 v2 v1
        have hn581 := ref32 p1137 p1138 p1139 p1140 p1141 v2 v1
        have hn582 := ref33 p1137 p1138 p1139 p1140 p1141 v2 v1
        have hn583 := ref34 p1137 p1138 p1139 p1140 p1141 v2 v1
        rw [op_free hn580 hn581 hn582 hn583]
        have hn584 := ref35 v1 p1137 p1138 p1139 p1140 p1141 v2
        have hn585 := ref36 v1 p1137 p1138 p1139 p1140 p1141 v2
        have hn586 := ref37 v1 p1137 p1138 p1139 p1140 p1141 v2
        have hn587 := ref38 v1 p1137 p1138 p1139 p1140 p1141 v2
        rw [op_free hn584 hn585 hn586 hn587]
        have hn588 := ref39 p1141 v1 p1137 p1138 p1139 p1140 v2
        have hn589 := ref40 p1141 v1 p1137 p1138 p1139 p1140 v2
        have hn590 := ref41 p1141 v1 p1137 p1138 p1139 p1140 v2
        have hn591 := ref42 p1141 v1 p1137 p1138 p1139 p1140 v2
        rw [op_free hn588 hn589 hn590 hn591]
        have hn592 := ref43 v1 p1141 p1137 p1138 p1139 p1140 v2
        rw [op_c2 v1 p1141 (node (node p1137 (node (node (node (node p1138 p1139) p1139) p1137) (node p1140 (node p1137 (node p1140 p1140))))) p1141) v2 hn592]
      by_cases hm593 : c4 v2 v0
      · obtain ⟨p1142, p1143, p1144, ea594, eb595⟩ := c4_elim hm593
        have e596 := ea594
        subst e596
        have e597 := (eb595).symm
        subst e597
        rw [op_c4 v2 p1143 p1144 hm527 hm549 hm571]
        have hn598 := ref1 v1
        have hn599 := ref2 v1
        have hn600 := ref3 v1
        have hn601 := ref4 v1
        rw [op_free hn598 hn599 hn600 hn601]
        have hn602 := ref44 p1143 p1144 v2 v1
        have hn603 := ref45 p1143 p1144 v2 v1
        have hn604 := ref46 p1143 p1144 v2 v1
        have hn605 := ref47 p1143 p1144 v2 v1
        rw [op_free hn602 hn603 hn604 hn605]
        have hn606 := ref48 v1 p1143 p1144 v2
        have hn607 := ref49 v1 p1143 p1144 v2
        have hn608 := ref50 v1 p1143 p1144 v2
        have hn609 := ref51 v1 p1143 p1144 v2
        rw [op_free hn606 hn607 hn608 hn609]
        have hn610 := ref52 p1144 v1 p1143 v2
        have hn611 := ref53 p1144 v1 p1143 v2
        have hn612 := ref54 p1144 v1 p1143 v2
        have hn613 := ref55 p1144 v1 p1143 v2
        rw [op_free hn610 hn611 hn612 hn613]
        have hn614 := ref56 v1 p1144 p1143 v2
        rw [op_c2 v1 p1144 (node p1143 p1144) v2 hn614]
      rw [op_free hm527 hm549 hm571 hm593]
      have hn615 := ref1 v1
      have hn616 := ref2 v1
      have hn617 := ref3 v1
      have hn618 := ref4 v1
      rw [op_free hn615 hn616 hn617 hn618]
      have hn619 := ref57 v0 v1
      have hn620 := ref58 v0 v1
      have hn621 := ref59 v0 v1
      have hn622 := ref60 v0 v1
      rw [op_free hn619 hn620 hn621 hn622]
      have hn623 := ref61 v1 v0
      have hn624 := ref62 v1 v0
      have hn625 := ref63 v1 v0
      have hn626 := ref64 v1 v0
      rw [op_free hn623 hn624 hn625 hn626]
      have hn627 := ref65 v2 v0 v1
      have hn628 := ref66 v2 v0 v1
      have hn629 := ref67 v2 v0 v1
      have hn630 := ref68 v2 v0 v1
      rw [op_free hn627 hn628 hn629 hn630]
      by_cases hm631 : c1 v1 (node (node v2 v0) (node v1 (node v0 (node v1 v1))))
      · obtain ⟨p1145, p1146, p1147, p1148, ea632, eb633⟩ := c1_elim hm631
        have e634 := ea632
        subst e634
        have e635 := Tr.node.inj eb633
        have e636 := Tr.node.inj e635.1
        have e637 := (e636.1).symm
        subst e637
        have e638 := e636.2
        subst e638
        rw [op_c1 v1 p1146 p1147 v0]
      have hn639 := ref69 v1 v2 v0
      by_cases hm640 : c3 v1 (node (node v2 v0) (node v1 (node v0 (node v1 v1))))
      · obtain ⟨p1149, p1150, p1151, p1152, p1153, p1154, ea641, eb642⟩ := c3_elim hm640
        have e643 := ea641
        subst e643
        have e644 := Tr.node.inj eb642
        have e645 := Tr.node.inj e644.1
        have e646 := (e645.1).symm
        subst e646
        have e647 := e645.2
        subst e647
        rw [op_c3 v1 p1150 p1151 p1152 p1153 v0 hm631 hn639]
      rw [op_c4 v1 v2 v0 hm631 hn639 hm640]
    have hn648 := ref253 p1121 p1117 p1118 p1119 p1120 v2 hm508
    rw [op_free hn506 hn507 hm508 hn648]
    by_cases hm649 : c1 (node p1121 (node (node (node p1117 (node (node (node (node p1118 p1119) p1119) p1117) (node p1120 (node p1117 (node p1120 p1120))))) p1121) (node v2 (node p1121 (node v2 v2))))) v0
    · obtain ⟨p1155, p1156, p1157, p1158, ea650, eb651⟩ := c1_elim hm649
      have e652 := ea650
      subst e652
      have e653 := (eb651).symm
      subst e653
      rw [op_c1 (node p1121 (node (node (node p1117 (node (node (node (node p1118 p1119) p1119) p1117) (node p1120 (node p1117 (node p1120 p1120))))) p1121) (node v2 (node p1121 (node v2 v2))))) p1156 p1157 p1158]
      have hn654 := ref1 v1
      have hn655 := ref2 v1
      have hn656 := ref3 v1
      have hn657 := ref4 v1
      rw [op_free hn654 hn655 hn656 hn657]
      have hn658 := ref254 p1156 p1157 p1158 p1121 p1117 p1118 p1119 p1120 v2 v1
      have hn659 := ref255 p1156 p1157 p1158 p1121 p1117 p1118 p1119 p1120 v2 v1
      have hn660 := ref256 p1156 p1157 p1158 p1121 p1117 p1118 p1119 p1120 v2 v1
      have hn661 := ref257 p1156 p1157 p1158 p1121 p1117 p1118 p1119 p1120 v2 v1
      rw [op_free hn658 hn659 hn660 hn661]
      have hn662 := ref258 v1 p1156 p1157 p1158 p1121 p1117 p1118 p1119 p1120 v2
      have hn663 := ref259 v1 p1156 p1157 p1158 p1121 p1117 p1118 p1119 p1120 v2
      have hn664 := ref260 v1 p1156 p1157 p1158 p1121 p1117 p1118 p1119 p1120 v2
      have hn665 := ref261 v1 p1156 p1157 p1158 p1121 p1117 p1118 p1119 p1120 v2
      rw [op_free hn662 hn663 hn664 hn665]
      have hn666 := ref262 p1158 v1 p1156 p1157 p1121 p1117 p1118 p1119 p1120 v2
      have hn667 := ref263 p1158 v1 p1156 p1157 p1121 p1117 p1118 p1119 p1120 v2
      have hn668 := ref264 p1158 v1 p1156 p1157 p1121 p1117 p1118 p1119 p1120 v2
      have hn669 := ref265 p1158 v1 p1156 p1157 p1121 p1117 p1118 p1119 p1120 v2
      rw [op_free hn666 hn667 hn668 hn669]
      have hn670 := ref266 v1 p1158 p1156 p1157 p1121 p1117 p1118 p1119 p1120 v2
      rw [op_c2 v1 p1158 (node (node (node p1156 p1157) p1157) p1158) (node p1121 (node (node (node p1117 (node (node (node (node p1118 p1119) p1119) p1117) (node p1120 (node p1117 (node p1120 p1120))))) p1121) (node v2 (node p1121 (node v2 v2))))) hn670]
    by_cases hm671 : c2 (node p1121 (node (node (node p1117 (node (node (node (node p1118 p1119) p1119) p1117) (node p1120 (node p1117 (node p1120 p1120))))) p1121) (node v2 (node p1121 (node v2 v2))))) v0
    · obtain ⟨p1159, p1160, p1161, p1162, ea672, eb673⟩ := c2_elim hm671
      have e674 := ea672
      subst e674
      have e675 := (eb673).symm
      subst e675
      rw [op_c2 (node p1121 (node (node (node p1117 (node (node (node (node p1118 p1119) p1119) p1117) (node p1120 (node p1117 (node p1120 p1120))))) p1121) (node v2 (node p1121 (node v2 v2))))) p1160 p1161 p1162 hm649]
      have hn676 := ref1 v1
      have hn677 := ref2 v1
      have hn678 := ref3 v1
      have hn679 := ref4 v1
      rw [op_free hn676 hn677 hn678 hn679]
      have hn680 := ref267 p1160 p1121 p1117 p1118 p1119 p1120 v2 p1161 p1162 v1
      have hn681 := ref268 p1160 p1121 p1117 p1118 p1119 p1120 v2 p1161 p1162 v1
      have hn682 := ref269 p1160 p1121 p1117 p1118 p1119 p1120 v2 p1161 p1162 v1
      have hn683 := ref270 p1160 p1121 p1117 p1118 p1119 p1120 v2 p1161 p1162 v1
      rw [op_free hn680 hn681 hn682 hn683]
      have hn684 := ref271 v1 p1160 p1121 p1117 p1118 p1119 p1120 v2 p1161 p1162
      have hn685 := ref272 v1 p1160 p1121 p1117 p1118 p1119 p1120 v2 p1161 p1162
      have hn686 := ref273 v1 p1160 p1121 p1117 p1118 p1119 p1120 v2 p1161 p1162
      have hn687 := ref274 v1 p1160 p1121 p1117 p1118 p1119 p1120 v2 p1161 p1162
      rw [op_free hn684 hn685 hn686 hn687]
      have hn688 := ref275 p1161 p1162 p1160 v1 p1121 p1117 p1118 p1119 p1120 v2
      have hn689 := ref276 p1161 p1162 p1160 v1 p1121 p1117 p1118 p1119 p1120 v2
      have hn690 := ref277 p1161 p1162 p1160 v1 p1121 p1117 p1118 p1119 p1120 v2
      have hn691 := ref278 p1161 p1162 p1160 v1 p1121 p1117 p1118 p1119 p1120 v2
      rw [op_free hn688 hn689 hn690 hn691]
      have hn692 := ref279 v1 p1161 p1162 p1160 p1121 p1117 p1118 p1119 p1120 v2
      rw [op_c2 v1 (node p1161 (node p1162 (node p1160 (node p1162 p1162)))) p1160 (node p1121 (node (node (node p1117 (node (node (node (node p1118 p1119) p1119) p1117) (node p1120 (node p1117 (node p1120 p1120))))) p1121) (node v2 (node p1121 (node v2 v2))))) hn692]
    by_cases hm693 : c3 (node p1121 (node (node (node p1117 (node (node (node (node p1118 p1119) p1119) p1117) (node p1120 (node p1117 (node p1120 p1120))))) p1121) (node v2 (node p1121 (node v2 v2))))) v0
    · obtain ⟨p1163, p1164, p1165, p1166, p1167, p1168, ea694, eb695⟩ := c3_elim hm693
      have e696 := ea694
      subst e696
      have e697 := (eb695).symm
      subst e697
      rw [op_c3 (node p1121 (node (node (node p1117 (node (node (node (node p1118 p1119) p1119) p1117) (node p1120 (node p1117 (node p1120 p1120))))) p1121) (node v2 (node p1121 (node v2 v2))))) p1164 p1165 p1166 p1167 p1168 hm649 hm671]
      have hn698 := ref1 v1
      have hn699 := ref2 v1
      have hn700 := ref3 v1
      have hn701 := ref4 v1
      rw [op_free hn698 hn699 hn700 hn701]
      have hn702 := ref280 p1164 p1165 p1166 p1167 p1168 p1121 p1117 p1118 p1119 p1120 v2 v1
      have hn703 := ref281 p1164 p1165 p1166 p1167 p1168 p1121 p1117 p1118 p1119 p1120 v2 v1
      have hn704 := ref282 p1164 p1165 p1166 p1167 p1168 p1121 p1117 p1118 p1119 p1120 v2 v1
      have hn705 := ref283 p1164 p1165 p1166 p1167 p1168 p1121 p1117 p1118 p1119 p1120 v2 v1
      rw [op_free hn702 hn703 hn704 hn705]
      have hn706 := ref284 v1 p1164 p1165 p1166 p1167 p1168 p1121 p1117 p1118 p1119 p1120 v2
      have hn707 := ref285 v1 p1164 p1165 p1166 p1167 p1168 p1121 p1117 p1118 p1119 p1120 v2
      have hn708 := ref286 v1 p1164 p1165 p1166 p1167 p1168 p1121 p1117 p1118 p1119 p1120 v2
      have hn709 := ref287 v1 p1164 p1165 p1166 p1167 p1168 p1121 p1117 p1118 p1119 p1120 v2
      rw [op_free hn706 hn707 hn708 hn709]
      have hn710 := ref288 p1168 v1 p1164 p1165 p1166 p1167 p1121 p1117 p1118 p1119 p1120 v2
      have hn711 := ref289 p1168 v1 p1164 p1165 p1166 p1167 p1121 p1117 p1118 p1119 p1120 v2
      have hn712 := ref290 p1168 v1 p1164 p1165 p1166 p1167 p1121 p1117 p1118 p1119 p1120 v2
      have hn713 := ref291 p1168 v1 p1164 p1165 p1166 p1167 p1121 p1117 p1118 p1119 p1120 v2
      rw [op_free hn710 hn711 hn712 hn713]
      have hn714 := ref292 v1 p1168 p1164 p1165 p1166 p1167 p1121 p1117 p1118 p1119 p1120 v2
      rw [op_c2 v1 p1168 (node (node p1164 (node (node (node (node p1165 p1166) p1166) p1164) (node p1167 (node p1164 (node p1167 p1167))))) p1168) (node p1121 (node (node (node p1117 (node (node (node (node p1118 p1119) p1119) p1117) (node p1120 (node p1117 (node p1120 p1120))))) p1121) (node v2 (node p1121 (node v2 v2))))) hn714]
    by_cases hm715 : c4 (node p1121 (node (node (node p1117 (node (node (node (node p1118 p1119) p1119) p1117) (node p1120 (node p1117 (node p1120 p1120))))) p1121) (node v2 (node p1121 (node v2 v2))))) v0
    · obtain ⟨p1169, p1170, p1171, ea716, eb717⟩ := c4_elim hm715
      have e718 := ea716
      subst e718
      have e719 := (eb717).symm
      subst e719
      rw [op_c4 (node p1121 (node (node (node p1117 (node (node (node (node p1118 p1119) p1119) p1117) (node p1120 (node p1117 (node p1120 p1120))))) p1121) (node v2 (node p1121 (node v2 v2))))) p1170 p1171 hm649 hm671 hm693]
      have hn720 := ref1 v1
      have hn721 := ref2 v1
      have hn722 := ref3 v1
      have hn723 := ref4 v1
      rw [op_free hn720 hn721 hn722 hn723]
      have hn724 := ref293 p1170 p1171 p1121 p1117 p1118 p1119 p1120 v2 v1
      have hn725 := ref294 p1170 p1171 p1121 p1117 p1118 p1119 p1120 v2 v1
      have hn726 := ref295 p1170 p1171 p1121 p1117 p1118 p1119 p1120 v2 v1
      have hn727 := ref296 p1170 p1171 p1121 p1117 p1118 p1119 p1120 v2 v1
      rw [op_free hn724 hn725 hn726 hn727]
      have hn728 := ref297 v1 p1170 p1171 p1121 p1117 p1118 p1119 p1120 v2
      have hn729 := ref298 v1 p1170 p1171 p1121 p1117 p1118 p1119 p1120 v2
      have hn730 := ref299 v1 p1170 p1171 p1121 p1117 p1118 p1119 p1120 v2
      have hn731 := ref300 v1 p1170 p1171 p1121 p1117 p1118 p1119 p1120 v2
      rw [op_free hn728 hn729 hn730 hn731]
      have hn732 := ref301 p1171 v1 p1170 p1121 p1117 p1118 p1119 p1120 v2
      have hn733 := ref302 p1171 v1 p1170 p1121 p1117 p1118 p1119 p1120 v2
      have hn734 := ref303 p1171 v1 p1170 p1121 p1117 p1118 p1119 p1120 v2
      have hn735 := ref304 p1171 v1 p1170 p1121 p1117 p1118 p1119 p1120 v2
      rw [op_free hn732 hn733 hn734 hn735]
      have hn736 := ref305 v1 p1171 p1170 p1121 p1117 p1118 p1119 p1120 v2
      rw [op_c2 v1 p1171 (node p1170 p1171) (node p1121 (node (node (node p1117 (node (node (node (node p1118 p1119) p1119) p1117) (node p1120 (node p1117 (node p1120 p1120))))) p1121) (node v2 (node p1121 (node v2 v2))))) hn736]
    rw [op_free hm649 hm671 hm693 hm715]
    have hn737 := ref1 v1
    have hn738 := ref2 v1
    have hn739 := ref3 v1
    have hn740 := ref4 v1
    rw [op_free hn737 hn738 hn739 hn740]
    have hn741 := ref57 v0 v1
    have hn742 := ref58 v0 v1
    have hn743 := ref59 v0 v1
    have hn744 := ref60 v0 v1
    rw [op_free hn741 hn742 hn743 hn744]
    have hn745 := ref61 v1 v0
    have hn746 := ref62 v1 v0
    have hn747 := ref63 v1 v0
    have hn748 := ref64 v1 v0
    rw [op_free hn745 hn746 hn747 hn748]
    have hn749 := ref306 p1121 p1117 p1118 p1119 p1120 v2 v0 v1
    have hn750 := ref307 p1121 p1117 p1118 p1119 p1120 v2 v0 v1
    have hn751 := ref308 p1121 p1117 p1118 p1119 p1120 v2 v0 v1
    have hn752 := ref309 p1121 p1117 p1118 p1119 p1120 v2 v0 v1
    rw [op_free hn749 hn750 hn751 hn752]
    have hn753 := ref310 v1 p1121 p1117 p1118 p1119 p1120 v2 v0
    have hn754 := ref311 v1 p1121 p1117 p1118 p1119 p1120 v2 v0
    have hn755 := ref312 v1 p1121 p1117 p1118 p1119 p1120 v2 v0
    rw [op_c4 v1 (node p1121 (node (node (node p1117 (node (node (node (node p1118 p1119) p1119) p1117) (node p1120 (node p1117 (node p1120 p1120))))) p1121) (node v2 (node p1121 (node v2 v2))))) v0 hn753 hn754 hn755]
  by_cases hm756 : c4 v2 v3
  · obtain ⟨p1172, p1173, p1174, ea757, eb758⟩ := c4_elim hm756
    have e759 := ea757
    subst e759
    have e760 := (eb758).symm
    subst e760
    rw [op_c4 v2 p1173 p1174 hm9 hm257 hm501]
    have hn761 := ref313 p1174 p1173 v2 hm9
    have hn762 := ref314 p1174 p1173 v2
    have hn763 := ref315 p1174 p1173 v2 hm501
    by_cases hm764 : c4 p1174 (node (node p1173 p1174) (node v2 (node p1174 (node v2 v2))))
    · obtain ⟨p1175, p1176, p1177, ea765, eb766⟩ := c4_elim hm764
      have e767 := ea765
      subst e767
      have e768 := Tr.node.inj eb766
      have e769 := Tr.node.inj e768.1
      have e770 := e769.1
      subst e770
      have e771 := e769.2
      subst e771
      have e772 := Tr.node.inj e768.2
      have e773 := e772.1
      subst e773
      rw [op_c4 v2 p1173 v2 hn761 hn762 hn763]
      by_cases hm774 : c1 v2 v0
      · obtain ⟨p1178, p1179, p1180, p1181, ea775, eb776⟩ := c1_elim hm774
        have e777 := ea775
        subst e777
        have e778 := (eb776).symm
        subst e778
        rw [op_c1 v2 p1179 p1180 p1181]
        have hn779 := ref1 v1
        have hn780 := ref2 v1
        have hn781 := ref3 v1
        have hn782 := ref4 v1
        rw [op_free hn779 hn780 hn781 hn782]
        have hn783 := ref5 p1179 p1180 p1181 v2 v1
        have hn784 := ref6 p1179 p1180 p1181 v2 v1
        have hn785 := ref7 p1179 p1180 p1181 v2 v1
        have hn786 := ref8 p1179 p1180 p1181 v2 v1
        rw [op_free hn783 hn784 hn785 hn786]
        have hn787 := ref9 v1 p1179 p1180 p1181 v2
        have hn788 := ref10 v1 p1179 p1180 p1181 v2
        have hn789 := ref11 v1 p1179 p1180 p1181 v2
        have hn790 := ref12 v1 p1179 p1180 p1181 v2
        rw [op_free hn787 hn788 hn789 hn790]
        have hn791 := ref13 p1181 v1 p1179 p1180 v2
        have hn792 := ref14 p1181 v1 p1179 p1180 v2
        have hn793 := ref15 p1181 v1 p1179 p1180 v2
        have hn794 := ref16 p1181 v1 p1179 p1180 v2
        rw [op_free hn791 hn792 hn793 hn794]
        have hn795 := ref17 v1 p1181 p1179 p1180 v2
        rw [op_c2 v1 p1181 (node (node (node p1179 p1180) p1180) p1181) v2 hn795]
      by_cases hm796 : c2 v2 v0
      · obtain ⟨p1182, p1183, p1184, p1185, ea797, eb798⟩ := c2_elim hm796
        have e799 := ea797
        subst e799
        have e800 := (eb798).symm
        subst e800
        rw [op_c2 v2 p1183 p1184 p1185 hm774]
        have hn801 := ref1 v1
        have hn802 := ref2 v1
        have hn803 := ref3 v1
        have hn804 := ref4 v1
        rw [op_free hn801 hn802 hn803 hn804]
        have hn805 := ref18 p1183 v2 p1184 p1185 v1
        have hn806 := ref19 p1183 v2 p1184 p1185 v1
        have hn807 := ref20 p1183 v2 p1184 p1185 v1
        have hn808 := ref21 p1183 v2 p1184 p1185 v1
        rw [op_free hn805 hn806 hn807 hn808]
        have hn809 := ref22 v1 p1183 v2 p1184 p1185
        have hn810 := ref23 v1 p1183 v2 p1184 p1185
        have hn811 := ref24 v1 p1183 v2 p1184 p1185
        have hn812 := ref25 v1 p1183 v2 p1184 p1185
        rw [op_free hn809 hn810 hn811 hn812]
        have hn813 := ref26 p1184 p1185 p1183 v1 v2
        have hn814 := ref27 p1184 p1185 p1183 v1 v2
        have hn815 := ref28 p1184 p1185 p1183 v1 v2
        have hn816 := ref29 p1184 p1185 p1183 v1 v2
        rw [op_free hn813 hn814 hn815 hn816]
        have hn817 := ref30 v1 p1184 p1185 p1183 v2
        rw [op_c2 v1 (node p1184 (node p1185 (node p1183 (node p1185 p1185)))) p1183 v2 hn817]
      by_cases hm818 : c3 v2 v0
      · obtain ⟨p1186, p1187, p1188, p1189, p1190, p1191, ea819, eb820⟩ := c3_elim hm818
        have e821 := ea819
        subst e821
        have e822 := (eb820).symm
        subst e822
        rw [op_c3 v2 p1187 p1188 p1189 p1190 p1191 hm774 hm796]
        have hn823 := ref1 v1
        have hn824 := ref2 v1
        have hn825 := ref3 v1
        have hn826 := ref4 v1
        rw [op_free hn823 hn824 hn825 hn826]
        have hn827 := ref31 p1187 p1188 p1189 p1190 p1191 v2 v1
        have hn828 := ref32 p1187 p1188 p1189 p1190 p1191 v2 v1
        have hn829 := ref33 p1187 p1188 p1189 p1190 p1191 v2 v1
        have hn830 := ref34 p1187 p1188 p1189 p1190 p1191 v2 v1
        rw [op_free hn827 hn828 hn829 hn830]
        have hn831 := ref35 v1 p1187 p1188 p1189 p1190 p1191 v2
        have hn832 := ref36 v1 p1187 p1188 p1189 p1190 p1191 v2
        have hn833 := ref37 v1 p1187 p1188 p1189 p1190 p1191 v2
        have hn834 := ref38 v1 p1187 p1188 p1189 p1190 p1191 v2
        rw [op_free hn831 hn832 hn833 hn834]
        have hn835 := ref39 p1191 v1 p1187 p1188 p1189 p1190 v2
        have hn836 := ref40 p1191 v1 p1187 p1188 p1189 p1190 v2
        have hn837 := ref41 p1191 v1 p1187 p1188 p1189 p1190 v2
        have hn838 := ref42 p1191 v1 p1187 p1188 p1189 p1190 v2
        rw [op_free hn835 hn836 hn837 hn838]
        have hn839 := ref43 v1 p1191 p1187 p1188 p1189 p1190 v2
        rw [op_c2 v1 p1191 (node (node p1187 (node (node (node (node p1188 p1189) p1189) p1187) (node p1190 (node p1187 (node p1190 p1190))))) p1191) v2 hn839]
      by_cases hm840 : c4 v2 v0
      · obtain ⟨p1192, p1193, p1194, ea841, eb842⟩ := c4_elim hm840
        have e843 := ea841
        subst e843
        have e844 := (eb842).symm
        subst e844
        rw [op_c4 v2 p1193 p1194 hm774 hm796 hm818]
        have hn845 := ref1 v1
        have hn846 := ref2 v1
        have hn847 := ref3 v1
        have hn848 := ref4 v1
        rw [op_free hn845 hn846 hn847 hn848]
        have hn849 := ref44 p1193 p1194 v2 v1
        have hn850 := ref45 p1193 p1194 v2 v1
        have hn851 := ref46 p1193 p1194 v2 v1
        have hn852 := ref47 p1193 p1194 v2 v1
        rw [op_free hn849 hn850 hn851 hn852]
        have hn853 := ref48 v1 p1193 p1194 v2
        have hn854 := ref49 v1 p1193 p1194 v2
        have hn855 := ref50 v1 p1193 p1194 v2
        have hn856 := ref51 v1 p1193 p1194 v2
        rw [op_free hn853 hn854 hn855 hn856]
        have hn857 := ref52 p1194 v1 p1193 v2
        have hn858 := ref53 p1194 v1 p1193 v2
        have hn859 := ref54 p1194 v1 p1193 v2
        have hn860 := ref55 p1194 v1 p1193 v2
        rw [op_free hn857 hn858 hn859 hn860]
        have hn861 := ref56 v1 p1194 p1193 v2
        rw [op_c2 v1 p1194 (node p1193 p1194) v2 hn861]
      rw [op_free hm774 hm796 hm818 hm840]
      have hn862 := ref1 v1
      have hn863 := ref2 v1
      have hn864 := ref3 v1
      have hn865 := ref4 v1
      rw [op_free hn862 hn863 hn864 hn865]
      have hn866 := ref57 v0 v1
      have hn867 := ref58 v0 v1
      have hn868 := ref59 v0 v1
      have hn869 := ref60 v0 v1
      rw [op_free hn866 hn867 hn868 hn869]
      have hn870 := ref61 v1 v0
      have hn871 := ref62 v1 v0
      have hn872 := ref63 v1 v0
      have hn873 := ref64 v1 v0
      rw [op_free hn870 hn871 hn872 hn873]
      have hn874 := ref65 v2 v0 v1
      have hn875 := ref66 v2 v0 v1
      have hn876 := ref67 v2 v0 v1
      have hn877 := ref68 v2 v0 v1
      rw [op_free hn874 hn875 hn876 hn877]
      by_cases hm878 : c1 v1 (node (node v2 v0) (node v1 (node v0 (node v1 v1))))
      · obtain ⟨p1195, p1196, p1197, p1198, ea879, eb880⟩ := c1_elim hm878
        have e881 := ea879
        subst e881
        have e882 := Tr.node.inj eb880
        have e883 := Tr.node.inj e882.1
        have e884 := (e883.1).symm
        subst e884
        have e885 := e883.2
        subst e885
        rw [op_c1 v1 p1196 p1197 v0]
      have hn886 := ref69 v1 v2 v0
      by_cases hm887 : c3 v1 (node (node v2 v0) (node v1 (node v0 (node v1 v1))))
      · obtain ⟨p1199, p1200, p1201, p1202, p1203, p1204, ea888, eb889⟩ := c3_elim hm887
        have e890 := ea888
        subst e890
        have e891 := Tr.node.inj eb889
        have e892 := Tr.node.inj e891.1
        have e893 := (e892.1).symm
        subst e893
        have e894 := e892.2
        subst e894
        rw [op_c3 v1 p1200 p1201 p1202 p1203 v0 hm878 hn886]
      rw [op_c4 v1 v2 v0 hm878 hn886 hm887]
    rw [op_free hn761 hn762 hn763 hm764]
    by_cases hm895 : c1 (node p1174 (node (node p1173 p1174) (node v2 (node p1174 (node v2 v2))))) v0
    · obtain ⟨p1205, p1206, p1207, p1208, ea896, eb897⟩ := c1_elim hm895
      have e898 := ea896
      subst e898
      have e899 := (eb897).symm
      subst e899
      rw [op_c1 (node p1174 (node (node p1173 p1174) (node v2 (node p1174 (node v2 v2))))) p1206 p1207 p1208]
      have hn900 := ref1 v1
      have hn901 := ref2 v1
      have hn902 := ref3 v1
      have hn903 := ref4 v1
      rw [op_free hn900 hn901 hn902 hn903]
      have hn904 := ref316 p1206 p1207 p1208 p1174 p1173 v2 v1
      have hn905 := ref317 p1206 p1207 p1208 p1174 p1173 v2 v1
      have hn906 := ref318 p1206 p1207 p1208 p1174 p1173 v2 v1
      have hn907 := ref319 p1206 p1207 p1208 p1174 p1173 v2 v1
      rw [op_free hn904 hn905 hn906 hn907]
      have hn908 := ref320 v1 p1206 p1207 p1208 p1174 p1173 v2
      have hn909 := ref321 v1 p1206 p1207 p1208 p1174 p1173 v2
      have hn910 := ref322 v1 p1206 p1207 p1208 p1174 p1173 v2
      have hn911 := ref323 v1 p1206 p1207 p1208 p1174 p1173 v2
      rw [op_free hn908 hn909 hn910 hn911]
      have hn912 := ref324 p1208 v1 p1206 p1207 p1174 p1173 v2
      have hn913 := ref325 p1208 v1 p1206 p1207 p1174 p1173 v2
      have hn914 := ref326 p1208 v1 p1206 p1207 p1174 p1173 v2
      have hn915 := ref327 p1208 v1 p1206 p1207 p1174 p1173 v2
      rw [op_free hn912 hn913 hn914 hn915]
      have hn916 := ref328 v1 p1208 p1206 p1207 p1174 p1173 v2
      rw [op_c2 v1 p1208 (node (node (node p1206 p1207) p1207) p1208) (node p1174 (node (node p1173 p1174) (node v2 (node p1174 (node v2 v2))))) hn916]
    by_cases hm917 : c2 (node p1174 (node (node p1173 p1174) (node v2 (node p1174 (node v2 v2))))) v0
    · obtain ⟨p1209, p1210, p1211, p1212, ea918, eb919⟩ := c2_elim hm917
      have e920 := ea918
      subst e920
      have e921 := (eb919).symm
      subst e921
      rw [op_c2 (node p1174 (node (node p1173 p1174) (node v2 (node p1174 (node v2 v2))))) p1210 p1211 p1212 hm895]
      have hn922 := ref1 v1
      have hn923 := ref2 v1
      have hn924 := ref3 v1
      have hn925 := ref4 v1
      rw [op_free hn922 hn923 hn924 hn925]
      have hn926 := ref329 p1210 p1174 p1173 v2 p1211 p1212 v1
      have hn927 := ref330 p1210 p1174 p1173 v2 p1211 p1212 v1
      have hn928 := ref331 p1210 p1174 p1173 v2 p1211 p1212 v1
      have hn929 := ref332 p1210 p1174 p1173 v2 p1211 p1212 v1
      rw [op_free hn926 hn927 hn928 hn929]
      have hn930 := ref333 v1 p1210 p1174 p1173 v2 p1211 p1212
      have hn931 := ref334 v1 p1210 p1174 p1173 v2 p1211 p1212
      have hn932 := ref335 v1 p1210 p1174 p1173 v2 p1211 p1212
      have hn933 := ref336 v1 p1210 p1174 p1173 v2 p1211 p1212
      rw [op_free hn930 hn931 hn932 hn933]
      have hn934 := ref337 p1211 p1212 p1210 v1 p1174 p1173 v2
      have hn935 := ref338 p1211 p1212 p1210 v1 p1174 p1173 v2
      have hn936 := ref339 p1211 p1212 p1210 v1 p1174 p1173 v2
      have hn937 := ref340 p1211 p1212 p1210 v1 p1174 p1173 v2
      rw [op_free hn934 hn935 hn936 hn937]
      have hn938 := ref341 v1 p1211 p1212 p1210 p1174 p1173 v2
      rw [op_c2 v1 (node p1211 (node p1212 (node p1210 (node p1212 p1212)))) p1210 (node p1174 (node (node p1173 p1174) (node v2 (node p1174 (node v2 v2))))) hn938]
    by_cases hm939 : c3 (node p1174 (node (node p1173 p1174) (node v2 (node p1174 (node v2 v2))))) v0
    · obtain ⟨p1213, p1214, p1215, p1216, p1217, p1218, ea940, eb941⟩ := c3_elim hm939
      have e942 := ea940
      subst e942
      have e943 := (eb941).symm
      subst e943
      rw [op_c3 (node p1174 (node (node p1173 p1174) (node v2 (node p1174 (node v2 v2))))) p1214 p1215 p1216 p1217 p1218 hm895 hm917]
      have hn944 := ref1 v1
      have hn945 := ref2 v1
      have hn946 := ref3 v1
      have hn947 := ref4 v1
      rw [op_free hn944 hn945 hn946 hn947]
      have hn948 := ref342 p1214 p1215 p1216 p1217 p1218 p1174 p1173 v2 v1
      have hn949 := ref343 p1214 p1215 p1216 p1217 p1218 p1174 p1173 v2 v1
      have hn950 := ref344 p1214 p1215 p1216 p1217 p1218 p1174 p1173 v2 v1
      have hn951 := ref345 p1214 p1215 p1216 p1217 p1218 p1174 p1173 v2 v1
      rw [op_free hn948 hn949 hn950 hn951]
      have hn952 := ref346 v1 p1214 p1215 p1216 p1217 p1218 p1174 p1173 v2
      have hn953 := ref347 v1 p1214 p1215 p1216 p1217 p1218 p1174 p1173 v2
      have hn954 := ref348 v1 p1214 p1215 p1216 p1217 p1218 p1174 p1173 v2
      have hn955 := ref349 v1 p1214 p1215 p1216 p1217 p1218 p1174 p1173 v2
      rw [op_free hn952 hn953 hn954 hn955]
      have hn956 := ref350 p1218 v1 p1214 p1215 p1216 p1217 p1174 p1173 v2
      have hn957 := ref351 p1218 v1 p1214 p1215 p1216 p1217 p1174 p1173 v2
      have hn958 := ref352 p1218 v1 p1214 p1215 p1216 p1217 p1174 p1173 v2
      have hn959 := ref353 p1218 v1 p1214 p1215 p1216 p1217 p1174 p1173 v2
      rw [op_free hn956 hn957 hn958 hn959]
      have hn960 := ref354 v1 p1218 p1214 p1215 p1216 p1217 p1174 p1173 v2
      rw [op_c2 v1 p1218 (node (node p1214 (node (node (node (node p1215 p1216) p1216) p1214) (node p1217 (node p1214 (node p1217 p1217))))) p1218) (node p1174 (node (node p1173 p1174) (node v2 (node p1174 (node v2 v2))))) hn960]
    by_cases hm961 : c4 (node p1174 (node (node p1173 p1174) (node v2 (node p1174 (node v2 v2))))) v0
    · obtain ⟨p1219, p1220, p1221, ea962, eb963⟩ := c4_elim hm961
      have e964 := ea962
      subst e964
      have e965 := (eb963).symm
      subst e965
      rw [op_c4 (node p1174 (node (node p1173 p1174) (node v2 (node p1174 (node v2 v2))))) p1220 p1221 hm895 hm917 hm939]
      have hn966 := ref1 v1
      have hn967 := ref2 v1
      have hn968 := ref3 v1
      have hn969 := ref4 v1
      rw [op_free hn966 hn967 hn968 hn969]
      have hn970 := ref355 p1220 p1221 p1174 p1173 v2 v1
      have hn971 := ref356 p1220 p1221 p1174 p1173 v2 v1
      have hn972 := ref357 p1220 p1221 p1174 p1173 v2 v1
      have hn973 := ref358 p1220 p1221 p1174 p1173 v2 v1
      rw [op_free hn970 hn971 hn972 hn973]
      have hn974 := ref359 v1 p1220 p1221 p1174 p1173 v2
      have hn975 := ref360 v1 p1220 p1221 p1174 p1173 v2
      have hn976 := ref361 v1 p1220 p1221 p1174 p1173 v2
      have hn977 := ref362 v1 p1220 p1221 p1174 p1173 v2
      rw [op_free hn974 hn975 hn976 hn977]
      have hn978 := ref363 p1221 v1 p1220 p1174 p1173 v2
      have hn979 := ref364 p1221 v1 p1220 p1174 p1173 v2
      have hn980 := ref365 p1221 v1 p1220 p1174 p1173 v2
      have hn981 := ref366 p1221 v1 p1220 p1174 p1173 v2
      rw [op_free hn978 hn979 hn980 hn981]
      have hn982 := ref367 v1 p1221 p1220 p1174 p1173 v2
      rw [op_c2 v1 p1221 (node p1220 p1221) (node p1174 (node (node p1173 p1174) (node v2 (node p1174 (node v2 v2))))) hn982]
    rw [op_free hm895 hm917 hm939 hm961]
    have hn983 := ref1 v1
    have hn984 := ref2 v1
    have hn985 := ref3 v1
    have hn986 := ref4 v1
    rw [op_free hn983 hn984 hn985 hn986]
    have hn987 := ref57 v0 v1
    have hn988 := ref58 v0 v1
    have hn989 := ref59 v0 v1
    have hn990 := ref60 v0 v1
    rw [op_free hn987 hn988 hn989 hn990]
    have hn991 := ref61 v1 v0
    have hn992 := ref62 v1 v0
    have hn993 := ref63 v1 v0
    have hn994 := ref64 v1 v0
    rw [op_free hn991 hn992 hn993 hn994]
    have hn995 := ref368 p1174 p1173 v2 v0 v1
    have hn996 := ref369 p1174 p1173 v2 v0 v1
    have hn997 := ref370 p1174 p1173 v2 v0 v1
    have hn998 := ref371 p1174 p1173 v2 v0 v1
    rw [op_free hn995 hn996 hn997 hn998]
    have hn999 := ref372 v1 p1174 p1173 v2 v0
    have hn1000 := ref373 v1 p1174 p1173 v2 v0
    have hn1001 := ref374 v1 p1174 p1173 v2 v0 hm9
    rw [op_c4 v1 (node p1174 (node (node p1173 p1174) (node v2 (node p1174 (node v2 v2))))) v0 hn999 hn1000 hn1001]
  rw [op_free hm9 hm257 hm501 hm756]
  have hn1002 := ref375 v2 v3
  have hn1003 := ref376 v2 v3
  have hn1004 := ref377 v2 v3
  have hn1005 := ref378 v2 v3
  rw [op_free hn1002 hn1003 hn1004 hn1005]
  by_cases hm1006 : c1 (node (node v2 v3) v3) v0
  · obtain ⟨p1222, p1223, p1224, p1225, ea1007, eb1008⟩ := c1_elim hm1006
    have e1009 := ea1007
    subst e1009
    have e1010 := (eb1008).symm
    subst e1010
    rw [op_c1 (node (node v2 v3) v3) p1223 p1224 p1225]
    have hn1011 := ref1 v1
    have hn1012 := ref2 v1
    have hn1013 := ref3 v1
    have hn1014 := ref4 v1
    rw [op_free hn1011 hn1012 hn1013 hn1014]
    have hn1015 := ref379 p1223 p1224 p1225 v2 v3 v1
    have hn1016 := ref380 p1223 p1224 p1225 v2 v3 v1
    have hn1017 := ref381 p1223 p1224 p1225 v2 v3 v1
    have hn1018 := ref382 p1223 p1224 p1225 v2 v3 v1
    rw [op_free hn1015 hn1016 hn1017 hn1018]
    have hn1019 := ref383 v1 p1223 p1224 p1225 v2 v3
    have hn1020 := ref384 v1 p1223 p1224 p1225 v2 v3
    have hn1021 := ref385 v1 p1223 p1224 p1225 v2 v3
    have hn1022 := ref386 v1 p1223 p1224 p1225 v2 v3
    rw [op_free hn1019 hn1020 hn1021 hn1022]
    have hn1023 := ref387 p1225 v1 p1223 p1224 v2 v3
    have hn1024 := ref388 p1225 v1 p1223 p1224 v2 v3
    have hn1025 := ref389 p1225 v1 p1223 p1224 v2 v3
    have hn1026 := ref390 p1225 v1 p1223 p1224 v2 v3
    rw [op_free hn1023 hn1024 hn1025 hn1026]
    have hn1027 := ref391 v1 p1225 p1223 p1224 v2 v3
    rw [op_c2 v1 p1225 (node (node (node p1223 p1224) p1224) p1225) (node (node v2 v3) v3) hn1027]
  by_cases hm1028 : c2 (node (node v2 v3) v3) v0
  · obtain ⟨p1226, p1227, p1228, p1229, ea1029, eb1030⟩ := c2_elim hm1028
    have e1031 := ea1029
    subst e1031
    have e1032 := (eb1030).symm
    subst e1032
    rw [op_c2 (node (node v2 v3) v3) p1227 p1228 p1229 hm1006]
    have hn1033 := ref1 v1
    have hn1034 := ref2 v1
    have hn1035 := ref3 v1
    have hn1036 := ref4 v1
    rw [op_free hn1033 hn1034 hn1035 hn1036]
    have hn1037 := ref392 p1227 v2 v3 p1228 p1229 v1
    have hn1038 := ref393 p1227 v2 v3 p1228 p1229 v1
    have hn1039 := ref394 p1227 v2 v3 p1228 p1229 v1
    have hn1040 := ref395 p1227 v2 v3 p1228 p1229 v1
    rw [op_free hn1037 hn1038 hn1039 hn1040]
    have hn1041 := ref396 v1 p1227 v2 v3 p1228 p1229
    have hn1042 := ref397 v1 p1227 v2 v3 p1228 p1229
    have hn1043 := ref398 v1 p1227 v2 v3 p1228 p1229
    have hn1044 := ref399 v1 p1227 v2 v3 p1228 p1229
    rw [op_free hn1041 hn1042 hn1043 hn1044]
    have hn1045 := ref400 p1228 p1229 p1227 v1 v2 v3
    have hn1046 := ref401 p1228 p1229 p1227 v1 v2 v3
    have hn1047 := ref402 p1228 p1229 p1227 v1 v2 v3
    have hn1048 := ref403 p1228 p1229 p1227 v1 v2 v3
    rw [op_free hn1045 hn1046 hn1047 hn1048]
    have hn1049 := ref404 v1 p1228 p1229 p1227 v2 v3
    rw [op_c2 v1 (node p1228 (node p1229 (node p1227 (node p1229 p1229)))) p1227 (node (node v2 v3) v3) hn1049]
  by_cases hm1050 : c3 (node (node v2 v3) v3) v0
  · obtain ⟨p1230, p1231, p1232, p1233, p1234, p1235, ea1051, eb1052⟩ := c3_elim hm1050
    have e1053 := ea1051
    subst e1053
    have e1054 := (eb1052).symm
    subst e1054
    rw [op_c3 (node (node v2 v3) v3) p1231 p1232 p1233 p1234 p1235 hm1006 hm1028]
    have hn1055 := ref1 v1
    have hn1056 := ref2 v1
    have hn1057 := ref3 v1
    have hn1058 := ref4 v1
    rw [op_free hn1055 hn1056 hn1057 hn1058]
    have hn1059 := ref405 p1231 p1232 p1233 p1234 p1235 v2 v3 v1
    have hn1060 := ref406 p1231 p1232 p1233 p1234 p1235 v2 v3 v1
    have hn1061 := ref407 p1231 p1232 p1233 p1234 p1235 v2 v3 v1
    have hn1062 := ref408 p1231 p1232 p1233 p1234 p1235 v2 v3 v1
    rw [op_free hn1059 hn1060 hn1061 hn1062]
    have hn1063 := ref409 v1 p1231 p1232 p1233 p1234 p1235 v2 v3
    have hn1064 := ref410 v1 p1231 p1232 p1233 p1234 p1235 v2 v3
    have hn1065 := ref411 v1 p1231 p1232 p1233 p1234 p1235 v2 v3
    have hn1066 := ref412 v1 p1231 p1232 p1233 p1234 p1235 v2 v3
    rw [op_free hn1063 hn1064 hn1065 hn1066]
    have hn1067 := ref413 p1235 v1 p1231 p1232 p1233 p1234 v2 v3
    have hn1068 := ref414 p1235 v1 p1231 p1232 p1233 p1234 v2 v3
    have hn1069 := ref415 p1235 v1 p1231 p1232 p1233 p1234 v2 v3
    have hn1070 := ref416 p1235 v1 p1231 p1232 p1233 p1234 v2 v3
    rw [op_free hn1067 hn1068 hn1069 hn1070]
    have hn1071 := ref417 v1 p1235 p1231 p1232 p1233 p1234 v2 v3
    rw [op_c2 v1 p1235 (node (node p1231 (node (node (node (node p1232 p1233) p1233) p1231) (node p1234 (node p1231 (node p1234 p1234))))) p1235) (node (node v2 v3) v3) hn1071]
  by_cases hm1072 : c4 (node (node v2 v3) v3) v0
  · obtain ⟨p1236, p1237, p1238, ea1073, eb1074⟩ := c4_elim hm1072
    have e1075 := ea1073
    subst e1075
    have e1076 := (eb1074).symm
    subst e1076
    rw [op_c4 (node (node v2 v3) v3) p1237 p1238 hm1006 hm1028 hm1050]
    have hn1077 := ref1 v1
    have hn1078 := ref2 v1
    have hn1079 := ref3 v1
    have hn1080 := ref4 v1
    rw [op_free hn1077 hn1078 hn1079 hn1080]
    have hn1081 := ref418 p1237 p1238 v2 v3 v1
    have hn1082 := ref419 p1237 p1238 v2 v3 v1
    have hn1083 := ref420 p1237 p1238 v2 v3 v1
    have hn1084 := ref421 p1237 p1238 v2 v3 v1
    rw [op_free hn1081 hn1082 hn1083 hn1084]
    have hn1085 := ref422 v1 p1237 p1238 v2 v3
    have hn1086 := ref423 v1 p1237 p1238 v2 v3
    have hn1087 := ref424 v1 p1237 p1238 v2 v3
    have hn1088 := ref425 v1 p1237 p1238 v2 v3
    rw [op_free hn1085 hn1086 hn1087 hn1088]
    have hn1089 := ref426 p1238 v1 p1237 v2 v3
    have hn1090 := ref427 p1238 v1 p1237 v2 v3
    have hn1091 := ref428 p1238 v1 p1237 v2 v3
    have hn1092 := ref429 p1238 v1 p1237 v2 v3
    rw [op_free hn1089 hn1090 hn1091 hn1092]
    have hn1093 := ref430 v1 p1238 p1237 v2 v3
    rw [op_c2 v1 p1238 (node p1237 p1238) (node (node v2 v3) v3) hn1093]
  rw [op_free hm1006 hm1028 hm1050 hm1072]
  have hn1094 := ref1 v1
  have hn1095 := ref2 v1
  have hn1096 := ref3 v1
  have hn1097 := ref4 v1
  rw [op_free hn1094 hn1095 hn1096 hn1097]
  have hn1098 := ref57 v0 v1
  have hn1099 := ref58 v0 v1
  have hn1100 := ref59 v0 v1
  have hn1101 := ref60 v0 v1
  rw [op_free hn1098 hn1099 hn1100 hn1101]
  have hn1102 := ref61 v1 v0
  have hn1103 := ref62 v1 v0
  have hn1104 := ref63 v1 v0
  have hn1105 := ref64 v1 v0
  rw [op_free hn1102 hn1103 hn1104 hn1105]
  have hn1106 := ref431 v2 v3 v0 v1
  have hn1107 := ref432 v2 v3 v0 v1
  have hn1108 := ref433 v2 v3 v0 v1
  have hn1109 := ref434 v2 v3 v0 v1
  rw [op_free hn1106 hn1107 hn1108 hn1109]
  rw [op_c1 v1 v2 v3 v0]

abbrev M : Type := {t : Tr // NF t}
def mop (a b : M) : M := ⟨op a.1 b.1, op_nf a.2 b.2⟩
theorem law_M (v0 v1 v2 v3 : M) : v0 = (mop v1 (mop (mop (mop (mop v2 v3) v3) v0) (mop v1 (mop v0 (mop v1 v1))))) :=
  Subtype.ext (law v0.1 v1.1 v2.1 v3.1 v0.2 v1.2 v2.2 v3.2)

/-- the model: an infinite magma (a copy of Nat inside) in which  x = y*((((z*w)*w)*x)*(y*(x*(y*y))))  holds -/
theorem model : ∃ (M : Type) (f : M → M → M) (e : Nat → M), (∀ i j : Nat, e i = e j → i = j) ∧
    ∀ (v0 v1 v2 v3 : M), v0 = (f v1 (f (f (f (f v2 v3) v3) v0) (f v1 (f v0 (f v1 v1))))) :=
  ⟨M, mop, fun i => ⟨leaf i, trivial⟩, fun i j h => Tr.leaf.inj (congrArg Subtype.val h), law_M⟩

end MDLab.TM10.A49d382b28d

#print axioms MDLab.TM10.A49d382b28d.model
