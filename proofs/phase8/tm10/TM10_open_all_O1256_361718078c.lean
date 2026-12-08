/-!
# A term model for  x = y*(((z*w)*x)*(y*(x*(y*y))))  (3 rules; mode nf; the law itself)

Written by p8/leanmodel10.py from an exact completion (p8/kb9.py).  Carrier: the binary trees in normal form (no subterm is an instance of a left side);
product: the first rule whose left side the pair matches, else the node.  Core Lean 4, no imports.
-/

set_option linter.unusedVariables false

namespace MDLab.TM10.A361718078c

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

/-- rule 1:  X0 * (node (node (node X1 X2) X3) (node X0 (node X3 (node X0 X0))))  ->  X3 -/
def c1 (a b : Tr) : Prop := b = (node (node (node (l (l (l b))) (r (l (l b)))) (r (l b))) (node a (node (r (l b)) (node a a))))

instance (a b : Tr) : Decidable (c1 a b) := by unfold c1; exact inferInstance

theorem c1_elim {a b : Tr} (h : c1 a b) : ∃ X0 X1 X2 X3, a = X0 ∧ b = (node (node (node X1 X2) X3) (node X0 (node X3 (node X0 X0)))) :=
  ⟨a, (l (l (l b))), (r (l (l b))), (r (l b)), rfl, h⟩

theorem c1_intro (X0 X1 X2 X3 : Tr) : c1 X0 (node (node (node X1 X2) X3) (node X0 (node X3 (node X0 X0)))) := by
  simp [c1, l, r]

/-- rule 2:  X0 * (node (node X1 X2) (node X0 (node X2 (node X0 X0))))  ->  X2 -/
def c2 (a b : Tr) : Prop := b = (node (node (l (l b)) (r (l b))) (node a (node (r (l b)) (node a a))))

instance (a b : Tr) : Decidable (c2 a b) := by unfold c2; exact inferInstance

theorem c2_elim {a b : Tr} (h : c2 a b) : ∃ X0 X1 X2, a = X0 ∧ b = (node (node X1 X2) (node X0 (node X2 (node X0 X0)))) :=
  ⟨a, (l (l b)), (r (l b)), rfl, h⟩

theorem c2_intro (X0 X1 X2 : Tr) : c2 X0 (node (node X1 X2) (node X0 (node X2 (node X0 X0)))) := by
  simp [c2, l, r]

/-- rule 3:  X0 * (node X1 (node X0 (node (node X2 (node X3 (node X1 (node X3 X3)))) (node X0 X0))))  ->  (node X2 (node X3 (node X1 (node X3 X3)))) -/
def c3 (a b : Tr) : Prop := b = (node (l b) (node a (node (node (l (l (r (r b)))) (node (l (r (l (r (r b))))) (node (l b) (node (l (r (l (r (r b))))) (l (r (l (r (r b))))))))) (node a a))))

instance (a b : Tr) : Decidable (c3 a b) := by unfold c3; exact inferInstance

theorem c3_elim {a b : Tr} (h : c3 a b) : ∃ X0 X1 X2 X3, a = X0 ∧ b = (node X1 (node X0 (node (node X2 (node X3 (node X1 (node X3 X3)))) (node X0 X0)))) :=
  ⟨a, (l b), (l (l (r (r b)))), (l (r (l (r (r b))))), rfl, h⟩

theorem c3_intro (X0 X1 X2 X3 : Tr) : c3 X0 (node X1 (node X0 (node (node X2 (node X3 (node X1 (node X3 X3)))) (node X0 X0)))) := by
  simp [c3, l, r]

def op (a b : Tr) : Tr := if c1 a b then (r (l b)) else if c2 a b then (r (l b)) else if c3 a b then (node (l (l (r (r b)))) (node (l (r (l (r (r b))))) (node (l b) (node (l (r (l (r (r b))))) (l (r (l (r (r b))))))))) else node a b

theorem op_free {a b : Tr} (h1 : ¬ c1 a b) (h2 : ¬ c2 a b) (h3 : ¬ c3 a b) : op a b = node a b := by
  rw [op, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]

theorem op_c1 (X0 X1 X2 X3 : Tr)  : op X0 (node (node (node X1 X2) X3) (node X0 (node X3 (node X0 X0)))) = X3 := by
  rw [op, if_pos (c1_intro X0 X1 X2 X3)] <;> rfl

theorem op_c2 (X0 X1 X2 : Tr) (h1 : ¬ c1 X0 (node (node X1 X2) (node X0 (node X2 (node X0 X0))))) : op X0 (node (node X1 X2) (node X0 (node X2 (node X0 X0)))) = X2 := by
  rw [op, ite_eq_right h1, if_pos (c2_intro X0 X1 X2)] <;> rfl

theorem op_c3 (X0 X1 X2 X3 : Tr) (h1 : ¬ c1 X0 (node X1 (node X0 (node (node X2 (node X3 (node X1 (node X3 X3)))) (node X0 X0))))) (h2 : ¬ c2 X0 (node X1 (node X0 (node (node X2 (node X3 (node X1 (node X3 X3)))) (node X0 X0))))) : op X0 (node X1 (node X0 (node (node X2 (node X3 (node X1 (node X3 X3)))) (node X0 X0)))) = (node X2 (node X3 (node X1 (node X3 X3)))) := by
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
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  exact absurd (congrArg sz eb) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref2 (v0 : Tr) : ¬ c2 v0 v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  exact absurd (congrArg sz eb) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref3 (v0 : Tr) : ¬ c3 v0 v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := ea
  subst e1
  exact absurd (congrArg sz eb) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref4 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node (node (node v0 v1) v2) (node v3 (node v2 (node v3 v3)))) (node v4 v4) := by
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
  have e7 := (e5.2).symm
  subst e7
  exact absurd (congrArg sz e4.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref5 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node (node (node v0 v1) v2) (node v3 (node v2 (node v3 v3)))) (node v4 v4) := by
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
  exact absurd (congrArg sz e4.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref6 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node (node (node v0 v1) v2) (node v3 (node v2 (node v3 v3)))) (node v4 v4) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  exact absurd (congrArg sz e2.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tr (Psub.tr (Psub.l _ _)))))))

theorem ref7 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 v0 (node (node (node (node v1 v2) v3) (node v4 (node v3 (node v4 v4)))) (node v0 v0)) := by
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
  have e7 := e3.2
  subst e7
  have e8 := Tr.node.inj e2.2
  exact absurd (congrArg sz e8.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref8 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 v0 (node (node (node (node v1 v2) v3) (node v4 (node v3 (node v4 v4)))) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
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

theorem ref9 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 v0 (node (node (node (node v1 v2) v3) (node v4 (node v3 (node v4 v4)))) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref10 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 v0 (node v1 (node (node (node (node v2 v3) v0) (node v4 (node v0 (node v4 v4)))) (node v1 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref11 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 v0 (node v1 (node (node (node (node v2 v3) v0) (node v4 (node v0 (node v4 v4)))) (node v1 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref12 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 v0 (node v1 (node (node (node (node v2 v3) v0) (node v4 (node v0 (node v4 v4)))) (node v1 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref13 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 v0 (node v1 (node v0 (node (node (node (node v2 v3) v1) (node v4 (node v1 (node v4 v4)))) (node v0 v0)))) := by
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

theorem ref14 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 v0 (node v1 (node v0 (node (node (node (node v2 v3) v1) (node v4 (node v1 (node v4 v4)))) (node v0 v0)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.2
  exact absurd (congrArg sz e5.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.r _ _)))))

theorem ref15 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node v0 v1) (node v2 (node v1 (node v2 v2)))) (node v3 v3) := by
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
  have e7 := (e5.2).symm
  subst e7
  exact absurd (congrArg sz e4.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref16 (v0 v1 v2 v3 : Tr) : ¬ c2 (node (node v0 v1) (node v2 (node v1 (node v2 v2)))) (node v3 v3) := by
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
  exact absurd (congrArg sz e4.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref17 (v0 v1 v2 v3 : Tr) : ¬ c3 (node (node v0 v1) (node v2 (node v1 (node v2 v2)))) (node v3 v3) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  exact absurd (congrArg sz e2.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tr (Psub.tr (Psub.l _ _)))))))

theorem ref18 (v0 v1 v2 v3 : Tr) : ¬ c1 v0 (node (node (node v1 v2) (node v3 (node v2 (node v3 v3)))) (node v0 v0)) := by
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
  have e7 := e3.2
  subst e7
  have e8 := Tr.node.inj e2.2
  exact absurd (congrArg sz e8.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref19 (v0 v1 v2 v3 : Tr) : ¬ c2 v0 (node (node (node v1 v2) (node v3 (node v2 (node v3 v3)))) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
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

theorem ref20 (v0 v1 v2 v3 : Tr) : ¬ c3 v0 (node (node (node v1 v2) (node v3 (node v2 (node v3 v3)))) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref21 (v0 v1 v2 v3 : Tr) : ¬ c1 v0 (node v1 (node (node (node v2 v0) (node v3 (node v0 (node v3 v3)))) (node v1 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref22 (v0 v1 v2 v3 : Tr) : ¬ c2 v0 (node v1 (node (node (node v2 v0) (node v3 (node v0 (node v3 v3)))) (node v1 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref23 (v0 v1 v2 v3 : Tr) : ¬ c3 v0 (node v1 (node (node (node v2 v0) (node v3 (node v0 (node v3 v3)))) (node v1 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref24 (v0 v1 v2 v3 : Tr) : ¬ c1 v0 (node v1 (node v0 (node (node (node v2 v1) (node v3 (node v1 (node v3 v3)))) (node v0 v0)))) := by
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

theorem ref25 (v0 v1 v2 v3 : Tr) : ¬ c2 v0 (node v1 (node v0 (node (node (node v2 v1) (node v3 (node v1 (node v3 v3)))) (node v0 v0)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.2
  exact absurd (congrArg sz e5.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.r _ _)))))

theorem ref26 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node v0 (node v1 (node (node v2 (node v3 (node v0 (node v3 v3)))) (node v1 v1)))) (node v4 v4) := by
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
  have e7 := (e5.2).symm
  subst e7
  exact absurd (congrArg sz e4.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref27 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node v0 (node v1 (node (node v2 (node v3 (node v0 (node v3 v3)))) (node v1 v1)))) (node v4 v4) := by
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
  exact absurd (congrArg sz e4.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref28 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node v0 (node v1 (node (node v2 (node v3 (node v0 (node v3 v3)))) (node v1 v1)))) (node v4 v4) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  exact absurd (congrArg sz e2.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tr (Psub.tr (Psub.l _ _)))))))

theorem ref29 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 v0 (node (node v1 (node v2 (node (node v3 (node v4 (node v1 (node v4 v4)))) (node v2 v2)))) (node v0 v0)) := by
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

theorem ref30 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 v0 (node (node v1 (node v2 (node (node v3 (node v4 (node v1 (node v4 v4)))) (node v2 v2)))) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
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

theorem ref31 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 v0 (node (node v1 (node v2 (node (node v3 (node v4 (node v1 (node v4 v4)))) (node v2 v2)))) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref32 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node v0 (node v1 (node v2 (node v1 v1)))) (node v3 (node (node v2 (node v4 (node (node v0 (node v1 (node v2 (node v1 v1)))) (node v4 v4)))) (node v3 v3))) := by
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

theorem ref33 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node v0 (node v1 (node v2 (node v1 v1)))) (node v3 (node (node v2 (node v4 (node (node v0 (node v1 (node v2 (node v1 v1)))) (node v4 v4)))) (node v3 v3))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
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

theorem ref34 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node v0 (node v1 (node v2 (node v1 v1)))) (node v3 (node (node v2 (node v4 (node (node v0 (node v1 (node v2 (node v1 v1)))) (node v4 v4)))) (node v3 v3))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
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

theorem ref35 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 v0 (node (node v1 (node v2 (node v3 (node v2 v2)))) (node v0 (node (node v3 (node v4 (node (node v1 (node v2 (node v3 (node v2 v2)))) (node v4 v4)))) (node v0 v0)))) := by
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

theorem ref36 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 v0 (node (node v1 (node v2 (node v3 (node v2 v2)))) (node v0 (node (node v3 (node v4 (node (node v1 (node v2 (node v3 (node v2 v2)))) (node v4 v4)))) (node v0 v0)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := e3.1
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

theorem ref37 (v0 v1 : Tr) : ¬ c1 v0 (node v1 v1) := by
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

theorem ref38 (v0 v1 : Tr) : ¬ c2 v0 (node v1 v1) := by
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
  exact absurd (congrArg sz e4.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref39 (v0 v1 : Tr) : ¬ c3 v0 (node v1 v1) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  exact absurd (congrArg sz e2.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tr (Psub.tr (Psub.l _ _)))))))

theorem ref40 (v0 v1 : Tr) : ¬ c1 v0 (node v1 (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref41 (v0 v1 : Tr) : ¬ c2 v0 (node v1 (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref42 (v0 v1 : Tr) : ¬ c3 v0 (node v1 (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref43 (v0 v1 v2 : Tr) : ¬ c1 (node v0 v1) (node v2 (node v1 (node v2 v2))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.r _ _)))

theorem ref44 (v0 v1 v2 : Tr) : ¬ c2 (node v0 v1) (node v2 (node v1 (node v2 v2))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.r _ _)))

theorem ref45 (v0 v1 v2 : Tr) : ¬ c3 (node v0 v1) (node v2 (node v1 (node v2 v2))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.r _ _)))

theorem ref46 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c1 (node (node (node v0 v1) v2) (node (node v3 (node v4 (node v5 (node v4 v4)))) (node v2 (node (node v3 (node v4 (node v5 (node v4 v4)))) (node v3 (node v4 (node v5 (node v4 v4)))))))) (node v6 v6) := by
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
  have e7 := (e5.2).symm
  subst e7
  exact absurd (congrArg sz e4.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref47 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c2 (node (node (node v0 v1) v2) (node (node v3 (node v4 (node v5 (node v4 v4)))) (node v2 (node (node v3 (node v4 (node v5 (node v4 v4)))) (node v3 (node v4 (node v5 (node v4 v4)))))))) (node v6 v6) := by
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
  exact absurd (congrArg sz e4.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref48 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c3 (node (node (node v0 v1) v2) (node (node v3 (node v4 (node v5 (node v4 v4)))) (node v2 (node (node v3 (node v4 (node v5 (node v4 v4)))) (node v3 (node v4 (node v5 (node v4 v4)))))))) (node v6 v6) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  exact absurd (congrArg sz e2.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tr (Psub.tr (Psub.l _ _)))))))

theorem ref49 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c1 v0 (node (node (node (node v1 v2) v3) (node (node v4 (node v5 (node v6 (node v5 v5)))) (node v3 (node (node v4 (node v5 (node v6 (node v5 v5)))) (node v4 (node v5 (node v6 (node v5 v5)))))))) (node v0 v0)) := by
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
  have e7 := e3.2
  subst e7
  have e8 := Tr.node.inj e2.2
  exact absurd (congrArg sz e8.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref50 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c2 v0 (node (node (node (node v1 v2) v3) (node (node v4 (node v5 (node v6 (node v5 v5)))) (node v3 (node (node v4 (node v5 (node v6 (node v5 v5)))) (node v4 (node v5 (node v6 (node v5 v5)))))))) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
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

theorem ref51 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c3 v0 (node (node (node (node v1 v2) v3) (node (node v4 (node v5 (node v6 (node v5 v5)))) (node v3 (node (node v4 (node v5 (node v6 (node v5 v5)))) (node v4 (node v5 (node v6 (node v5 v5)))))))) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref52 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c1 v0 (node v1 (node (node (node (node v2 v3) v0) (node (node v4 (node v5 (node v6 (node v5 v5)))) (node v0 (node (node v4 (node v5 (node v6 (node v5 v5)))) (node v4 (node v5 (node v6 (node v5 v5)))))))) (node v1 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref53 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c2 v0 (node v1 (node (node (node (node v2 v3) v0) (node (node v4 (node v5 (node v6 (node v5 v5)))) (node v0 (node (node v4 (node v5 (node v6 (node v5 v5)))) (node v4 (node v5 (node v6 (node v5 v5)))))))) (node v1 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref54 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c3 v0 (node v1 (node (node (node (node v2 v3) v0) (node (node v4 (node v5 (node v6 (node v5 v5)))) (node v0 (node (node v4 (node v5 (node v6 (node v5 v5)))) (node v4 (node v5 (node v6 (node v5 v5)))))))) (node v1 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref55 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c1 v0 (node v1 (node v0 (node (node (node (node v2 v3) v1) (node (node v4 (node v5 (node v6 (node v5 v5)))) (node v1 (node (node v4 (node v5 (node v6 (node v5 v5)))) (node v4 (node v5 (node v6 (node v5 v5)))))))) (node v0 v0)))) := by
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

theorem ref56 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c2 v0 (node v1 (node v0 (node (node (node (node v2 v3) v1) (node (node v4 (node v5 (node v6 (node v5 v5)))) (node v1 (node (node v4 (node v5 (node v6 (node v5 v5)))) (node v4 (node v5 (node v6 (node v5 v5)))))))) (node v0 v0)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.2
  exact absurd (congrArg sz e5.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.r _ _)))))

theorem ref57 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 (node (node v0 v1) (node (node v2 (node v3 (node v4 (node v3 v3)))) (node v1 (node (node v2 (node v3 (node v4 (node v3 v3)))) (node v2 (node v3 (node v4 (node v3 v3)))))))) (node v5 v5) := by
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
  have e7 := (e5.2).symm
  subst e7
  exact absurd (congrArg sz e4.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref58 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 (node (node v0 v1) (node (node v2 (node v3 (node v4 (node v3 v3)))) (node v1 (node (node v2 (node v3 (node v4 (node v3 v3)))) (node v2 (node v3 (node v4 (node v3 v3)))))))) (node v5 v5) := by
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
  exact absurd (congrArg sz e4.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref59 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c3 (node (node v0 v1) (node (node v2 (node v3 (node v4 (node v3 v3)))) (node v1 (node (node v2 (node v3 (node v4 (node v3 v3)))) (node v2 (node v3 (node v4 (node v3 v3)))))))) (node v5 v5) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  exact absurd (congrArg sz e2.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tr (Psub.tr (Psub.l _ _)))))))

theorem ref60 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 v0 (node (node (node v1 v2) (node (node v3 (node v4 (node v5 (node v4 v4)))) (node v2 (node (node v3 (node v4 (node v5 (node v4 v4)))) (node v3 (node v4 (node v5 (node v4 v4)))))))) (node v0 v0)) := by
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
  have e7 := e3.2
  subst e7
  have e8 := Tr.node.inj e2.2
  exact absurd (congrArg sz e8.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref61 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 v0 (node (node (node v1 v2) (node (node v3 (node v4 (node v5 (node v4 v4)))) (node v2 (node (node v3 (node v4 (node v5 (node v4 v4)))) (node v3 (node v4 (node v5 (node v4 v4)))))))) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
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

theorem ref62 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c3 v0 (node (node (node v1 v2) (node (node v3 (node v4 (node v5 (node v4 v4)))) (node v2 (node (node v3 (node v4 (node v5 (node v4 v4)))) (node v3 (node v4 (node v5 (node v4 v4)))))))) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref63 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 v0 (node v1 (node (node (node v2 v0) (node (node v3 (node v4 (node v5 (node v4 v4)))) (node v0 (node (node v3 (node v4 (node v5 (node v4 v4)))) (node v3 (node v4 (node v5 (node v4 v4)))))))) (node v1 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref64 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 v0 (node v1 (node (node (node v2 v0) (node (node v3 (node v4 (node v5 (node v4 v4)))) (node v0 (node (node v3 (node v4 (node v5 (node v4 v4)))) (node v3 (node v4 (node v5 (node v4 v4)))))))) (node v1 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref65 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c3 v0 (node v1 (node (node (node v2 v0) (node (node v3 (node v4 (node v5 (node v4 v4)))) (node v0 (node (node v3 (node v4 (node v5 (node v4 v4)))) (node v3 (node v4 (node v5 (node v4 v4)))))))) (node v1 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref66 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 v0 (node v1 (node v0 (node (node (node v2 v1) (node (node v3 (node v4 (node v5 (node v4 v4)))) (node v1 (node (node v3 (node v4 (node v5 (node v4 v4)))) (node v3 (node v4 (node v5 (node v4 v4)))))))) (node v0 v0)))) := by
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

theorem ref67 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 v0 (node v1 (node v0 (node (node (node v2 v1) (node (node v3 (node v4 (node v5 (node v4 v4)))) (node v1 (node (node v3 (node v4 (node v5 (node v4 v4)))) (node v3 (node v4 (node v5 (node v4 v4)))))))) (node v0 v0)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.2
  exact absurd (congrArg sz e5.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.r _ _)))))

theorem ref68 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c1 (node v0 (node (node v1 (node v2 (node v3 (node v2 v2)))) (node (node v4 (node v5 (node v0 (node v5 v5)))) (node (node v1 (node v2 (node v3 (node v2 v2)))) (node v1 (node v2 (node v3 (node v2 v2)))))))) (node v6 v6) := by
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
  have e7 := (e5.2).symm
  subst e7
  exact absurd (congrArg sz e4.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref69 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c2 (node v0 (node (node v1 (node v2 (node v3 (node v2 v2)))) (node (node v4 (node v5 (node v0 (node v5 v5)))) (node (node v1 (node v2 (node v3 (node v2 v2)))) (node v1 (node v2 (node v3 (node v2 v2)))))))) (node v6 v6) := by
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
  exact absurd (congrArg sz e4.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref70 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c3 (node v0 (node (node v1 (node v2 (node v3 (node v2 v2)))) (node (node v4 (node v5 (node v0 (node v5 v5)))) (node (node v1 (node v2 (node v3 (node v2 v2)))) (node v1 (node v2 (node v3 (node v2 v2)))))))) (node v6 v6) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  exact absurd (congrArg sz e2.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tr (Psub.tr (Psub.l _ _)))))))

theorem ref71 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c1 v0 (node (node v1 (node (node v2 (node v3 (node v4 (node v3 v3)))) (node (node v5 (node v6 (node v1 (node v6 v6)))) (node (node v2 (node v3 (node v4 (node v3 v3)))) (node v2 (node v3 (node v4 (node v3 v3)))))))) (node v0 v0)) := by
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

theorem ref72 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c2 v0 (node (node v1 (node (node v2 (node v3 (node v4 (node v3 v3)))) (node (node v5 (node v6 (node v1 (node v6 v6)))) (node (node v2 (node v3 (node v4 (node v3 v3)))) (node v2 (node v3 (node v4 (node v3 v3)))))))) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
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

theorem ref73 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c3 v0 (node (node v1 (node (node v2 (node v3 (node v4 (node v3 v3)))) (node (node v5 (node v6 (node v1 (node v6 v6)))) (node (node v2 (node v3 (node v4 (node v3 v3)))) (node v2 (node v3 (node v4 (node v3 v3)))))))) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref74 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c1 (node v0 (node v1 (node v2 (node v1 v1)))) (node v3 (node (node v2 (node (node v4 (node v5 (node v6 (node v5 v5)))) (node (node v0 (node v1 (node v2 (node v1 v1)))) (node (node v4 (node v5 (node v6 (node v5 v5)))) (node v4 (node v5 (node v6 (node v5 v5)))))))) (node v3 v3))) := by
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

theorem ref75 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c2 (node v0 (node v1 (node v2 (node v1 v1)))) (node v3 (node (node v2 (node (node v4 (node v5 (node v6 (node v5 v5)))) (node (node v0 (node v1 (node v2 (node v1 v1)))) (node (node v4 (node v5 (node v6 (node v5 v5)))) (node v4 (node v5 (node v6 (node v5 v5)))))))) (node v3 v3))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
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

theorem ref76 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c3 (node v0 (node v1 (node v2 (node v1 v1)))) (node v3 (node (node v2 (node (node v4 (node v5 (node v6 (node v5 v5)))) (node (node v0 (node v1 (node v2 (node v1 v1)))) (node (node v4 (node v5 (node v6 (node v5 v5)))) (node v4 (node v5 (node v6 (node v5 v5)))))))) (node v3 v3))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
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

theorem ref77 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c1 v0 (node (node v1 (node v2 (node v3 (node v2 v2)))) (node v0 (node (node v3 (node (node v4 (node v5 (node v6 (node v5 v5)))) (node (node v1 (node v2 (node v3 (node v2 v2)))) (node (node v4 (node v5 (node v6 (node v5 v5)))) (node v4 (node v5 (node v6 (node v5 v5)))))))) (node v0 v0)))) := by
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

theorem ref78 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c2 v0 (node (node v1 (node v2 (node v3 (node v2 v2)))) (node v0 (node (node v3 (node (node v4 (node v5 (node v6 (node v5 v5)))) (node (node v1 (node v2 (node v3 (node v2 v2)))) (node (node v4 (node v5 (node v6 (node v5 v5)))) (node v4 (node v5 (node v6 (node v5 v5)))))))) (node v0 v0)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := e3.1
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

theorem ref79 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node (node v0 (node v1 (node v2 (node v1 v1)))) v3) (node v4 (node v3 (node v4 v4))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.r _ _)))

theorem ref80 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node (node v0 (node v1 (node v2 (node v1 v1)))) v3) (node v4 (node v3 (node v4 v4))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.r _ _)))

theorem ref81 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node (node v0 (node v1 (node v2 (node v1 v1)))) v3) (node v4 (node v3 (node v4 v4))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.r _ _)))

theorem ref82 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 (node (node (node v0 v1) v2) (node (node v3 v4) (node v2 (node (node v3 v4) (node v3 v4))))) (node v5 v5) := by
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
  have e7 := (e5.2).symm
  subst e7
  exact absurd (congrArg sz e4.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref83 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 (node (node (node v0 v1) v2) (node (node v3 v4) (node v2 (node (node v3 v4) (node v3 v4))))) (node v5 v5) := by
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
  exact absurd (congrArg sz e4.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref84 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c3 (node (node (node v0 v1) v2) (node (node v3 v4) (node v2 (node (node v3 v4) (node v3 v4))))) (node v5 v5) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  exact absurd (congrArg sz e2.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tr (Psub.tr (Psub.l _ _)))))))

theorem ref85 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 v0 (node (node (node (node v1 v2) v3) (node (node v4 v5) (node v3 (node (node v4 v5) (node v4 v5))))) (node v0 v0)) := by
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
  have e7 := e3.2
  subst e7
  have e8 := Tr.node.inj e2.2
  exact absurd (congrArg sz e8.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref86 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 v0 (node (node (node (node v1 v2) v3) (node (node v4 v5) (node v3 (node (node v4 v5) (node v4 v5))))) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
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

theorem ref87 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c3 v0 (node (node (node (node v1 v2) v3) (node (node v4 v5) (node v3 (node (node v4 v5) (node v4 v5))))) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref88 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 v0 (node v1 (node (node (node (node v2 v3) v0) (node (node v4 v5) (node v0 (node (node v4 v5) (node v4 v5))))) (node v1 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref89 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 v0 (node v1 (node (node (node (node v2 v3) v0) (node (node v4 v5) (node v0 (node (node v4 v5) (node v4 v5))))) (node v1 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref90 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c3 v0 (node v1 (node (node (node (node v2 v3) v0) (node (node v4 v5) (node v0 (node (node v4 v5) (node v4 v5))))) (node v1 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref91 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 v0 (node v1 (node v0 (node (node (node (node v2 v3) v1) (node (node v4 v5) (node v1 (node (node v4 v5) (node v4 v5))))) (node v0 v0)))) := by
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

theorem ref92 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 v0 (node v1 (node v0 (node (node (node (node v2 v3) v1) (node (node v4 v5) (node v1 (node (node v4 v5) (node v4 v5))))) (node v0 v0)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.2
  exact absurd (congrArg sz e5.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.r _ _)))))

theorem ref93 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node (node v0 v1) (node (node v2 v3) (node v1 (node (node v2 v3) (node v2 v3))))) (node v4 v4) := by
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
  have e7 := (e5.2).symm
  subst e7
  exact absurd (congrArg sz e4.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref94 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node (node v0 v1) (node (node v2 v3) (node v1 (node (node v2 v3) (node v2 v3))))) (node v4 v4) := by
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
  exact absurd (congrArg sz e4.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref95 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node (node v0 v1) (node (node v2 v3) (node v1 (node (node v2 v3) (node v2 v3))))) (node v4 v4) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  exact absurd (congrArg sz e2.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tr (Psub.tr (Psub.l _ _)))))))

theorem ref96 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 v0 (node (node (node v1 v2) (node (node v3 v4) (node v2 (node (node v3 v4) (node v3 v4))))) (node v0 v0)) := by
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
  have e7 := e3.2
  subst e7
  have e8 := Tr.node.inj e2.2
  exact absurd (congrArg sz e8.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref97 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 v0 (node (node (node v1 v2) (node (node v3 v4) (node v2 (node (node v3 v4) (node v3 v4))))) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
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

theorem ref98 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 v0 (node (node (node v1 v2) (node (node v3 v4) (node v2 (node (node v3 v4) (node v3 v4))))) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref99 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 v0 (node v1 (node (node (node v2 v0) (node (node v3 v4) (node v0 (node (node v3 v4) (node v3 v4))))) (node v1 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref100 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 v0 (node v1 (node (node (node v2 v0) (node (node v3 v4) (node v0 (node (node v3 v4) (node v3 v4))))) (node v1 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref101 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 v0 (node v1 (node (node (node v2 v0) (node (node v3 v4) (node v0 (node (node v3 v4) (node v3 v4))))) (node v1 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref102 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 v0 (node v1 (node v0 (node (node (node v2 v1) (node (node v3 v4) (node v1 (node (node v3 v4) (node v3 v4))))) (node v0 v0)))) := by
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

theorem ref103 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 v0 (node v1 (node v0 (node (node (node v2 v1) (node (node v3 v4) (node v1 (node (node v3 v4) (node v3 v4))))) (node v0 v0)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.2
  exact absurd (congrArg sz e5.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.r _ _)))))

theorem ref104 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 (node v0 (node (node v1 v2) (node (node v3 (node v4 (node v0 (node v4 v4)))) (node (node v1 v2) (node v1 v2))))) (node v5 v5) := by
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
  have e7 := (e5.2).symm
  subst e7
  exact absurd (congrArg sz e4.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref105 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 (node v0 (node (node v1 v2) (node (node v3 (node v4 (node v0 (node v4 v4)))) (node (node v1 v2) (node v1 v2))))) (node v5 v5) := by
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
  exact absurd (congrArg sz e4.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref106 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c3 (node v0 (node (node v1 v2) (node (node v3 (node v4 (node v0 (node v4 v4)))) (node (node v1 v2) (node v1 v2))))) (node v5 v5) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  exact absurd (congrArg sz e2.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tr (Psub.tr (Psub.l _ _)))))))

theorem ref107 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 v0 (node (node v1 (node (node v2 v3) (node (node v4 (node v5 (node v1 (node v5 v5)))) (node (node v2 v3) (node v2 v3))))) (node v0 v0)) := by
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

theorem ref108 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 v0 (node (node v1 (node (node v2 v3) (node (node v4 (node v5 (node v1 (node v5 v5)))) (node (node v2 v3) (node v2 v3))))) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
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

theorem ref109 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c3 v0 (node (node v1 (node (node v2 v3) (node (node v4 (node v5 (node v1 (node v5 v5)))) (node (node v2 v3) (node v2 v3))))) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref110 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 (node v0 (node v1 (node v2 (node v1 v1)))) (node v3 (node (node v2 (node (node v4 v5) (node (node v0 (node v1 (node v2 (node v1 v1)))) (node (node v4 v5) (node v4 v5))))) (node v3 v3))) := by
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

theorem ref111 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 (node v0 (node v1 (node v2 (node v1 v1)))) (node v3 (node (node v2 (node (node v4 v5) (node (node v0 (node v1 (node v2 (node v1 v1)))) (node (node v4 v5) (node v4 v5))))) (node v3 v3))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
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

theorem ref112 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c3 (node v0 (node v1 (node v2 (node v1 v1)))) (node v3 (node (node v2 (node (node v4 v5) (node (node v0 (node v1 (node v2 (node v1 v1)))) (node (node v4 v5) (node v4 v5))))) (node v3 v3))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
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

theorem ref113 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 v0 (node (node v1 (node v2 (node v3 (node v2 v2)))) (node v0 (node (node v3 (node (node v4 v5) (node (node v1 (node v2 (node v3 (node v2 v2)))) (node (node v4 v5) (node v4 v5))))) (node v0 v0)))) := by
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
  exact absurd (congrArg sz e13.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref114 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 v0 (node (node v1 (node v2 (node v3 (node v2 v2)))) (node v0 (node (node v3 (node (node v4 v5) (node (node v1 (node v2 (node v3 (node v2 v2)))) (node (node v4 v5) (node v4 v5))))) (node v0 v0)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := e3.1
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
  exact absurd (congrArg sz e13.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref115 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node v0 v1) v2) (node v3 (node v2 (node v3 v3))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.r _ _)))

theorem ref116 (v0 v1 v2 v3 : Tr) : ¬ c2 (node (node v0 v1) v2) (node v3 (node v2 (node v3 v3))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.r _ _)))

theorem ref117 (v0 v1 v2 v3 : Tr) : ¬ c3 (node (node v0 v1) v2) (node v3 (node v2 (node v3 v3))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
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
  · obtain ⟨p1005, p1006, p1007, ea, eb⟩ := c2_elim hc2
    have e3 := ea
    subst e3
    have e4 := (eb).symm
    subst e4
    rw [op_c2 v0 p1006 p1007 hc1]
    exact (nf_r (nf_l hv1))
  by_cases hc3 : c3 v0 v1
  · obtain ⟨p1008, p1009, p1010, p1011, ea, eb⟩ := c3_elim hc3
    have e5 := ea
    subst e5
    have e6 := (eb).symm
    subst e6
    rw [op_c3 v0 p1009 p1010 p1011 hc1 hc2]
    exact (nf_mk (nf_l (nf_l (nf_r (nf_r hv1)))) (nf_mk (nf_l (nf_r (nf_l (nf_r (nf_r hv1))))) (nf_mk (nf_l hv1) (nf_mk (nf_l (nf_r (nf_l (nf_r (nf_r hv1))))) (nf_l (nf_r (nf_l (nf_r (nf_r hv1))))) (nf_c1 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r hv1))))))) (nf_c2 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r hv1))))))) (nf_c3 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r hv1)))))))) (nf_c1 (nf_r (nf_r (nf_l (nf_r (nf_r hv1)))))) (nf_c2 (nf_r (nf_r (nf_l (nf_r (nf_r hv1)))))) (nf_c3 (nf_r (nf_r (nf_l (nf_r (nf_r hv1))))))) (nf_c1 (nf_r (nf_l (nf_r (nf_r hv1))))) (nf_c2 (nf_r (nf_l (nf_r (nf_r hv1))))) (nf_c3 (nf_r (nf_l (nf_r (nf_r hv1)))))) (nf_c1 (nf_l (nf_r (nf_r hv1)))) (nf_c2 (nf_l (nf_r (nf_r hv1)))) (nf_c3 (nf_l (nf_r (nf_r hv1)))))
  rw [op_free hc1 hc2 hc3]
  exact nf_mk hv0 hv1 hc1 hc2 hc3

theorem law (v0 v1 v2 v3 : Tr) (hv0 : NF v0) (hv1 : NF v1) (hv2 : NF v2) (hv3 : NF v3) : v0 = (op v1 (op (op (op v2 v3) v0) (op v1 (op v0 (op v1 v1))))) := by
  by_cases hm7 : c1 v2 v3
  · obtain ⟨p1012, p1013, p1014, p1015, ea8, eb9⟩ := c1_elim hm7
    have e10 := ea8
    subst e10
    have e11 := (eb9).symm
    subst e11
    rw [op_c1 v2 p1013 p1014 p1015]
    by_cases hm12 : c1 p1015 v0
    · obtain ⟨p1016, p1017, p1018, p1019, ea13, eb14⟩ := c1_elim hm12
      have e15 := ea13
      subst e15
      have e16 := (eb14).symm
      subst e16
      rw [op_c1 p1015 p1017 p1018 p1019]
      have hn17 := ref1 v1
      have hn18 := ref2 v1
      have hn19 := ref3 v1
      rw [op_free hn17 hn18 hn19]
      have hn20 := ref4 p1017 p1018 p1019 p1015 v1
      have hn21 := ref5 p1017 p1018 p1019 p1015 v1
      have hn22 := ref6 p1017 p1018 p1019 p1015 v1
      rw [op_free hn20 hn21 hn22]
      have hn23 := ref7 v1 p1017 p1018 p1019 p1015
      have hn24 := ref8 v1 p1017 p1018 p1019 p1015
      have hn25 := ref9 v1 p1017 p1018 p1019 p1015
      rw [op_free hn23 hn24 hn25]
      have hn26 := ref10 p1019 v1 p1017 p1018 p1015
      have hn27 := ref11 p1019 v1 p1017 p1018 p1015
      have hn28 := ref12 p1019 v1 p1017 p1018 p1015
      rw [op_free hn26 hn27 hn28]
      have hn29 := ref13 v1 p1019 p1017 p1018 p1015
      have hn30 := ref14 v1 p1019 p1017 p1018 p1015
      rw [op_c3 v1 p1019 (node (node p1017 p1018) p1019) p1015 hn29 hn30]
    by_cases hm31 : c2 p1015 v0
    · obtain ⟨p1020, p1021, p1022, ea32, eb33⟩ := c2_elim hm31
      have e34 := ea32
      subst e34
      have e35 := (eb33).symm
      subst e35
      rw [op_c2 p1015 p1021 p1022 hm12]
      have hn36 := ref1 v1
      have hn37 := ref2 v1
      have hn38 := ref3 v1
      rw [op_free hn36 hn37 hn38]
      have hn39 := ref15 p1021 p1022 p1015 v1
      have hn40 := ref16 p1021 p1022 p1015 v1
      have hn41 := ref17 p1021 p1022 p1015 v1
      rw [op_free hn39 hn40 hn41]
      have hn42 := ref18 v1 p1021 p1022 p1015
      have hn43 := ref19 v1 p1021 p1022 p1015
      have hn44 := ref20 v1 p1021 p1022 p1015
      rw [op_free hn42 hn43 hn44]
      have hn45 := ref21 p1022 v1 p1021 p1015
      have hn46 := ref22 p1022 v1 p1021 p1015
      have hn47 := ref23 p1022 v1 p1021 p1015
      rw [op_free hn45 hn46 hn47]
      have hn48 := ref24 v1 p1022 p1021 p1015
      have hn49 := ref25 v1 p1022 p1021 p1015
      rw [op_c3 v1 p1022 (node p1021 p1022) p1015 hn48 hn49]
    by_cases hm50 : c3 p1015 v0
    · obtain ⟨p1023, p1024, p1025, p1026, ea51, eb52⟩ := c3_elim hm50
      have e53 := ea51
      subst e53
      have e54 := (eb52).symm
      subst e54
      rw [op_c3 p1015 p1024 p1025 p1026 hm12 hm31]
      have hn55 := ref1 v1
      have hn56 := ref2 v1
      have hn57 := ref3 v1
      rw [op_free hn55 hn56 hn57]
      have hn58 := ref26 p1024 p1015 p1025 p1026 v1
      have hn59 := ref27 p1024 p1015 p1025 p1026 v1
      have hn60 := ref28 p1024 p1015 p1025 p1026 v1
      rw [op_free hn58 hn59 hn60]
      have hn61 := ref29 v1 p1024 p1015 p1025 p1026
      have hn62 := ref30 v1 p1024 p1015 p1025 p1026
      have hn63 := ref31 v1 p1024 p1015 p1025 p1026
      rw [op_free hn61 hn62 hn63]
      have hn64 := ref32 p1025 p1026 p1024 v1 p1015
      have hn65 := ref33 p1025 p1026 p1024 v1 p1015
      have hn66 := ref34 p1025 p1026 p1024 v1 p1015
      rw [op_free hn64 hn65 hn66]
      have hn67 := ref35 v1 p1025 p1026 p1024 p1015
      have hn68 := ref36 v1 p1025 p1026 p1024 p1015
      rw [op_c3 v1 (node p1025 (node p1026 (node p1024 (node p1026 p1026)))) p1024 p1015 hn67 hn68]
    rw [op_free hm12 hm31 hm50]
    have hn69 := ref1 v1
    have hn70 := ref2 v1
    have hn71 := ref3 v1
    rw [op_free hn69 hn70 hn71]
    have hn72 := ref37 v0 v1
    have hn73 := ref38 v0 v1
    have hn74 := ref39 v0 v1
    rw [op_free hn72 hn73 hn74]
    have hn75 := ref40 v1 v0
    have hn76 := ref41 v1 v0
    have hn77 := ref42 v1 v0
    rw [op_free hn75 hn76 hn77]
    have hn78 := ref43 p1015 v0 v1
    have hn79 := ref44 p1015 v0 v1
    have hn80 := ref45 p1015 v0 v1
    rw [op_free hn78 hn79 hn80]
    by_cases hm81 : c1 v1 (node (node p1015 v0) (node v1 (node v0 (node v1 v1))))
    · obtain ⟨p1027, p1028, p1029, p1030, ea82, eb83⟩ := c1_elim hm81
      have e84 := ea82
      subst e84
      have e85 := Tr.node.inj eb83
      have e86 := Tr.node.inj e85.1
      have e87 := (e86.1).symm
      subst e87
      have e88 := e86.2
      subst e88
      rw [op_c1 v1 p1028 p1029 v0]
    rw [op_c2 v1 p1015 v0 hm81]
  by_cases hm89 : c2 v2 v3
  · obtain ⟨p1031, p1032, p1033, ea90, eb91⟩ := c2_elim hm89
    have e92 := ea90
    subst e92
    have e93 := (eb91).symm
    subst e93
    rw [op_c2 v2 p1032 p1033 hm7]
    by_cases hm94 : c1 p1033 v0
    · obtain ⟨p1034, p1035, p1036, p1037, ea95, eb96⟩ := c1_elim hm94
      have e97 := ea95
      subst e97
      have e98 := (eb96).symm
      subst e98
      rw [op_c1 p1033 p1035 p1036 p1037]
      have hn99 := ref1 v1
      have hn100 := ref2 v1
      have hn101 := ref3 v1
      rw [op_free hn99 hn100 hn101]
      have hn102 := ref4 p1035 p1036 p1037 p1033 v1
      have hn103 := ref5 p1035 p1036 p1037 p1033 v1
      have hn104 := ref6 p1035 p1036 p1037 p1033 v1
      rw [op_free hn102 hn103 hn104]
      have hn105 := ref7 v1 p1035 p1036 p1037 p1033
      have hn106 := ref8 v1 p1035 p1036 p1037 p1033
      have hn107 := ref9 v1 p1035 p1036 p1037 p1033
      rw [op_free hn105 hn106 hn107]
      have hn108 := ref10 p1037 v1 p1035 p1036 p1033
      have hn109 := ref11 p1037 v1 p1035 p1036 p1033
      have hn110 := ref12 p1037 v1 p1035 p1036 p1033
      rw [op_free hn108 hn109 hn110]
      have hn111 := ref13 v1 p1037 p1035 p1036 p1033
      have hn112 := ref14 v1 p1037 p1035 p1036 p1033
      rw [op_c3 v1 p1037 (node (node p1035 p1036) p1037) p1033 hn111 hn112]
    by_cases hm113 : c2 p1033 v0
    · obtain ⟨p1038, p1039, p1040, ea114, eb115⟩ := c2_elim hm113
      have e116 := ea114
      subst e116
      have e117 := (eb115).symm
      subst e117
      rw [op_c2 p1033 p1039 p1040 hm94]
      have hn118 := ref1 v1
      have hn119 := ref2 v1
      have hn120 := ref3 v1
      rw [op_free hn118 hn119 hn120]
      have hn121 := ref15 p1039 p1040 p1033 v1
      have hn122 := ref16 p1039 p1040 p1033 v1
      have hn123 := ref17 p1039 p1040 p1033 v1
      rw [op_free hn121 hn122 hn123]
      have hn124 := ref18 v1 p1039 p1040 p1033
      have hn125 := ref19 v1 p1039 p1040 p1033
      have hn126 := ref20 v1 p1039 p1040 p1033
      rw [op_free hn124 hn125 hn126]
      have hn127 := ref21 p1040 v1 p1039 p1033
      have hn128 := ref22 p1040 v1 p1039 p1033
      have hn129 := ref23 p1040 v1 p1039 p1033
      rw [op_free hn127 hn128 hn129]
      have hn130 := ref24 v1 p1040 p1039 p1033
      have hn131 := ref25 v1 p1040 p1039 p1033
      rw [op_c3 v1 p1040 (node p1039 p1040) p1033 hn130 hn131]
    by_cases hm132 : c3 p1033 v0
    · obtain ⟨p1041, p1042, p1043, p1044, ea133, eb134⟩ := c3_elim hm132
      have e135 := ea133
      subst e135
      have e136 := (eb134).symm
      subst e136
      rw [op_c3 p1033 p1042 p1043 p1044 hm94 hm113]
      have hn137 := ref1 v1
      have hn138 := ref2 v1
      have hn139 := ref3 v1
      rw [op_free hn137 hn138 hn139]
      have hn140 := ref26 p1042 p1033 p1043 p1044 v1
      have hn141 := ref27 p1042 p1033 p1043 p1044 v1
      have hn142 := ref28 p1042 p1033 p1043 p1044 v1
      rw [op_free hn140 hn141 hn142]
      have hn143 := ref29 v1 p1042 p1033 p1043 p1044
      have hn144 := ref30 v1 p1042 p1033 p1043 p1044
      have hn145 := ref31 v1 p1042 p1033 p1043 p1044
      rw [op_free hn143 hn144 hn145]
      have hn146 := ref32 p1043 p1044 p1042 v1 p1033
      have hn147 := ref33 p1043 p1044 p1042 v1 p1033
      have hn148 := ref34 p1043 p1044 p1042 v1 p1033
      rw [op_free hn146 hn147 hn148]
      have hn149 := ref35 v1 p1043 p1044 p1042 p1033
      have hn150 := ref36 v1 p1043 p1044 p1042 p1033
      rw [op_c3 v1 (node p1043 (node p1044 (node p1042 (node p1044 p1044)))) p1042 p1033 hn149 hn150]
    rw [op_free hm94 hm113 hm132]
    have hn151 := ref1 v1
    have hn152 := ref2 v1
    have hn153 := ref3 v1
    rw [op_free hn151 hn152 hn153]
    have hn154 := ref37 v0 v1
    have hn155 := ref38 v0 v1
    have hn156 := ref39 v0 v1
    rw [op_free hn154 hn155 hn156]
    have hn157 := ref40 v1 v0
    have hn158 := ref41 v1 v0
    have hn159 := ref42 v1 v0
    rw [op_free hn157 hn158 hn159]
    have hn160 := ref43 p1033 v0 v1
    have hn161 := ref44 p1033 v0 v1
    have hn162 := ref45 p1033 v0 v1
    rw [op_free hn160 hn161 hn162]
    by_cases hm163 : c1 v1 (node (node p1033 v0) (node v1 (node v0 (node v1 v1))))
    · obtain ⟨p1045, p1046, p1047, p1048, ea164, eb165⟩ := c1_elim hm163
      have e166 := ea164
      subst e166
      have e167 := Tr.node.inj eb165
      have e168 := Tr.node.inj e167.1
      have e169 := (e168.1).symm
      subst e169
      have e170 := e168.2
      subst e170
      rw [op_c1 v1 p1046 p1047 v0]
    rw [op_c2 v1 p1033 v0 hm163]
  by_cases hm171 : c3 v2 v3
  · obtain ⟨p1049, p1050, p1051, p1052, ea172, eb173⟩ := c3_elim hm171
    have e174 := ea172
    subst e174
    have e175 := (eb173).symm
    subst e175
    rw [op_c3 v2 p1050 p1051 p1052 hm7 hm89]
    by_cases hm176 : c1 (node p1051 (node p1052 (node p1050 (node p1052 p1052)))) v0
    · obtain ⟨p1053, p1054, p1055, p1056, ea177, eb178⟩ := c1_elim hm176
      have e179 := ea177
      subst e179
      have e180 := (eb178).symm
      subst e180
      rw [op_c1 (node p1051 (node p1052 (node p1050 (node p1052 p1052)))) p1054 p1055 p1056]
      have hn181 := ref1 v1
      have hn182 := ref2 v1
      have hn183 := ref3 v1
      rw [op_free hn181 hn182 hn183]
      have hn184 := ref46 p1054 p1055 p1056 p1051 p1052 p1050 v1
      have hn185 := ref47 p1054 p1055 p1056 p1051 p1052 p1050 v1
      have hn186 := ref48 p1054 p1055 p1056 p1051 p1052 p1050 v1
      rw [op_free hn184 hn185 hn186]
      have hn187 := ref49 v1 p1054 p1055 p1056 p1051 p1052 p1050
      have hn188 := ref50 v1 p1054 p1055 p1056 p1051 p1052 p1050
      have hn189 := ref51 v1 p1054 p1055 p1056 p1051 p1052 p1050
      rw [op_free hn187 hn188 hn189]
      have hn190 := ref52 p1056 v1 p1054 p1055 p1051 p1052 p1050
      have hn191 := ref53 p1056 v1 p1054 p1055 p1051 p1052 p1050
      have hn192 := ref54 p1056 v1 p1054 p1055 p1051 p1052 p1050
      rw [op_free hn190 hn191 hn192]
      have hn193 := ref55 v1 p1056 p1054 p1055 p1051 p1052 p1050
      have hn194 := ref56 v1 p1056 p1054 p1055 p1051 p1052 p1050
      rw [op_c3 v1 p1056 (node (node p1054 p1055) p1056) (node p1051 (node p1052 (node p1050 (node p1052 p1052)))) hn193 hn194]
    by_cases hm195 : c2 (node p1051 (node p1052 (node p1050 (node p1052 p1052)))) v0
    · obtain ⟨p1057, p1058, p1059, ea196, eb197⟩ := c2_elim hm195
      have e198 := ea196
      subst e198
      have e199 := (eb197).symm
      subst e199
      rw [op_c2 (node p1051 (node p1052 (node p1050 (node p1052 p1052)))) p1058 p1059 hm176]
      have hn200 := ref1 v1
      have hn201 := ref2 v1
      have hn202 := ref3 v1
      rw [op_free hn200 hn201 hn202]
      have hn203 := ref57 p1058 p1059 p1051 p1052 p1050 v1
      have hn204 := ref58 p1058 p1059 p1051 p1052 p1050 v1
      have hn205 := ref59 p1058 p1059 p1051 p1052 p1050 v1
      rw [op_free hn203 hn204 hn205]
      have hn206 := ref60 v1 p1058 p1059 p1051 p1052 p1050
      have hn207 := ref61 v1 p1058 p1059 p1051 p1052 p1050
      have hn208 := ref62 v1 p1058 p1059 p1051 p1052 p1050
      rw [op_free hn206 hn207 hn208]
      have hn209 := ref63 p1059 v1 p1058 p1051 p1052 p1050
      have hn210 := ref64 p1059 v1 p1058 p1051 p1052 p1050
      have hn211 := ref65 p1059 v1 p1058 p1051 p1052 p1050
      rw [op_free hn209 hn210 hn211]
      have hn212 := ref66 v1 p1059 p1058 p1051 p1052 p1050
      have hn213 := ref67 v1 p1059 p1058 p1051 p1052 p1050
      rw [op_c3 v1 p1059 (node p1058 p1059) (node p1051 (node p1052 (node p1050 (node p1052 p1052)))) hn212 hn213]
    by_cases hm214 : c3 (node p1051 (node p1052 (node p1050 (node p1052 p1052)))) v0
    · obtain ⟨p1060, p1061, p1062, p1063, ea215, eb216⟩ := c3_elim hm214
      have e217 := ea215
      subst e217
      have e218 := (eb216).symm
      subst e218
      rw [op_c3 (node p1051 (node p1052 (node p1050 (node p1052 p1052)))) p1061 p1062 p1063 hm176 hm195]
      have hn219 := ref1 v1
      have hn220 := ref2 v1
      have hn221 := ref3 v1
      rw [op_free hn219 hn220 hn221]
      have hn222 := ref68 p1061 p1051 p1052 p1050 p1062 p1063 v1
      have hn223 := ref69 p1061 p1051 p1052 p1050 p1062 p1063 v1
      have hn224 := ref70 p1061 p1051 p1052 p1050 p1062 p1063 v1
      rw [op_free hn222 hn223 hn224]
      have hn225 := ref71 v1 p1061 p1051 p1052 p1050 p1062 p1063
      have hn226 := ref72 v1 p1061 p1051 p1052 p1050 p1062 p1063
      have hn227 := ref73 v1 p1061 p1051 p1052 p1050 p1062 p1063
      rw [op_free hn225 hn226 hn227]
      have hn228 := ref74 p1062 p1063 p1061 v1 p1051 p1052 p1050
      have hn229 := ref75 p1062 p1063 p1061 v1 p1051 p1052 p1050
      have hn230 := ref76 p1062 p1063 p1061 v1 p1051 p1052 p1050
      rw [op_free hn228 hn229 hn230]
      have hn231 := ref77 v1 p1062 p1063 p1061 p1051 p1052 p1050
      have hn232 := ref78 v1 p1062 p1063 p1061 p1051 p1052 p1050
      rw [op_c3 v1 (node p1062 (node p1063 (node p1061 (node p1063 p1063)))) p1061 (node p1051 (node p1052 (node p1050 (node p1052 p1052)))) hn231 hn232]
    rw [op_free hm176 hm195 hm214]
    have hn233 := ref1 v1
    have hn234 := ref2 v1
    have hn235 := ref3 v1
    rw [op_free hn233 hn234 hn235]
    have hn236 := ref37 v0 v1
    have hn237 := ref38 v0 v1
    have hn238 := ref39 v0 v1
    rw [op_free hn236 hn237 hn238]
    have hn239 := ref40 v1 v0
    have hn240 := ref41 v1 v0
    have hn241 := ref42 v1 v0
    rw [op_free hn239 hn240 hn241]
    have hn242 := ref79 p1051 p1052 p1050 v0 v1
    have hn243 := ref80 p1051 p1052 p1050 v0 v1
    have hn244 := ref81 p1051 p1052 p1050 v0 v1
    rw [op_free hn242 hn243 hn244]
    rw [op_c1 v1 p1051 (node p1052 (node p1050 (node p1052 p1052))) v0]
  rw [op_free hm7 hm89 hm171]
  by_cases hm245 : c1 (node v2 v3) v0
  · obtain ⟨p1064, p1065, p1066, p1067, ea246, eb247⟩ := c1_elim hm245
    have e248 := ea246
    subst e248
    have e249 := (eb247).symm
    subst e249
    rw [op_c1 (node v2 v3) p1065 p1066 p1067]
    have hn250 := ref1 v1
    have hn251 := ref2 v1
    have hn252 := ref3 v1
    rw [op_free hn250 hn251 hn252]
    have hn253 := ref82 p1065 p1066 p1067 v2 v3 v1
    have hn254 := ref83 p1065 p1066 p1067 v2 v3 v1
    have hn255 := ref84 p1065 p1066 p1067 v2 v3 v1
    rw [op_free hn253 hn254 hn255]
    have hn256 := ref85 v1 p1065 p1066 p1067 v2 v3
    have hn257 := ref86 v1 p1065 p1066 p1067 v2 v3
    have hn258 := ref87 v1 p1065 p1066 p1067 v2 v3
    rw [op_free hn256 hn257 hn258]
    have hn259 := ref88 p1067 v1 p1065 p1066 v2 v3
    have hn260 := ref89 p1067 v1 p1065 p1066 v2 v3
    have hn261 := ref90 p1067 v1 p1065 p1066 v2 v3
    rw [op_free hn259 hn260 hn261]
    have hn262 := ref91 v1 p1067 p1065 p1066 v2 v3
    have hn263 := ref92 v1 p1067 p1065 p1066 v2 v3
    rw [op_c3 v1 p1067 (node (node p1065 p1066) p1067) (node v2 v3) hn262 hn263]
  by_cases hm264 : c2 (node v2 v3) v0
  · obtain ⟨p1068, p1069, p1070, ea265, eb266⟩ := c2_elim hm264
    have e267 := ea265
    subst e267
    have e268 := (eb266).symm
    subst e268
    rw [op_c2 (node v2 v3) p1069 p1070 hm245]
    have hn269 := ref1 v1
    have hn270 := ref2 v1
    have hn271 := ref3 v1
    rw [op_free hn269 hn270 hn271]
    have hn272 := ref93 p1069 p1070 v2 v3 v1
    have hn273 := ref94 p1069 p1070 v2 v3 v1
    have hn274 := ref95 p1069 p1070 v2 v3 v1
    rw [op_free hn272 hn273 hn274]
    have hn275 := ref96 v1 p1069 p1070 v2 v3
    have hn276 := ref97 v1 p1069 p1070 v2 v3
    have hn277 := ref98 v1 p1069 p1070 v2 v3
    rw [op_free hn275 hn276 hn277]
    have hn278 := ref99 p1070 v1 p1069 v2 v3
    have hn279 := ref100 p1070 v1 p1069 v2 v3
    have hn280 := ref101 p1070 v1 p1069 v2 v3
    rw [op_free hn278 hn279 hn280]
    have hn281 := ref102 v1 p1070 p1069 v2 v3
    have hn282 := ref103 v1 p1070 p1069 v2 v3
    rw [op_c3 v1 p1070 (node p1069 p1070) (node v2 v3) hn281 hn282]
  by_cases hm283 : c3 (node v2 v3) v0
  · obtain ⟨p1071, p1072, p1073, p1074, ea284, eb285⟩ := c3_elim hm283
    have e286 := ea284
    subst e286
    have e287 := (eb285).symm
    subst e287
    rw [op_c3 (node v2 v3) p1072 p1073 p1074 hm245 hm264]
    have hn288 := ref1 v1
    have hn289 := ref2 v1
    have hn290 := ref3 v1
    rw [op_free hn288 hn289 hn290]
    have hn291 := ref104 p1072 v2 v3 p1073 p1074 v1
    have hn292 := ref105 p1072 v2 v3 p1073 p1074 v1
    have hn293 := ref106 p1072 v2 v3 p1073 p1074 v1
    rw [op_free hn291 hn292 hn293]
    have hn294 := ref107 v1 p1072 v2 v3 p1073 p1074
    have hn295 := ref108 v1 p1072 v2 v3 p1073 p1074
    have hn296 := ref109 v1 p1072 v2 v3 p1073 p1074
    rw [op_free hn294 hn295 hn296]
    have hn297 := ref110 p1073 p1074 p1072 v1 v2 v3
    have hn298 := ref111 p1073 p1074 p1072 v1 v2 v3
    have hn299 := ref112 p1073 p1074 p1072 v1 v2 v3
    rw [op_free hn297 hn298 hn299]
    have hn300 := ref113 v1 p1073 p1074 p1072 v2 v3
    have hn301 := ref114 v1 p1073 p1074 p1072 v2 v3
    rw [op_c3 v1 (node p1073 (node p1074 (node p1072 (node p1074 p1074)))) p1072 (node v2 v3) hn300 hn301]
  rw [op_free hm245 hm264 hm283]
  have hn302 := ref1 v1
  have hn303 := ref2 v1
  have hn304 := ref3 v1
  rw [op_free hn302 hn303 hn304]
  have hn305 := ref37 v0 v1
  have hn306 := ref38 v0 v1
  have hn307 := ref39 v0 v1
  rw [op_free hn305 hn306 hn307]
  have hn308 := ref40 v1 v0
  have hn309 := ref41 v1 v0
  have hn310 := ref42 v1 v0
  rw [op_free hn308 hn309 hn310]
  have hn311 := ref115 v2 v3 v0 v1
  have hn312 := ref116 v2 v3 v0 v1
  have hn313 := ref117 v2 v3 v0 v1
  rw [op_free hn311 hn312 hn313]
  rw [op_c1 v1 v2 v3 v0]

abbrev M : Type := {t : Tr // NF t}
def mop (a b : M) : M := ⟨op a.1 b.1, op_nf a.2 b.2⟩
theorem law_M (v0 v1 v2 v3 : M) : v0 = (mop v1 (mop (mop (mop v2 v3) v0) (mop v1 (mop v0 (mop v1 v1))))) :=
  Subtype.ext (law v0.1 v1.1 v2.1 v3.1 v0.2 v1.2 v2.2 v3.2)

/-- the model: an infinite magma (a copy of Nat inside) in which  x = y*(((z*w)*x)*(y*(x*(y*y))))  holds -/
theorem model : ∃ (M : Type) (f : M → M → M) (e : Nat → M), (∀ i j : Nat, e i = e j → i = j) ∧
    ∀ (v0 v1 v2 v3 : M), v0 = (f v1 (f (f (f v2 v3) v0) (f v1 (f v0 (f v1 v1))))) :=
  ⟨M, mop, fun i => ⟨leaf i, trivial⟩, fun i j h => Tr.leaf.inj (congrArg Subtype.val h), law_M⟩

end MDLab.TM10.A361718078c

#print axioms MDLab.TM10.A361718078c.model
