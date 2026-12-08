/-!
# A term model for  x = (y*x)*((x*((z*(y*y))*y))*y)  (2 rules; mode nf; the law itself)

Written by p8/leanmodel10.py from an exact completion (p8/kb9.py).  Carrier: the binary trees in normal form (no subterm is an instance of a left side);
product: the first rule whose left side the pair matches, else the node.  Core Lean 4, no imports.
-/

set_option linter.unusedVariables false

namespace MDLab.TM10.A6551e16a07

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

/-- rule 1:  (node X0 X1) * (node (node X1 (node (node X2 (node X0 X0)) X0)) X0)  ->  X1 -/
def c1 (a b : Tr) : Prop := a = (node (l a) (r a)) ∧ b = (node (node (r a) (node (node (l (l (r (l b)))) (node (l a) (l a))) (l a))) (l a))

instance (a b : Tr) : Decidable (c1 a b) := by unfold c1; exact inferInstance

theorem c1_elim {a b : Tr} (h : c1 a b) : ∃ X0 X1 X2, a = (node X0 X1) ∧ b = (node (node X1 (node (node X2 (node X0 X0)) X0)) X0) :=
  ⟨(l a), (r a), (l (l (r (l b)))), h.1, h.2⟩

theorem c1_intro (X0 X1 X2 : Tr) : c1 (node X0 X1) (node (node X1 (node (node X2 (node X0 X0)) X0)) X0) := by
  simp [c1, l, r]

/-- rule 2:  X0 * (node (node (node (node X0 (node (node X1 (node X2 X2)) X2)) X2) (node (node X3 (node X4 X4)) X4)) X4)  ->  (node (node X0 (node (node X1 (node X2 X2)) X2)) X2) -/
def c2 (a b : Tr) : Prop := b = (node (node (node (node a (node (node (l (l (r (l (l (l b)))))) (node (l (r (l (r (l (l (l b))))))) (l (r (l (r (l (l (l b))))))))) (l (r (l (r (l (l (l b))))))))) (l (r (l (r (l (l (l b)))))))) (node (node (l (l (r (l b)))) (node (l (r (l (r (l b))))) (l (r (l (r (l b))))))) (l (r (l (r (l b))))))) (l (r (l (r (l b))))))

instance (a b : Tr) : Decidable (c2 a b) := by unfold c2; exact inferInstance

theorem c2_elim {a b : Tr} (h : c2 a b) : ∃ X0 X1 X2 X3 X4, a = X0 ∧ b = (node (node (node (node X0 (node (node X1 (node X2 X2)) X2)) X2) (node (node X3 (node X4 X4)) X4)) X4) :=
  ⟨a, (l (l (r (l (l (l b)))))), (l (r (l (r (l (l (l b))))))), (l (l (r (l b)))), (l (r (l (r (l b))))), rfl, h⟩

theorem c2_intro (X0 X1 X2 X3 X4 : Tr) : c2 X0 (node (node (node (node X0 (node (node X1 (node X2 X2)) X2)) X2) (node (node X3 (node X4 X4)) X4)) X4) := by
  simp [c2, l, r]

def op (a b : Tr) : Tr := if c1 a b then (r a) else if c2 a b then (node (node a (node (node (l (l (r (l (l (l b)))))) (node (l (r (l (r (l (l (l b))))))) (l (r (l (r (l (l (l b))))))))) (l (r (l (r (l (l (l b))))))))) (l (r (l (r (l (l (l b)))))))) else node a b

theorem op_free {a b : Tr} (h1 : ¬ c1 a b) (h2 : ¬ c2 a b) : op a b = node a b := by
  rw [op, ite_eq_right h1, ite_eq_right h2]

theorem op_c1 (X0 X1 X2 : Tr)  : op (node X0 X1) (node (node X1 (node (node X2 (node X0 X0)) X0)) X0) = X1 := by
  rw [op, if_pos (c1_intro X0 X1 X2)] <;> rfl

theorem op_c2 (X0 X1 X2 X3 X4 : Tr) (h1 : ¬ c1 X0 (node (node (node (node X0 (node (node X1 (node X2 X2)) X2)) X2) (node (node X3 (node X4 X4)) X4)) X4)) : op X0 (node (node (node (node X0 (node (node X1 (node X2 X2)) X2)) X2) (node (node X3 (node X4 X4)) X4)) X4) = (node (node X0 (node (node X1 (node X2 X2)) X2)) X2) := by
  rw [op, ite_eq_right h1, if_pos (c2_intro X0 X1 X2 X3 X4)] <;> rfl

/-- normal form: no subterm is an instance of a left side -/
def NF : Tr → Prop
  | leaf _ => True
  | node a b => NF a ∧ NF b ∧ ¬ c1 a b ∧ ¬ c2 a b

theorem nf_l {a b : Tr} (h : NF (node a b)) : NF a := h.1

theorem nf_r {a b : Tr} (h : NF (node a b)) : NF b := h.2.1

theorem nf_c1 {a b : Tr} (h : NF (node a b)) : ¬ c1 a b := h.2.2.1

theorem nf_c2 {a b : Tr} (h : NF (node a b)) : ¬ c2 a b := h.2.2.2

theorem nf_mk {a b : Tr} (ha : NF a) (hb : NF b) (h1 : ¬ c1 a b) (h2 : ¬ c2 a b) : NF (node a b) := by
  unfold NF; exact ⟨ha, hb, h1, h2⟩

attribute [irreducible] op c1 c2

theorem ref1 (v0 v1 : Tr) : ¬ c1 (node v0 v1) (node v0 v1) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := e1.2
  subst e3
  have e4 := Tr.node.inj eb
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tr (Psub.l _ _))))))

theorem ref2 (v0 v1 : Tr) : ¬ c2 (node v0 v1) (node v0 v1) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref3 (v0 v1 v2 : Tr) : ¬ c1 v0 (node (node v1 v2) (node v1 v2)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := e3.1
  subst e4
  have e5 := (e3.2).symm
  subst e5
  exact absurd (congrArg sz e2.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tr (Psub.l _ _))))))

theorem ref4 (v0 v1 v2 : Tr) : ¬ c2 v0 (node (node v1 v2) (node v1 v2)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := (e3.1).symm
  subst e4
  have e5 := (e3.2).symm
  subst e5
  exact absurd (congrArg sz e2.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tr (Psub.l _ _))))))

theorem ref5 (v0 v1 v2 : Tr) : ¬ c1 (node v0 (node (node v1 v2) (node v1 v2))) (node v1 v2) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := e1.2
  subst e3
  have e4 := Tr.node.inj eb
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref6 (v0 v1 v2 : Tr) : ¬ c2 (node v0 (node (node v1 v2) (node v1 v2))) (node v1 v2) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _))))))))

theorem ref7 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node v0 (node (node v1 (node v2 v2)) v2)) v2) (node (node v3 (node (node v2 v0) (node v2 v0))) (node v2 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := e1.2
  subst e3
  have e4 := Tr.node.inj eb
  have e5 := Tr.node.inj e4.1
  have e6 := (e5.1).symm
  subst e6
  have e7 := Tr.node.inj e5.2
  have e8 := Tr.node.inj e7.1
  have e9 := e8.1
  subst e9
  exact absurd (congrArg sz e8.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref8 (v0 v1 v2 v3 : Tr) : ¬ c2 (node (node v0 (node (node v1 (node v2 v2)) v2)) v2) (node (node v3 (node (node v2 v0) (node v2 v0))) (node v2 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := (e3.1).symm
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := Tr.node.inj e5.1
  have e7 := e6.1
  subst e7
  have e8 := (e6.2).symm
  subst e8
  exact absurd (congrArg sz e5.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref9 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node (node v0 (node (node v1 (node v2 v2)) v2)) v2) (node (node v3 (node (node v2 v0) (node v2 v0))) (node v2 v0))) (node v2 v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := e1.2
  subst e3
  have e4 := Tr.node.inj eb
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _)))))))

theorem ref10 (v0 v1 v2 v3 : Tr) : ¬ c2 (node (node (node v0 (node (node v1 (node v2 v2)) v2)) v2) (node (node v3 (node (node v2 v0) (node v2 v0))) (node v2 v0))) (node v2 v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.tr (Psub.l _ _)))))))))))

theorem ref11 (v0 v1 v2 v3 : Tr) : ¬ c1 v0 (node (node (node (node v0 (node (node v1 (node v2 v2)) v2)) v2) (node (node v3 (node (node v2 v0) (node v2 v0))) (node v2 v0))) (node v2 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  exact absurd (congrArg sz e3.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.r _ _)))))

theorem ref12 (v0 : Tr) : ¬ c1 v0 v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tr (Psub.l _ _))))))

theorem ref13 (v0 : Tr) : ¬ c2 v0 v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  exact absurd (congrArg sz eb) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref14 (v0 v1 : Tr) : ¬ c1 v0 (node v1 v1) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  exact absurd (congrArg sz e2.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tr (Psub.l _ _))))))

theorem ref15 (v0 v1 : Tr) : ¬ c2 v0 (node v1 v1) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  exact absurd (congrArg sz e2.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tr (Psub.l _ _))))))

theorem ref16 (v0 v1 : Tr) : ¬ c1 (node v0 (node v1 v1)) v1 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := e1.2
  subst e3
  exact absurd (congrArg sz eb) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref17 (v0 v1 : Tr) : ¬ c2 (node v0 (node v1 v1)) v1 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  exact absurd (congrArg sz eb) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _))))))))

theorem ref18 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 (node (node (node (node v0 (node (node v1 (node v2 v2)) v2)) v2) (node (node v3 (node v4 v4)) v4)) v4) (node (node v5 (node v0 v0)) v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := e1.2
  subst e3
  have e4 := Tr.node.inj eb
  have e5 := Tr.node.inj e4.1
  have e6 := (e5.1).symm
  subst e6
  have e7 := Tr.node.inj e5.2
  exact absurd (congrArg sz e7.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref19 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 (node (node (node (node v0 (node (node v1 (node v2 v2)) v2)) v2) (node (node v3 (node v4 v4)) v4)) v4) (node (node v5 (node v0 v0)) v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := (e3.1).symm
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := (e5.1).symm
  subst e6
  exact absurd (congrArg sz e5.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref20 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 (node (node (node (node (node v0 (node (node v1 (node v2 v2)) v2)) v2) (node (node v3 (node v4 v4)) v4)) v4) (node (node v5 (node v0 v0)) v0)) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := e1.2
  subst e3
  exact absurd (congrArg sz eb) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _)))))))

theorem ref21 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 (node (node (node (node (node v0 (node (node v1 (node v2 v2)) v2)) v2) (node (node v3 (node v4 v4)) v4)) v4) (node (node v5 (node v0 v0)) v0)) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  exact absurd (congrArg sz eb) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))))))

theorem ref22 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 (node (node v0 (node (node v1 (node v2 v2)) v2)) v2) (node (node (node (node (node (node v0 (node (node v1 (node v2 v2)) v2)) v2) (node (node v3 (node v4 v4)) v4)) v4) (node (node v5 (node v0 v0)) v0)) v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := e1.2
  subst e3
  have e4 := Tr.node.inj eb
  have e5 := Tr.node.inj e4.1
  exact absurd (congrArg sz e5.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.tr (Psub.l _ _)))))))))

theorem ref23 (v0 v1 v2 : Tr) : ¬ c1 v0 (node (node v1 (node v2 v2)) v2) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := e3.1
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := (e5.1).symm
  subst e6
  exact absurd (congrArg sz e5.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref24 (v0 v1 v2 : Tr) : ¬ c2 v0 (node (node v1 (node v2 v2)) v2) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := (e3.1).symm
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := (e5.1).symm
  subst e6
  exact absurd (congrArg sz e5.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref25 (v0 v1 v2 : Tr) : ¬ c1 (node v0 (node (node v1 (node v2 v2)) v2)) v2 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := e1.2
  subst e3
  exact absurd (congrArg sz eb) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _)))))))

theorem ref26 (v0 v1 v2 : Tr) : ¬ c2 (node v0 (node (node v1 (node v2 v2)) v2)) v2 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, p1505, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  exact absurd (congrArg sz eb) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.tr (Psub.l _ _))))))))))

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
  · obtain ⟨p1004, p1005, p1006, p1007, p1008, ea, eb⟩ := c2_elim hc2
    have e3 := ea
    subst e3
    have e4 := (eb).symm
    subst e4
    rw [op_c2 v0 p1005 p1006 p1007 p1008 hc1]
    exact (nf_mk (nf_mk hv0 (nf_mk (nf_mk (nf_l (nf_l (nf_r (nf_l (nf_l (nf_l hv1)))))) (nf_mk (nf_l (nf_r (nf_l (nf_r (nf_l (nf_l (nf_l hv1))))))) (nf_l (nf_r (nf_l (nf_r (nf_l (nf_l (nf_l hv1))))))) (nf_c1 (nf_r (nf_l (nf_r (nf_l (nf_l (nf_l hv1))))))) (nf_c2 (nf_r (nf_l (nf_r (nf_l (nf_l (nf_l hv1)))))))) (nf_c1 (nf_l (nf_r (nf_l (nf_l (nf_l hv1)))))) (nf_c2 (nf_l (nf_r (nf_l (nf_l (nf_l hv1))))))) (nf_l (nf_r (nf_l (nf_r (nf_l (nf_l (nf_l hv1))))))) (nf_c1 (nf_r (nf_l (nf_l (nf_l hv1))))) (nf_c2 (nf_r (nf_l (nf_l (nf_l hv1)))))) (nf_c1 (nf_l (nf_l (nf_l hv1)))) (nf_c2 (nf_l (nf_l (nf_l hv1))))) (nf_l (nf_r (nf_l (nf_r (nf_l (nf_l (nf_l hv1))))))) (nf_c1 (nf_l (nf_l hv1))) (nf_c2 (nf_l (nf_l hv1))))
  rw [op_free hc1 hc2]
  exact nf_mk hv0 hv1 hc1 hc2

theorem law (v0 v1 v2 : Tr) (hv0 : NF v0) (hv1 : NF v1) (hv2 : NF v2) : v0 = (op (op v1 v0) (op (op v0 (op (op v2 (op v1 v1)) v1)) v1)) := by
  by_cases hm5 : c1 v1 v0
  · obtain ⟨p1009, p1010, p1011, ea6, eb7⟩ := c1_elim hm5
    have e8 := (ea6).symm
    subst e8
    have e9 := (eb7).symm
    subst e9
    rw [op_c1 p1009 p1010 p1011]
    have hn10 := ref1 p1009 p1010
    have hn11 := ref2 p1009 p1010
    rw [op_free hn10 hn11]
    have hn12 := ref3 v2 p1009 p1010
    have hn13 := ref4 v2 p1009 p1010
    rw [op_free hn12 hn13]
    have hn14 := ref5 v2 p1009 p1010
    have hn15 := ref6 v2 p1009 p1010
    rw [op_free hn14 hn15]
    have hn16 := ref7 p1010 p1011 p1009 v2
    have hn17 := ref8 p1010 p1011 p1009 v2
    rw [op_free hn16 hn17]
    have hn18 := ref9 p1010 p1011 p1009 v2
    have hn19 := ref10 p1010 p1011 p1009 v2
    rw [op_free hn18 hn19]
    have hn20 := ref11 p1010 p1011 p1009 v2
    rw [op_c2 p1010 p1011 p1009 v2 (node p1009 p1010) hn20]
  by_cases hm21 : c2 v1 v0
  · obtain ⟨p1012, p1013, p1014, p1015, p1016, ea22, eb23⟩ := c2_elim hm21
    have e24 := ea22
    subst e24
    have e25 := (eb23).symm
    subst e25
    rw [op_c2 v1 p1013 p1014 p1015 p1016 hm5]
    have hn26 := ref12 v1
    have hn27 := ref13 v1
    rw [op_free hn26 hn27]
    have hn28 := ref14 v2 v1
    have hn29 := ref15 v2 v1
    rw [op_free hn28 hn29]
    have hn30 := ref16 v2 v1
    have hn31 := ref17 v2 v1
    rw [op_free hn30 hn31]
    have hn32 := ref18 v1 p1013 p1014 p1015 p1016 v2
    have hn33 := ref19 v1 p1013 p1014 p1015 p1016 v2
    rw [op_free hn32 hn33]
    have hn34 := ref20 v1 p1013 p1014 p1015 p1016 v2
    have hn35 := ref21 v1 p1013 p1014 p1015 p1016 v2
    rw [op_free hn34 hn35]
    have hn36 := ref22 v1 p1013 p1014 p1015 p1016 v2
    rw [op_c2 (node (node v1 (node (node p1013 (node p1014 p1014)) p1014)) p1014) p1015 p1016 v2 v1 hn36]
  rw [op_free hm5 hm21]
  have hn37 := ref12 v1
  have hn38 := ref13 v1
  rw [op_free hn37 hn38]
  have hn39 := ref14 v2 v1
  have hn40 := ref15 v2 v1
  rw [op_free hn39 hn40]
  have hn41 := ref16 v2 v1
  have hn42 := ref17 v2 v1
  rw [op_free hn41 hn42]
  have hn43 := ref23 v0 v2 v1
  have hn44 := ref24 v0 v2 v1
  rw [op_free hn43 hn44]
  have hn45 := ref25 v0 v2 v1
  have hn46 := ref26 v0 v2 v1
  rw [op_free hn45 hn46]
  rw [op_c1 v1 v0 v2]

abbrev M : Type := {t : Tr // NF t}
def mop (a b : M) : M := ⟨op a.1 b.1, op_nf a.2 b.2⟩
theorem law_M (v0 v1 v2 : M) : v0 = (mop (mop v1 v0) (mop (mop v0 (mop (mop v2 (mop v1 v1)) v1)) v1)) :=
  Subtype.ext (law v0.1 v1.1 v2.1 v0.2 v1.2 v2.2)

/-- the model: an infinite magma (a copy of Nat inside) in which  x = (y*x)*((x*((z*(y*y))*y))*y)  holds -/
theorem model : ∃ (M : Type) (f : M → M → M) (e : Nat → M), (∀ i j : Nat, e i = e j → i = j) ∧
    ∀ (v0 v1 v2 : M), v0 = (f (f v1 v0) (f (f v0 (f (f v2 (f v1 v1)) v1)) v1)) :=
  ⟨M, mop, fun i => ⟨leaf i, trivial⟩, fun i j h => Tr.leaf.inj (congrArg Subtype.val h), law_M⟩

end MDLab.TM10.A6551e16a07

#print axioms MDLab.TM10.A6551e16a07.model
