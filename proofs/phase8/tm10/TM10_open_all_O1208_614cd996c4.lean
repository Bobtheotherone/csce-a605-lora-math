/-!
# A term model for  x = y*(((y*(x*z))*x)*(y*(x*(y*y))))  (4 rules; mode nf; the law itself)

Written by p8/leanmodel10.py from an exact completion (p8/kb9.py).  Carrier: the binary trees in normal form (no subterm is an instance of a left side);
product: the first rule whose left side the pair matches, else the node.  Core Lean 4, no imports.
-/

set_option linter.unusedVariables false

namespace MDLab.TM10.A614cd996c4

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

/-- rule 1:  X0 * (node (node (node X0 (node X1 X2)) X1) (node X0 (node X1 (node X0 X0))))  ->  X1 -/
def c1 (a b : Tr) : Prop := b = (node (node (node a (node (l (r (l (l b)))) (r (r (l (l b)))))) (l (r (l (l b))))) (node a (node (l (r (l (l b)))) (node a a))))

instance (a b : Tr) : Decidable (c1 a b) := by unfold c1; exact inferInstance

theorem c1_elim {a b : Tr} (h : c1 a b) : ∃ X0 X1 X2, a = X0 ∧ b = (node (node (node X0 (node X1 X2)) X1) (node X0 (node X1 (node X0 X0)))) :=
  ⟨a, (l (r (l (l b)))), (r (r (l (l b)))), rfl, h⟩

theorem c1_intro (X0 X1 X2 : Tr) : c1 X0 (node (node (node X0 (node X1 X2)) X1) (node X0 (node X1 (node X0 X0)))) := by
  simp [c1, l, r]

/-- rule 2:  X0 * (node (node (node X0 X1) X2) (node X0 (node X2 (node X0 X0))))  ->  X2 -/
def c2 (a b : Tr) : Prop := b = (node (node (node a (r (l (l b)))) (r (l b))) (node a (node (r (l b)) (node a a))))

instance (a b : Tr) : Decidable (c2 a b) := by unfold c2; exact inferInstance

theorem c2_elim {a b : Tr} (h : c2 a b) : ∃ X0 X1 X2, a = X0 ∧ b = (node (node (node X0 X1) X2) (node X0 (node X2 (node X0 X0)))) :=
  ⟨a, (r (l (l b))), (r (l b)), rfl, h⟩

theorem c2_intro (X0 X1 X2 : Tr) : c2 X0 (node (node (node X0 X1) X2) (node X0 (node X2 (node X0 X0)))) := by
  simp [c2, l, r]

/-- rule 3:  X0 * (node (node X1 X2) (node X0 (node X2 (node X0 X0))))  ->  X2 -/
def c3 (a b : Tr) : Prop := b = (node (node (l (l b)) (r (l b))) (node a (node (r (l b)) (node a a))))

instance (a b : Tr) : Decidable (c3 a b) := by unfold c3; exact inferInstance

theorem c3_elim {a b : Tr} (h : c3 a b) : ∃ X0 X1 X2, a = X0 ∧ b = (node (node X1 X2) (node X0 (node X2 (node X0 X0)))) :=
  ⟨a, (l (l b)), (r (l b)), rfl, h⟩

theorem c3_intro (X0 X1 X2 : Tr) : c3 X0 (node (node X1 X2) (node X0 (node X2 (node X0 X0)))) := by
  simp [c3, l, r]

/-- rule 4:  X0 * (node X1 (node X0 (node (node X2 (node X3 (node X1 (node X3 X3)))) (node X0 X0))))  ->  (node X2 (node X3 (node X1 (node X3 X3)))) -/
def c4 (a b : Tr) : Prop := b = (node (l b) (node a (node (node (l (l (r (r b)))) (node (l (r (l (r (r b))))) (node (l b) (node (l (r (l (r (r b))))) (l (r (l (r (r b))))))))) (node a a))))

instance (a b : Tr) : Decidable (c4 a b) := by unfold c4; exact inferInstance

theorem c4_elim {a b : Tr} (h : c4 a b) : ∃ X0 X1 X2 X3, a = X0 ∧ b = (node X1 (node X0 (node (node X2 (node X3 (node X1 (node X3 X3)))) (node X0 X0)))) :=
  ⟨a, (l b), (l (l (r (r b)))), (l (r (l (r (r b))))), rfl, h⟩

theorem c4_intro (X0 X1 X2 X3 : Tr) : c4 X0 (node X1 (node X0 (node (node X2 (node X3 (node X1 (node X3 X3)))) (node X0 X0)))) := by
  simp [c4, l, r]

def op (a b : Tr) : Tr := if c1 a b then (l (r (l (l b)))) else if c2 a b then (r (l b)) else if c3 a b then (r (l b)) else if c4 a b then (node (l (l (r (r b)))) (node (l (r (l (r (r b))))) (node (l b) (node (l (r (l (r (r b))))) (l (r (l (r (r b))))))))) else node a b

theorem op_free {a b : Tr} (h1 : ¬ c1 a b) (h2 : ¬ c2 a b) (h3 : ¬ c3 a b) (h4 : ¬ c4 a b) : op a b = node a b := by
  rw [op, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4]

theorem op_c1 (X0 X1 X2 : Tr)  : op X0 (node (node (node X0 (node X1 X2)) X1) (node X0 (node X1 (node X0 X0)))) = X1 := by
  rw [op, if_pos (c1_intro X0 X1 X2)] <;> rfl

theorem op_c2 (X0 X1 X2 : Tr) (h1 : ¬ c1 X0 (node (node (node X0 X1) X2) (node X0 (node X2 (node X0 X0))))) : op X0 (node (node (node X0 X1) X2) (node X0 (node X2 (node X0 X0)))) = X2 := by
  rw [op, ite_eq_right h1, if_pos (c2_intro X0 X1 X2)] <;> rfl

theorem op_c3 (X0 X1 X2 : Tr) (h1 : ¬ c1 X0 (node (node X1 X2) (node X0 (node X2 (node X0 X0))))) (h2 : ¬ c2 X0 (node (node X1 X2) (node X0 (node X2 (node X0 X0))))) : op X0 (node (node X1 X2) (node X0 (node X2 (node X0 X0)))) = X2 := by
  rw [op, ite_eq_right h1, ite_eq_right h2, if_pos (c3_intro X0 X1 X2)] <;> rfl

theorem op_c4 (X0 X1 X2 X3 : Tr) (h1 : ¬ c1 X0 (node X1 (node X0 (node (node X2 (node X3 (node X1 (node X3 X3)))) (node X0 X0))))) (h2 : ¬ c2 X0 (node X1 (node X0 (node (node X2 (node X3 (node X1 (node X3 X3)))) (node X0 X0))))) (h3 : ¬ c3 X0 (node X1 (node X0 (node (node X2 (node X3 (node X1 (node X3 X3)))) (node X0 X0))))) : op X0 (node X1 (node X0 (node (node X2 (node X3 (node X1 (node X3 X3)))) (node X0 X0)))) = (node X2 (node X3 (node X1 (node X3 X3)))) := by
  rw [op, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, if_pos (c4_intro X0 X1 X2 X3)] <;> rfl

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

theorem ref1 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node (node v0 (node v1 v2)) v1) (node v0 (node v1 (node v0 v0)))) (node v3 v3) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := Tr.node.inj e6.1
  exact absurd (congrArg sz e7.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref2 (v0 v1 v2 v3 : Tr) : ¬ c2 (node (node (node v0 (node v1 v2)) v1) (node v0 (node v1 (node v0 v0)))) (node v3 v3) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := Tr.node.inj e6.1
  exact absurd (congrArg sz e7.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref3 (v0 v1 v2 v3 : Tr) : ¬ c3 (node (node (node v0 (node v1 v2)) v1) (node v0 (node v1 (node v0 v0)))) (node v3 v3) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := (e4.1).symm
  subst e5
  exact absurd (congrArg sz e4.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref4 (v0 v1 v2 v3 : Tr) : ¬ c4 (node (node (node v0 (node v1 v2)) v1) (node v0 (node v1 (node v0 v0)))) (node v3 v3) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  exact absurd (congrArg sz e2.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tr (Psub.tr (Psub.l _ _)))))))

theorem ref5 (v0 v1 v2 v3 : Tr) : ¬ c1 v0 (node (node (node (node v1 (node v2 v3)) v2) (node v1 (node v2 (node v1 v1)))) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := e4.1
  subst e5
  have e6 := (e4.2).symm
  subst e6
  exact absurd (congrArg sz e3.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.l _ _)))))

theorem ref6 (v0 v1 v2 v3 : Tr) : ¬ c2 v0 (node (node (node (node v1 (node v2 v3)) v2) (node v1 (node v2 (node v1 v1)))) (node v0 v0)) := by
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
  have e7 := e3.2
  subst e7
  have e8 := Tr.node.inj e2.2
  have e9 := Tr.node.inj e8.2
  exact absurd (congrArg sz e9.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref7 (v0 v1 v2 v3 : Tr) : ¬ c3 v0 (node (node (node (node v1 (node v2 v3)) v2) (node v1 (node v2 (node v1 v1)))) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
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

theorem ref8 (v0 v1 v2 v3 : Tr) : ¬ c4 v0 (node (node (node (node v1 (node v2 v3)) v2) (node v1 (node v2 (node v1 v1)))) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref9 (v0 v1 v2 v3 : Tr) : ¬ c1 v0 (node v1 (node (node (node (node v2 (node v0 v3)) v0) (node v2 (node v0 (node v2 v2)))) (node v1 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _))))))

theorem ref10 (v0 v1 v2 v3 : Tr) : ¬ c2 v0 (node v1 (node (node (node (node v2 (node v0 v3)) v0) (node v2 (node v0 (node v2 v2)))) (node v1 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _))))))

theorem ref11 (v0 v1 v2 v3 : Tr) : ¬ c3 v0 (node v1 (node (node (node (node v2 (node v0 v3)) v0) (node v2 (node v0 (node v2 v2)))) (node v1 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _))))))

theorem ref12 (v0 v1 v2 v3 : Tr) : ¬ c4 v0 (node v1 (node (node (node (node v2 (node v0 v3)) v0) (node v2 (node v0 (node v2 v2)))) (node v1 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _))))))

theorem ref13 (v0 v1 v2 v3 : Tr) : ¬ c1 v0 (node v1 (node v0 (node (node (node (node v2 (node v1 v3)) v1) (node v2 (node v1 (node v2 v2)))) (node v0 v0)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.2
  exact absurd (congrArg sz e5.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _)))))))))

theorem ref14 (v0 v1 v2 v3 : Tr) : ¬ c2 v0 (node v1 (node v0 (node (node (node (node v2 (node v1 v3)) v1) (node v2 (node v1 (node v2 v2)))) (node v0 v0)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.2
  exact absurd (congrArg sz e5.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.r _ _)))))))

theorem ref15 (v0 v1 v2 v3 : Tr) : ¬ c3 v0 (node v1 (node v0 (node (node (node (node v2 (node v1 v3)) v1) (node v2 (node v1 (node v2 v2)))) (node v0 v0)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.2
  exact absurd (congrArg sz e5.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.r _ _)))))))

theorem ref16 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node (node v0 v1) v2) (node v0 (node v2 (node v0 v0)))) (node v3 v3) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := Tr.node.inj e6.1
  exact absurd (congrArg sz e7.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref17 (v0 v1 v2 v3 : Tr) : ¬ c2 (node (node (node v0 v1) v2) (node v0 (node v2 (node v0 v0)))) (node v3 v3) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := Tr.node.inj e6.1
  exact absurd (congrArg sz e7.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref18 (v0 v1 v2 v3 : Tr) : ¬ c3 (node (node (node v0 v1) v2) (node v0 (node v2 (node v0 v0)))) (node v3 v3) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := (e4.1).symm
  subst e5
  exact absurd (congrArg sz e4.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref19 (v0 v1 v2 v3 : Tr) : ¬ c4 (node (node (node v0 v1) v2) (node v0 (node v2 (node v0 v0)))) (node v3 v3) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  exact absurd (congrArg sz e2.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tr (Psub.tr (Psub.l _ _)))))))

theorem ref20 (v0 v1 v2 v3 : Tr) : ¬ c1 v0 (node (node (node (node v1 v2) v3) (node v1 (node v3 (node v1 v1)))) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := e4.1
  subst e5
  have e6 := (e4.2).symm
  subst e6
  exact absurd (congrArg sz e3.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.l _ _)))))

theorem ref21 (v0 v1 v2 v3 : Tr) : ¬ c2 v0 (node (node (node (node v1 v2) v3) (node v1 (node v3 (node v1 v1)))) (node v0 v0)) := by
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
  have e7 := e3.2
  subst e7
  have e8 := Tr.node.inj e2.2
  have e9 := Tr.node.inj e8.2
  exact absurd (congrArg sz e9.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref22 (v0 v1 v2 v3 : Tr) : ¬ c3 v0 (node (node (node (node v1 v2) v3) (node v1 (node v3 (node v1 v1)))) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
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

theorem ref23 (v0 v1 v2 v3 : Tr) : ¬ c4 v0 (node (node (node (node v1 v2) v3) (node v1 (node v3 (node v1 v1)))) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref24 (v0 v1 v2 v3 : Tr) : ¬ c1 v0 (node v1 (node (node (node (node v2 v3) v0) (node v2 (node v0 (node v2 v2)))) (node v1 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref25 (v0 v1 v2 v3 : Tr) : ¬ c2 v0 (node v1 (node (node (node (node v2 v3) v0) (node v2 (node v0 (node v2 v2)))) (node v1 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref26 (v0 v1 v2 v3 : Tr) : ¬ c3 v0 (node v1 (node (node (node (node v2 v3) v0) (node v2 (node v0 (node v2 v2)))) (node v1 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref27 (v0 v1 v2 v3 : Tr) : ¬ c4 v0 (node v1 (node (node (node (node v2 v3) v0) (node v2 (node v0 (node v2 v2)))) (node v1 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref28 (v0 v1 v2 v3 : Tr) : ¬ c1 v0 (node v1 (node v0 (node (node (node (node v2 v3) v1) (node v2 (node v1 (node v2 v2)))) (node v0 v0)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.2
  exact absurd (congrArg sz e5.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tr (Psub.l _ _)))))))

theorem ref29 (v0 v1 v2 v3 : Tr) : ¬ c2 v0 (node v1 (node v0 (node (node (node (node v2 v3) v1) (node v2 (node v1 (node v2 v2)))) (node v0 v0)))) := by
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

theorem ref30 (v0 v1 v2 v3 : Tr) : ¬ c3 v0 (node v1 (node v0 (node (node (node (node v2 v3) v1) (node v2 (node v1 (node v2 v2)))) (node v0 v0)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.2
  exact absurd (congrArg sz e5.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.r _ _)))))

theorem ref31 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node v0 v1) (node v2 (node v1 (node v2 v2)))) (node v3 v3) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  exact absurd (congrArg sz e6.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref32 (v0 v1 v2 v3 : Tr) : ¬ c2 (node (node v0 v1) (node v2 (node v1 (node v2 v2)))) (node v3 v3) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  exact absurd (congrArg sz e6.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref33 (v0 v1 v2 v3 : Tr) : ¬ c3 (node (node v0 v1) (node v2 (node v1 (node v2 v2)))) (node v3 v3) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := (e4.1).symm
  subst e5
  exact absurd (congrArg sz e4.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref34 (v0 v1 v2 v3 : Tr) : ¬ c4 (node (node v0 v1) (node v2 (node v1 (node v2 v2)))) (node v3 v3) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  exact absurd (congrArg sz e2.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tr (Psub.tr (Psub.l _ _)))))))

theorem ref35 (v0 v1 v2 v3 : Tr) : ¬ c1 v0 (node (node (node v1 v2) (node v3 (node v2 (node v3 v3)))) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := (e4.1).symm
  subst e5
  have e6 := (e4.2).symm
  subst e6
  exact absurd (congrArg sz e3.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.l _ _)))))

theorem ref36 (v0 v1 v2 v3 : Tr) : ¬ c2 v0 (node (node (node v1 v2) (node v3 (node v2 (node v3 v3)))) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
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

theorem ref37 (v0 v1 v2 v3 : Tr) : ¬ c3 v0 (node (node (node v1 v2) (node v3 (node v2 (node v3 v3)))) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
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

theorem ref38 (v0 v1 v2 v3 : Tr) : ¬ c4 v0 (node (node (node v1 v2) (node v3 (node v2 (node v3 v3)))) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref39 (v0 v1 v2 v3 : Tr) : ¬ c1 v0 (node v1 (node (node (node v2 v0) (node v3 (node v0 (node v3 v3)))) (node v1 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref40 (v0 v1 v2 v3 : Tr) : ¬ c2 v0 (node v1 (node (node (node v2 v0) (node v3 (node v0 (node v3 v3)))) (node v1 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref41 (v0 v1 v2 v3 : Tr) : ¬ c3 v0 (node v1 (node (node (node v2 v0) (node v3 (node v0 (node v3 v3)))) (node v1 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref42 (v0 v1 v2 v3 : Tr) : ¬ c4 v0 (node v1 (node (node (node v2 v0) (node v3 (node v0 (node v3 v3)))) (node v1 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref43 (v0 v1 v2 v3 : Tr) : ¬ c1 v0 (node v1 (node v0 (node (node (node v2 v1) (node v3 (node v1 (node v3 v3)))) (node v0 v0)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.2
  exact absurd (congrArg sz e5.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tr (Psub.l _ _)))))))

theorem ref44 (v0 v1 v2 v3 : Tr) : ¬ c2 v0 (node v1 (node v0 (node (node (node v2 v1) (node v3 (node v1 (node v3 v3)))) (node v0 v0)))) := by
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

theorem ref45 (v0 v1 v2 v3 : Tr) : ¬ c3 v0 (node v1 (node v0 (node (node (node v2 v1) (node v3 (node v1 (node v3 v3)))) (node v0 v0)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.2
  exact absurd (congrArg sz e5.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.r _ _)))))

theorem ref46 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node v0 (node v1 (node (node v2 (node v3 (node v0 (node v3 v3)))) (node v1 v1)))) (node v4 v4) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  exact absurd (congrArg sz e5.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref47 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node v0 (node v1 (node (node v2 (node v3 (node v0 (node v3 v3)))) (node v1 v1)))) (node v4 v4) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  exact absurd (congrArg sz e5.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref48 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node v0 (node v1 (node (node v2 (node v3 (node v0 (node v3 v3)))) (node v1 v1)))) (node v4 v4) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := (e4.1).symm
  subst e5
  exact absurd (congrArg sz e4.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref49 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node v0 (node v1 (node (node v2 (node v3 (node v0 (node v3 v3)))) (node v1 v1)))) (node v4 v4) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  exact absurd (congrArg sz e2.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tr (Psub.tr (Psub.l _ _)))))))

theorem ref50 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 v0 (node (node v1 (node v2 (node (node v3 (node v4 (node v1 (node v4 v4)))) (node v2 v2)))) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := (e3.1).symm
  subst e4
  exact absurd (congrArg sz e3.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tr (Psub.tr (Psub.tl (Psub.tr (Psub.l _ _)))))))))

theorem ref51 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 v0 (node (node v1 (node v2 (node (node v3 (node v4 (node v1 (node v4 v4)))) (node v2 v2)))) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := (e3.1).symm
  subst e4
  have e5 := e3.2
  subst e5
  have e6 := Tr.node.inj e2.2
  exact absurd (congrArg sz e6.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tr (Psub.tr (Psub.tl (Psub.l _ _)))))))))

theorem ref52 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 v0 (node (node v1 (node v2 (node (node v3 (node v4 (node v1 (node v4 v4)))) (node v2 v2)))) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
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

theorem ref53 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 v0 (node (node v1 (node v2 (node (node v3 (node v4 (node v1 (node v4 v4)))) (node v2 v2)))) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref54 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node v0 (node v1 (node v2 (node v1 v1)))) (node v3 (node (node v2 (node v4 (node (node v0 (node v1 (node v2 (node v1 v1)))) (node v4 v4)))) (node v3 v3))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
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

theorem ref55 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node v0 (node v1 (node v2 (node v1 v1)))) (node v3 (node (node v2 (node v4 (node (node v0 (node v1 (node v2 (node v1 v1)))) (node v4 v4)))) (node v3 v3))) := by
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

theorem ref56 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node v0 (node v1 (node v2 (node v1 v1)))) (node v3 (node (node v2 (node v4 (node (node v0 (node v1 (node v2 (node v1 v1)))) (node v4 v4)))) (node v3 v3))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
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

theorem ref57 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node v0 (node v1 (node v2 (node v1 v1)))) (node v3 (node (node v2 (node v4 (node (node v0 (node v1 (node v2 (node v1 v1)))) (node v4 v4)))) (node v3 v3))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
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

theorem ref58 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 v0 (node (node v1 (node v2 (node v3 (node v2 v2)))) (node v0 (node (node v3 (node v4 (node (node v1 (node v2 (node v3 (node v2 v2)))) (node v4 v4)))) (node v0 v0)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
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
  exact absurd (congrArg sz e12.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref59 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 v0 (node (node v1 (node v2 (node v3 (node v2 v2)))) (node v0 (node (node v3 (node v4 (node (node v1 (node v2 (node v3 (node v2 v2)))) (node v4 v4)))) (node v0 v0)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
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

theorem ref60 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 v0 (node (node v1 (node v2 (node v3 (node v2 v2)))) (node v0 (node (node v3 (node v4 (node (node v1 (node v2 (node v3 (node v2 v2)))) (node v4 v4)))) (node v0 v0)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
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

theorem ref61 (v0 v1 : Tr) : ¬ c1 v0 (node v1 v1) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref62 (v0 v1 : Tr) : ¬ c2 v0 (node v1 v1) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref63 (v0 v1 : Tr) : ¬ c3 v0 (node v1 v1) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := (e4.1).symm
  subst e5
  exact absurd (congrArg sz e4.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref64 (v0 v1 : Tr) : ¬ c4 v0 (node v1 v1) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  exact absurd (congrArg sz e2.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tr (Psub.tr (Psub.l _ _)))))))

theorem ref65 (v0 v1 : Tr) : ¬ c1 v0 (node v1 (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref66 (v0 v1 : Tr) : ¬ c2 v0 (node v1 (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref67 (v0 v1 : Tr) : ¬ c3 v0 (node v1 (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref68 (v0 v1 : Tr) : ¬ c4 v0 (node v1 (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref69 (v0 v1 v2 : Tr) : ¬ c1 (node v0 v1) (node v2 (node v1 (node v2 v2))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.r _ _)))

theorem ref70 (v0 v1 v2 : Tr) : ¬ c2 (node v0 v1) (node v2 (node v1 (node v2 v2))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.r _ _)))

theorem ref71 (v0 v1 v2 : Tr) : ¬ c3 (node v0 v1) (node v2 (node v1 (node v2 v2))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.r _ _)))

theorem ref72 (v0 v1 v2 : Tr) : ¬ c4 (node v0 v1) (node v2 (node v1 (node v2 v2))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.r _ _)))

theorem ref73 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 (node (node (node (node v0 (node v1 (node v2 (node v1 v1)))) (node v3 v4)) v3) (node (node v0 (node v1 (node v2 (node v1 v1)))) (node v3 (node (node v0 (node v1 (node v2 (node v1 v1)))) (node v0 (node v1 (node v2 (node v1 v1)))))))) (node v5 v5) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := Tr.node.inj e6.1
  have e8 := Tr.node.inj e7.1
  exact absurd (congrArg sz e8.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref74 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 (node (node (node (node v0 (node v1 (node v2 (node v1 v1)))) (node v3 v4)) v3) (node (node v0 (node v1 (node v2 (node v1 v1)))) (node v3 (node (node v0 (node v1 (node v2 (node v1 v1)))) (node v0 (node v1 (node v2 (node v1 v1)))))))) (node v5 v5) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := Tr.node.inj e6.1
  have e8 := Tr.node.inj e7.1
  exact absurd (congrArg sz e8.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref75 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c3 (node (node (node (node v0 (node v1 (node v2 (node v1 v1)))) (node v3 v4)) v3) (node (node v0 (node v1 (node v2 (node v1 v1)))) (node v3 (node (node v0 (node v1 (node v2 (node v1 v1)))) (node v0 (node v1 (node v2 (node v1 v1)))))))) (node v5 v5) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := (e4.1).symm
  subst e5
  exact absurd (congrArg sz e4.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref76 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c4 (node (node (node (node v0 (node v1 (node v2 (node v1 v1)))) (node v3 v4)) v3) (node (node v0 (node v1 (node v2 (node v1 v1)))) (node v3 (node (node v0 (node v1 (node v2 (node v1 v1)))) (node v0 (node v1 (node v2 (node v1 v1)))))))) (node v5 v5) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  exact absurd (congrArg sz e2.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tr (Psub.tr (Psub.l _ _)))))))

theorem ref77 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 v0 (node (node (node (node (node v1 (node v2 (node v3 (node v2 v2)))) (node v4 v5)) v4) (node (node v1 (node v2 (node v3 (node v2 v2)))) (node v4 (node (node v1 (node v2 (node v3 (node v2 v2)))) (node v1 (node v2 (node v3 (node v2 v2)))))))) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := e4.1
  subst e5
  have e6 := (e4.2).symm
  subst e6
  exact absurd (congrArg sz e3.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.l _ _)))))

theorem ref78 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 v0 (node (node (node (node (node v1 (node v2 (node v3 (node v2 v2)))) (node v4 v5)) v4) (node (node v1 (node v2 (node v3 (node v2 v2)))) (node v4 (node (node v1 (node v2 (node v3 (node v2 v2)))) (node v1 (node v2 (node v3 (node v2 v2)))))))) (node v0 v0)) := by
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
  have e7 := e3.2
  subst e7
  have e8 := Tr.node.inj e2.2
  have e9 := Tr.node.inj e8.2
  have e10 := Tr.node.inj e9.1
  exact absurd (congrArg sz e10.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref79 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c3 v0 (node (node (node (node (node v1 (node v2 (node v3 (node v2 v2)))) (node v4 v5)) v4) (node (node v1 (node v2 (node v3 (node v2 v2)))) (node v4 (node (node v1 (node v2 (node v3 (node v2 v2)))) (node v1 (node v2 (node v3 (node v2 v2)))))))) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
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

theorem ref80 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c4 v0 (node (node (node (node (node v1 (node v2 (node v3 (node v2 v2)))) (node v4 v5)) v4) (node (node v1 (node v2 (node v3 (node v2 v2)))) (node v4 (node (node v1 (node v2 (node v3 (node v2 v2)))) (node v1 (node v2 (node v3 (node v2 v2)))))))) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref81 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 v0 (node v1 (node (node (node (node (node v2 (node v3 (node v4 (node v3 v3)))) (node v0 v5)) v0) (node (node v2 (node v3 (node v4 (node v3 v3)))) (node v0 (node (node v2 (node v3 (node v4 (node v3 v3)))) (node v2 (node v3 (node v4 (node v3 v3)))))))) (node v1 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _))))))

theorem ref82 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 v0 (node v1 (node (node (node (node (node v2 (node v3 (node v4 (node v3 v3)))) (node v0 v5)) v0) (node (node v2 (node v3 (node v4 (node v3 v3)))) (node v0 (node (node v2 (node v3 (node v4 (node v3 v3)))) (node v2 (node v3 (node v4 (node v3 v3)))))))) (node v1 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _))))))

theorem ref83 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c3 v0 (node v1 (node (node (node (node (node v2 (node v3 (node v4 (node v3 v3)))) (node v0 v5)) v0) (node (node v2 (node v3 (node v4 (node v3 v3)))) (node v0 (node (node v2 (node v3 (node v4 (node v3 v3)))) (node v2 (node v3 (node v4 (node v3 v3)))))))) (node v1 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _))))))

theorem ref84 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c4 v0 (node v1 (node (node (node (node (node v2 (node v3 (node v4 (node v3 v3)))) (node v0 v5)) v0) (node (node v2 (node v3 (node v4 (node v3 v3)))) (node v0 (node (node v2 (node v3 (node v4 (node v3 v3)))) (node v2 (node v3 (node v4 (node v3 v3)))))))) (node v1 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _))))))

theorem ref85 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 v0 (node v1 (node v0 (node (node (node (node (node v2 (node v3 (node v4 (node v3 v3)))) (node v1 v5)) v1) (node (node v2 (node v3 (node v4 (node v3 v3)))) (node v1 (node (node v2 (node v3 (node v4 (node v3 v3)))) (node v2 (node v3 (node v4 (node v3 v3)))))))) (node v0 v0)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.2
  exact absurd (congrArg sz e5.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _)))))))))

theorem ref86 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 v0 (node v1 (node v0 (node (node (node (node (node v2 (node v3 (node v4 (node v3 v3)))) (node v1 v5)) v1) (node (node v2 (node v3 (node v4 (node v3 v3)))) (node v1 (node (node v2 (node v3 (node v4 (node v3 v3)))) (node v2 (node v3 (node v4 (node v3 v3)))))))) (node v0 v0)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.2
  exact absurd (congrArg sz e5.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.r _ _)))))))

theorem ref87 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c3 v0 (node v1 (node v0 (node (node (node (node (node v2 (node v3 (node v4 (node v3 v3)))) (node v1 v5)) v1) (node (node v2 (node v3 (node v4 (node v3 v3)))) (node v1 (node (node v2 (node v3 (node v4 (node v3 v3)))) (node v2 (node v3 (node v4 (node v3 v3)))))))) (node v0 v0)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.2
  exact absurd (congrArg sz e5.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.r _ _)))))))

theorem ref88 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 (node (node (node (node v0 (node v1 (node v2 (node v1 v1)))) v3) v4) (node (node v0 (node v1 (node v2 (node v1 v1)))) (node v4 (node (node v0 (node v1 (node v2 (node v1 v1)))) (node v0 (node v1 (node v2 (node v1 v1)))))))) (node v5 v5) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := Tr.node.inj e6.1
  have e8 := Tr.node.inj e7.1
  exact absurd (congrArg sz e8.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref89 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 (node (node (node (node v0 (node v1 (node v2 (node v1 v1)))) v3) v4) (node (node v0 (node v1 (node v2 (node v1 v1)))) (node v4 (node (node v0 (node v1 (node v2 (node v1 v1)))) (node v0 (node v1 (node v2 (node v1 v1)))))))) (node v5 v5) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  have e7 := Tr.node.inj e6.1
  have e8 := Tr.node.inj e7.1
  exact absurd (congrArg sz e8.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref90 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c3 (node (node (node (node v0 (node v1 (node v2 (node v1 v1)))) v3) v4) (node (node v0 (node v1 (node v2 (node v1 v1)))) (node v4 (node (node v0 (node v1 (node v2 (node v1 v1)))) (node v0 (node v1 (node v2 (node v1 v1)))))))) (node v5 v5) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := (e4.1).symm
  subst e5
  exact absurd (congrArg sz e4.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref91 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c4 (node (node (node (node v0 (node v1 (node v2 (node v1 v1)))) v3) v4) (node (node v0 (node v1 (node v2 (node v1 v1)))) (node v4 (node (node v0 (node v1 (node v2 (node v1 v1)))) (node v0 (node v1 (node v2 (node v1 v1)))))))) (node v5 v5) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  exact absurd (congrArg sz e2.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tr (Psub.tr (Psub.l _ _)))))))

theorem ref92 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 v0 (node (node (node (node (node v1 (node v2 (node v3 (node v2 v2)))) v4) v5) (node (node v1 (node v2 (node v3 (node v2 v2)))) (node v5 (node (node v1 (node v2 (node v3 (node v2 v2)))) (node v1 (node v2 (node v3 (node v2 v2)))))))) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := e4.1
  subst e5
  have e6 := (e4.2).symm
  subst e6
  exact absurd (congrArg sz e3.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.l _ _)))))

theorem ref93 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 v0 (node (node (node (node (node v1 (node v2 (node v3 (node v2 v2)))) v4) v5) (node (node v1 (node v2 (node v3 (node v2 v2)))) (node v5 (node (node v1 (node v2 (node v3 (node v2 v2)))) (node v1 (node v2 (node v3 (node v2 v2)))))))) (node v0 v0)) := by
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
  have e7 := e3.2
  subst e7
  have e8 := Tr.node.inj e2.2
  have e9 := Tr.node.inj e8.2
  have e10 := Tr.node.inj e9.1
  exact absurd (congrArg sz e10.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref94 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c3 v0 (node (node (node (node (node v1 (node v2 (node v3 (node v2 v2)))) v4) v5) (node (node v1 (node v2 (node v3 (node v2 v2)))) (node v5 (node (node v1 (node v2 (node v3 (node v2 v2)))) (node v1 (node v2 (node v3 (node v2 v2)))))))) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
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

theorem ref95 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c4 v0 (node (node (node (node (node v1 (node v2 (node v3 (node v2 v2)))) v4) v5) (node (node v1 (node v2 (node v3 (node v2 v2)))) (node v5 (node (node v1 (node v2 (node v3 (node v2 v2)))) (node v1 (node v2 (node v3 (node v2 v2)))))))) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref96 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 v0 (node v1 (node (node (node (node (node v2 (node v3 (node v4 (node v3 v3)))) v5) v0) (node (node v2 (node v3 (node v4 (node v3 v3)))) (node v0 (node (node v2 (node v3 (node v4 (node v3 v3)))) (node v2 (node v3 (node v4 (node v3 v3)))))))) (node v1 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref97 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 v0 (node v1 (node (node (node (node (node v2 (node v3 (node v4 (node v3 v3)))) v5) v0) (node (node v2 (node v3 (node v4 (node v3 v3)))) (node v0 (node (node v2 (node v3 (node v4 (node v3 v3)))) (node v2 (node v3 (node v4 (node v3 v3)))))))) (node v1 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref98 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c3 v0 (node v1 (node (node (node (node (node v2 (node v3 (node v4 (node v3 v3)))) v5) v0) (node (node v2 (node v3 (node v4 (node v3 v3)))) (node v0 (node (node v2 (node v3 (node v4 (node v3 v3)))) (node v2 (node v3 (node v4 (node v3 v3)))))))) (node v1 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref99 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c4 v0 (node v1 (node (node (node (node (node v2 (node v3 (node v4 (node v3 v3)))) v5) v0) (node (node v2 (node v3 (node v4 (node v3 v3)))) (node v0 (node (node v2 (node v3 (node v4 (node v3 v3)))) (node v2 (node v3 (node v4 (node v3 v3)))))))) (node v1 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref100 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 v0 (node v1 (node v0 (node (node (node (node (node v2 (node v3 (node v4 (node v3 v3)))) v5) v1) (node (node v2 (node v3 (node v4 (node v3 v3)))) (node v1 (node (node v2 (node v3 (node v4 (node v3 v3)))) (node v2 (node v3 (node v4 (node v3 v3)))))))) (node v0 v0)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.2
  exact absurd (congrArg sz e5.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tr (Psub.l _ _)))))))

theorem ref101 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 v0 (node v1 (node v0 (node (node (node (node (node v2 (node v3 (node v4 (node v3 v3)))) v5) v1) (node (node v2 (node v3 (node v4 (node v3 v3)))) (node v1 (node (node v2 (node v3 (node v4 (node v3 v3)))) (node v2 (node v3 (node v4 (node v3 v3)))))))) (node v0 v0)))) := by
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

theorem ref102 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c3 v0 (node v1 (node v0 (node (node (node (node (node v2 (node v3 (node v4 (node v3 v3)))) v5) v1) (node (node v2 (node v3 (node v4 (node v3 v3)))) (node v1 (node (node v2 (node v3 (node v4 (node v3 v3)))) (node v2 (node v3 (node v4 (node v3 v3)))))))) (node v0 v0)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.2
  exact absurd (congrArg sz e5.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.r _ _)))))

theorem ref103 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 (node (node v0 v1) (node (node v2 (node v3 (node v4 (node v3 v3)))) (node v1 (node (node v2 (node v3 (node v4 (node v3 v3)))) (node v2 (node v3 (node v4 (node v3 v3)))))))) (node v5 v5) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  exact absurd (congrArg sz e6.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref104 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 (node (node v0 v1) (node (node v2 (node v3 (node v4 (node v3 v3)))) (node v1 (node (node v2 (node v3 (node v4 (node v3 v3)))) (node v2 (node v3 (node v4 (node v3 v3)))))))) (node v5 v5) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := Tr.node.inj e5.1
  exact absurd (congrArg sz e6.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref105 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c3 (node (node v0 v1) (node (node v2 (node v3 (node v4 (node v3 v3)))) (node v1 (node (node v2 (node v3 (node v4 (node v3 v3)))) (node v2 (node v3 (node v4 (node v3 v3)))))))) (node v5 v5) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := (e4.1).symm
  subst e5
  exact absurd (congrArg sz e4.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref106 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c4 (node (node v0 v1) (node (node v2 (node v3 (node v4 (node v3 v3)))) (node v1 (node (node v2 (node v3 (node v4 (node v3 v3)))) (node v2 (node v3 (node v4 (node v3 v3)))))))) (node v5 v5) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  exact absurd (congrArg sz e2.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tr (Psub.tr (Psub.l _ _)))))))

theorem ref107 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 v0 (node (node (node v1 v2) (node (node v3 (node v4 (node v5 (node v4 v4)))) (node v2 (node (node v3 (node v4 (node v5 (node v4 v4)))) (node v3 (node v4 (node v5 (node v4 v4)))))))) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := (e4.1).symm
  subst e5
  have e6 := (e4.2).symm
  subst e6
  exact absurd (congrArg sz e3.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.l _ _)))))

theorem ref108 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 v0 (node (node (node v1 v2) (node (node v3 (node v4 (node v5 (node v4 v4)))) (node v2 (node (node v3 (node v4 (node v5 (node v4 v4)))) (node v3 (node v4 (node v5 (node v4 v4)))))))) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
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

theorem ref109 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c3 v0 (node (node (node v1 v2) (node (node v3 (node v4 (node v5 (node v4 v4)))) (node v2 (node (node v3 (node v4 (node v5 (node v4 v4)))) (node v3 (node v4 (node v5 (node v4 v4)))))))) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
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

theorem ref110 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c4 v0 (node (node (node v1 v2) (node (node v3 (node v4 (node v5 (node v4 v4)))) (node v2 (node (node v3 (node v4 (node v5 (node v4 v4)))) (node v3 (node v4 (node v5 (node v4 v4)))))))) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref111 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 v0 (node v1 (node (node (node v2 v0) (node (node v3 (node v4 (node v5 (node v4 v4)))) (node v0 (node (node v3 (node v4 (node v5 (node v4 v4)))) (node v3 (node v4 (node v5 (node v4 v4)))))))) (node v1 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref112 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 v0 (node v1 (node (node (node v2 v0) (node (node v3 (node v4 (node v5 (node v4 v4)))) (node v0 (node (node v3 (node v4 (node v5 (node v4 v4)))) (node v3 (node v4 (node v5 (node v4 v4)))))))) (node v1 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref113 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c3 v0 (node v1 (node (node (node v2 v0) (node (node v3 (node v4 (node v5 (node v4 v4)))) (node v0 (node (node v3 (node v4 (node v5 (node v4 v4)))) (node v3 (node v4 (node v5 (node v4 v4)))))))) (node v1 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref114 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c4 v0 (node v1 (node (node (node v2 v0) (node (node v3 (node v4 (node v5 (node v4 v4)))) (node v0 (node (node v3 (node v4 (node v5 (node v4 v4)))) (node v3 (node v4 (node v5 (node v4 v4)))))))) (node v1 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref115 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 v0 (node v1 (node v0 (node (node (node v2 v1) (node (node v3 (node v4 (node v5 (node v4 v4)))) (node v1 (node (node v3 (node v4 (node v5 (node v4 v4)))) (node v3 (node v4 (node v5 (node v4 v4)))))))) (node v0 v0)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.2
  exact absurd (congrArg sz e5.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tr (Psub.l _ _)))))))

theorem ref116 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 v0 (node v1 (node v0 (node (node (node v2 v1) (node (node v3 (node v4 (node v5 (node v4 v4)))) (node v1 (node (node v3 (node v4 (node v5 (node v4 v4)))) (node v3 (node v4 (node v5 (node v4 v4)))))))) (node v0 v0)))) := by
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

theorem ref117 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c3 v0 (node v1 (node v0 (node (node (node v2 v1) (node (node v3 (node v4 (node v5 (node v4 v4)))) (node v1 (node (node v3 (node v4 (node v5 (node v4 v4)))) (node v3 (node v4 (node v5 (node v4 v4)))))))) (node v0 v0)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.2
  exact absurd (congrArg sz e5.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.r _ _)))))

theorem ref118 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c1 (node v0 (node (node v1 (node v2 (node v3 (node v2 v2)))) (node (node v4 (node v5 (node v0 (node v5 v5)))) (node (node v1 (node v2 (node v3 (node v2 v2)))) (node v1 (node v2 (node v3 (node v2 v2)))))))) (node v6 v6) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  exact absurd (congrArg sz e5.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref119 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c2 (node v0 (node (node v1 (node v2 (node v3 (node v2 v2)))) (node (node v4 (node v5 (node v0 (node v5 v5)))) (node (node v1 (node v2 (node v3 (node v2 v2)))) (node v1 (node v2 (node v3 (node v2 v2)))))))) (node v6 v6) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  exact absurd (congrArg sz e5.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref120 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c3 (node v0 (node (node v1 (node v2 (node v3 (node v2 v2)))) (node (node v4 (node v5 (node v0 (node v5 v5)))) (node (node v1 (node v2 (node v3 (node v2 v2)))) (node v1 (node v2 (node v3 (node v2 v2)))))))) (node v6 v6) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := (e4.1).symm
  subst e5
  exact absurd (congrArg sz e4.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref121 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c4 (node v0 (node (node v1 (node v2 (node v3 (node v2 v2)))) (node (node v4 (node v5 (node v0 (node v5 v5)))) (node (node v1 (node v2 (node v3 (node v2 v2)))) (node v1 (node v2 (node v3 (node v2 v2)))))))) (node v6 v6) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  exact absurd (congrArg sz e2.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tr (Psub.tr (Psub.l _ _)))))))

theorem ref122 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c1 v0 (node (node v1 (node (node v2 (node v3 (node v4 (node v3 v3)))) (node (node v5 (node v6 (node v1 (node v6 v6)))) (node (node v2 (node v3 (node v4 (node v3 v3)))) (node v2 (node v3 (node v4 (node v3 v3)))))))) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := (e3.1).symm
  subst e4
  exact absurd (congrArg sz e3.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tr (Psub.tr (Psub.tl (Psub.tr (Psub.l _ _)))))))))

theorem ref123 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c2 v0 (node (node v1 (node (node v2 (node v3 (node v4 (node v3 v3)))) (node (node v5 (node v6 (node v1 (node v6 v6)))) (node (node v2 (node v3 (node v4 (node v3 v3)))) (node v2 (node v3 (node v4 (node v3 v3)))))))) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := (e3.1).symm
  subst e4
  have e5 := e3.2
  subst e5
  have e6 := Tr.node.inj e2.2
  exact absurd (congrArg sz e6.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tr (Psub.tr (Psub.tl (Psub.l _ _)))))))))

theorem ref124 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c3 v0 (node (node v1 (node (node v2 (node v3 (node v4 (node v3 v3)))) (node (node v5 (node v6 (node v1 (node v6 v6)))) (node (node v2 (node v3 (node v4 (node v3 v3)))) (node v2 (node v3 (node v4 (node v3 v3)))))))) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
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

theorem ref125 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c4 v0 (node (node v1 (node (node v2 (node v3 (node v4 (node v3 v3)))) (node (node v5 (node v6 (node v1 (node v6 v6)))) (node (node v2 (node v3 (node v4 (node v3 v3)))) (node v2 (node v3 (node v4 (node v3 v3)))))))) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref126 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c1 (node v0 (node v1 (node v2 (node v1 v1)))) (node v3 (node (node v2 (node (node v4 (node v5 (node v6 (node v5 v5)))) (node (node v0 (node v1 (node v2 (node v1 v1)))) (node (node v4 (node v5 (node v6 (node v5 v5)))) (node v4 (node v5 (node v6 (node v5 v5)))))))) (node v3 v3))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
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

theorem ref127 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c2 (node v0 (node v1 (node v2 (node v1 v1)))) (node v3 (node (node v2 (node (node v4 (node v5 (node v6 (node v5 v5)))) (node (node v0 (node v1 (node v2 (node v1 v1)))) (node (node v4 (node v5 (node v6 (node v5 v5)))) (node v4 (node v5 (node v6 (node v5 v5)))))))) (node v3 v3))) := by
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

theorem ref128 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c3 (node v0 (node v1 (node v2 (node v1 v1)))) (node v3 (node (node v2 (node (node v4 (node v5 (node v6 (node v5 v5)))) (node (node v0 (node v1 (node v2 (node v1 v1)))) (node (node v4 (node v5 (node v6 (node v5 v5)))) (node v4 (node v5 (node v6 (node v5 v5)))))))) (node v3 v3))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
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

theorem ref129 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c4 (node v0 (node v1 (node v2 (node v1 v1)))) (node v3 (node (node v2 (node (node v4 (node v5 (node v6 (node v5 v5)))) (node (node v0 (node v1 (node v2 (node v1 v1)))) (node (node v4 (node v5 (node v6 (node v5 v5)))) (node v4 (node v5 (node v6 (node v5 v5)))))))) (node v3 v3))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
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

theorem ref130 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c1 v0 (node (node v1 (node v2 (node v3 (node v2 v2)))) (node v0 (node (node v3 (node (node v4 (node v5 (node v6 (node v5 v5)))) (node (node v1 (node v2 (node v3 (node v2 v2)))) (node (node v4 (node v5 (node v6 (node v5 v5)))) (node v4 (node v5 (node v6 (node v5 v5)))))))) (node v0 v0)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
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
  exact absurd (congrArg sz e13.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref131 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c2 v0 (node (node v1 (node v2 (node v3 (node v2 v2)))) (node v0 (node (node v3 (node (node v4 (node v5 (node v6 (node v5 v5)))) (node (node v1 (node v2 (node v3 (node v2 v2)))) (node (node v4 (node v5 (node v6 (node v5 v5)))) (node v4 (node v5 (node v6 (node v5 v5)))))))) (node v0 v0)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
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

theorem ref132 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c3 v0 (node (node v1 (node v2 (node v3 (node v2 v2)))) (node v0 (node (node v3 (node (node v4 (node v5 (node v6 (node v5 v5)))) (node (node v1 (node v2 (node v3 (node v2 v2)))) (node (node v4 (node v5 (node v6 (node v5 v5)))) (node v4 (node v5 (node v6 (node v5 v5)))))))) (node v0 v0)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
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

theorem ref133 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node (node v0 (node v1 (node v2 (node v1 v1)))) v3) (node v4 (node v3 (node v4 v4))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.r _ _)))

theorem ref134 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node (node v0 (node v1 (node v2 (node v1 v1)))) v3) (node v4 (node v3 (node v4 v4))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.r _ _)))

theorem ref135 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node (node v0 (node v1 (node v2 (node v1 v1)))) v3) (node v4 (node v3 (node v4 v4))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.r _ _)))

theorem ref136 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node (node v0 (node v1 (node v2 (node v1 v1)))) v3) (node v4 (node v3 (node v4 v4))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.r _ _)))

theorem ref137 (v0 : Tr) : ¬ c1 v0 v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  exact absurd (congrArg sz eb) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref138 (v0 : Tr) : ¬ c2 v0 v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  exact absurd (congrArg sz eb) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref139 (v0 : Tr) : ¬ c3 v0 v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := ea
  subst e1
  exact absurd (congrArg sz eb) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref140 (v0 : Tr) : ¬ c4 v0 v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  exact absurd (congrArg sz eb) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref141 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node (node (node v0 v1) (node v2 v3)) v2) (node (node v0 v1) (node v2 (node (node v0 v1) (node v0 v1))))) (node v0 v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))

theorem ref142 (v0 v1 v2 v3 : Tr) : ¬ c2 (node (node (node (node v0 v1) (node v2 v3)) v2) (node (node v0 v1) (node v2 (node (node v0 v1) (node v0 v1))))) (node v0 v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))

theorem ref143 (v0 v1 v2 v3 : Tr) : ¬ c3 (node (node (node (node v0 v1) (node v2 v3)) v2) (node (node v0 v1) (node v2 (node (node v0 v1) (node v0 v1))))) (node v0 v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref144 (v0 v1 v2 v3 : Tr) : ¬ c4 (node (node (node (node v0 v1) (node v2 v3)) v2) (node (node v0 v1) (node v2 (node (node v0 v1) (node v0 v1))))) (node v0 v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  exact absurd (congrArg sz e2.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref145 (v0 v1 v2 v3 : Tr) : ¬ c1 v0 (node (node (node (node (node v0 v1) (node v2 v3)) v2) (node (node v0 v1) (node v2 (node (node v0 v1) (node v0 v1))))) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref146 (v0 v1 v2 v3 : Tr) : ¬ c2 v0 (node (node (node (node (node v0 v1) (node v2 v3)) v2) (node (node v0 v1) (node v2 (node (node v0 v1) (node v0 v1))))) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref147 (v0 v1 v2 v3 : Tr) : ¬ c3 v0 (node (node (node (node (node v0 v1) (node v2 v3)) v2) (node (node v0 v1) (node v2 (node (node v0 v1) (node v0 v1))))) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := e3.1
  subst e4
  have e5 := e3.2
  subst e5
  have e6 := Tr.node.inj e2.2
  exact absurd (congrArg sz e6.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref148 (v0 v1 v2 v3 : Tr) : ¬ c4 v0 (node (node (node (node (node v0 v1) (node v2 v3)) v2) (node (node v0 v1) (node v2 (node (node v0 v1) (node v0 v1))))) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))))

theorem ref149 (v0 v1 v2 v3 : Tr) : ¬ c1 v0 (node v1 (node (node (node (node (node v1 v2) (node v0 v3)) v0) (node (node v1 v2) (node v0 (node (node v1 v2) (node v1 v2))))) (node v1 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))

theorem ref150 (v0 v1 v2 v3 : Tr) : ¬ c2 v0 (node v1 (node (node (node (node (node v1 v2) (node v0 v3)) v0) (node (node v1 v2) (node v0 (node (node v1 v2) (node v1 v2))))) (node v1 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))

theorem ref151 (v0 v1 v2 v3 : Tr) : ¬ c3 v0 (node v1 (node (node (node (node (node v1 v2) (node v0 v3)) v0) (node (node v1 v2) (node v0 (node (node v1 v2) (node v1 v2))))) (node v1 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _))))))

theorem ref152 (v0 v1 v2 v3 : Tr) : ¬ c4 v0 (node v1 (node (node (node (node (node v1 v2) (node v0 v3)) v0) (node (node v1 v2) (node v0 (node (node v1 v2) (node v1 v2))))) (node v1 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _))))))

theorem ref153 (v0 v1 v2 v3 : Tr) : ¬ c1 v0 (node v1 (node v0 (node (node (node (node (node v0 v2) (node v1 v3)) v1) (node (node v0 v2) (node v1 (node (node v0 v2) (node v0 v2))))) (node v0 v0)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.2
  exact absurd (congrArg sz e5.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _)))))))))

theorem ref154 (v0 v1 v2 v3 : Tr) : ¬ c2 v0 (node v1 (node v0 (node (node (node (node (node v0 v2) (node v1 v3)) v1) (node (node v0 v2) (node v1 (node (node v0 v2) (node v0 v2))))) (node v0 v0)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.2
  exact absurd (congrArg sz e5.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.r _ _)))))))

theorem ref155 (v0 v1 v2 v3 : Tr) : ¬ c3 v0 (node v1 (node v0 (node (node (node (node (node v0 v2) (node v1 v3)) v1) (node (node v0 v2) (node v1 (node (node v0 v2) (node v0 v2))))) (node v0 v0)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.2
  exact absurd (congrArg sz e5.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.r _ _)))))))

theorem ref156 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node (node (node v0 v1) v2) v3) (node (node v0 v1) (node v3 (node (node v0 v1) (node v0 v1))))) (node v0 v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))

theorem ref157 (v0 v1 v2 v3 : Tr) : ¬ c2 (node (node (node (node v0 v1) v2) v3) (node (node v0 v1) (node v3 (node (node v0 v1) (node v0 v1))))) (node v0 v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))

theorem ref158 (v0 v1 v2 v3 : Tr) : ¬ c3 (node (node (node (node v0 v1) v2) v3) (node (node v0 v1) (node v3 (node (node v0 v1) (node v0 v1))))) (node v0 v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref159 (v0 v1 v2 v3 : Tr) : ¬ c4 (node (node (node (node v0 v1) v2) v3) (node (node v0 v1) (node v3 (node (node v0 v1) (node v0 v1))))) (node v0 v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  exact absurd (congrArg sz e2.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref160 (v0 v1 v2 v3 : Tr) : ¬ c1 v0 (node (node (node (node (node v0 v1) v2) v3) (node (node v0 v1) (node v3 (node (node v0 v1) (node v0 v1))))) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref161 (v0 v1 v2 v3 : Tr) : ¬ c2 v0 (node (node (node (node (node v0 v1) v2) v3) (node (node v0 v1) (node v3 (node (node v0 v1) (node v0 v1))))) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref162 (v0 v1 v2 v3 : Tr) : ¬ c3 v0 (node (node (node (node (node v0 v1) v2) v3) (node (node v0 v1) (node v3 (node (node v0 v1) (node v0 v1))))) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := e3.1
  subst e4
  have e5 := e3.2
  subst e5
  have e6 := Tr.node.inj e2.2
  exact absurd (congrArg sz e6.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref163 (v0 v1 v2 v3 : Tr) : ¬ c4 v0 (node (node (node (node (node v0 v1) v2) v3) (node (node v0 v1) (node v3 (node (node v0 v1) (node v0 v1))))) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))))

theorem ref164 (v0 v1 v2 v3 : Tr) : ¬ c1 v0 (node v1 (node (node (node (node (node v1 v2) v3) v0) (node (node v1 v2) (node v0 (node (node v1 v2) (node v1 v2))))) (node v1 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))

theorem ref165 (v0 v1 v2 v3 : Tr) : ¬ c2 v0 (node v1 (node (node (node (node (node v1 v2) v3) v0) (node (node v1 v2) (node v0 (node (node v1 v2) (node v1 v2))))) (node v1 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))

theorem ref166 (v0 v1 v2 v3 : Tr) : ¬ c3 v0 (node v1 (node (node (node (node (node v1 v2) v3) v0) (node (node v1 v2) (node v0 (node (node v1 v2) (node v1 v2))))) (node v1 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref167 (v0 v1 v2 v3 : Tr) : ¬ c4 v0 (node v1 (node (node (node (node (node v1 v2) v3) v0) (node (node v1 v2) (node v0 (node (node v1 v2) (node v1 v2))))) (node v1 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref168 (v0 v1 v2 v3 : Tr) : ¬ c1 v0 (node v1 (node v0 (node (node (node (node (node v0 v2) v3) v1) (node (node v0 v2) (node v1 (node (node v0 v2) (node v0 v2))))) (node v0 v0)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.2
  exact absurd (congrArg sz e5.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tr (Psub.l _ _)))))))

theorem ref169 (v0 v1 v2 v3 : Tr) : ¬ c2 v0 (node v1 (node v0 (node (node (node (node (node v0 v2) v3) v1) (node (node v0 v2) (node v1 (node (node v0 v2) (node v0 v2))))) (node v0 v0)))) := by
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

theorem ref170 (v0 v1 v2 v3 : Tr) : ¬ c3 v0 (node v1 (node v0 (node (node (node (node (node v0 v2) v3) v1) (node (node v0 v2) (node v1 (node (node v0 v2) (node v0 v2))))) (node v0 v0)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.2
  exact absurd (congrArg sz e5.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.r _ _)))))

theorem ref171 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node v0 v1) (node (node v2 v3) (node v1 (node (node v2 v3) (node v2 v3))))) (node v2 v2) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _)))))))

theorem ref172 (v0 v1 v2 v3 : Tr) : ¬ c2 (node (node v0 v1) (node (node v2 v3) (node v1 (node (node v2 v3) (node v2 v3))))) (node v2 v2) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _)))))))

theorem ref173 (v0 v1 v2 v3 : Tr) : ¬ c3 (node (node v0 v1) (node (node v2 v3) (node v1 (node (node v2 v3) (node v2 v3))))) (node v2 v2) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref174 (v0 v1 v2 v3 : Tr) : ¬ c4 (node (node v0 v1) (node (node v2 v3) (node v1 (node (node v2 v3) (node v2 v3))))) (node v2 v2) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  exact absurd (congrArg sz e2.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref175 (v0 v1 v2 v3 : Tr) : ¬ c1 v0 (node (node (node v1 v2) (node (node v0 v3) (node v2 (node (node v0 v3) (node v0 v3))))) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := (e4.1).symm
  subst e5
  have e6 := (e4.2).symm
  subst e6
  exact absurd (congrArg sz e3.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.l _ _)))))

theorem ref176 (v0 v1 v2 v3 : Tr) : ¬ c2 v0 (node (node (node v1 v2) (node (node v0 v3) (node v2 (node (node v0 v3) (node v0 v3))))) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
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
  exact absurd (congrArg sz e8.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref177 (v0 v1 v2 v3 : Tr) : ¬ c3 v0 (node (node (node v1 v2) (node (node v0 v3) (node v2 (node (node v0 v3) (node v0 v3))))) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := e3.1
  subst e4
  have e5 := e3.2
  subst e5
  have e6 := Tr.node.inj e2.2
  exact absurd (congrArg sz e6.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref178 (v0 v1 v2 v3 : Tr) : ¬ c4 v0 (node (node (node v1 v2) (node (node v0 v3) (node v2 (node (node v0 v3) (node v0 v3))))) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tr (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _)))))))))

theorem ref179 (v0 v1 v2 v3 : Tr) : ¬ c1 v0 (node v1 (node (node (node v2 v0) (node (node v1 v3) (node v0 (node (node v1 v3) (node v1 v3))))) (node v1 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref180 (v0 v1 v2 v3 : Tr) : ¬ c2 v0 (node v1 (node (node (node v2 v0) (node (node v1 v3) (node v0 (node (node v1 v3) (node v1 v3))))) (node v1 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref181 (v0 v1 v2 v3 : Tr) : ¬ c3 v0 (node v1 (node (node (node v2 v0) (node (node v1 v3) (node v0 (node (node v1 v3) (node v1 v3))))) (node v1 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref182 (v0 v1 v2 v3 : Tr) : ¬ c4 v0 (node v1 (node (node (node v2 v0) (node (node v1 v3) (node v0 (node (node v1 v3) (node v1 v3))))) (node v1 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref183 (v0 v1 v2 v3 : Tr) : ¬ c1 v0 (node v1 (node v0 (node (node (node v2 v1) (node (node v0 v3) (node v1 (node (node v0 v3) (node v0 v3))))) (node v0 v0)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.2
  exact absurd (congrArg sz e5.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tr (Psub.l _ _)))))))

theorem ref184 (v0 v1 v2 v3 : Tr) : ¬ c2 v0 (node v1 (node v0 (node (node (node v2 v1) (node (node v0 v3) (node v1 (node (node v0 v3) (node v0 v3))))) (node v0 v0)))) := by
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

theorem ref185 (v0 v1 v2 v3 : Tr) : ¬ c3 v0 (node v1 (node v0 (node (node (node v2 v1) (node (node v0 v3) (node v1 (node (node v0 v3) (node v0 v3))))) (node v0 v0)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.2
  exact absurd (congrArg sz e5.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.r _ _)))))

theorem ref186 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node v0 (node (node v1 v2) (node (node v3 (node v4 (node v0 (node v4 v4)))) (node (node v1 v2) (node v1 v2))))) (node v1 v1) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _)))))))

theorem ref187 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node v0 (node (node v1 v2) (node (node v3 (node v4 (node v0 (node v4 v4)))) (node (node v1 v2) (node v1 v2))))) (node v1 v1) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _)))))))

theorem ref188 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node v0 (node (node v1 v2) (node (node v3 (node v4 (node v0 (node v4 v4)))) (node (node v1 v2) (node v1 v2))))) (node v1 v1) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref189 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node v0 (node (node v1 v2) (node (node v3 (node v4 (node v0 (node v4 v4)))) (node (node v1 v2) (node v1 v2))))) (node v1 v1) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  exact absurd (congrArg sz e2.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref190 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 v0 (node (node v1 (node (node v0 v2) (node (node v3 (node v4 (node v1 (node v4 v4)))) (node (node v0 v2) (node v0 v2))))) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := (e3.1).symm
  subst e4
  exact absurd (congrArg sz e3.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tr (Psub.tr (Psub.tl (Psub.tr (Psub.l _ _)))))))))

theorem ref191 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 v0 (node (node v1 (node (node v0 v2) (node (node v3 (node v4 (node v1 (node v4 v4)))) (node (node v0 v2) (node v0 v2))))) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := (e3.1).symm
  subst e4
  have e5 := e3.2
  subst e5
  have e6 := Tr.node.inj e2.2
  exact absurd (congrArg sz e6.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref192 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 v0 (node (node v1 (node (node v0 v2) (node (node v3 (node v4 (node v1 (node v4 v4)))) (node (node v0 v2) (node v0 v2))))) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := e3.1
  subst e4
  have e5 := e3.2
  subst e5
  have e6 := Tr.node.inj e2.2
  exact absurd (congrArg sz e6.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref193 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 v0 (node (node v1 (node (node v0 v2) (node (node v3 (node v4 (node v1 (node v4 v4)))) (node (node v0 v2) (node v0 v2))))) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tr (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _)))))))))

theorem ref194 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node v0 (node v1 (node v2 (node v1 v1)))) (node v3 (node (node v2 (node (node v3 v4) (node (node v0 (node v1 (node v2 (node v1 v1)))) (node (node v3 v4) (node v3 v4))))) (node v3 v3))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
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
  exact absurd (congrArg sz e7.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _)))))))

theorem ref195 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node v0 (node v1 (node v2 (node v1 v1)))) (node v3 (node (node v2 (node (node v3 v4) (node (node v0 (node v1 (node v2 (node v1 v1)))) (node (node v3 v4) (node v3 v4))))) (node v3 v3))) := by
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
  exact absurd (congrArg sz e7.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _)))))))

theorem ref196 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node v0 (node v1 (node v2 (node v1 v1)))) (node v3 (node (node v2 (node (node v3 v4) (node (node v0 (node v1 (node v2 (node v1 v1)))) (node (node v3 v4) (node v3 v4))))) (node v3 v3))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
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

theorem ref197 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node v0 (node v1 (node v2 (node v1 v1)))) (node v3 (node (node v2 (node (node v3 v4) (node (node v0 (node v1 (node v2 (node v1 v1)))) (node (node v3 v4) (node v3 v4))))) (node v3 v3))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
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

theorem ref198 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 v0 (node (node v1 (node v2 (node v3 (node v2 v2)))) (node v0 (node (node v3 (node (node v0 v4) (node (node v1 (node v2 (node v3 (node v2 v2)))) (node (node v0 v4) (node v0 v4))))) (node v0 v0)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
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
  exact absurd (congrArg sz e13.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref199 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 v0 (node (node v1 (node v2 (node v3 (node v2 v2)))) (node v0 (node (node v3 (node (node v0 v4) (node (node v1 (node v2 (node v3 (node v2 v2)))) (node (node v0 v4) (node v0 v4))))) (node v0 v0)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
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
  exact absurd (congrArg sz e13.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref200 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 v0 (node (node v1 (node v2 (node v3 (node v2 v2)))) (node v0 (node (node v3 (node (node v0 v4) (node (node v1 (node v2 (node v3 (node v2 v2)))) (node (node v0 v4) (node v0 v4))))) (node v0 v0)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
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
  have e14 := (e13.1).symm
  subst e14
  exact absurd (congrArg sz e13.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref201 (v0 v1 v2 : Tr) : ¬ c1 (node (node v0 v1) v2) (node v0 (node v2 (node v0 v0))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref202 (v0 v1 v2 : Tr) : ¬ c2 (node (node v0 v1) v2) (node v0 (node v2 (node v0 v0))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref203 (v0 v1 v2 : Tr) : ¬ c3 (node (node v0 v1) v2) (node v0 (node v2 (node v0 v0))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.r _ _)))

theorem ref204 (v0 v1 v2 : Tr) : ¬ c4 (node (node v0 v1) v2) (node v0 (node v2 (node v0 v0))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.r _ _)))

theorem ref205 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 (node (node (node (node v0 (node v1 (node v2 (node v3 (node v2 v2))))) (node v4 v5)) v4) (node (node v0 (node v1 (node v2 (node v3 (node v2 v2))))) (node v4 (node (node v0 (node v1 (node v2 (node v3 (node v2 v2))))) (node v0 (node v1 (node v2 (node v3 (node v2 v2))))))))) (node v0 v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))

theorem ref206 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 (node (node (node (node v0 (node v1 (node v2 (node v3 (node v2 v2))))) (node v4 v5)) v4) (node (node v0 (node v1 (node v2 (node v3 (node v2 v2))))) (node v4 (node (node v0 (node v1 (node v2 (node v3 (node v2 v2))))) (node v0 (node v1 (node v2 (node v3 (node v2 v2))))))))) (node v0 v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))

theorem ref207 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c3 (node (node (node (node v0 (node v1 (node v2 (node v3 (node v2 v2))))) (node v4 v5)) v4) (node (node v0 (node v1 (node v2 (node v3 (node v2 v2))))) (node v4 (node (node v0 (node v1 (node v2 (node v3 (node v2 v2))))) (node v0 (node v1 (node v2 (node v3 (node v2 v2))))))))) (node v0 v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref208 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c4 (node (node (node (node v0 (node v1 (node v2 (node v3 (node v2 v2))))) (node v4 v5)) v4) (node (node v0 (node v1 (node v2 (node v3 (node v2 v2))))) (node v4 (node (node v0 (node v1 (node v2 (node v3 (node v2 v2))))) (node v0 (node v1 (node v2 (node v3 (node v2 v2))))))))) (node v0 v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  exact absurd (congrArg sz e2.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref209 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 v0 (node (node (node (node (node v0 (node v1 (node v2 (node v3 (node v2 v2))))) (node v4 v5)) v4) (node (node v0 (node v1 (node v2 (node v3 (node v2 v2))))) (node v4 (node (node v0 (node v1 (node v2 (node v3 (node v2 v2))))) (node v0 (node v1 (node v2 (node v3 (node v2 v2))))))))) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref210 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 v0 (node (node (node (node (node v0 (node v1 (node v2 (node v3 (node v2 v2))))) (node v4 v5)) v4) (node (node v0 (node v1 (node v2 (node v3 (node v2 v2))))) (node v4 (node (node v0 (node v1 (node v2 (node v3 (node v2 v2))))) (node v0 (node v1 (node v2 (node v3 (node v2 v2))))))))) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref211 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c3 v0 (node (node (node (node (node v0 (node v1 (node v2 (node v3 (node v2 v2))))) (node v4 v5)) v4) (node (node v0 (node v1 (node v2 (node v3 (node v2 v2))))) (node v4 (node (node v0 (node v1 (node v2 (node v3 (node v2 v2))))) (node v0 (node v1 (node v2 (node v3 (node v2 v2))))))))) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := e3.1
  subst e4
  have e5 := e3.2
  subst e5
  have e6 := Tr.node.inj e2.2
  exact absurd (congrArg sz e6.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref212 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c4 v0 (node (node (node (node (node v0 (node v1 (node v2 (node v3 (node v2 v2))))) (node v4 v5)) v4) (node (node v0 (node v1 (node v2 (node v3 (node v2 v2))))) (node v4 (node (node v0 (node v1 (node v2 (node v3 (node v2 v2))))) (node v0 (node v1 (node v2 (node v3 (node v2 v2))))))))) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))))

theorem ref213 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 v0 (node v1 (node (node (node (node (node v1 (node v2 (node v3 (node v4 (node v3 v3))))) (node v0 v5)) v0) (node (node v1 (node v2 (node v3 (node v4 (node v3 v3))))) (node v0 (node (node v1 (node v2 (node v3 (node v4 (node v3 v3))))) (node v1 (node v2 (node v3 (node v4 (node v3 v3))))))))) (node v1 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))

theorem ref214 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 v0 (node v1 (node (node (node (node (node v1 (node v2 (node v3 (node v4 (node v3 v3))))) (node v0 v5)) v0) (node (node v1 (node v2 (node v3 (node v4 (node v3 v3))))) (node v0 (node (node v1 (node v2 (node v3 (node v4 (node v3 v3))))) (node v1 (node v2 (node v3 (node v4 (node v3 v3))))))))) (node v1 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))

theorem ref215 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c3 v0 (node v1 (node (node (node (node (node v1 (node v2 (node v3 (node v4 (node v3 v3))))) (node v0 v5)) v0) (node (node v1 (node v2 (node v3 (node v4 (node v3 v3))))) (node v0 (node (node v1 (node v2 (node v3 (node v4 (node v3 v3))))) (node v1 (node v2 (node v3 (node v4 (node v3 v3))))))))) (node v1 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _))))))

theorem ref216 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c4 v0 (node v1 (node (node (node (node (node v1 (node v2 (node v3 (node v4 (node v3 v3))))) (node v0 v5)) v0) (node (node v1 (node v2 (node v3 (node v4 (node v3 v3))))) (node v0 (node (node v1 (node v2 (node v3 (node v4 (node v3 v3))))) (node v1 (node v2 (node v3 (node v4 (node v3 v3))))))))) (node v1 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _))))))

theorem ref217 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 v0 (node v1 (node v0 (node (node (node (node (node v0 (node v2 (node v3 (node v4 (node v3 v3))))) (node v1 v5)) v1) (node (node v0 (node v2 (node v3 (node v4 (node v3 v3))))) (node v1 (node (node v0 (node v2 (node v3 (node v4 (node v3 v3))))) (node v0 (node v2 (node v3 (node v4 (node v3 v3))))))))) (node v0 v0)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.2
  exact absurd (congrArg sz e5.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _)))))))))

theorem ref218 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 v0 (node v1 (node v0 (node (node (node (node (node v0 (node v2 (node v3 (node v4 (node v3 v3))))) (node v1 v5)) v1) (node (node v0 (node v2 (node v3 (node v4 (node v3 v3))))) (node v1 (node (node v0 (node v2 (node v3 (node v4 (node v3 v3))))) (node v0 (node v2 (node v3 (node v4 (node v3 v3))))))))) (node v0 v0)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.2
  exact absurd (congrArg sz e5.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.r _ _)))))))

theorem ref219 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c3 v0 (node v1 (node v0 (node (node (node (node (node v0 (node v2 (node v3 (node v4 (node v3 v3))))) (node v1 v5)) v1) (node (node v0 (node v2 (node v3 (node v4 (node v3 v3))))) (node v1 (node (node v0 (node v2 (node v3 (node v4 (node v3 v3))))) (node v0 (node v2 (node v3 (node v4 (node v3 v3))))))))) (node v0 v0)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.2
  exact absurd (congrArg sz e5.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.r _ _)))))))

theorem ref220 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 (node (node (node (node v0 (node v1 (node v2 (node v3 (node v2 v2))))) v4) v5) (node (node v0 (node v1 (node v2 (node v3 (node v2 v2))))) (node v5 (node (node v0 (node v1 (node v2 (node v3 (node v2 v2))))) (node v0 (node v1 (node v2 (node v3 (node v2 v2))))))))) (node v0 v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))

theorem ref221 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 (node (node (node (node v0 (node v1 (node v2 (node v3 (node v2 v2))))) v4) v5) (node (node v0 (node v1 (node v2 (node v3 (node v2 v2))))) (node v5 (node (node v0 (node v1 (node v2 (node v3 (node v2 v2))))) (node v0 (node v1 (node v2 (node v3 (node v2 v2))))))))) (node v0 v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))

theorem ref222 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c3 (node (node (node (node v0 (node v1 (node v2 (node v3 (node v2 v2))))) v4) v5) (node (node v0 (node v1 (node v2 (node v3 (node v2 v2))))) (node v5 (node (node v0 (node v1 (node v2 (node v3 (node v2 v2))))) (node v0 (node v1 (node v2 (node v3 (node v2 v2))))))))) (node v0 v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref223 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c4 (node (node (node (node v0 (node v1 (node v2 (node v3 (node v2 v2))))) v4) v5) (node (node v0 (node v1 (node v2 (node v3 (node v2 v2))))) (node v5 (node (node v0 (node v1 (node v2 (node v3 (node v2 v2))))) (node v0 (node v1 (node v2 (node v3 (node v2 v2))))))))) (node v0 v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  exact absurd (congrArg sz e2.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref224 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 v0 (node (node (node (node (node v0 (node v1 (node v2 (node v3 (node v2 v2))))) v4) v5) (node (node v0 (node v1 (node v2 (node v3 (node v2 v2))))) (node v5 (node (node v0 (node v1 (node v2 (node v3 (node v2 v2))))) (node v0 (node v1 (node v2 (node v3 (node v2 v2))))))))) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref225 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 v0 (node (node (node (node (node v0 (node v1 (node v2 (node v3 (node v2 v2))))) v4) v5) (node (node v0 (node v1 (node v2 (node v3 (node v2 v2))))) (node v5 (node (node v0 (node v1 (node v2 (node v3 (node v2 v2))))) (node v0 (node v1 (node v2 (node v3 (node v2 v2))))))))) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref226 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c3 v0 (node (node (node (node (node v0 (node v1 (node v2 (node v3 (node v2 v2))))) v4) v5) (node (node v0 (node v1 (node v2 (node v3 (node v2 v2))))) (node v5 (node (node v0 (node v1 (node v2 (node v3 (node v2 v2))))) (node v0 (node v1 (node v2 (node v3 (node v2 v2))))))))) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := e3.1
  subst e4
  have e5 := e3.2
  subst e5
  have e6 := Tr.node.inj e2.2
  exact absurd (congrArg sz e6.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref227 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c4 v0 (node (node (node (node (node v0 (node v1 (node v2 (node v3 (node v2 v2))))) v4) v5) (node (node v0 (node v1 (node v2 (node v3 (node v2 v2))))) (node v5 (node (node v0 (node v1 (node v2 (node v3 (node v2 v2))))) (node v0 (node v1 (node v2 (node v3 (node v2 v2))))))))) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))))

theorem ref228 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 v0 (node v1 (node (node (node (node (node v1 (node v2 (node v3 (node v4 (node v3 v3))))) v5) v0) (node (node v1 (node v2 (node v3 (node v4 (node v3 v3))))) (node v0 (node (node v1 (node v2 (node v3 (node v4 (node v3 v3))))) (node v1 (node v2 (node v3 (node v4 (node v3 v3))))))))) (node v1 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))

theorem ref229 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 v0 (node v1 (node (node (node (node (node v1 (node v2 (node v3 (node v4 (node v3 v3))))) v5) v0) (node (node v1 (node v2 (node v3 (node v4 (node v3 v3))))) (node v0 (node (node v1 (node v2 (node v3 (node v4 (node v3 v3))))) (node v1 (node v2 (node v3 (node v4 (node v3 v3))))))))) (node v1 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))

theorem ref230 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c3 v0 (node v1 (node (node (node (node (node v1 (node v2 (node v3 (node v4 (node v3 v3))))) v5) v0) (node (node v1 (node v2 (node v3 (node v4 (node v3 v3))))) (node v0 (node (node v1 (node v2 (node v3 (node v4 (node v3 v3))))) (node v1 (node v2 (node v3 (node v4 (node v3 v3))))))))) (node v1 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref231 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c4 v0 (node v1 (node (node (node (node (node v1 (node v2 (node v3 (node v4 (node v3 v3))))) v5) v0) (node (node v1 (node v2 (node v3 (node v4 (node v3 v3))))) (node v0 (node (node v1 (node v2 (node v3 (node v4 (node v3 v3))))) (node v1 (node v2 (node v3 (node v4 (node v3 v3))))))))) (node v1 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref232 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 v0 (node v1 (node v0 (node (node (node (node (node v0 (node v2 (node v3 (node v4 (node v3 v3))))) v5) v1) (node (node v0 (node v2 (node v3 (node v4 (node v3 v3))))) (node v1 (node (node v0 (node v2 (node v3 (node v4 (node v3 v3))))) (node v0 (node v2 (node v3 (node v4 (node v3 v3))))))))) (node v0 v0)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.2
  exact absurd (congrArg sz e5.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tr (Psub.l _ _)))))))

theorem ref233 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 v0 (node v1 (node v0 (node (node (node (node (node v0 (node v2 (node v3 (node v4 (node v3 v3))))) v5) v1) (node (node v0 (node v2 (node v3 (node v4 (node v3 v3))))) (node v1 (node (node v0 (node v2 (node v3 (node v4 (node v3 v3))))) (node v0 (node v2 (node v3 (node v4 (node v3 v3))))))))) (node v0 v0)))) := by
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

theorem ref234 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c3 v0 (node v1 (node v0 (node (node (node (node (node v0 (node v2 (node v3 (node v4 (node v3 v3))))) v5) v1) (node (node v0 (node v2 (node v3 (node v4 (node v3 v3))))) (node v1 (node (node v0 (node v2 (node v3 (node v4 (node v3 v3))))) (node v0 (node v2 (node v3 (node v4 (node v3 v3))))))))) (node v0 v0)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.2
  exact absurd (congrArg sz e5.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.r _ _)))))

theorem ref235 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 (node (node v0 v1) (node (node v2 (node v3 (node v4 (node v5 (node v4 v4))))) (node v1 (node (node v2 (node v3 (node v4 (node v5 (node v4 v4))))) (node v2 (node v3 (node v4 (node v5 (node v4 v4))))))))) (node v2 v2) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _)))))))

theorem ref236 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 (node (node v0 v1) (node (node v2 (node v3 (node v4 (node v5 (node v4 v4))))) (node v1 (node (node v2 (node v3 (node v4 (node v5 (node v4 v4))))) (node v2 (node v3 (node v4 (node v5 (node v4 v4))))))))) (node v2 v2) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _)))))))

theorem ref237 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c3 (node (node v0 v1) (node (node v2 (node v3 (node v4 (node v5 (node v4 v4))))) (node v1 (node (node v2 (node v3 (node v4 (node v5 (node v4 v4))))) (node v2 (node v3 (node v4 (node v5 (node v4 v4))))))))) (node v2 v2) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref238 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c4 (node (node v0 v1) (node (node v2 (node v3 (node v4 (node v5 (node v4 v4))))) (node v1 (node (node v2 (node v3 (node v4 (node v5 (node v4 v4))))) (node v2 (node v3 (node v4 (node v5 (node v4 v4))))))))) (node v2 v2) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  exact absurd (congrArg sz e2.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref239 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 v0 (node (node (node v1 v2) (node (node v0 (node v3 (node v4 (node v5 (node v4 v4))))) (node v2 (node (node v0 (node v3 (node v4 (node v5 (node v4 v4))))) (node v0 (node v3 (node v4 (node v5 (node v4 v4))))))))) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := (e4.1).symm
  subst e5
  have e6 := (e4.2).symm
  subst e6
  exact absurd (congrArg sz e3.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.l _ _)))))

theorem ref240 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 v0 (node (node (node v1 v2) (node (node v0 (node v3 (node v4 (node v5 (node v4 v4))))) (node v2 (node (node v0 (node v3 (node v4 (node v5 (node v4 v4))))) (node v0 (node v3 (node v4 (node v5 (node v4 v4))))))))) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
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
  exact absurd (congrArg sz e8.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref241 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c3 v0 (node (node (node v1 v2) (node (node v0 (node v3 (node v4 (node v5 (node v4 v4))))) (node v2 (node (node v0 (node v3 (node v4 (node v5 (node v4 v4))))) (node v0 (node v3 (node v4 (node v5 (node v4 v4))))))))) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := e3.1
  subst e4
  have e5 := e3.2
  subst e5
  have e6 := Tr.node.inj e2.2
  exact absurd (congrArg sz e6.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref242 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c4 v0 (node (node (node v1 v2) (node (node v0 (node v3 (node v4 (node v5 (node v4 v4))))) (node v2 (node (node v0 (node v3 (node v4 (node v5 (node v4 v4))))) (node v0 (node v3 (node v4 (node v5 (node v4 v4))))))))) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tr (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _)))))))))

theorem ref243 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 v0 (node v1 (node (node (node v2 v0) (node (node v1 (node v3 (node v4 (node v5 (node v4 v4))))) (node v0 (node (node v1 (node v3 (node v4 (node v5 (node v4 v4))))) (node v1 (node v3 (node v4 (node v5 (node v4 v4))))))))) (node v1 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref244 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 v0 (node v1 (node (node (node v2 v0) (node (node v1 (node v3 (node v4 (node v5 (node v4 v4))))) (node v0 (node (node v1 (node v3 (node v4 (node v5 (node v4 v4))))) (node v1 (node v3 (node v4 (node v5 (node v4 v4))))))))) (node v1 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref245 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c3 v0 (node v1 (node (node (node v2 v0) (node (node v1 (node v3 (node v4 (node v5 (node v4 v4))))) (node v0 (node (node v1 (node v3 (node v4 (node v5 (node v4 v4))))) (node v1 (node v3 (node v4 (node v5 (node v4 v4))))))))) (node v1 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref246 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c4 v0 (node v1 (node (node (node v2 v0) (node (node v1 (node v3 (node v4 (node v5 (node v4 v4))))) (node v0 (node (node v1 (node v3 (node v4 (node v5 (node v4 v4))))) (node v1 (node v3 (node v4 (node v5 (node v4 v4))))))))) (node v1 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.r _ _))))

theorem ref247 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 v0 (node v1 (node v0 (node (node (node v2 v1) (node (node v0 (node v3 (node v4 (node v5 (node v4 v4))))) (node v1 (node (node v0 (node v3 (node v4 (node v5 (node v4 v4))))) (node v0 (node v3 (node v4 (node v5 (node v4 v4))))))))) (node v0 v0)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.2
  exact absurd (congrArg sz e5.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tr (Psub.l _ _)))))))

theorem ref248 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 v0 (node v1 (node v0 (node (node (node v2 v1) (node (node v0 (node v3 (node v4 (node v5 (node v4 v4))))) (node v1 (node (node v0 (node v3 (node v4 (node v5 (node v4 v4))))) (node v0 (node v3 (node v4 (node v5 (node v4 v4))))))))) (node v0 v0)))) := by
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

theorem ref249 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c3 v0 (node v1 (node v0 (node (node (node v2 v1) (node (node v0 (node v3 (node v4 (node v5 (node v4 v4))))) (node v1 (node (node v0 (node v3 (node v4 (node v5 (node v4 v4))))) (node v0 (node v3 (node v4 (node v5 (node v4 v4))))))))) (node v0 v0)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.2
  exact absurd (congrArg sz e5.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.r _ _)))))

theorem ref250 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c1 (node v0 (node (node v1 (node v2 (node v3 (node v4 (node v3 v3))))) (node (node v5 (node v6 (node v0 (node v6 v6)))) (node (node v1 (node v2 (node v3 (node v4 (node v3 v3))))) (node v1 (node v2 (node v3 (node v4 (node v3 v3))))))))) (node v1 v1) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _)))))))

theorem ref251 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c2 (node v0 (node (node v1 (node v2 (node v3 (node v4 (node v3 v3))))) (node (node v5 (node v6 (node v0 (node v6 v6)))) (node (node v1 (node v2 (node v3 (node v4 (node v3 v3))))) (node v1 (node v2 (node v3 (node v4 (node v3 v3))))))))) (node v1 v1) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _)))))))

theorem ref252 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c3 (node v0 (node (node v1 (node v2 (node v3 (node v4 (node v3 v3))))) (node (node v5 (node v6 (node v0 (node v6 v6)))) (node (node v1 (node v2 (node v3 (node v4 (node v3 v3))))) (node v1 (node v2 (node v3 (node v4 (node v3 v3))))))))) (node v1 v1) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref253 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c4 (node v0 (node (node v1 (node v2 (node v3 (node v4 (node v3 v3))))) (node (node v5 (node v6 (node v0 (node v6 v6)))) (node (node v1 (node v2 (node v3 (node v4 (node v3 v3))))) (node v1 (node v2 (node v3 (node v4 (node v3 v3))))))))) (node v1 v1) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  exact absurd (congrArg sz e2.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref254 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c1 v0 (node (node v1 (node (node v0 (node v2 (node v3 (node v4 (node v3 v3))))) (node (node v5 (node v6 (node v1 (node v6 v6)))) (node (node v0 (node v2 (node v3 (node v4 (node v3 v3))))) (node v0 (node v2 (node v3 (node v4 (node v3 v3))))))))) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := (e3.1).symm
  subst e4
  exact absurd (congrArg sz e3.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tr (Psub.tr (Psub.tl (Psub.tr (Psub.l _ _)))))))))

theorem ref255 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c2 v0 (node (node v1 (node (node v0 (node v2 (node v3 (node v4 (node v3 v3))))) (node (node v5 (node v6 (node v1 (node v6 v6)))) (node (node v0 (node v2 (node v3 (node v4 (node v3 v3))))) (node v0 (node v2 (node v3 (node v4 (node v3 v3))))))))) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := (e3.1).symm
  subst e4
  have e5 := e3.2
  subst e5
  have e6 := Tr.node.inj e2.2
  exact absurd (congrArg sz e6.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref256 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c3 v0 (node (node v1 (node (node v0 (node v2 (node v3 (node v4 (node v3 v3))))) (node (node v5 (node v6 (node v1 (node v6 v6)))) (node (node v0 (node v2 (node v3 (node v4 (node v3 v3))))) (node v0 (node v2 (node v3 (node v4 (node v3 v3))))))))) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := e3.1
  subst e4
  have e5 := e3.2
  subst e5
  have e6 := Tr.node.inj e2.2
  exact absurd (congrArg sz e6.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref257 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c4 v0 (node (node v1 (node (node v0 (node v2 (node v3 (node v4 (node v3 v3))))) (node (node v5 (node v6 (node v1 (node v6 v6)))) (node (node v0 (node v2 (node v3 (node v4 (node v3 v3))))) (node v0 (node v2 (node v3 (node v4 (node v3 v3))))))))) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tr (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _)))))))))

theorem ref258 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c1 (node v0 (node v1 (node v2 (node v1 v1)))) (node v3 (node (node v2 (node (node v3 (node v4 (node v5 (node v6 (node v5 v5))))) (node (node v0 (node v1 (node v2 (node v1 v1)))) (node (node v3 (node v4 (node v5 (node v6 (node v5 v5))))) (node v3 (node v4 (node v5 (node v6 (node v5 v5))))))))) (node v3 v3))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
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
  exact absurd (congrArg sz e7.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _)))))))

theorem ref259 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c2 (node v0 (node v1 (node v2 (node v1 v1)))) (node v3 (node (node v2 (node (node v3 (node v4 (node v5 (node v6 (node v5 v5))))) (node (node v0 (node v1 (node v2 (node v1 v1)))) (node (node v3 (node v4 (node v5 (node v6 (node v5 v5))))) (node v3 (node v4 (node v5 (node v6 (node v5 v5))))))))) (node v3 v3))) := by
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
  exact absurd (congrArg sz e7.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _)))))))

theorem ref260 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c3 (node v0 (node v1 (node v2 (node v1 v1)))) (node v3 (node (node v2 (node (node v3 (node v4 (node v5 (node v6 (node v5 v5))))) (node (node v0 (node v1 (node v2 (node v1 v1)))) (node (node v3 (node v4 (node v5 (node v6 (node v5 v5))))) (node v3 (node v4 (node v5 (node v6 (node v5 v5))))))))) (node v3 v3))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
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

theorem ref261 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c4 (node v0 (node v1 (node v2 (node v1 v1)))) (node v3 (node (node v2 (node (node v3 (node v4 (node v5 (node v6 (node v5 v5))))) (node (node v0 (node v1 (node v2 (node v1 v1)))) (node (node v3 (node v4 (node v5 (node v6 (node v5 v5))))) (node v3 (node v4 (node v5 (node v6 (node v5 v5))))))))) (node v3 v3))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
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

theorem ref262 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c1 v0 (node (node v1 (node v2 (node v3 (node v2 v2)))) (node v0 (node (node v3 (node (node v0 (node v4 (node v5 (node v6 (node v5 v5))))) (node (node v1 (node v2 (node v3 (node v2 v2)))) (node (node v0 (node v4 (node v5 (node v6 (node v5 v5))))) (node v0 (node v4 (node v5 (node v6 (node v5 v5))))))))) (node v0 v0)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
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
  exact absurd (congrArg sz e13.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref263 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c2 v0 (node (node v1 (node v2 (node v3 (node v2 v2)))) (node v0 (node (node v3 (node (node v0 (node v4 (node v5 (node v6 (node v5 v5))))) (node (node v1 (node v2 (node v3 (node v2 v2)))) (node (node v0 (node v4 (node v5 (node v6 (node v5 v5))))) (node v0 (node v4 (node v5 (node v6 (node v5 v5))))))))) (node v0 v0)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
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
  exact absurd (congrArg sz e13.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref264 (v0 v1 v2 v3 v4 v5 v6 : Tr) : ¬ c3 v0 (node (node v1 (node v2 (node v3 (node v2 v2)))) (node v0 (node (node v3 (node (node v0 (node v4 (node v5 (node v6 (node v5 v5))))) (node (node v1 (node v2 (node v3 (node v2 v2)))) (node (node v0 (node v4 (node v5 (node v6 (node v5 v5))))) (node v0 (node v4 (node v5 (node v6 (node v5 v5))))))))) (node v0 v0)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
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
  have e14 := (e13.1).symm
  subst e14
  have e15 := Tr.node.inj e13.2
  exact absurd (congrArg sz e15.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref265 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node (node v0 (node v1 (node v2 (node v3 (node v2 v2))))) v4) (node v0 (node v4 (node v0 v0))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref266 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node (node v0 (node v1 (node v2 (node v3 (node v2 v2))))) v4) (node v0 (node v4 (node v0 v0))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref267 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node (node v0 (node v1 (node v2 (node v3 (node v2 v2))))) v4) (node v0 (node v4 (node v0 v0))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.r _ _)))

theorem ref268 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node (node v0 (node v1 (node v2 (node v3 (node v2 v2))))) v4) (node v0 (node v4 (node v0 v0))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.r _ _)))

theorem ref269 (v0 v1 v2 : Tr) : ¬ c1 v0 (node (node v1 (node v0 v2)) v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := (e3.1).symm
  subst e4
  have e5 := e3.2
  subst e5
  exact absurd (congrArg sz e2.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref270 (v0 v1 v2 : Tr) : ¬ c2 v0 (node (node v1 (node v0 v2)) v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := (e3.1).symm
  subst e4
  have e5 := e3.2
  subst e5
  exact absurd (congrArg sz e2.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref271 (v0 v1 v2 : Tr) : ¬ c3 v0 (node (node v1 (node v0 v2)) v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := e3.1
  subst e4
  have e5 := e3.2
  subst e5
  exact absurd (congrArg sz e2.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref272 (v0 v1 v2 : Tr) : ¬ c4 v0 (node (node v1 (node v0 v2)) v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  exact absurd (congrArg sz e2.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref273 (v0 v1 v2 : Tr) : ¬ c1 (node (node v0 (node v1 v2)) v1) (node v0 v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref274 (v0 v1 v2 : Tr) : ¬ c2 (node (node v0 (node v1 v2)) v1) (node v0 v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref275 (v0 v1 v2 : Tr) : ¬ c3 (node (node v0 (node v1 v2)) v1) (node v0 v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref276 (v0 v1 v2 : Tr) : ¬ c4 (node (node v0 (node v1 v2)) v1) (node v0 v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  exact absurd (congrArg sz e2.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref277 (v0 v1 v2 : Tr) : ¬ c1 v0 (node (node (node v0 (node v1 v2)) v1) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.2
  have e6 := e5.1
  subst e6
  have e7 := e5.2
  subst e7
  have e8 := Tr.node.inj e2.2
  exact absurd (congrArg sz e8.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref278 (v0 v1 v2 : Tr) : ¬ c2 v0 (node (node (node v0 (node v1 v2)) v1) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := e4.2
  subst e5
  have e6 := e3.2
  subst e6
  have e7 := Tr.node.inj e2.2
  exact absurd (congrArg sz e7.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref279 (v0 v1 v2 : Tr) : ¬ c3 v0 (node (node (node v0 (node v1 v2)) v1) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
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

theorem ref280 (v0 v1 v2 : Tr) : ¬ c4 v0 (node (node (node v0 (node v1 v2)) v1) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _))))))))

theorem ref281 (v0 v1 v2 : Tr) : ¬ c1 (node v0 (node (node v1 (node v0 v2)) v0)) (node v1 (node (node (node v1 (node v0 v2)) v0) (node v1 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _)))))))

theorem ref282 (v0 v1 v2 : Tr) : ¬ c2 (node v0 (node (node v1 (node v0 v2)) v0)) (node v1 (node (node (node v1 (node v0 v2)) v0) (node v1 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _)))))))

theorem ref283 (v0 v1 v2 : Tr) : ¬ c3 (node v0 (node (node v1 (node v0 v2)) v0)) (node v1 (node (node (node v1 (node v0 v2)) v0) (node v1 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  exact absurd (congrArg sz e5.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref284 (v0 v1 v2 : Tr) : ¬ c4 (node v0 (node (node v1 (node v0 v2)) v0)) (node v1 (node (node (node v1 (node v0 v2)) v0) (node v1 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  exact absurd (congrArg sz e5.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref285 (v0 v1 v2 : Tr) : ¬ c1 v0 (node (node v1 (node (node v0 (node v1 v2)) v1)) (node v0 (node (node (node v0 (node v1 v2)) v1) (node v0 v0)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := (e3.1).symm
  subst e4
  exact absurd (congrArg sz e3.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tr (Psub.l _ _)))))))

theorem ref286 (v0 v1 v2 : Tr) : ¬ c1 v0 (node (node v1 v2) v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := (e3.1).symm
  subst e4
  have e5 := e3.2
  subst e5
  exact absurd (congrArg sz e2.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref287 (v0 v1 v2 : Tr) : ¬ c2 v0 (node (node v1 v2) v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := (e3.1).symm
  subst e4
  have e5 := e3.2
  subst e5
  exact absurd (congrArg sz e2.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref288 (v0 v1 v2 : Tr) : ¬ c3 v0 (node (node v1 v2) v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := e3.1
  subst e4
  have e5 := e3.2
  subst e5
  exact absurd (congrArg sz e2.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref289 (v0 v1 v2 : Tr) : ¬ c4 v0 (node (node v1 v2) v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  exact absurd (congrArg sz e2.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref290 (v0 v1 v2 : Tr) : ¬ c1 (node (node v0 v1) v2) (node v0 v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref291 (v0 v1 v2 : Tr) : ¬ c2 (node (node v0 v1) v2) (node v0 v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref292 (v0 v1 v2 : Tr) : ¬ c3 (node (node v0 v1) v2) (node v0 v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref293 (v0 v1 v2 : Tr) : ¬ c4 (node (node v0 v1) v2) (node v0 v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  exact absurd (congrArg sz e2.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref294 (v0 v1 v2 : Tr) : ¬ c1 v0 (node (node (node v0 v1) v2) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := (e4.2).symm
  subst e5
  have e6 := e3.2
  subst e6
  have e7 := Tr.node.inj e2.2
  exact absurd (congrArg sz e7.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref295 (v0 v1 v2 : Tr) : ¬ c2 v0 (node (node (node v0 v1) v2) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := e4.2
  subst e5
  have e6 := e3.2
  subst e6
  have e7 := Tr.node.inj e2.2
  exact absurd (congrArg sz e7.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref296 (v0 v1 v2 : Tr) : ¬ c3 v0 (node (node (node v0 v1) v2) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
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

theorem ref297 (v0 v1 v2 : Tr) : ¬ c4 v0 (node (node (node v0 v1) v2) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _))))))))

theorem ref298 (v0 v1 v2 : Tr) : ¬ c1 (node v0 (node (node v1 v2) v0)) (node v1 (node (node (node v1 v2) v0) (node v1 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _)))))))

theorem ref299 (v0 v1 v2 : Tr) : ¬ c2 (node v0 (node (node v1 v2) v0)) (node v1 (node (node (node v1 v2) v0) (node v1 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _)))))))

theorem ref300 (v0 v1 v2 : Tr) : ¬ c3 (node v0 (node (node v1 v2) v0)) (node v1 (node (node (node v1 v2) v0) (node v1 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  have e7 := Tr.node.inj e5.2
  have e8 := Tr.node.inj e7.1
  exact absurd (congrArg sz e8.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref301 (v0 v1 v2 : Tr) : ¬ c4 (node v0 (node (node v1 v2) v0)) (node v1 (node (node (node v1 v2) v0) (node v1 v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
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
  exact absurd (congrArg sz e7.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref302 (v0 v1 v2 : Tr) : ¬ c1 v0 (node (node v1 (node (node v0 v2) v1)) (node v0 (node (node (node v0 v2) v1) (node v0 v0)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := (e3.1).symm
  subst e4
  exact absurd (congrArg sz e3.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.l _ _)))))

theorem ref303 (v0 v1 : Tr) : ¬ c1 v0 (node v1 v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  exact absurd (congrArg sz e2.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref304 (v0 v1 : Tr) : ¬ c2 v0 (node v1 v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  exact absurd (congrArg sz e2.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref305 (v0 v1 : Tr) : ¬ c3 v0 (node v1 v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  exact absurd (congrArg sz e2.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref306 (v0 v1 : Tr) : ¬ c4 v0 (node v1 v0) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  exact absurd (congrArg sz e2.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref307 (v0 v1 v2 : Tr) : ¬ c1 (node v0 v1) (node v2 v2) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  exact absurd (congrArg sz e5.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref308 (v0 v1 v2 : Tr) : ¬ c2 (node v0 v1) (node v2 v2) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  exact absurd (congrArg sz e5.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref309 (v0 v1 v2 : Tr) : ¬ c3 (node v0 v1) (node v2 v2) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := (e4.1).symm
  subst e5
  exact absurd (congrArg sz e4.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref310 (v0 v1 v2 : Tr) : ¬ c4 (node v0 v1) (node v2 v2) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  exact absurd (congrArg sz e2.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tr (Psub.tr (Psub.l _ _)))))))

theorem ref311 (v0 v1 v2 : Tr) : ¬ c1 v0 (node (node v1 v2) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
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

theorem ref312 (v0 v1 v2 : Tr) : ¬ c2 v0 (node (node v1 v2) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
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

theorem ref313 (v0 v1 v2 : Tr) : ¬ c3 v0 (node (node v1 v2) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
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

theorem ref314 (v0 v1 v2 : Tr) : ¬ c4 v0 (node (node v1 v2) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref315 (v0 v1 v2 : Tr) : ¬ c1 (node v0 (node v1 v0)) (node v2 (node (node v1 v0) (node v2 v2))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := (e5.1).symm
  subst e6
  exact absurd (congrArg sz e5.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref316 (v0 v1 v2 : Tr) : ¬ c2 (node v0 (node v1 v0)) (node v2 (node (node v1 v0) (node v2 v2))) := by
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
  exact absurd (congrArg sz e5.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref317 (v0 v1 v2 : Tr) : ¬ c3 (node v0 (node v1 v0)) (node v2 (node (node v1 v0) (node v2 v2))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := (e5.1).symm
  subst e6
  exact absurd (congrArg sz e5.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref318 (v0 v1 v2 : Tr) : ¬ c4 (node v0 (node v1 v0)) (node v2 (node (node v1 v0) (node v2 v2))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := (e5.1).symm
  subst e6
  exact absurd (congrArg sz e5.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref319 (v0 v1 v2 : Tr) : ¬ c1 v0 (node (node v1 (node v2 v1)) (node v0 (node (node v2 v1) (node v0 v0)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := (e3.1).symm
  subst e4
  exact absurd (congrArg sz e3.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.l _ _)))))

theorem ref320 (v0 v1 v2 : Tr) : ¬ c1 (node v0 (node v1 (node v2 (node v1 v1)))) v2 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  exact absurd (congrArg sz eb) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.tr (Psub.l _ _))))))))

theorem ref321 (v0 v1 v2 : Tr) : ¬ c2 (node v0 (node v1 (node v2 (node v1 v1)))) v2 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  exact absurd (congrArg sz eb) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.tr (Psub.l _ _))))))))

theorem ref322 (v0 v1 v2 : Tr) : ¬ c3 (node v0 (node v1 (node v2 (node v1 v1)))) v2 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := ea
  subst e1
  exact absurd (congrArg sz eb) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tr (Psub.tr (Psub.l _ _)))))))

theorem ref323 (v0 v1 v2 : Tr) : ¬ c4 (node v0 (node v1 (node v2 (node v1 v1)))) v2 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  exact absurd (congrArg sz eb) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tr (Psub.tr (Psub.l _ _)))))))

theorem ref324 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node v0 (node v1 (node v2 (node v1 v1)))) v2) (node v3 (node v2 (node v3 v3))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tr (Psub.l _ _))))))

theorem ref325 (v0 v1 v2 v3 : Tr) : ¬ c2 (node (node v0 (node v1 (node v2 (node v1 v1)))) v2) (node v3 (node v2 (node v3 v3))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tr (Psub.l _ _))))))

theorem ref326 (v0 v1 v2 v3 : Tr) : ¬ c3 (node (node v0 (node v1 (node v2 (node v1 v1)))) v2) (node v3 (node v2 (node v3 v3))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tr (Psub.l _ _))))))

theorem ref327 (v0 v1 v2 v3 : Tr) : ¬ c4 (node (node v0 (node v1 (node v2 (node v1 v1)))) v2) (node v3 (node v2 (node v3 v3))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tr (Psub.l _ _))))))

theorem ref328 (v0 v1 v2 : Tr) : ¬ c1 (node v0 (node v1 v2)) v1 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  exact absurd (congrArg sz eb) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _)))))))

theorem ref329 (v0 v1 v2 : Tr) : ¬ c2 (node v0 (node v1 v2)) v1 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  exact absurd (congrArg sz eb) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _)))))))

theorem ref330 (v0 v1 v2 : Tr) : ¬ c3 (node v0 (node v1 v2)) v1 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := ea
  subst e1
  exact absurd (congrArg sz eb) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tr (Psub.l _ _))))))

theorem ref331 (v0 v1 v2 : Tr) : ¬ c4 (node v0 (node v1 v2)) v1 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  exact absurd (congrArg sz eb) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tr (Psub.l _ _))))))

theorem ref332 (v0 v1 v2 : Tr) : ¬ c1 (node (node v0 (node v1 v2)) v1) (node v0 (node v1 (node v0 v0))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref333 (v0 v1 v2 : Tr) : ¬ c2 (node (node v0 (node v1 v2)) v1) (node v0 (node v1 (node v0 v0))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref334 (v0 v1 v2 : Tr) : ¬ c3 (node (node v0 (node v1 v2)) v1) (node v0 (node v1 (node v0 v0))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.l _ _)))))

theorem ref335 (v0 v1 v2 : Tr) : ¬ c4 (node (node v0 (node v1 v2)) v1) (node v0 (node v1 (node v0 v0))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.l _ _)))))

theorem op_nf {v0 v1 : Tr} (hv0 : NF v0) (hv1 : NF v1) : NF (op v0 v1) := by
  by_cases hc1 : c1 v0 v1
  · obtain ⟨p1001, p1002, p1003, ea, eb⟩ := c1_elim hc1
    have e1 := ea
    subst e1
    have e2 := (eb).symm
    subst e2
    rw [op_c1 v0 p1002 p1003]
    exact (nf_l (nf_r (nf_l (nf_l hv1))))
  by_cases hc2 : c2 v0 v1
  · obtain ⟨p1004, p1005, p1006, ea, eb⟩ := c2_elim hc2
    have e3 := ea
    subst e3
    have e4 := (eb).symm
    subst e4
    rw [op_c2 v0 p1005 p1006 hc1]
    exact (nf_r (nf_l hv1))
  by_cases hc3 : c3 v0 v1
  · obtain ⟨p1007, p1008, p1009, ea, eb⟩ := c3_elim hc3
    have e5 := ea
    subst e5
    have e6 := (eb).symm
    subst e6
    rw [op_c3 v0 p1008 p1009 hc1 hc2]
    exact (nf_r (nf_l hv1))
  by_cases hc4 : c4 v0 v1
  · obtain ⟨p1010, p1011, p1012, p1013, ea, eb⟩ := c4_elim hc4
    have e7 := ea
    subst e7
    have e8 := (eb).symm
    subst e8
    rw [op_c4 v0 p1011 p1012 p1013 hc1 hc2 hc3]
    exact (nf_mk (nf_l (nf_l (nf_r (nf_r hv1)))) (nf_mk (nf_l (nf_r (nf_l (nf_r (nf_r hv1))))) (nf_mk (nf_l hv1) (nf_mk (nf_l (nf_r (nf_l (nf_r (nf_r hv1))))) (nf_l (nf_r (nf_l (nf_r (nf_r hv1))))) (nf_c1 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r hv1))))))) (nf_c2 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r hv1))))))) (nf_c3 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r hv1))))))) (nf_c4 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r hv1)))))))) (nf_c1 (nf_r (nf_r (nf_l (nf_r (nf_r hv1)))))) (nf_c2 (nf_r (nf_r (nf_l (nf_r (nf_r hv1)))))) (nf_c3 (nf_r (nf_r (nf_l (nf_r (nf_r hv1)))))) (nf_c4 (nf_r (nf_r (nf_l (nf_r (nf_r hv1))))))) (nf_c1 (nf_r (nf_l (nf_r (nf_r hv1))))) (nf_c2 (nf_r (nf_l (nf_r (nf_r hv1))))) (nf_c3 (nf_r (nf_l (nf_r (nf_r hv1))))) (nf_c4 (nf_r (nf_l (nf_r (nf_r hv1)))))) (nf_c1 (nf_l (nf_r (nf_r hv1)))) (nf_c2 (nf_l (nf_r (nf_r hv1)))) (nf_c3 (nf_l (nf_r (nf_r hv1)))) (nf_c4 (nf_l (nf_r (nf_r hv1)))))
  rw [op_free hc1 hc2 hc3 hc4]
  exact nf_mk hv0 hv1 hc1 hc2 hc3 hc4

theorem law (v0 v1 v2 : Tr) (hv0 : NF v0) (hv1 : NF v1) (hv2 : NF v2) : v0 = (op v1 (op (op (op v1 (op v0 v2)) v0) (op v1 (op v0 (op v1 v1))))) := by
  by_cases hm9 : c1 v0 v2
  · obtain ⟨p1014, p1015, p1016, ea10, eb11⟩ := c1_elim hm9
    have e12 := ea10
    subst e12
    have e13 := (eb11).symm
    subst e13
    rw [op_c1 v0 p1015 p1016]
    by_cases hm14 : c1 v1 p1015
    · obtain ⟨p1017, p1018, p1019, ea15, eb16⟩ := c1_elim hm14
      have e17 := ea15
      subst e17
      have e18 := (eb16).symm
      subst e18
      rw [op_c1 v1 p1018 p1019]
      by_cases hm19 : c1 p1018 v0
      · obtain ⟨p1020, p1021, p1022, ea20, eb21⟩ := c1_elim hm19
        have e22 := ea20
        subst e22
        have e23 := (eb21).symm
        subst e23
        rw [op_c1 p1018 p1021 p1022]
        rw [op_free (nf_c1 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_l (nf_l hv2)))))))) (nf_c2 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_l (nf_l hv2)))))))) (nf_c3 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_l (nf_l hv2)))))))) (nf_c4 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_l (nf_l hv2))))))))]
        have hn24 := ref1 p1018 p1021 p1022 v1
        have hn25 := ref2 p1018 p1021 p1022 v1
        have hn26 := ref3 p1018 p1021 p1022 v1
        have hn27 := ref4 p1018 p1021 p1022 v1
        rw [op_free hn24 hn25 hn26 hn27]
        have hn28 := ref5 v1 p1018 p1021 p1022
        have hn29 := ref6 v1 p1018 p1021 p1022
        have hn30 := ref7 v1 p1018 p1021 p1022
        have hn31 := ref8 v1 p1018 p1021 p1022
        rw [op_free hn28 hn29 hn30 hn31]
        have hn32 := ref9 p1021 v1 p1018 p1022
        have hn33 := ref10 p1021 v1 p1018 p1022
        have hn34 := ref11 p1021 v1 p1018 p1022
        have hn35 := ref12 p1021 v1 p1018 p1022
        rw [op_free hn32 hn33 hn34 hn35]
        have hn36 := ref13 v1 p1021 p1018 p1022
        have hn37 := ref14 v1 p1021 p1018 p1022
        have hn38 := ref15 v1 p1021 p1018 p1022
        rw [op_c4 v1 p1021 (node (node p1018 (node p1021 p1022)) p1021) p1018 hn36 hn37 hn38]
      by_cases hm39 : c2 p1018 v0
      · obtain ⟨p1023, p1024, p1025, ea40, eb41⟩ := c2_elim hm39
        have e42 := ea40
        subst e42
        have e43 := (eb41).symm
        subst e43
        rw [op_c2 p1018 p1024 p1025 hm19]
        rw [op_free (nf_c1 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_l (nf_l hv2)))))))) (nf_c2 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_l (nf_l hv2)))))))) (nf_c3 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_l (nf_l hv2)))))))) (nf_c4 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_l (nf_l hv2))))))))]
        have hn44 := ref16 p1018 p1024 p1025 v1
        have hn45 := ref17 p1018 p1024 p1025 v1
        have hn46 := ref18 p1018 p1024 p1025 v1
        have hn47 := ref19 p1018 p1024 p1025 v1
        rw [op_free hn44 hn45 hn46 hn47]
        have hn48 := ref20 v1 p1018 p1024 p1025
        have hn49 := ref21 v1 p1018 p1024 p1025
        have hn50 := ref22 v1 p1018 p1024 p1025
        have hn51 := ref23 v1 p1018 p1024 p1025
        rw [op_free hn48 hn49 hn50 hn51]
        have hn52 := ref24 p1025 v1 p1018 p1024
        have hn53 := ref25 p1025 v1 p1018 p1024
        have hn54 := ref26 p1025 v1 p1018 p1024
        have hn55 := ref27 p1025 v1 p1018 p1024
        rw [op_free hn52 hn53 hn54 hn55]
        have hn56 := ref28 v1 p1025 p1018 p1024
        have hn57 := ref29 v1 p1025 p1018 p1024
        have hn58 := ref30 v1 p1025 p1018 p1024
        rw [op_c4 v1 p1025 (node (node p1018 p1024) p1025) p1018 hn56 hn57 hn58]
      by_cases hm59 : c3 p1018 v0
      · obtain ⟨p1026, p1027, p1028, ea60, eb61⟩ := c3_elim hm59
        have e62 := ea60
        subst e62
        have e63 := (eb61).symm
        subst e63
        rw [op_c3 p1018 p1027 p1028 hm19 hm39]
        rw [op_free (nf_c1 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_l (nf_l hv2)))))))) (nf_c2 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_l (nf_l hv2)))))))) (nf_c3 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_l (nf_l hv2)))))))) (nf_c4 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_l (nf_l hv2))))))))]
        have hn64 := ref31 p1027 p1028 p1018 v1
        have hn65 := ref32 p1027 p1028 p1018 v1
        have hn66 := ref33 p1027 p1028 p1018 v1
        have hn67 := ref34 p1027 p1028 p1018 v1
        rw [op_free hn64 hn65 hn66 hn67]
        have hn68 := ref35 v1 p1027 p1028 p1018
        have hn69 := ref36 v1 p1027 p1028 p1018
        have hn70 := ref37 v1 p1027 p1028 p1018
        have hn71 := ref38 v1 p1027 p1028 p1018
        rw [op_free hn68 hn69 hn70 hn71]
        have hn72 := ref39 p1028 v1 p1027 p1018
        have hn73 := ref40 p1028 v1 p1027 p1018
        have hn74 := ref41 p1028 v1 p1027 p1018
        have hn75 := ref42 p1028 v1 p1027 p1018
        rw [op_free hn72 hn73 hn74 hn75]
        have hn76 := ref43 v1 p1028 p1027 p1018
        have hn77 := ref44 v1 p1028 p1027 p1018
        have hn78 := ref45 v1 p1028 p1027 p1018
        rw [op_c4 v1 p1028 (node p1027 p1028) p1018 hn76 hn77 hn78]
      by_cases hm79 : c4 p1018 v0
      · obtain ⟨p1029, p1030, p1031, p1032, ea80, eb81⟩ := c4_elim hm79
        have e82 := ea80
        subst e82
        have e83 := (eb81).symm
        subst e83
        rw [op_c4 p1018 p1030 p1031 p1032 hm19 hm39 hm59]
        rw [op_free (nf_c1 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_l (nf_l hv2)))))))) (nf_c2 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_l (nf_l hv2)))))))) (nf_c3 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_l (nf_l hv2)))))))) (nf_c4 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_l (nf_l hv2))))))))]
        have hn84 := ref46 p1030 p1018 p1031 p1032 v1
        have hn85 := ref47 p1030 p1018 p1031 p1032 v1
        have hn86 := ref48 p1030 p1018 p1031 p1032 v1
        have hn87 := ref49 p1030 p1018 p1031 p1032 v1
        rw [op_free hn84 hn85 hn86 hn87]
        have hn88 := ref50 v1 p1030 p1018 p1031 p1032
        have hn89 := ref51 v1 p1030 p1018 p1031 p1032
        have hn90 := ref52 v1 p1030 p1018 p1031 p1032
        have hn91 := ref53 v1 p1030 p1018 p1031 p1032
        rw [op_free hn88 hn89 hn90 hn91]
        have hn92 := ref54 p1031 p1032 p1030 v1 p1018
        have hn93 := ref55 p1031 p1032 p1030 v1 p1018
        have hn94 := ref56 p1031 p1032 p1030 v1 p1018
        have hn95 := ref57 p1031 p1032 p1030 v1 p1018
        rw [op_free hn92 hn93 hn94 hn95]
        have hn96 := ref58 v1 p1031 p1032 p1030 p1018
        have hn97 := ref59 v1 p1031 p1032 p1030 p1018
        have hn98 := ref60 v1 p1031 p1032 p1030 p1018
        rw [op_c4 v1 (node p1031 (node p1032 (node p1030 (node p1032 p1032)))) p1030 p1018 hn96 hn97 hn98]
      rw [op_free hm19 hm39 hm59 hm79]
      rw [op_free (nf_c1 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_l (nf_l hv2)))))))) (nf_c2 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_l (nf_l hv2)))))))) (nf_c3 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_l (nf_l hv2)))))))) (nf_c4 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_l (nf_l hv2))))))))]
      have hn99 := ref61 v0 v1
      have hn100 := ref62 v0 v1
      have hn101 := ref63 v0 v1
      have hn102 := ref64 v0 v1
      rw [op_free hn99 hn100 hn101 hn102]
      have hn103 := ref65 v1 v0
      have hn104 := ref66 v1 v0
      have hn105 := ref67 v1 v0
      have hn106 := ref68 v1 v0
      rw [op_free hn103 hn104 hn105 hn106]
      have hn107 := ref69 p1018 v0 v1
      have hn108 := ref70 p1018 v0 v1
      have hn109 := ref71 p1018 v0 v1
      have hn110 := ref72 p1018 v0 v1
      rw [op_free hn107 hn108 hn109 hn110]
      by_cases hm111 : c1 v1 (node (node p1018 v0) (node v1 (node v0 (node v1 v1))))
      · obtain ⟨p1033, p1034, p1035, ea112, eb113⟩ := c1_elim hm111
        have e114 := ea112
        subst e114
        have e115 := Tr.node.inj eb113
        have e116 := Tr.node.inj e115.1
        have e117 := (e116.1).symm
        subst e117
        have e118 := e116.2
        subst e118
        rw [op_c1 v1 v0 p1035]
      by_cases hm119 : c2 v1 (node (node p1018 v0) (node v1 (node v0 (node v1 v1))))
      · obtain ⟨p1036, p1037, p1038, ea120, eb121⟩ := c2_elim hm119
        have e122 := ea120
        subst e122
        have e123 := Tr.node.inj eb121
        have e124 := Tr.node.inj e123.1
        have e125 := (e124.1).symm
        subst e125
        have e126 := e124.2
        subst e126
        rw [op_c2 v1 p1037 v0 hm111]
      rw [op_c3 v1 p1018 v0 hm111 hm119]
    by_cases hm127 : c2 v1 p1015
    · obtain ⟨p1039, p1040, p1041, ea128, eb129⟩ := c2_elim hm127
      have e130 := ea128
      subst e130
      have e131 := (eb129).symm
      subst e131
      rw [op_c2 v1 p1040 p1041 hm14]
      by_cases hm132 : c1 p1041 v0
      · obtain ⟨p1042, p1043, p1044, ea133, eb134⟩ := c1_elim hm132
        have e135 := ea133
        subst e135
        have e136 := (eb134).symm
        subst e136
        rw [op_c1 p1041 p1043 p1044]
        rw [op_free (nf_c1 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_l (nf_l hv2)))))))) (nf_c2 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_l (nf_l hv2)))))))) (nf_c3 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_l (nf_l hv2)))))))) (nf_c4 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_l (nf_l hv2))))))))]
        have hn137 := ref1 p1041 p1043 p1044 v1
        have hn138 := ref2 p1041 p1043 p1044 v1
        have hn139 := ref3 p1041 p1043 p1044 v1
        have hn140 := ref4 p1041 p1043 p1044 v1
        rw [op_free hn137 hn138 hn139 hn140]
        have hn141 := ref5 v1 p1041 p1043 p1044
        have hn142 := ref6 v1 p1041 p1043 p1044
        have hn143 := ref7 v1 p1041 p1043 p1044
        have hn144 := ref8 v1 p1041 p1043 p1044
        rw [op_free hn141 hn142 hn143 hn144]
        have hn145 := ref9 p1043 v1 p1041 p1044
        have hn146 := ref10 p1043 v1 p1041 p1044
        have hn147 := ref11 p1043 v1 p1041 p1044
        have hn148 := ref12 p1043 v1 p1041 p1044
        rw [op_free hn145 hn146 hn147 hn148]
        have hn149 := ref13 v1 p1043 p1041 p1044
        have hn150 := ref14 v1 p1043 p1041 p1044
        have hn151 := ref15 v1 p1043 p1041 p1044
        rw [op_c4 v1 p1043 (node (node p1041 (node p1043 p1044)) p1043) p1041 hn149 hn150 hn151]
      by_cases hm152 : c2 p1041 v0
      · obtain ⟨p1045, p1046, p1047, ea153, eb154⟩ := c2_elim hm152
        have e155 := ea153
        subst e155
        have e156 := (eb154).symm
        subst e156
        rw [op_c2 p1041 p1046 p1047 hm132]
        rw [op_free (nf_c1 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_l (nf_l hv2)))))))) (nf_c2 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_l (nf_l hv2)))))))) (nf_c3 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_l (nf_l hv2)))))))) (nf_c4 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_l (nf_l hv2))))))))]
        have hn157 := ref16 p1041 p1046 p1047 v1
        have hn158 := ref17 p1041 p1046 p1047 v1
        have hn159 := ref18 p1041 p1046 p1047 v1
        have hn160 := ref19 p1041 p1046 p1047 v1
        rw [op_free hn157 hn158 hn159 hn160]
        have hn161 := ref20 v1 p1041 p1046 p1047
        have hn162 := ref21 v1 p1041 p1046 p1047
        have hn163 := ref22 v1 p1041 p1046 p1047
        have hn164 := ref23 v1 p1041 p1046 p1047
        rw [op_free hn161 hn162 hn163 hn164]
        have hn165 := ref24 p1047 v1 p1041 p1046
        have hn166 := ref25 p1047 v1 p1041 p1046
        have hn167 := ref26 p1047 v1 p1041 p1046
        have hn168 := ref27 p1047 v1 p1041 p1046
        rw [op_free hn165 hn166 hn167 hn168]
        have hn169 := ref28 v1 p1047 p1041 p1046
        have hn170 := ref29 v1 p1047 p1041 p1046
        have hn171 := ref30 v1 p1047 p1041 p1046
        rw [op_c4 v1 p1047 (node (node p1041 p1046) p1047) p1041 hn169 hn170 hn171]
      by_cases hm172 : c3 p1041 v0
      · obtain ⟨p1048, p1049, p1050, ea173, eb174⟩ := c3_elim hm172
        have e175 := ea173
        subst e175
        have e176 := (eb174).symm
        subst e176
        rw [op_c3 p1041 p1049 p1050 hm132 hm152]
        rw [op_free (nf_c1 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_l (nf_l hv2)))))))) (nf_c2 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_l (nf_l hv2)))))))) (nf_c3 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_l (nf_l hv2)))))))) (nf_c4 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_l (nf_l hv2))))))))]
        have hn177 := ref31 p1049 p1050 p1041 v1
        have hn178 := ref32 p1049 p1050 p1041 v1
        have hn179 := ref33 p1049 p1050 p1041 v1
        have hn180 := ref34 p1049 p1050 p1041 v1
        rw [op_free hn177 hn178 hn179 hn180]
        have hn181 := ref35 v1 p1049 p1050 p1041
        have hn182 := ref36 v1 p1049 p1050 p1041
        have hn183 := ref37 v1 p1049 p1050 p1041
        have hn184 := ref38 v1 p1049 p1050 p1041
        rw [op_free hn181 hn182 hn183 hn184]
        have hn185 := ref39 p1050 v1 p1049 p1041
        have hn186 := ref40 p1050 v1 p1049 p1041
        have hn187 := ref41 p1050 v1 p1049 p1041
        have hn188 := ref42 p1050 v1 p1049 p1041
        rw [op_free hn185 hn186 hn187 hn188]
        have hn189 := ref43 v1 p1050 p1049 p1041
        have hn190 := ref44 v1 p1050 p1049 p1041
        have hn191 := ref45 v1 p1050 p1049 p1041
        rw [op_c4 v1 p1050 (node p1049 p1050) p1041 hn189 hn190 hn191]
      by_cases hm192 : c4 p1041 v0
      · obtain ⟨p1051, p1052, p1053, p1054, ea193, eb194⟩ := c4_elim hm192
        have e195 := ea193
        subst e195
        have e196 := (eb194).symm
        subst e196
        rw [op_c4 p1041 p1052 p1053 p1054 hm132 hm152 hm172]
        rw [op_free (nf_c1 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_l (nf_l hv2)))))))) (nf_c2 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_l (nf_l hv2)))))))) (nf_c3 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_l (nf_l hv2)))))))) (nf_c4 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_l (nf_l hv2))))))))]
        have hn197 := ref46 p1052 p1041 p1053 p1054 v1
        have hn198 := ref47 p1052 p1041 p1053 p1054 v1
        have hn199 := ref48 p1052 p1041 p1053 p1054 v1
        have hn200 := ref49 p1052 p1041 p1053 p1054 v1
        rw [op_free hn197 hn198 hn199 hn200]
        have hn201 := ref50 v1 p1052 p1041 p1053 p1054
        have hn202 := ref51 v1 p1052 p1041 p1053 p1054
        have hn203 := ref52 v1 p1052 p1041 p1053 p1054
        have hn204 := ref53 v1 p1052 p1041 p1053 p1054
        rw [op_free hn201 hn202 hn203 hn204]
        have hn205 := ref54 p1053 p1054 p1052 v1 p1041
        have hn206 := ref55 p1053 p1054 p1052 v1 p1041
        have hn207 := ref56 p1053 p1054 p1052 v1 p1041
        have hn208 := ref57 p1053 p1054 p1052 v1 p1041
        rw [op_free hn205 hn206 hn207 hn208]
        have hn209 := ref58 v1 p1053 p1054 p1052 p1041
        have hn210 := ref59 v1 p1053 p1054 p1052 p1041
        have hn211 := ref60 v1 p1053 p1054 p1052 p1041
        rw [op_c4 v1 (node p1053 (node p1054 (node p1052 (node p1054 p1054)))) p1052 p1041 hn209 hn210 hn211]
      rw [op_free hm132 hm152 hm172 hm192]
      rw [op_free (nf_c1 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_l (nf_l hv2)))))))) (nf_c2 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_l (nf_l hv2)))))))) (nf_c3 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_l (nf_l hv2)))))))) (nf_c4 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_l (nf_l hv2))))))))]
      have hn212 := ref61 v0 v1
      have hn213 := ref62 v0 v1
      have hn214 := ref63 v0 v1
      have hn215 := ref64 v0 v1
      rw [op_free hn212 hn213 hn214 hn215]
      have hn216 := ref65 v1 v0
      have hn217 := ref66 v1 v0
      have hn218 := ref67 v1 v0
      have hn219 := ref68 v1 v0
      rw [op_free hn216 hn217 hn218 hn219]
      have hn220 := ref69 p1041 v0 v1
      have hn221 := ref70 p1041 v0 v1
      have hn222 := ref71 p1041 v0 v1
      have hn223 := ref72 p1041 v0 v1
      rw [op_free hn220 hn221 hn222 hn223]
      by_cases hm224 : c1 v1 (node (node p1041 v0) (node v1 (node v0 (node v1 v1))))
      · obtain ⟨p1055, p1056, p1057, ea225, eb226⟩ := c1_elim hm224
        have e227 := ea225
        subst e227
        have e228 := Tr.node.inj eb226
        have e229 := Tr.node.inj e228.1
        have e230 := (e229.1).symm
        subst e230
        have e231 := e229.2
        subst e231
        rw [op_c1 v1 v0 p1057]
      by_cases hm232 : c2 v1 (node (node p1041 v0) (node v1 (node v0 (node v1 v1))))
      · obtain ⟨p1058, p1059, p1060, ea233, eb234⟩ := c2_elim hm232
        have e235 := ea233
        subst e235
        have e236 := Tr.node.inj eb234
        have e237 := Tr.node.inj e236.1
        have e238 := (e237.1).symm
        subst e238
        have e239 := e237.2
        subst e239
        rw [op_c2 v1 p1059 v0 hm224]
      rw [op_c3 v1 p1041 v0 hm224 hm232]
    by_cases hm240 : c3 v1 p1015
    · obtain ⟨p1061, p1062, p1063, ea241, eb242⟩ := c3_elim hm240
      have e243 := ea241
      subst e243
      have e244 := (eb242).symm
      subst e244
      rw [op_c3 v1 p1062 p1063 hm14 hm127]
      by_cases hm245 : c1 p1063 v0
      · obtain ⟨p1064, p1065, p1066, ea246, eb247⟩ := c1_elim hm245
        have e248 := ea246
        subst e248
        have e249 := (eb247).symm
        subst e249
        rw [op_c1 p1063 p1065 p1066]
        rw [op_free (nf_c1 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_l (nf_l hv2)))))))) (nf_c2 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_l (nf_l hv2)))))))) (nf_c3 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_l (nf_l hv2)))))))) (nf_c4 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_l (nf_l hv2))))))))]
        have hn250 := ref1 p1063 p1065 p1066 v1
        have hn251 := ref2 p1063 p1065 p1066 v1
        have hn252 := ref3 p1063 p1065 p1066 v1
        have hn253 := ref4 p1063 p1065 p1066 v1
        rw [op_free hn250 hn251 hn252 hn253]
        have hn254 := ref5 v1 p1063 p1065 p1066
        have hn255 := ref6 v1 p1063 p1065 p1066
        have hn256 := ref7 v1 p1063 p1065 p1066
        have hn257 := ref8 v1 p1063 p1065 p1066
        rw [op_free hn254 hn255 hn256 hn257]
        have hn258 := ref9 p1065 v1 p1063 p1066
        have hn259 := ref10 p1065 v1 p1063 p1066
        have hn260 := ref11 p1065 v1 p1063 p1066
        have hn261 := ref12 p1065 v1 p1063 p1066
        rw [op_free hn258 hn259 hn260 hn261]
        have hn262 := ref13 v1 p1065 p1063 p1066
        have hn263 := ref14 v1 p1065 p1063 p1066
        have hn264 := ref15 v1 p1065 p1063 p1066
        rw [op_c4 v1 p1065 (node (node p1063 (node p1065 p1066)) p1065) p1063 hn262 hn263 hn264]
      by_cases hm265 : c2 p1063 v0
      · obtain ⟨p1067, p1068, p1069, ea266, eb267⟩ := c2_elim hm265
        have e268 := ea266
        subst e268
        have e269 := (eb267).symm
        subst e269
        rw [op_c2 p1063 p1068 p1069 hm245]
        rw [op_free (nf_c1 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_l (nf_l hv2)))))))) (nf_c2 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_l (nf_l hv2)))))))) (nf_c3 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_l (nf_l hv2)))))))) (nf_c4 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_l (nf_l hv2))))))))]
        have hn270 := ref16 p1063 p1068 p1069 v1
        have hn271 := ref17 p1063 p1068 p1069 v1
        have hn272 := ref18 p1063 p1068 p1069 v1
        have hn273 := ref19 p1063 p1068 p1069 v1
        rw [op_free hn270 hn271 hn272 hn273]
        have hn274 := ref20 v1 p1063 p1068 p1069
        have hn275 := ref21 v1 p1063 p1068 p1069
        have hn276 := ref22 v1 p1063 p1068 p1069
        have hn277 := ref23 v1 p1063 p1068 p1069
        rw [op_free hn274 hn275 hn276 hn277]
        have hn278 := ref24 p1069 v1 p1063 p1068
        have hn279 := ref25 p1069 v1 p1063 p1068
        have hn280 := ref26 p1069 v1 p1063 p1068
        have hn281 := ref27 p1069 v1 p1063 p1068
        rw [op_free hn278 hn279 hn280 hn281]
        have hn282 := ref28 v1 p1069 p1063 p1068
        have hn283 := ref29 v1 p1069 p1063 p1068
        have hn284 := ref30 v1 p1069 p1063 p1068
        rw [op_c4 v1 p1069 (node (node p1063 p1068) p1069) p1063 hn282 hn283 hn284]
      by_cases hm285 : c3 p1063 v0
      · obtain ⟨p1070, p1071, p1072, ea286, eb287⟩ := c3_elim hm285
        have e288 := ea286
        subst e288
        have e289 := (eb287).symm
        subst e289
        rw [op_c3 p1063 p1071 p1072 hm245 hm265]
        rw [op_free (nf_c1 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_l (nf_l hv2)))))))) (nf_c2 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_l (nf_l hv2)))))))) (nf_c3 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_l (nf_l hv2)))))))) (nf_c4 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_l (nf_l hv2))))))))]
        have hn290 := ref31 p1071 p1072 p1063 v1
        have hn291 := ref32 p1071 p1072 p1063 v1
        have hn292 := ref33 p1071 p1072 p1063 v1
        have hn293 := ref34 p1071 p1072 p1063 v1
        rw [op_free hn290 hn291 hn292 hn293]
        have hn294 := ref35 v1 p1071 p1072 p1063
        have hn295 := ref36 v1 p1071 p1072 p1063
        have hn296 := ref37 v1 p1071 p1072 p1063
        have hn297 := ref38 v1 p1071 p1072 p1063
        rw [op_free hn294 hn295 hn296 hn297]
        have hn298 := ref39 p1072 v1 p1071 p1063
        have hn299 := ref40 p1072 v1 p1071 p1063
        have hn300 := ref41 p1072 v1 p1071 p1063
        have hn301 := ref42 p1072 v1 p1071 p1063
        rw [op_free hn298 hn299 hn300 hn301]
        have hn302 := ref43 v1 p1072 p1071 p1063
        have hn303 := ref44 v1 p1072 p1071 p1063
        have hn304 := ref45 v1 p1072 p1071 p1063
        rw [op_c4 v1 p1072 (node p1071 p1072) p1063 hn302 hn303 hn304]
      by_cases hm305 : c4 p1063 v0
      · obtain ⟨p1073, p1074, p1075, p1076, ea306, eb307⟩ := c4_elim hm305
        have e308 := ea306
        subst e308
        have e309 := (eb307).symm
        subst e309
        rw [op_c4 p1063 p1074 p1075 p1076 hm245 hm265 hm285]
        rw [op_free (nf_c1 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_l (nf_l hv2)))))))) (nf_c2 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_l (nf_l hv2)))))))) (nf_c3 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_l (nf_l hv2)))))))) (nf_c4 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_l (nf_l hv2))))))))]
        have hn310 := ref46 p1074 p1063 p1075 p1076 v1
        have hn311 := ref47 p1074 p1063 p1075 p1076 v1
        have hn312 := ref48 p1074 p1063 p1075 p1076 v1
        have hn313 := ref49 p1074 p1063 p1075 p1076 v1
        rw [op_free hn310 hn311 hn312 hn313]
        have hn314 := ref50 v1 p1074 p1063 p1075 p1076
        have hn315 := ref51 v1 p1074 p1063 p1075 p1076
        have hn316 := ref52 v1 p1074 p1063 p1075 p1076
        have hn317 := ref53 v1 p1074 p1063 p1075 p1076
        rw [op_free hn314 hn315 hn316 hn317]
        have hn318 := ref54 p1075 p1076 p1074 v1 p1063
        have hn319 := ref55 p1075 p1076 p1074 v1 p1063
        have hn320 := ref56 p1075 p1076 p1074 v1 p1063
        have hn321 := ref57 p1075 p1076 p1074 v1 p1063
        rw [op_free hn318 hn319 hn320 hn321]
        have hn322 := ref58 v1 p1075 p1076 p1074 p1063
        have hn323 := ref59 v1 p1075 p1076 p1074 p1063
        have hn324 := ref60 v1 p1075 p1076 p1074 p1063
        rw [op_c4 v1 (node p1075 (node p1076 (node p1074 (node p1076 p1076)))) p1074 p1063 hn322 hn323 hn324]
      rw [op_free hm245 hm265 hm285 hm305]
      rw [op_free (nf_c1 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_l (nf_l hv2)))))))) (nf_c2 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_l (nf_l hv2)))))))) (nf_c3 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_l (nf_l hv2)))))))) (nf_c4 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_l (nf_l hv2))))))))]
      have hn325 := ref61 v0 v1
      have hn326 := ref62 v0 v1
      have hn327 := ref63 v0 v1
      have hn328 := ref64 v0 v1
      rw [op_free hn325 hn326 hn327 hn328]
      have hn329 := ref65 v1 v0
      have hn330 := ref66 v1 v0
      have hn331 := ref67 v1 v0
      have hn332 := ref68 v1 v0
      rw [op_free hn329 hn330 hn331 hn332]
      have hn333 := ref69 p1063 v0 v1
      have hn334 := ref70 p1063 v0 v1
      have hn335 := ref71 p1063 v0 v1
      have hn336 := ref72 p1063 v0 v1
      rw [op_free hn333 hn334 hn335 hn336]
      by_cases hm337 : c1 v1 (node (node p1063 v0) (node v1 (node v0 (node v1 v1))))
      · obtain ⟨p1077, p1078, p1079, ea338, eb339⟩ := c1_elim hm337
        have e340 := ea338
        subst e340
        have e341 := Tr.node.inj eb339
        have e342 := Tr.node.inj e341.1
        have e343 := (e342.1).symm
        subst e343
        have e344 := e342.2
        subst e344
        rw [op_c1 v1 v0 p1079]
      by_cases hm345 : c2 v1 (node (node p1063 v0) (node v1 (node v0 (node v1 v1))))
      · obtain ⟨p1080, p1081, p1082, ea346, eb347⟩ := c2_elim hm345
        have e348 := ea346
        subst e348
        have e349 := Tr.node.inj eb347
        have e350 := Tr.node.inj e349.1
        have e351 := (e350.1).symm
        subst e351
        have e352 := e350.2
        subst e352
        rw [op_c2 v1 p1081 v0 hm337]
      rw [op_c3 v1 p1063 v0 hm337 hm345]
    by_cases hm353 : c4 v1 p1015
    · obtain ⟨p1083, p1084, p1085, p1086, ea354, eb355⟩ := c4_elim hm353
      have e356 := ea354
      subst e356
      have e357 := (eb355).symm
      subst e357
      rw [op_c4 v1 p1084 p1085 p1086 hm14 hm127 hm240]
      by_cases hm358 : c1 (node p1085 (node p1086 (node p1084 (node p1086 p1086)))) v0
      · obtain ⟨p1087, p1088, p1089, ea359, eb360⟩ := c1_elim hm358
        have e361 := ea359
        subst e361
        have e362 := (eb360).symm
        subst e362
        rw [op_c1 (node p1085 (node p1086 (node p1084 (node p1086 p1086)))) p1088 p1089]
        rw [op_free (nf_c1 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_l (nf_l hv2)))))))) (nf_c2 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_l (nf_l hv2)))))))) (nf_c3 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_l (nf_l hv2)))))))) (nf_c4 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_l (nf_l hv2))))))))]
        have hn363 := ref73 p1085 p1086 p1084 p1088 p1089 v1
        have hn364 := ref74 p1085 p1086 p1084 p1088 p1089 v1
        have hn365 := ref75 p1085 p1086 p1084 p1088 p1089 v1
        have hn366 := ref76 p1085 p1086 p1084 p1088 p1089 v1
        rw [op_free hn363 hn364 hn365 hn366]
        have hn367 := ref77 v1 p1085 p1086 p1084 p1088 p1089
        have hn368 := ref78 v1 p1085 p1086 p1084 p1088 p1089
        have hn369 := ref79 v1 p1085 p1086 p1084 p1088 p1089
        have hn370 := ref80 v1 p1085 p1086 p1084 p1088 p1089
        rw [op_free hn367 hn368 hn369 hn370]
        have hn371 := ref81 p1088 v1 p1085 p1086 p1084 p1089
        have hn372 := ref82 p1088 v1 p1085 p1086 p1084 p1089
        have hn373 := ref83 p1088 v1 p1085 p1086 p1084 p1089
        have hn374 := ref84 p1088 v1 p1085 p1086 p1084 p1089
        rw [op_free hn371 hn372 hn373 hn374]
        have hn375 := ref85 v1 p1088 p1085 p1086 p1084 p1089
        have hn376 := ref86 v1 p1088 p1085 p1086 p1084 p1089
        have hn377 := ref87 v1 p1088 p1085 p1086 p1084 p1089
        rw [op_c4 v1 p1088 (node (node (node p1085 (node p1086 (node p1084 (node p1086 p1086)))) (node p1088 p1089)) p1088) (node p1085 (node p1086 (node p1084 (node p1086 p1086)))) hn375 hn376 hn377]
      by_cases hm378 : c2 (node p1085 (node p1086 (node p1084 (node p1086 p1086)))) v0
      · obtain ⟨p1090, p1091, p1092, ea379, eb380⟩ := c2_elim hm378
        have e381 := ea379
        subst e381
        have e382 := (eb380).symm
        subst e382
        rw [op_c2 (node p1085 (node p1086 (node p1084 (node p1086 p1086)))) p1091 p1092 hm358]
        rw [op_free (nf_c1 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_l (nf_l hv2)))))))) (nf_c2 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_l (nf_l hv2)))))))) (nf_c3 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_l (nf_l hv2)))))))) (nf_c4 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_l (nf_l hv2))))))))]
        have hn383 := ref88 p1085 p1086 p1084 p1091 p1092 v1
        have hn384 := ref89 p1085 p1086 p1084 p1091 p1092 v1
        have hn385 := ref90 p1085 p1086 p1084 p1091 p1092 v1
        have hn386 := ref91 p1085 p1086 p1084 p1091 p1092 v1
        rw [op_free hn383 hn384 hn385 hn386]
        have hn387 := ref92 v1 p1085 p1086 p1084 p1091 p1092
        have hn388 := ref93 v1 p1085 p1086 p1084 p1091 p1092
        have hn389 := ref94 v1 p1085 p1086 p1084 p1091 p1092
        have hn390 := ref95 v1 p1085 p1086 p1084 p1091 p1092
        rw [op_free hn387 hn388 hn389 hn390]
        have hn391 := ref96 p1092 v1 p1085 p1086 p1084 p1091
        have hn392 := ref97 p1092 v1 p1085 p1086 p1084 p1091
        have hn393 := ref98 p1092 v1 p1085 p1086 p1084 p1091
        have hn394 := ref99 p1092 v1 p1085 p1086 p1084 p1091
        rw [op_free hn391 hn392 hn393 hn394]
        have hn395 := ref100 v1 p1092 p1085 p1086 p1084 p1091
        have hn396 := ref101 v1 p1092 p1085 p1086 p1084 p1091
        have hn397 := ref102 v1 p1092 p1085 p1086 p1084 p1091
        rw [op_c4 v1 p1092 (node (node (node p1085 (node p1086 (node p1084 (node p1086 p1086)))) p1091) p1092) (node p1085 (node p1086 (node p1084 (node p1086 p1086)))) hn395 hn396 hn397]
      by_cases hm398 : c3 (node p1085 (node p1086 (node p1084 (node p1086 p1086)))) v0
      · obtain ⟨p1093, p1094, p1095, ea399, eb400⟩ := c3_elim hm398
        have e401 := ea399
        subst e401
        have e402 := (eb400).symm
        subst e402
        rw [op_c3 (node p1085 (node p1086 (node p1084 (node p1086 p1086)))) p1094 p1095 hm358 hm378]
        rw [op_free (nf_c1 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_l (nf_l hv2)))))))) (nf_c2 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_l (nf_l hv2)))))))) (nf_c3 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_l (nf_l hv2)))))))) (nf_c4 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_l (nf_l hv2))))))))]
        have hn403 := ref103 p1094 p1095 p1085 p1086 p1084 v1
        have hn404 := ref104 p1094 p1095 p1085 p1086 p1084 v1
        have hn405 := ref105 p1094 p1095 p1085 p1086 p1084 v1
        have hn406 := ref106 p1094 p1095 p1085 p1086 p1084 v1
        rw [op_free hn403 hn404 hn405 hn406]
        have hn407 := ref107 v1 p1094 p1095 p1085 p1086 p1084
        have hn408 := ref108 v1 p1094 p1095 p1085 p1086 p1084
        have hn409 := ref109 v1 p1094 p1095 p1085 p1086 p1084
        have hn410 := ref110 v1 p1094 p1095 p1085 p1086 p1084
        rw [op_free hn407 hn408 hn409 hn410]
        have hn411 := ref111 p1095 v1 p1094 p1085 p1086 p1084
        have hn412 := ref112 p1095 v1 p1094 p1085 p1086 p1084
        have hn413 := ref113 p1095 v1 p1094 p1085 p1086 p1084
        have hn414 := ref114 p1095 v1 p1094 p1085 p1086 p1084
        rw [op_free hn411 hn412 hn413 hn414]
        have hn415 := ref115 v1 p1095 p1094 p1085 p1086 p1084
        have hn416 := ref116 v1 p1095 p1094 p1085 p1086 p1084
        have hn417 := ref117 v1 p1095 p1094 p1085 p1086 p1084
        rw [op_c4 v1 p1095 (node p1094 p1095) (node p1085 (node p1086 (node p1084 (node p1086 p1086)))) hn415 hn416 hn417]
      by_cases hm418 : c4 (node p1085 (node p1086 (node p1084 (node p1086 p1086)))) v0
      · obtain ⟨p1096, p1097, p1098, p1099, ea419, eb420⟩ := c4_elim hm418
        have e421 := ea419
        subst e421
        have e422 := (eb420).symm
        subst e422
        rw [op_c4 (node p1085 (node p1086 (node p1084 (node p1086 p1086)))) p1097 p1098 p1099 hm358 hm378 hm398]
        rw [op_free (nf_c1 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_l (nf_l hv2)))))))) (nf_c2 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_l (nf_l hv2)))))))) (nf_c3 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_l (nf_l hv2)))))))) (nf_c4 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_l (nf_l hv2))))))))]
        have hn423 := ref118 p1097 p1085 p1086 p1084 p1098 p1099 v1
        have hn424 := ref119 p1097 p1085 p1086 p1084 p1098 p1099 v1
        have hn425 := ref120 p1097 p1085 p1086 p1084 p1098 p1099 v1
        have hn426 := ref121 p1097 p1085 p1086 p1084 p1098 p1099 v1
        rw [op_free hn423 hn424 hn425 hn426]
        have hn427 := ref122 v1 p1097 p1085 p1086 p1084 p1098 p1099
        have hn428 := ref123 v1 p1097 p1085 p1086 p1084 p1098 p1099
        have hn429 := ref124 v1 p1097 p1085 p1086 p1084 p1098 p1099
        have hn430 := ref125 v1 p1097 p1085 p1086 p1084 p1098 p1099
        rw [op_free hn427 hn428 hn429 hn430]
        have hn431 := ref126 p1098 p1099 p1097 v1 p1085 p1086 p1084
        have hn432 := ref127 p1098 p1099 p1097 v1 p1085 p1086 p1084
        have hn433 := ref128 p1098 p1099 p1097 v1 p1085 p1086 p1084
        have hn434 := ref129 p1098 p1099 p1097 v1 p1085 p1086 p1084
        rw [op_free hn431 hn432 hn433 hn434]
        have hn435 := ref130 v1 p1098 p1099 p1097 p1085 p1086 p1084
        have hn436 := ref131 v1 p1098 p1099 p1097 p1085 p1086 p1084
        have hn437 := ref132 v1 p1098 p1099 p1097 p1085 p1086 p1084
        rw [op_c4 v1 (node p1098 (node p1099 (node p1097 (node p1099 p1099)))) p1097 (node p1085 (node p1086 (node p1084 (node p1086 p1086)))) hn435 hn436 hn437]
      rw [op_free hm358 hm378 hm398 hm418]
      rw [op_free (nf_c1 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_l (nf_l hv2)))))))) (nf_c2 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_l (nf_l hv2)))))))) (nf_c3 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_l (nf_l hv2)))))))) (nf_c4 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_l (nf_l hv2))))))))]
      have hn438 := ref61 v0 v1
      have hn439 := ref62 v0 v1
      have hn440 := ref63 v0 v1
      have hn441 := ref64 v0 v1
      rw [op_free hn438 hn439 hn440 hn441]
      have hn442 := ref65 v1 v0
      have hn443 := ref66 v1 v0
      have hn444 := ref67 v1 v0
      have hn445 := ref68 v1 v0
      rw [op_free hn442 hn443 hn444 hn445]
      have hn446 := ref133 p1085 p1086 p1084 v0 v1
      have hn447 := ref134 p1085 p1086 p1084 v0 v1
      have hn448 := ref135 p1085 p1086 p1084 v0 v1
      have hn449 := ref136 p1085 p1086 p1084 v0 v1
      rw [op_free hn446 hn447 hn448 hn449]
      by_cases hm450 : c1 v1 (node (node (node p1085 (node p1086 (node p1084 (node p1086 p1086)))) v0) (node v1 (node v0 (node v1 v1))))
      · obtain ⟨p1100, p1101, p1102, ea451, eb452⟩ := c1_elim hm450
        have e453 := ea451
        subst e453
        have e454 := Tr.node.inj eb452
        have e455 := Tr.node.inj e454.1
        have e456 := Tr.node.inj e455.1
        have e457 := (e456.1).symm
        subst e457
        have e458 := Tr.node.inj e456.2
        have e459 := e458.1
        subst e459
        have e460 := e458.2
        subst e460
        have e461 := e455.2
        subst e461
        rw [op_c1 v1 v0 (node p1084 (node v0 v0))]
      by_cases hm462 : c2 v1 (node (node (node p1085 (node p1086 (node p1084 (node p1086 p1086)))) v0) (node v1 (node v0 (node v1 v1))))
      · obtain ⟨p1103, p1104, p1105, ea463, eb464⟩ := c2_elim hm462
        have e465 := ea463
        subst e465
        have e466 := Tr.node.inj eb464
        have e467 := Tr.node.inj e466.1
        have e468 := Tr.node.inj e467.1
        have e469 := (e468.1).symm
        subst e469
        have e470 := e468.2
        subst e470
        have e471 := e467.2
        subst e471
        rw [op_c2 v1 (node p1086 (node p1084 (node p1086 p1086))) v0 hm450]
      rw [op_c3 v1 (node p1085 (node p1086 (node p1084 (node p1086 p1086)))) v0 hm450 hm462]
    rw [op_free hm14 hm127 hm240 hm353]
    by_cases hm472 : c1 (node v1 p1015) v0
    · obtain ⟨p1106, p1107, p1108, ea473, eb474⟩ := c1_elim hm472
      have e475 := ea473
      subst e475
      have e476 := (eb474).symm
      subst e476
      rw [op_c1 (node v1 p1015) p1107 p1108]
      have hn477 := ref137 v1
      have hn478 := ref138 v1
      have hn479 := ref139 v1
      have hn480 := ref140 v1
      rw [op_free hn477 hn478 hn479 hn480]
      have hn481 := ref141 v1 p1015 p1107 p1108
      have hn482 := ref142 v1 p1015 p1107 p1108
      have hn483 := ref143 v1 p1015 p1107 p1108
      have hn484 := ref144 v1 p1015 p1107 p1108
      rw [op_free hn481 hn482 hn483 hn484]
      have hn485 := ref145 v1 p1015 p1107 p1108
      have hn486 := ref146 v1 p1015 p1107 p1108
      have hn487 := ref147 v1 p1015 p1107 p1108
      have hn488 := ref148 v1 p1015 p1107 p1108
      rw [op_free hn485 hn486 hn487 hn488]
      have hn489 := ref149 p1107 v1 p1015 p1108
      have hn490 := ref150 p1107 v1 p1015 p1108
      have hn491 := ref151 p1107 v1 p1015 p1108
      have hn492 := ref152 p1107 v1 p1015 p1108
      rw [op_free hn489 hn490 hn491 hn492]
      have hn493 := ref153 v1 p1107 p1015 p1108
      have hn494 := ref154 v1 p1107 p1015 p1108
      have hn495 := ref155 v1 p1107 p1015 p1108
      rw [op_c4 v1 p1107 (node (node (node v1 p1015) (node p1107 p1108)) p1107) (node v1 p1015) hn493 hn494 hn495]
    by_cases hm496 : c2 (node v1 p1015) v0
    · obtain ⟨p1109, p1110, p1111, ea497, eb498⟩ := c2_elim hm496
      have e499 := ea497
      subst e499
      have e500 := (eb498).symm
      subst e500
      rw [op_c2 (node v1 p1015) p1110 p1111 hm472]
      have hn501 := ref137 v1
      have hn502 := ref138 v1
      have hn503 := ref139 v1
      have hn504 := ref140 v1
      rw [op_free hn501 hn502 hn503 hn504]
      have hn505 := ref156 v1 p1015 p1110 p1111
      have hn506 := ref157 v1 p1015 p1110 p1111
      have hn507 := ref158 v1 p1015 p1110 p1111
      have hn508 := ref159 v1 p1015 p1110 p1111
      rw [op_free hn505 hn506 hn507 hn508]
      have hn509 := ref160 v1 p1015 p1110 p1111
      have hn510 := ref161 v1 p1015 p1110 p1111
      have hn511 := ref162 v1 p1015 p1110 p1111
      have hn512 := ref163 v1 p1015 p1110 p1111
      rw [op_free hn509 hn510 hn511 hn512]
      have hn513 := ref164 p1111 v1 p1015 p1110
      have hn514 := ref165 p1111 v1 p1015 p1110
      have hn515 := ref166 p1111 v1 p1015 p1110
      have hn516 := ref167 p1111 v1 p1015 p1110
      rw [op_free hn513 hn514 hn515 hn516]
      have hn517 := ref168 v1 p1111 p1015 p1110
      have hn518 := ref169 v1 p1111 p1015 p1110
      have hn519 := ref170 v1 p1111 p1015 p1110
      rw [op_c4 v1 p1111 (node (node (node v1 p1015) p1110) p1111) (node v1 p1015) hn517 hn518 hn519]
    by_cases hm520 : c3 (node v1 p1015) v0
    · obtain ⟨p1112, p1113, p1114, ea521, eb522⟩ := c3_elim hm520
      have e523 := ea521
      subst e523
      have e524 := (eb522).symm
      subst e524
      rw [op_c3 (node v1 p1015) p1113 p1114 hm472 hm496]
      have hn525 := ref137 v1
      have hn526 := ref138 v1
      have hn527 := ref139 v1
      have hn528 := ref140 v1
      rw [op_free hn525 hn526 hn527 hn528]
      have hn529 := ref171 p1113 p1114 v1 p1015
      have hn530 := ref172 p1113 p1114 v1 p1015
      have hn531 := ref173 p1113 p1114 v1 p1015
      have hn532 := ref174 p1113 p1114 v1 p1015
      rw [op_free hn529 hn530 hn531 hn532]
      have hn533 := ref175 v1 p1113 p1114 p1015
      have hn534 := ref176 v1 p1113 p1114 p1015
      have hn535 := ref177 v1 p1113 p1114 p1015
      have hn536 := ref178 v1 p1113 p1114 p1015
      rw [op_free hn533 hn534 hn535 hn536]
      have hn537 := ref179 p1114 v1 p1113 p1015
      have hn538 := ref180 p1114 v1 p1113 p1015
      have hn539 := ref181 p1114 v1 p1113 p1015
      have hn540 := ref182 p1114 v1 p1113 p1015
      rw [op_free hn537 hn538 hn539 hn540]
      have hn541 := ref183 v1 p1114 p1113 p1015
      have hn542 := ref184 v1 p1114 p1113 p1015
      have hn543 := ref185 v1 p1114 p1113 p1015
      rw [op_c4 v1 p1114 (node p1113 p1114) (node v1 p1015) hn541 hn542 hn543]
    by_cases hm544 : c4 (node v1 p1015) v0
    · obtain ⟨p1115, p1116, p1117, p1118, ea545, eb546⟩ := c4_elim hm544
      have e547 := ea545
      subst e547
      have e548 := (eb546).symm
      subst e548
      rw [op_c4 (node v1 p1015) p1116 p1117 p1118 hm472 hm496 hm520]
      have hn549 := ref137 v1
      have hn550 := ref138 v1
      have hn551 := ref139 v1
      have hn552 := ref140 v1
      rw [op_free hn549 hn550 hn551 hn552]
      have hn553 := ref186 p1116 v1 p1015 p1117 p1118
      have hn554 := ref187 p1116 v1 p1015 p1117 p1118
      have hn555 := ref188 p1116 v1 p1015 p1117 p1118
      have hn556 := ref189 p1116 v1 p1015 p1117 p1118
      rw [op_free hn553 hn554 hn555 hn556]
      have hn557 := ref190 v1 p1116 p1015 p1117 p1118
      have hn558 := ref191 v1 p1116 p1015 p1117 p1118
      have hn559 := ref192 v1 p1116 p1015 p1117 p1118
      have hn560 := ref193 v1 p1116 p1015 p1117 p1118
      rw [op_free hn557 hn558 hn559 hn560]
      have hn561 := ref194 p1117 p1118 p1116 v1 p1015
      have hn562 := ref195 p1117 p1118 p1116 v1 p1015
      have hn563 := ref196 p1117 p1118 p1116 v1 p1015
      have hn564 := ref197 p1117 p1118 p1116 v1 p1015
      rw [op_free hn561 hn562 hn563 hn564]
      have hn565 := ref198 v1 p1117 p1118 p1116 p1015
      have hn566 := ref199 v1 p1117 p1118 p1116 p1015
      have hn567 := ref200 v1 p1117 p1118 p1116 p1015
      rw [op_c4 v1 (node p1117 (node p1118 (node p1116 (node p1118 p1118)))) p1116 (node v1 p1015) hn565 hn566 hn567]
    rw [op_free hm472 hm496 hm520 hm544]
    have hn568 := ref137 v1
    have hn569 := ref138 v1
    have hn570 := ref139 v1
    have hn571 := ref140 v1
    rw [op_free hn568 hn569 hn570 hn571]
    have hn572 := ref61 v0 v1
    have hn573 := ref62 v0 v1
    have hn574 := ref63 v0 v1
    have hn575 := ref64 v0 v1
    rw [op_free hn572 hn573 hn574 hn575]
    have hn576 := ref65 v1 v0
    have hn577 := ref66 v1 v0
    have hn578 := ref67 v1 v0
    have hn579 := ref68 v1 v0
    rw [op_free hn576 hn577 hn578 hn579]
    have hn580 := ref201 v1 p1015 v0
    have hn581 := ref202 v1 p1015 v0
    have hn582 := ref203 v1 p1015 v0
    have hn583 := ref204 v1 p1015 v0
    rw [op_free hn580 hn581 hn582 hn583]
    by_cases hm584 : c1 v1 (node (node (node v1 p1015) v0) (node v1 (node v0 (node v1 v1))))
    · obtain ⟨p1119, p1120, p1121, ea585, eb586⟩ := c1_elim hm584
      have e587 := ea585
      subst e587
      have e588 := Tr.node.inj eb586
      have e589 := Tr.node.inj e588.1
      have e590 := Tr.node.inj e589.1
      have e591 := (e590.2).symm
      subst e591
      have e592 := e589.2
      subst e592
      rw [op_c1 v1 v0 p1121]
    rw [op_c2 v1 p1015 v0 hm584]
  by_cases hm593 : c2 v0 v2
  · obtain ⟨p1122, p1123, p1124, ea594, eb595⟩ := c2_elim hm593
    have e596 := ea594
    subst e596
    have e597 := (eb595).symm
    subst e597
    rw [op_c2 v0 p1123 p1124 hm9]
    by_cases hm598 : c1 v1 p1124
    · obtain ⟨p1125, p1126, p1127, ea599, eb600⟩ := c1_elim hm598
      have e601 := ea599
      subst e601
      have e602 := (eb600).symm
      subst e602
      rw [op_c1 v1 p1126 p1127]
      by_cases hm603 : c1 p1126 v0
      · obtain ⟨p1128, p1129, p1130, ea604, eb605⟩ := c1_elim hm603
        have e606 := ea604
        subst e606
        have e607 := (eb605).symm
        subst e607
        rw [op_c1 p1126 p1129 p1130]
        rw [op_free (nf_c1 (nf_r (nf_r (nf_r (nf_r (nf_l hv2)))))) (nf_c2 (nf_r (nf_r (nf_r (nf_r (nf_l hv2)))))) (nf_c3 (nf_r (nf_r (nf_r (nf_r (nf_l hv2)))))) (nf_c4 (nf_r (nf_r (nf_r (nf_r (nf_l hv2))))))]
        have hn608 := ref1 p1126 p1129 p1130 v1
        have hn609 := ref2 p1126 p1129 p1130 v1
        have hn610 := ref3 p1126 p1129 p1130 v1
        have hn611 := ref4 p1126 p1129 p1130 v1
        rw [op_free hn608 hn609 hn610 hn611]
        have hn612 := ref5 v1 p1126 p1129 p1130
        have hn613 := ref6 v1 p1126 p1129 p1130
        have hn614 := ref7 v1 p1126 p1129 p1130
        have hn615 := ref8 v1 p1126 p1129 p1130
        rw [op_free hn612 hn613 hn614 hn615]
        have hn616 := ref9 p1129 v1 p1126 p1130
        have hn617 := ref10 p1129 v1 p1126 p1130
        have hn618 := ref11 p1129 v1 p1126 p1130
        have hn619 := ref12 p1129 v1 p1126 p1130
        rw [op_free hn616 hn617 hn618 hn619]
        have hn620 := ref13 v1 p1129 p1126 p1130
        have hn621 := ref14 v1 p1129 p1126 p1130
        have hn622 := ref15 v1 p1129 p1126 p1130
        rw [op_c4 v1 p1129 (node (node p1126 (node p1129 p1130)) p1129) p1126 hn620 hn621 hn622]
      by_cases hm623 : c2 p1126 v0
      · obtain ⟨p1131, p1132, p1133, ea624, eb625⟩ := c2_elim hm623
        have e626 := ea624
        subst e626
        have e627 := (eb625).symm
        subst e627
        rw [op_c2 p1126 p1132 p1133 hm603]
        rw [op_free (nf_c1 (nf_r (nf_r (nf_r (nf_r (nf_l hv2)))))) (nf_c2 (nf_r (nf_r (nf_r (nf_r (nf_l hv2)))))) (nf_c3 (nf_r (nf_r (nf_r (nf_r (nf_l hv2)))))) (nf_c4 (nf_r (nf_r (nf_r (nf_r (nf_l hv2))))))]
        have hn628 := ref16 p1126 p1132 p1133 v1
        have hn629 := ref17 p1126 p1132 p1133 v1
        have hn630 := ref18 p1126 p1132 p1133 v1
        have hn631 := ref19 p1126 p1132 p1133 v1
        rw [op_free hn628 hn629 hn630 hn631]
        have hn632 := ref20 v1 p1126 p1132 p1133
        have hn633 := ref21 v1 p1126 p1132 p1133
        have hn634 := ref22 v1 p1126 p1132 p1133
        have hn635 := ref23 v1 p1126 p1132 p1133
        rw [op_free hn632 hn633 hn634 hn635]
        have hn636 := ref24 p1133 v1 p1126 p1132
        have hn637 := ref25 p1133 v1 p1126 p1132
        have hn638 := ref26 p1133 v1 p1126 p1132
        have hn639 := ref27 p1133 v1 p1126 p1132
        rw [op_free hn636 hn637 hn638 hn639]
        have hn640 := ref28 v1 p1133 p1126 p1132
        have hn641 := ref29 v1 p1133 p1126 p1132
        have hn642 := ref30 v1 p1133 p1126 p1132
        rw [op_c4 v1 p1133 (node (node p1126 p1132) p1133) p1126 hn640 hn641 hn642]
      by_cases hm643 : c3 p1126 v0
      · obtain ⟨p1134, p1135, p1136, ea644, eb645⟩ := c3_elim hm643
        have e646 := ea644
        subst e646
        have e647 := (eb645).symm
        subst e647
        rw [op_c3 p1126 p1135 p1136 hm603 hm623]
        rw [op_free (nf_c1 (nf_r (nf_r (nf_r (nf_r (nf_l hv2)))))) (nf_c2 (nf_r (nf_r (nf_r (nf_r (nf_l hv2)))))) (nf_c3 (nf_r (nf_r (nf_r (nf_r (nf_l hv2)))))) (nf_c4 (nf_r (nf_r (nf_r (nf_r (nf_l hv2))))))]
        have hn648 := ref31 p1135 p1136 p1126 v1
        have hn649 := ref32 p1135 p1136 p1126 v1
        have hn650 := ref33 p1135 p1136 p1126 v1
        have hn651 := ref34 p1135 p1136 p1126 v1
        rw [op_free hn648 hn649 hn650 hn651]
        have hn652 := ref35 v1 p1135 p1136 p1126
        have hn653 := ref36 v1 p1135 p1136 p1126
        have hn654 := ref37 v1 p1135 p1136 p1126
        have hn655 := ref38 v1 p1135 p1136 p1126
        rw [op_free hn652 hn653 hn654 hn655]
        have hn656 := ref39 p1136 v1 p1135 p1126
        have hn657 := ref40 p1136 v1 p1135 p1126
        have hn658 := ref41 p1136 v1 p1135 p1126
        have hn659 := ref42 p1136 v1 p1135 p1126
        rw [op_free hn656 hn657 hn658 hn659]
        have hn660 := ref43 v1 p1136 p1135 p1126
        have hn661 := ref44 v1 p1136 p1135 p1126
        have hn662 := ref45 v1 p1136 p1135 p1126
        rw [op_c4 v1 p1136 (node p1135 p1136) p1126 hn660 hn661 hn662]
      by_cases hm663 : c4 p1126 v0
      · obtain ⟨p1137, p1138, p1139, p1140, ea664, eb665⟩ := c4_elim hm663
        have e666 := ea664
        subst e666
        have e667 := (eb665).symm
        subst e667
        rw [op_c4 p1126 p1138 p1139 p1140 hm603 hm623 hm643]
        rw [op_free (nf_c1 (nf_r (nf_r (nf_r (nf_r (nf_l hv2)))))) (nf_c2 (nf_r (nf_r (nf_r (nf_r (nf_l hv2)))))) (nf_c3 (nf_r (nf_r (nf_r (nf_r (nf_l hv2)))))) (nf_c4 (nf_r (nf_r (nf_r (nf_r (nf_l hv2))))))]
        have hn668 := ref46 p1138 p1126 p1139 p1140 v1
        have hn669 := ref47 p1138 p1126 p1139 p1140 v1
        have hn670 := ref48 p1138 p1126 p1139 p1140 v1
        have hn671 := ref49 p1138 p1126 p1139 p1140 v1
        rw [op_free hn668 hn669 hn670 hn671]
        have hn672 := ref50 v1 p1138 p1126 p1139 p1140
        have hn673 := ref51 v1 p1138 p1126 p1139 p1140
        have hn674 := ref52 v1 p1138 p1126 p1139 p1140
        have hn675 := ref53 v1 p1138 p1126 p1139 p1140
        rw [op_free hn672 hn673 hn674 hn675]
        have hn676 := ref54 p1139 p1140 p1138 v1 p1126
        have hn677 := ref55 p1139 p1140 p1138 v1 p1126
        have hn678 := ref56 p1139 p1140 p1138 v1 p1126
        have hn679 := ref57 p1139 p1140 p1138 v1 p1126
        rw [op_free hn676 hn677 hn678 hn679]
        have hn680 := ref58 v1 p1139 p1140 p1138 p1126
        have hn681 := ref59 v1 p1139 p1140 p1138 p1126
        have hn682 := ref60 v1 p1139 p1140 p1138 p1126
        rw [op_c4 v1 (node p1139 (node p1140 (node p1138 (node p1140 p1140)))) p1138 p1126 hn680 hn681 hn682]
      rw [op_free hm603 hm623 hm643 hm663]
      rw [op_free (nf_c1 (nf_r (nf_r (nf_r (nf_r (nf_l hv2)))))) (nf_c2 (nf_r (nf_r (nf_r (nf_r (nf_l hv2)))))) (nf_c3 (nf_r (nf_r (nf_r (nf_r (nf_l hv2)))))) (nf_c4 (nf_r (nf_r (nf_r (nf_r (nf_l hv2))))))]
      have hn683 := ref61 v0 v1
      have hn684 := ref62 v0 v1
      have hn685 := ref63 v0 v1
      have hn686 := ref64 v0 v1
      rw [op_free hn683 hn684 hn685 hn686]
      have hn687 := ref65 v1 v0
      have hn688 := ref66 v1 v0
      have hn689 := ref67 v1 v0
      have hn690 := ref68 v1 v0
      rw [op_free hn687 hn688 hn689 hn690]
      have hn691 := ref69 p1126 v0 v1
      have hn692 := ref70 p1126 v0 v1
      have hn693 := ref71 p1126 v0 v1
      have hn694 := ref72 p1126 v0 v1
      rw [op_free hn691 hn692 hn693 hn694]
      by_cases hm695 : c1 v1 (node (node p1126 v0) (node v1 (node v0 (node v1 v1))))
      · obtain ⟨p1141, p1142, p1143, ea696, eb697⟩ := c1_elim hm695
        have e698 := ea696
        subst e698
        have e699 := Tr.node.inj eb697
        have e700 := Tr.node.inj e699.1
        have e701 := (e700.1).symm
        subst e701
        have e702 := e700.2
        subst e702
        rw [op_c1 v1 v0 p1143]
      by_cases hm703 : c2 v1 (node (node p1126 v0) (node v1 (node v0 (node v1 v1))))
      · obtain ⟨p1144, p1145, p1146, ea704, eb705⟩ := c2_elim hm703
        have e706 := ea704
        subst e706
        have e707 := Tr.node.inj eb705
        have e708 := Tr.node.inj e707.1
        have e709 := (e708.1).symm
        subst e709
        have e710 := e708.2
        subst e710
        rw [op_c2 v1 p1145 v0 hm695]
      rw [op_c3 v1 p1126 v0 hm695 hm703]
    by_cases hm711 : c2 v1 p1124
    · obtain ⟨p1147, p1148, p1149, ea712, eb713⟩ := c2_elim hm711
      have e714 := ea712
      subst e714
      have e715 := (eb713).symm
      subst e715
      rw [op_c2 v1 p1148 p1149 hm598]
      by_cases hm716 : c1 p1149 v0
      · obtain ⟨p1150, p1151, p1152, ea717, eb718⟩ := c1_elim hm716
        have e719 := ea717
        subst e719
        have e720 := (eb718).symm
        subst e720
        rw [op_c1 p1149 p1151 p1152]
        rw [op_free (nf_c1 (nf_r (nf_r (nf_r (nf_r (nf_l hv2)))))) (nf_c2 (nf_r (nf_r (nf_r (nf_r (nf_l hv2)))))) (nf_c3 (nf_r (nf_r (nf_r (nf_r (nf_l hv2)))))) (nf_c4 (nf_r (nf_r (nf_r (nf_r (nf_l hv2))))))]
        have hn721 := ref1 p1149 p1151 p1152 v1
        have hn722 := ref2 p1149 p1151 p1152 v1
        have hn723 := ref3 p1149 p1151 p1152 v1
        have hn724 := ref4 p1149 p1151 p1152 v1
        rw [op_free hn721 hn722 hn723 hn724]
        have hn725 := ref5 v1 p1149 p1151 p1152
        have hn726 := ref6 v1 p1149 p1151 p1152
        have hn727 := ref7 v1 p1149 p1151 p1152
        have hn728 := ref8 v1 p1149 p1151 p1152
        rw [op_free hn725 hn726 hn727 hn728]
        have hn729 := ref9 p1151 v1 p1149 p1152
        have hn730 := ref10 p1151 v1 p1149 p1152
        have hn731 := ref11 p1151 v1 p1149 p1152
        have hn732 := ref12 p1151 v1 p1149 p1152
        rw [op_free hn729 hn730 hn731 hn732]
        have hn733 := ref13 v1 p1151 p1149 p1152
        have hn734 := ref14 v1 p1151 p1149 p1152
        have hn735 := ref15 v1 p1151 p1149 p1152
        rw [op_c4 v1 p1151 (node (node p1149 (node p1151 p1152)) p1151) p1149 hn733 hn734 hn735]
      by_cases hm736 : c2 p1149 v0
      · obtain ⟨p1153, p1154, p1155, ea737, eb738⟩ := c2_elim hm736
        have e739 := ea737
        subst e739
        have e740 := (eb738).symm
        subst e740
        rw [op_c2 p1149 p1154 p1155 hm716]
        rw [op_free (nf_c1 (nf_r (nf_r (nf_r (nf_r (nf_l hv2)))))) (nf_c2 (nf_r (nf_r (nf_r (nf_r (nf_l hv2)))))) (nf_c3 (nf_r (nf_r (nf_r (nf_r (nf_l hv2)))))) (nf_c4 (nf_r (nf_r (nf_r (nf_r (nf_l hv2))))))]
        have hn741 := ref16 p1149 p1154 p1155 v1
        have hn742 := ref17 p1149 p1154 p1155 v1
        have hn743 := ref18 p1149 p1154 p1155 v1
        have hn744 := ref19 p1149 p1154 p1155 v1
        rw [op_free hn741 hn742 hn743 hn744]
        have hn745 := ref20 v1 p1149 p1154 p1155
        have hn746 := ref21 v1 p1149 p1154 p1155
        have hn747 := ref22 v1 p1149 p1154 p1155
        have hn748 := ref23 v1 p1149 p1154 p1155
        rw [op_free hn745 hn746 hn747 hn748]
        have hn749 := ref24 p1155 v1 p1149 p1154
        have hn750 := ref25 p1155 v1 p1149 p1154
        have hn751 := ref26 p1155 v1 p1149 p1154
        have hn752 := ref27 p1155 v1 p1149 p1154
        rw [op_free hn749 hn750 hn751 hn752]
        have hn753 := ref28 v1 p1155 p1149 p1154
        have hn754 := ref29 v1 p1155 p1149 p1154
        have hn755 := ref30 v1 p1155 p1149 p1154
        rw [op_c4 v1 p1155 (node (node p1149 p1154) p1155) p1149 hn753 hn754 hn755]
      by_cases hm756 : c3 p1149 v0
      · obtain ⟨p1156, p1157, p1158, ea757, eb758⟩ := c3_elim hm756
        have e759 := ea757
        subst e759
        have e760 := (eb758).symm
        subst e760
        rw [op_c3 p1149 p1157 p1158 hm716 hm736]
        rw [op_free (nf_c1 (nf_r (nf_r (nf_r (nf_r (nf_l hv2)))))) (nf_c2 (nf_r (nf_r (nf_r (nf_r (nf_l hv2)))))) (nf_c3 (nf_r (nf_r (nf_r (nf_r (nf_l hv2)))))) (nf_c4 (nf_r (nf_r (nf_r (nf_r (nf_l hv2))))))]
        have hn761 := ref31 p1157 p1158 p1149 v1
        have hn762 := ref32 p1157 p1158 p1149 v1
        have hn763 := ref33 p1157 p1158 p1149 v1
        have hn764 := ref34 p1157 p1158 p1149 v1
        rw [op_free hn761 hn762 hn763 hn764]
        have hn765 := ref35 v1 p1157 p1158 p1149
        have hn766 := ref36 v1 p1157 p1158 p1149
        have hn767 := ref37 v1 p1157 p1158 p1149
        have hn768 := ref38 v1 p1157 p1158 p1149
        rw [op_free hn765 hn766 hn767 hn768]
        have hn769 := ref39 p1158 v1 p1157 p1149
        have hn770 := ref40 p1158 v1 p1157 p1149
        have hn771 := ref41 p1158 v1 p1157 p1149
        have hn772 := ref42 p1158 v1 p1157 p1149
        rw [op_free hn769 hn770 hn771 hn772]
        have hn773 := ref43 v1 p1158 p1157 p1149
        have hn774 := ref44 v1 p1158 p1157 p1149
        have hn775 := ref45 v1 p1158 p1157 p1149
        rw [op_c4 v1 p1158 (node p1157 p1158) p1149 hn773 hn774 hn775]
      by_cases hm776 : c4 p1149 v0
      · obtain ⟨p1159, p1160, p1161, p1162, ea777, eb778⟩ := c4_elim hm776
        have e779 := ea777
        subst e779
        have e780 := (eb778).symm
        subst e780
        rw [op_c4 p1149 p1160 p1161 p1162 hm716 hm736 hm756]
        rw [op_free (nf_c1 (nf_r (nf_r (nf_r (nf_r (nf_l hv2)))))) (nf_c2 (nf_r (nf_r (nf_r (nf_r (nf_l hv2)))))) (nf_c3 (nf_r (nf_r (nf_r (nf_r (nf_l hv2)))))) (nf_c4 (nf_r (nf_r (nf_r (nf_r (nf_l hv2))))))]
        have hn781 := ref46 p1160 p1149 p1161 p1162 v1
        have hn782 := ref47 p1160 p1149 p1161 p1162 v1
        have hn783 := ref48 p1160 p1149 p1161 p1162 v1
        have hn784 := ref49 p1160 p1149 p1161 p1162 v1
        rw [op_free hn781 hn782 hn783 hn784]
        have hn785 := ref50 v1 p1160 p1149 p1161 p1162
        have hn786 := ref51 v1 p1160 p1149 p1161 p1162
        have hn787 := ref52 v1 p1160 p1149 p1161 p1162
        have hn788 := ref53 v1 p1160 p1149 p1161 p1162
        rw [op_free hn785 hn786 hn787 hn788]
        have hn789 := ref54 p1161 p1162 p1160 v1 p1149
        have hn790 := ref55 p1161 p1162 p1160 v1 p1149
        have hn791 := ref56 p1161 p1162 p1160 v1 p1149
        have hn792 := ref57 p1161 p1162 p1160 v1 p1149
        rw [op_free hn789 hn790 hn791 hn792]
        have hn793 := ref58 v1 p1161 p1162 p1160 p1149
        have hn794 := ref59 v1 p1161 p1162 p1160 p1149
        have hn795 := ref60 v1 p1161 p1162 p1160 p1149
        rw [op_c4 v1 (node p1161 (node p1162 (node p1160 (node p1162 p1162)))) p1160 p1149 hn793 hn794 hn795]
      rw [op_free hm716 hm736 hm756 hm776]
      rw [op_free (nf_c1 (nf_r (nf_r (nf_r (nf_r (nf_l hv2)))))) (nf_c2 (nf_r (nf_r (nf_r (nf_r (nf_l hv2)))))) (nf_c3 (nf_r (nf_r (nf_r (nf_r (nf_l hv2)))))) (nf_c4 (nf_r (nf_r (nf_r (nf_r (nf_l hv2))))))]
      have hn796 := ref61 v0 v1
      have hn797 := ref62 v0 v1
      have hn798 := ref63 v0 v1
      have hn799 := ref64 v0 v1
      rw [op_free hn796 hn797 hn798 hn799]
      have hn800 := ref65 v1 v0
      have hn801 := ref66 v1 v0
      have hn802 := ref67 v1 v0
      have hn803 := ref68 v1 v0
      rw [op_free hn800 hn801 hn802 hn803]
      have hn804 := ref69 p1149 v0 v1
      have hn805 := ref70 p1149 v0 v1
      have hn806 := ref71 p1149 v0 v1
      have hn807 := ref72 p1149 v0 v1
      rw [op_free hn804 hn805 hn806 hn807]
      by_cases hm808 : c1 v1 (node (node p1149 v0) (node v1 (node v0 (node v1 v1))))
      · obtain ⟨p1163, p1164, p1165, ea809, eb810⟩ := c1_elim hm808
        have e811 := ea809
        subst e811
        have e812 := Tr.node.inj eb810
        have e813 := Tr.node.inj e812.1
        have e814 := (e813.1).symm
        subst e814
        have e815 := e813.2
        subst e815
        rw [op_c1 v1 v0 p1165]
      by_cases hm816 : c2 v1 (node (node p1149 v0) (node v1 (node v0 (node v1 v1))))
      · obtain ⟨p1166, p1167, p1168, ea817, eb818⟩ := c2_elim hm816
        have e819 := ea817
        subst e819
        have e820 := Tr.node.inj eb818
        have e821 := Tr.node.inj e820.1
        have e822 := (e821.1).symm
        subst e822
        have e823 := e821.2
        subst e823
        rw [op_c2 v1 p1167 v0 hm808]
      rw [op_c3 v1 p1149 v0 hm808 hm816]
    by_cases hm824 : c3 v1 p1124
    · obtain ⟨p1169, p1170, p1171, ea825, eb826⟩ := c3_elim hm824
      have e827 := ea825
      subst e827
      have e828 := (eb826).symm
      subst e828
      rw [op_c3 v1 p1170 p1171 hm598 hm711]
      by_cases hm829 : c1 p1171 v0
      · obtain ⟨p1172, p1173, p1174, ea830, eb831⟩ := c1_elim hm829
        have e832 := ea830
        subst e832
        have e833 := (eb831).symm
        subst e833
        rw [op_c1 p1171 p1173 p1174]
        rw [op_free (nf_c1 (nf_r (nf_r (nf_r (nf_r (nf_l hv2)))))) (nf_c2 (nf_r (nf_r (nf_r (nf_r (nf_l hv2)))))) (nf_c3 (nf_r (nf_r (nf_r (nf_r (nf_l hv2)))))) (nf_c4 (nf_r (nf_r (nf_r (nf_r (nf_l hv2))))))]
        have hn834 := ref1 p1171 p1173 p1174 v1
        have hn835 := ref2 p1171 p1173 p1174 v1
        have hn836 := ref3 p1171 p1173 p1174 v1
        have hn837 := ref4 p1171 p1173 p1174 v1
        rw [op_free hn834 hn835 hn836 hn837]
        have hn838 := ref5 v1 p1171 p1173 p1174
        have hn839 := ref6 v1 p1171 p1173 p1174
        have hn840 := ref7 v1 p1171 p1173 p1174
        have hn841 := ref8 v1 p1171 p1173 p1174
        rw [op_free hn838 hn839 hn840 hn841]
        have hn842 := ref9 p1173 v1 p1171 p1174
        have hn843 := ref10 p1173 v1 p1171 p1174
        have hn844 := ref11 p1173 v1 p1171 p1174
        have hn845 := ref12 p1173 v1 p1171 p1174
        rw [op_free hn842 hn843 hn844 hn845]
        have hn846 := ref13 v1 p1173 p1171 p1174
        have hn847 := ref14 v1 p1173 p1171 p1174
        have hn848 := ref15 v1 p1173 p1171 p1174
        rw [op_c4 v1 p1173 (node (node p1171 (node p1173 p1174)) p1173) p1171 hn846 hn847 hn848]
      by_cases hm849 : c2 p1171 v0
      · obtain ⟨p1175, p1176, p1177, ea850, eb851⟩ := c2_elim hm849
        have e852 := ea850
        subst e852
        have e853 := (eb851).symm
        subst e853
        rw [op_c2 p1171 p1176 p1177 hm829]
        rw [op_free (nf_c1 (nf_r (nf_r (nf_r (nf_r (nf_l hv2)))))) (nf_c2 (nf_r (nf_r (nf_r (nf_r (nf_l hv2)))))) (nf_c3 (nf_r (nf_r (nf_r (nf_r (nf_l hv2)))))) (nf_c4 (nf_r (nf_r (nf_r (nf_r (nf_l hv2))))))]
        have hn854 := ref16 p1171 p1176 p1177 v1
        have hn855 := ref17 p1171 p1176 p1177 v1
        have hn856 := ref18 p1171 p1176 p1177 v1
        have hn857 := ref19 p1171 p1176 p1177 v1
        rw [op_free hn854 hn855 hn856 hn857]
        have hn858 := ref20 v1 p1171 p1176 p1177
        have hn859 := ref21 v1 p1171 p1176 p1177
        have hn860 := ref22 v1 p1171 p1176 p1177
        have hn861 := ref23 v1 p1171 p1176 p1177
        rw [op_free hn858 hn859 hn860 hn861]
        have hn862 := ref24 p1177 v1 p1171 p1176
        have hn863 := ref25 p1177 v1 p1171 p1176
        have hn864 := ref26 p1177 v1 p1171 p1176
        have hn865 := ref27 p1177 v1 p1171 p1176
        rw [op_free hn862 hn863 hn864 hn865]
        have hn866 := ref28 v1 p1177 p1171 p1176
        have hn867 := ref29 v1 p1177 p1171 p1176
        have hn868 := ref30 v1 p1177 p1171 p1176
        rw [op_c4 v1 p1177 (node (node p1171 p1176) p1177) p1171 hn866 hn867 hn868]
      by_cases hm869 : c3 p1171 v0
      · obtain ⟨p1178, p1179, p1180, ea870, eb871⟩ := c3_elim hm869
        have e872 := ea870
        subst e872
        have e873 := (eb871).symm
        subst e873
        rw [op_c3 p1171 p1179 p1180 hm829 hm849]
        rw [op_free (nf_c1 (nf_r (nf_r (nf_r (nf_r (nf_l hv2)))))) (nf_c2 (nf_r (nf_r (nf_r (nf_r (nf_l hv2)))))) (nf_c3 (nf_r (nf_r (nf_r (nf_r (nf_l hv2)))))) (nf_c4 (nf_r (nf_r (nf_r (nf_r (nf_l hv2))))))]
        have hn874 := ref31 p1179 p1180 p1171 v1
        have hn875 := ref32 p1179 p1180 p1171 v1
        have hn876 := ref33 p1179 p1180 p1171 v1
        have hn877 := ref34 p1179 p1180 p1171 v1
        rw [op_free hn874 hn875 hn876 hn877]
        have hn878 := ref35 v1 p1179 p1180 p1171
        have hn879 := ref36 v1 p1179 p1180 p1171
        have hn880 := ref37 v1 p1179 p1180 p1171
        have hn881 := ref38 v1 p1179 p1180 p1171
        rw [op_free hn878 hn879 hn880 hn881]
        have hn882 := ref39 p1180 v1 p1179 p1171
        have hn883 := ref40 p1180 v1 p1179 p1171
        have hn884 := ref41 p1180 v1 p1179 p1171
        have hn885 := ref42 p1180 v1 p1179 p1171
        rw [op_free hn882 hn883 hn884 hn885]
        have hn886 := ref43 v1 p1180 p1179 p1171
        have hn887 := ref44 v1 p1180 p1179 p1171
        have hn888 := ref45 v1 p1180 p1179 p1171
        rw [op_c4 v1 p1180 (node p1179 p1180) p1171 hn886 hn887 hn888]
      by_cases hm889 : c4 p1171 v0
      · obtain ⟨p1181, p1182, p1183, p1184, ea890, eb891⟩ := c4_elim hm889
        have e892 := ea890
        subst e892
        have e893 := (eb891).symm
        subst e893
        rw [op_c4 p1171 p1182 p1183 p1184 hm829 hm849 hm869]
        rw [op_free (nf_c1 (nf_r (nf_r (nf_r (nf_r (nf_l hv2)))))) (nf_c2 (nf_r (nf_r (nf_r (nf_r (nf_l hv2)))))) (nf_c3 (nf_r (nf_r (nf_r (nf_r (nf_l hv2)))))) (nf_c4 (nf_r (nf_r (nf_r (nf_r (nf_l hv2))))))]
        have hn894 := ref46 p1182 p1171 p1183 p1184 v1
        have hn895 := ref47 p1182 p1171 p1183 p1184 v1
        have hn896 := ref48 p1182 p1171 p1183 p1184 v1
        have hn897 := ref49 p1182 p1171 p1183 p1184 v1
        rw [op_free hn894 hn895 hn896 hn897]
        have hn898 := ref50 v1 p1182 p1171 p1183 p1184
        have hn899 := ref51 v1 p1182 p1171 p1183 p1184
        have hn900 := ref52 v1 p1182 p1171 p1183 p1184
        have hn901 := ref53 v1 p1182 p1171 p1183 p1184
        rw [op_free hn898 hn899 hn900 hn901]
        have hn902 := ref54 p1183 p1184 p1182 v1 p1171
        have hn903 := ref55 p1183 p1184 p1182 v1 p1171
        have hn904 := ref56 p1183 p1184 p1182 v1 p1171
        have hn905 := ref57 p1183 p1184 p1182 v1 p1171
        rw [op_free hn902 hn903 hn904 hn905]
        have hn906 := ref58 v1 p1183 p1184 p1182 p1171
        have hn907 := ref59 v1 p1183 p1184 p1182 p1171
        have hn908 := ref60 v1 p1183 p1184 p1182 p1171
        rw [op_c4 v1 (node p1183 (node p1184 (node p1182 (node p1184 p1184)))) p1182 p1171 hn906 hn907 hn908]
      rw [op_free hm829 hm849 hm869 hm889]
      rw [op_free (nf_c1 (nf_r (nf_r (nf_r (nf_r (nf_l hv2)))))) (nf_c2 (nf_r (nf_r (nf_r (nf_r (nf_l hv2)))))) (nf_c3 (nf_r (nf_r (nf_r (nf_r (nf_l hv2)))))) (nf_c4 (nf_r (nf_r (nf_r (nf_r (nf_l hv2))))))]
      have hn909 := ref61 v0 v1
      have hn910 := ref62 v0 v1
      have hn911 := ref63 v0 v1
      have hn912 := ref64 v0 v1
      rw [op_free hn909 hn910 hn911 hn912]
      have hn913 := ref65 v1 v0
      have hn914 := ref66 v1 v0
      have hn915 := ref67 v1 v0
      have hn916 := ref68 v1 v0
      rw [op_free hn913 hn914 hn915 hn916]
      have hn917 := ref69 p1171 v0 v1
      have hn918 := ref70 p1171 v0 v1
      have hn919 := ref71 p1171 v0 v1
      have hn920 := ref72 p1171 v0 v1
      rw [op_free hn917 hn918 hn919 hn920]
      by_cases hm921 : c1 v1 (node (node p1171 v0) (node v1 (node v0 (node v1 v1))))
      · obtain ⟨p1185, p1186, p1187, ea922, eb923⟩ := c1_elim hm921
        have e924 := ea922
        subst e924
        have e925 := Tr.node.inj eb923
        have e926 := Tr.node.inj e925.1
        have e927 := (e926.1).symm
        subst e927
        have e928 := e926.2
        subst e928
        rw [op_c1 v1 v0 p1187]
      by_cases hm929 : c2 v1 (node (node p1171 v0) (node v1 (node v0 (node v1 v1))))
      · obtain ⟨p1188, p1189, p1190, ea930, eb931⟩ := c2_elim hm929
        have e932 := ea930
        subst e932
        have e933 := Tr.node.inj eb931
        have e934 := Tr.node.inj e933.1
        have e935 := (e934.1).symm
        subst e935
        have e936 := e934.2
        subst e936
        rw [op_c2 v1 p1189 v0 hm921]
      rw [op_c3 v1 p1171 v0 hm921 hm929]
    by_cases hm937 : c4 v1 p1124
    · obtain ⟨p1191, p1192, p1193, p1194, ea938, eb939⟩ := c4_elim hm937
      have e940 := ea938
      subst e940
      have e941 := (eb939).symm
      subst e941
      rw [op_c4 v1 p1192 p1193 p1194 hm598 hm711 hm824]
      by_cases hm942 : c1 (node p1193 (node p1194 (node p1192 (node p1194 p1194)))) v0
      · obtain ⟨p1195, p1196, p1197, ea943, eb944⟩ := c1_elim hm942
        have e945 := ea943
        subst e945
        have e946 := (eb944).symm
        subst e946
        rw [op_c1 (node p1193 (node p1194 (node p1192 (node p1194 p1194)))) p1196 p1197]
        rw [op_free (nf_c1 (nf_r (nf_r (nf_r (nf_r (nf_l hv2)))))) (nf_c2 (nf_r (nf_r (nf_r (nf_r (nf_l hv2)))))) (nf_c3 (nf_r (nf_r (nf_r (nf_r (nf_l hv2)))))) (nf_c4 (nf_r (nf_r (nf_r (nf_r (nf_l hv2))))))]
        have hn947 := ref73 p1193 p1194 p1192 p1196 p1197 v1
        have hn948 := ref74 p1193 p1194 p1192 p1196 p1197 v1
        have hn949 := ref75 p1193 p1194 p1192 p1196 p1197 v1
        have hn950 := ref76 p1193 p1194 p1192 p1196 p1197 v1
        rw [op_free hn947 hn948 hn949 hn950]
        have hn951 := ref77 v1 p1193 p1194 p1192 p1196 p1197
        have hn952 := ref78 v1 p1193 p1194 p1192 p1196 p1197
        have hn953 := ref79 v1 p1193 p1194 p1192 p1196 p1197
        have hn954 := ref80 v1 p1193 p1194 p1192 p1196 p1197
        rw [op_free hn951 hn952 hn953 hn954]
        have hn955 := ref81 p1196 v1 p1193 p1194 p1192 p1197
        have hn956 := ref82 p1196 v1 p1193 p1194 p1192 p1197
        have hn957 := ref83 p1196 v1 p1193 p1194 p1192 p1197
        have hn958 := ref84 p1196 v1 p1193 p1194 p1192 p1197
        rw [op_free hn955 hn956 hn957 hn958]
        have hn959 := ref85 v1 p1196 p1193 p1194 p1192 p1197
        have hn960 := ref86 v1 p1196 p1193 p1194 p1192 p1197
        have hn961 := ref87 v1 p1196 p1193 p1194 p1192 p1197
        rw [op_c4 v1 p1196 (node (node (node p1193 (node p1194 (node p1192 (node p1194 p1194)))) (node p1196 p1197)) p1196) (node p1193 (node p1194 (node p1192 (node p1194 p1194)))) hn959 hn960 hn961]
      by_cases hm962 : c2 (node p1193 (node p1194 (node p1192 (node p1194 p1194)))) v0
      · obtain ⟨p1198, p1199, p1200, ea963, eb964⟩ := c2_elim hm962
        have e965 := ea963
        subst e965
        have e966 := (eb964).symm
        subst e966
        rw [op_c2 (node p1193 (node p1194 (node p1192 (node p1194 p1194)))) p1199 p1200 hm942]
        rw [op_free (nf_c1 (nf_r (nf_r (nf_r (nf_r (nf_l hv2)))))) (nf_c2 (nf_r (nf_r (nf_r (nf_r (nf_l hv2)))))) (nf_c3 (nf_r (nf_r (nf_r (nf_r (nf_l hv2)))))) (nf_c4 (nf_r (nf_r (nf_r (nf_r (nf_l hv2))))))]
        have hn967 := ref88 p1193 p1194 p1192 p1199 p1200 v1
        have hn968 := ref89 p1193 p1194 p1192 p1199 p1200 v1
        have hn969 := ref90 p1193 p1194 p1192 p1199 p1200 v1
        have hn970 := ref91 p1193 p1194 p1192 p1199 p1200 v1
        rw [op_free hn967 hn968 hn969 hn970]
        have hn971 := ref92 v1 p1193 p1194 p1192 p1199 p1200
        have hn972 := ref93 v1 p1193 p1194 p1192 p1199 p1200
        have hn973 := ref94 v1 p1193 p1194 p1192 p1199 p1200
        have hn974 := ref95 v1 p1193 p1194 p1192 p1199 p1200
        rw [op_free hn971 hn972 hn973 hn974]
        have hn975 := ref96 p1200 v1 p1193 p1194 p1192 p1199
        have hn976 := ref97 p1200 v1 p1193 p1194 p1192 p1199
        have hn977 := ref98 p1200 v1 p1193 p1194 p1192 p1199
        have hn978 := ref99 p1200 v1 p1193 p1194 p1192 p1199
        rw [op_free hn975 hn976 hn977 hn978]
        have hn979 := ref100 v1 p1200 p1193 p1194 p1192 p1199
        have hn980 := ref101 v1 p1200 p1193 p1194 p1192 p1199
        have hn981 := ref102 v1 p1200 p1193 p1194 p1192 p1199
        rw [op_c4 v1 p1200 (node (node (node p1193 (node p1194 (node p1192 (node p1194 p1194)))) p1199) p1200) (node p1193 (node p1194 (node p1192 (node p1194 p1194)))) hn979 hn980 hn981]
      by_cases hm982 : c3 (node p1193 (node p1194 (node p1192 (node p1194 p1194)))) v0
      · obtain ⟨p1201, p1202, p1203, ea983, eb984⟩ := c3_elim hm982
        have e985 := ea983
        subst e985
        have e986 := (eb984).symm
        subst e986
        rw [op_c3 (node p1193 (node p1194 (node p1192 (node p1194 p1194)))) p1202 p1203 hm942 hm962]
        rw [op_free (nf_c1 (nf_r (nf_r (nf_r (nf_r (nf_l hv2)))))) (nf_c2 (nf_r (nf_r (nf_r (nf_r (nf_l hv2)))))) (nf_c3 (nf_r (nf_r (nf_r (nf_r (nf_l hv2)))))) (nf_c4 (nf_r (nf_r (nf_r (nf_r (nf_l hv2))))))]
        have hn987 := ref103 p1202 p1203 p1193 p1194 p1192 v1
        have hn988 := ref104 p1202 p1203 p1193 p1194 p1192 v1
        have hn989 := ref105 p1202 p1203 p1193 p1194 p1192 v1
        have hn990 := ref106 p1202 p1203 p1193 p1194 p1192 v1
        rw [op_free hn987 hn988 hn989 hn990]
        have hn991 := ref107 v1 p1202 p1203 p1193 p1194 p1192
        have hn992 := ref108 v1 p1202 p1203 p1193 p1194 p1192
        have hn993 := ref109 v1 p1202 p1203 p1193 p1194 p1192
        have hn994 := ref110 v1 p1202 p1203 p1193 p1194 p1192
        rw [op_free hn991 hn992 hn993 hn994]
        have hn995 := ref111 p1203 v1 p1202 p1193 p1194 p1192
        have hn996 := ref112 p1203 v1 p1202 p1193 p1194 p1192
        have hn997 := ref113 p1203 v1 p1202 p1193 p1194 p1192
        have hn998 := ref114 p1203 v1 p1202 p1193 p1194 p1192
        rw [op_free hn995 hn996 hn997 hn998]
        have hn999 := ref115 v1 p1203 p1202 p1193 p1194 p1192
        have hn1000 := ref116 v1 p1203 p1202 p1193 p1194 p1192
        have hn1001 := ref117 v1 p1203 p1202 p1193 p1194 p1192
        rw [op_c4 v1 p1203 (node p1202 p1203) (node p1193 (node p1194 (node p1192 (node p1194 p1194)))) hn999 hn1000 hn1001]
      by_cases hm1002 : c4 (node p1193 (node p1194 (node p1192 (node p1194 p1194)))) v0
      · obtain ⟨p1204, p1205, p1206, p1207, ea1003, eb1004⟩ := c4_elim hm1002
        have e1005 := ea1003
        subst e1005
        have e1006 := (eb1004).symm
        subst e1006
        rw [op_c4 (node p1193 (node p1194 (node p1192 (node p1194 p1194)))) p1205 p1206 p1207 hm942 hm962 hm982]
        rw [op_free (nf_c1 (nf_r (nf_r (nf_r (nf_r (nf_l hv2)))))) (nf_c2 (nf_r (nf_r (nf_r (nf_r (nf_l hv2)))))) (nf_c3 (nf_r (nf_r (nf_r (nf_r (nf_l hv2)))))) (nf_c4 (nf_r (nf_r (nf_r (nf_r (nf_l hv2))))))]
        have hn1007 := ref118 p1205 p1193 p1194 p1192 p1206 p1207 v1
        have hn1008 := ref119 p1205 p1193 p1194 p1192 p1206 p1207 v1
        have hn1009 := ref120 p1205 p1193 p1194 p1192 p1206 p1207 v1
        have hn1010 := ref121 p1205 p1193 p1194 p1192 p1206 p1207 v1
        rw [op_free hn1007 hn1008 hn1009 hn1010]
        have hn1011 := ref122 v1 p1205 p1193 p1194 p1192 p1206 p1207
        have hn1012 := ref123 v1 p1205 p1193 p1194 p1192 p1206 p1207
        have hn1013 := ref124 v1 p1205 p1193 p1194 p1192 p1206 p1207
        have hn1014 := ref125 v1 p1205 p1193 p1194 p1192 p1206 p1207
        rw [op_free hn1011 hn1012 hn1013 hn1014]
        have hn1015 := ref126 p1206 p1207 p1205 v1 p1193 p1194 p1192
        have hn1016 := ref127 p1206 p1207 p1205 v1 p1193 p1194 p1192
        have hn1017 := ref128 p1206 p1207 p1205 v1 p1193 p1194 p1192
        have hn1018 := ref129 p1206 p1207 p1205 v1 p1193 p1194 p1192
        rw [op_free hn1015 hn1016 hn1017 hn1018]
        have hn1019 := ref130 v1 p1206 p1207 p1205 p1193 p1194 p1192
        have hn1020 := ref131 v1 p1206 p1207 p1205 p1193 p1194 p1192
        have hn1021 := ref132 v1 p1206 p1207 p1205 p1193 p1194 p1192
        rw [op_c4 v1 (node p1206 (node p1207 (node p1205 (node p1207 p1207)))) p1205 (node p1193 (node p1194 (node p1192 (node p1194 p1194)))) hn1019 hn1020 hn1021]
      rw [op_free hm942 hm962 hm982 hm1002]
      rw [op_free (nf_c1 (nf_r (nf_r (nf_r (nf_r (nf_l hv2)))))) (nf_c2 (nf_r (nf_r (nf_r (nf_r (nf_l hv2)))))) (nf_c3 (nf_r (nf_r (nf_r (nf_r (nf_l hv2)))))) (nf_c4 (nf_r (nf_r (nf_r (nf_r (nf_l hv2))))))]
      have hn1022 := ref61 v0 v1
      have hn1023 := ref62 v0 v1
      have hn1024 := ref63 v0 v1
      have hn1025 := ref64 v0 v1
      rw [op_free hn1022 hn1023 hn1024 hn1025]
      have hn1026 := ref65 v1 v0
      have hn1027 := ref66 v1 v0
      have hn1028 := ref67 v1 v0
      have hn1029 := ref68 v1 v0
      rw [op_free hn1026 hn1027 hn1028 hn1029]
      have hn1030 := ref133 p1193 p1194 p1192 v0 v1
      have hn1031 := ref134 p1193 p1194 p1192 v0 v1
      have hn1032 := ref135 p1193 p1194 p1192 v0 v1
      have hn1033 := ref136 p1193 p1194 p1192 v0 v1
      rw [op_free hn1030 hn1031 hn1032 hn1033]
      by_cases hm1034 : c1 v1 (node (node (node p1193 (node p1194 (node p1192 (node p1194 p1194)))) v0) (node v1 (node v0 (node v1 v1))))
      · obtain ⟨p1208, p1209, p1210, ea1035, eb1036⟩ := c1_elim hm1034
        have e1037 := ea1035
        subst e1037
        have e1038 := Tr.node.inj eb1036
        have e1039 := Tr.node.inj e1038.1
        have e1040 := Tr.node.inj e1039.1
        have e1041 := (e1040.1).symm
        subst e1041
        have e1042 := Tr.node.inj e1040.2
        have e1043 := e1042.1
        subst e1043
        have e1044 := e1042.2
        subst e1044
        have e1045 := e1039.2
        subst e1045
        rw [op_c1 v1 v0 (node p1192 (node v0 v0))]
      by_cases hm1046 : c2 v1 (node (node (node p1193 (node p1194 (node p1192 (node p1194 p1194)))) v0) (node v1 (node v0 (node v1 v1))))
      · obtain ⟨p1211, p1212, p1213, ea1047, eb1048⟩ := c2_elim hm1046
        have e1049 := ea1047
        subst e1049
        have e1050 := Tr.node.inj eb1048
        have e1051 := Tr.node.inj e1050.1
        have e1052 := Tr.node.inj e1051.1
        have e1053 := (e1052.1).symm
        subst e1053
        have e1054 := e1052.2
        subst e1054
        have e1055 := e1051.2
        subst e1055
        rw [op_c2 v1 (node p1194 (node p1192 (node p1194 p1194))) v0 hm1034]
      rw [op_c3 v1 (node p1193 (node p1194 (node p1192 (node p1194 p1194)))) v0 hm1034 hm1046]
    rw [op_free hm598 hm711 hm824 hm937]
    by_cases hm1056 : c1 (node v1 p1124) v0
    · obtain ⟨p1214, p1215, p1216, ea1057, eb1058⟩ := c1_elim hm1056
      have e1059 := ea1057
      subst e1059
      have e1060 := (eb1058).symm
      subst e1060
      rw [op_c1 (node v1 p1124) p1215 p1216]
      have hn1061 := ref137 v1
      have hn1062 := ref138 v1
      have hn1063 := ref139 v1
      have hn1064 := ref140 v1
      rw [op_free hn1061 hn1062 hn1063 hn1064]
      have hn1065 := ref141 v1 p1124 p1215 p1216
      have hn1066 := ref142 v1 p1124 p1215 p1216
      have hn1067 := ref143 v1 p1124 p1215 p1216
      have hn1068 := ref144 v1 p1124 p1215 p1216
      rw [op_free hn1065 hn1066 hn1067 hn1068]
      have hn1069 := ref145 v1 p1124 p1215 p1216
      have hn1070 := ref146 v1 p1124 p1215 p1216
      have hn1071 := ref147 v1 p1124 p1215 p1216
      have hn1072 := ref148 v1 p1124 p1215 p1216
      rw [op_free hn1069 hn1070 hn1071 hn1072]
      have hn1073 := ref149 p1215 v1 p1124 p1216
      have hn1074 := ref150 p1215 v1 p1124 p1216
      have hn1075 := ref151 p1215 v1 p1124 p1216
      have hn1076 := ref152 p1215 v1 p1124 p1216
      rw [op_free hn1073 hn1074 hn1075 hn1076]
      have hn1077 := ref153 v1 p1215 p1124 p1216
      have hn1078 := ref154 v1 p1215 p1124 p1216
      have hn1079 := ref155 v1 p1215 p1124 p1216
      rw [op_c4 v1 p1215 (node (node (node v1 p1124) (node p1215 p1216)) p1215) (node v1 p1124) hn1077 hn1078 hn1079]
    by_cases hm1080 : c2 (node v1 p1124) v0
    · obtain ⟨p1217, p1218, p1219, ea1081, eb1082⟩ := c2_elim hm1080
      have e1083 := ea1081
      subst e1083
      have e1084 := (eb1082).symm
      subst e1084
      rw [op_c2 (node v1 p1124) p1218 p1219 hm1056]
      have hn1085 := ref137 v1
      have hn1086 := ref138 v1
      have hn1087 := ref139 v1
      have hn1088 := ref140 v1
      rw [op_free hn1085 hn1086 hn1087 hn1088]
      have hn1089 := ref156 v1 p1124 p1218 p1219
      have hn1090 := ref157 v1 p1124 p1218 p1219
      have hn1091 := ref158 v1 p1124 p1218 p1219
      have hn1092 := ref159 v1 p1124 p1218 p1219
      rw [op_free hn1089 hn1090 hn1091 hn1092]
      have hn1093 := ref160 v1 p1124 p1218 p1219
      have hn1094 := ref161 v1 p1124 p1218 p1219
      have hn1095 := ref162 v1 p1124 p1218 p1219
      have hn1096 := ref163 v1 p1124 p1218 p1219
      rw [op_free hn1093 hn1094 hn1095 hn1096]
      have hn1097 := ref164 p1219 v1 p1124 p1218
      have hn1098 := ref165 p1219 v1 p1124 p1218
      have hn1099 := ref166 p1219 v1 p1124 p1218
      have hn1100 := ref167 p1219 v1 p1124 p1218
      rw [op_free hn1097 hn1098 hn1099 hn1100]
      have hn1101 := ref168 v1 p1219 p1124 p1218
      have hn1102 := ref169 v1 p1219 p1124 p1218
      have hn1103 := ref170 v1 p1219 p1124 p1218
      rw [op_c4 v1 p1219 (node (node (node v1 p1124) p1218) p1219) (node v1 p1124) hn1101 hn1102 hn1103]
    by_cases hm1104 : c3 (node v1 p1124) v0
    · obtain ⟨p1220, p1221, p1222, ea1105, eb1106⟩ := c3_elim hm1104
      have e1107 := ea1105
      subst e1107
      have e1108 := (eb1106).symm
      subst e1108
      rw [op_c3 (node v1 p1124) p1221 p1222 hm1056 hm1080]
      have hn1109 := ref137 v1
      have hn1110 := ref138 v1
      have hn1111 := ref139 v1
      have hn1112 := ref140 v1
      rw [op_free hn1109 hn1110 hn1111 hn1112]
      have hn1113 := ref171 p1221 p1222 v1 p1124
      have hn1114 := ref172 p1221 p1222 v1 p1124
      have hn1115 := ref173 p1221 p1222 v1 p1124
      have hn1116 := ref174 p1221 p1222 v1 p1124
      rw [op_free hn1113 hn1114 hn1115 hn1116]
      have hn1117 := ref175 v1 p1221 p1222 p1124
      have hn1118 := ref176 v1 p1221 p1222 p1124
      have hn1119 := ref177 v1 p1221 p1222 p1124
      have hn1120 := ref178 v1 p1221 p1222 p1124
      rw [op_free hn1117 hn1118 hn1119 hn1120]
      have hn1121 := ref179 p1222 v1 p1221 p1124
      have hn1122 := ref180 p1222 v1 p1221 p1124
      have hn1123 := ref181 p1222 v1 p1221 p1124
      have hn1124 := ref182 p1222 v1 p1221 p1124
      rw [op_free hn1121 hn1122 hn1123 hn1124]
      have hn1125 := ref183 v1 p1222 p1221 p1124
      have hn1126 := ref184 v1 p1222 p1221 p1124
      have hn1127 := ref185 v1 p1222 p1221 p1124
      rw [op_c4 v1 p1222 (node p1221 p1222) (node v1 p1124) hn1125 hn1126 hn1127]
    by_cases hm1128 : c4 (node v1 p1124) v0
    · obtain ⟨p1223, p1224, p1225, p1226, ea1129, eb1130⟩ := c4_elim hm1128
      have e1131 := ea1129
      subst e1131
      have e1132 := (eb1130).symm
      subst e1132
      rw [op_c4 (node v1 p1124) p1224 p1225 p1226 hm1056 hm1080 hm1104]
      have hn1133 := ref137 v1
      have hn1134 := ref138 v1
      have hn1135 := ref139 v1
      have hn1136 := ref140 v1
      rw [op_free hn1133 hn1134 hn1135 hn1136]
      have hn1137 := ref186 p1224 v1 p1124 p1225 p1226
      have hn1138 := ref187 p1224 v1 p1124 p1225 p1226
      have hn1139 := ref188 p1224 v1 p1124 p1225 p1226
      have hn1140 := ref189 p1224 v1 p1124 p1225 p1226
      rw [op_free hn1137 hn1138 hn1139 hn1140]
      have hn1141 := ref190 v1 p1224 p1124 p1225 p1226
      have hn1142 := ref191 v1 p1224 p1124 p1225 p1226
      have hn1143 := ref192 v1 p1224 p1124 p1225 p1226
      have hn1144 := ref193 v1 p1224 p1124 p1225 p1226
      rw [op_free hn1141 hn1142 hn1143 hn1144]
      have hn1145 := ref194 p1225 p1226 p1224 v1 p1124
      have hn1146 := ref195 p1225 p1226 p1224 v1 p1124
      have hn1147 := ref196 p1225 p1226 p1224 v1 p1124
      have hn1148 := ref197 p1225 p1226 p1224 v1 p1124
      rw [op_free hn1145 hn1146 hn1147 hn1148]
      have hn1149 := ref198 v1 p1225 p1226 p1224 p1124
      have hn1150 := ref199 v1 p1225 p1226 p1224 p1124
      have hn1151 := ref200 v1 p1225 p1226 p1224 p1124
      rw [op_c4 v1 (node p1225 (node p1226 (node p1224 (node p1226 p1226)))) p1224 (node v1 p1124) hn1149 hn1150 hn1151]
    rw [op_free hm1056 hm1080 hm1104 hm1128]
    have hn1152 := ref137 v1
    have hn1153 := ref138 v1
    have hn1154 := ref139 v1
    have hn1155 := ref140 v1
    rw [op_free hn1152 hn1153 hn1154 hn1155]
    have hn1156 := ref61 v0 v1
    have hn1157 := ref62 v0 v1
    have hn1158 := ref63 v0 v1
    have hn1159 := ref64 v0 v1
    rw [op_free hn1156 hn1157 hn1158 hn1159]
    have hn1160 := ref65 v1 v0
    have hn1161 := ref66 v1 v0
    have hn1162 := ref67 v1 v0
    have hn1163 := ref68 v1 v0
    rw [op_free hn1160 hn1161 hn1162 hn1163]
    have hn1164 := ref201 v1 p1124 v0
    have hn1165 := ref202 v1 p1124 v0
    have hn1166 := ref203 v1 p1124 v0
    have hn1167 := ref204 v1 p1124 v0
    rw [op_free hn1164 hn1165 hn1166 hn1167]
    by_cases hm1168 : c1 v1 (node (node (node v1 p1124) v0) (node v1 (node v0 (node v1 v1))))
    · obtain ⟨p1227, p1228, p1229, ea1169, eb1170⟩ := c1_elim hm1168
      have e1171 := ea1169
      subst e1171
      have e1172 := Tr.node.inj eb1170
      have e1173 := Tr.node.inj e1172.1
      have e1174 := Tr.node.inj e1173.1
      have e1175 := (e1174.2).symm
      subst e1175
      have e1176 := e1173.2
      subst e1176
      rw [op_c1 v1 v0 p1229]
    rw [op_c2 v1 p1124 v0 hm1168]
  by_cases hm1177 : c3 v0 v2
  · obtain ⟨p1230, p1231, p1232, ea1178, eb1179⟩ := c3_elim hm1177
    have e1180 := ea1178
    subst e1180
    have e1181 := (eb1179).symm
    subst e1181
    rw [op_c3 v0 p1231 p1232 hm9 hm593]
    by_cases hm1182 : c1 v1 p1232
    · obtain ⟨p1233, p1234, p1235, ea1183, eb1184⟩ := c1_elim hm1182
      have e1185 := ea1183
      subst e1185
      have e1186 := (eb1184).symm
      subst e1186
      rw [op_c1 v1 p1234 p1235]
      by_cases hm1187 : c1 p1234 v0
      · obtain ⟨p1236, p1237, p1238, ea1188, eb1189⟩ := c1_elim hm1187
        have e1190 := ea1188
        subst e1190
        have e1191 := (eb1189).symm
        subst e1191
        rw [op_c1 p1234 p1237 p1238]
        rw [op_free (nf_c1 (nf_r (nf_r (nf_r (nf_r (nf_l hv2)))))) (nf_c2 (nf_r (nf_r (nf_r (nf_r (nf_l hv2)))))) (nf_c3 (nf_r (nf_r (nf_r (nf_r (nf_l hv2)))))) (nf_c4 (nf_r (nf_r (nf_r (nf_r (nf_l hv2))))))]
        have hn1192 := ref1 p1234 p1237 p1238 v1
        have hn1193 := ref2 p1234 p1237 p1238 v1
        have hn1194 := ref3 p1234 p1237 p1238 v1
        have hn1195 := ref4 p1234 p1237 p1238 v1
        rw [op_free hn1192 hn1193 hn1194 hn1195]
        have hn1196 := ref5 v1 p1234 p1237 p1238
        have hn1197 := ref6 v1 p1234 p1237 p1238
        have hn1198 := ref7 v1 p1234 p1237 p1238
        have hn1199 := ref8 v1 p1234 p1237 p1238
        rw [op_free hn1196 hn1197 hn1198 hn1199]
        have hn1200 := ref9 p1237 v1 p1234 p1238
        have hn1201 := ref10 p1237 v1 p1234 p1238
        have hn1202 := ref11 p1237 v1 p1234 p1238
        have hn1203 := ref12 p1237 v1 p1234 p1238
        rw [op_free hn1200 hn1201 hn1202 hn1203]
        have hn1204 := ref13 v1 p1237 p1234 p1238
        have hn1205 := ref14 v1 p1237 p1234 p1238
        have hn1206 := ref15 v1 p1237 p1234 p1238
        rw [op_c4 v1 p1237 (node (node p1234 (node p1237 p1238)) p1237) p1234 hn1204 hn1205 hn1206]
      by_cases hm1207 : c2 p1234 v0
      · obtain ⟨p1239, p1240, p1241, ea1208, eb1209⟩ := c2_elim hm1207
        have e1210 := ea1208
        subst e1210
        have e1211 := (eb1209).symm
        subst e1211
        rw [op_c2 p1234 p1240 p1241 hm1187]
        rw [op_free (nf_c1 (nf_r (nf_r (nf_r (nf_r (nf_l hv2)))))) (nf_c2 (nf_r (nf_r (nf_r (nf_r (nf_l hv2)))))) (nf_c3 (nf_r (nf_r (nf_r (nf_r (nf_l hv2)))))) (nf_c4 (nf_r (nf_r (nf_r (nf_r (nf_l hv2))))))]
        have hn1212 := ref16 p1234 p1240 p1241 v1
        have hn1213 := ref17 p1234 p1240 p1241 v1
        have hn1214 := ref18 p1234 p1240 p1241 v1
        have hn1215 := ref19 p1234 p1240 p1241 v1
        rw [op_free hn1212 hn1213 hn1214 hn1215]
        have hn1216 := ref20 v1 p1234 p1240 p1241
        have hn1217 := ref21 v1 p1234 p1240 p1241
        have hn1218 := ref22 v1 p1234 p1240 p1241
        have hn1219 := ref23 v1 p1234 p1240 p1241
        rw [op_free hn1216 hn1217 hn1218 hn1219]
        have hn1220 := ref24 p1241 v1 p1234 p1240
        have hn1221 := ref25 p1241 v1 p1234 p1240
        have hn1222 := ref26 p1241 v1 p1234 p1240
        have hn1223 := ref27 p1241 v1 p1234 p1240
        rw [op_free hn1220 hn1221 hn1222 hn1223]
        have hn1224 := ref28 v1 p1241 p1234 p1240
        have hn1225 := ref29 v1 p1241 p1234 p1240
        have hn1226 := ref30 v1 p1241 p1234 p1240
        rw [op_c4 v1 p1241 (node (node p1234 p1240) p1241) p1234 hn1224 hn1225 hn1226]
      by_cases hm1227 : c3 p1234 v0
      · obtain ⟨p1242, p1243, p1244, ea1228, eb1229⟩ := c3_elim hm1227
        have e1230 := ea1228
        subst e1230
        have e1231 := (eb1229).symm
        subst e1231
        rw [op_c3 p1234 p1243 p1244 hm1187 hm1207]
        rw [op_free (nf_c1 (nf_r (nf_r (nf_r (nf_r (nf_l hv2)))))) (nf_c2 (nf_r (nf_r (nf_r (nf_r (nf_l hv2)))))) (nf_c3 (nf_r (nf_r (nf_r (nf_r (nf_l hv2)))))) (nf_c4 (nf_r (nf_r (nf_r (nf_r (nf_l hv2))))))]
        have hn1232 := ref31 p1243 p1244 p1234 v1
        have hn1233 := ref32 p1243 p1244 p1234 v1
        have hn1234 := ref33 p1243 p1244 p1234 v1
        have hn1235 := ref34 p1243 p1244 p1234 v1
        rw [op_free hn1232 hn1233 hn1234 hn1235]
        have hn1236 := ref35 v1 p1243 p1244 p1234
        have hn1237 := ref36 v1 p1243 p1244 p1234
        have hn1238 := ref37 v1 p1243 p1244 p1234
        have hn1239 := ref38 v1 p1243 p1244 p1234
        rw [op_free hn1236 hn1237 hn1238 hn1239]
        have hn1240 := ref39 p1244 v1 p1243 p1234
        have hn1241 := ref40 p1244 v1 p1243 p1234
        have hn1242 := ref41 p1244 v1 p1243 p1234
        have hn1243 := ref42 p1244 v1 p1243 p1234
        rw [op_free hn1240 hn1241 hn1242 hn1243]
        have hn1244 := ref43 v1 p1244 p1243 p1234
        have hn1245 := ref44 v1 p1244 p1243 p1234
        have hn1246 := ref45 v1 p1244 p1243 p1234
        rw [op_c4 v1 p1244 (node p1243 p1244) p1234 hn1244 hn1245 hn1246]
      by_cases hm1247 : c4 p1234 v0
      · obtain ⟨p1245, p1246, p1247, p1248, ea1248, eb1249⟩ := c4_elim hm1247
        have e1250 := ea1248
        subst e1250
        have e1251 := (eb1249).symm
        subst e1251
        rw [op_c4 p1234 p1246 p1247 p1248 hm1187 hm1207 hm1227]
        rw [op_free (nf_c1 (nf_r (nf_r (nf_r (nf_r (nf_l hv2)))))) (nf_c2 (nf_r (nf_r (nf_r (nf_r (nf_l hv2)))))) (nf_c3 (nf_r (nf_r (nf_r (nf_r (nf_l hv2)))))) (nf_c4 (nf_r (nf_r (nf_r (nf_r (nf_l hv2))))))]
        have hn1252 := ref46 p1246 p1234 p1247 p1248 v1
        have hn1253 := ref47 p1246 p1234 p1247 p1248 v1
        have hn1254 := ref48 p1246 p1234 p1247 p1248 v1
        have hn1255 := ref49 p1246 p1234 p1247 p1248 v1
        rw [op_free hn1252 hn1253 hn1254 hn1255]
        have hn1256 := ref50 v1 p1246 p1234 p1247 p1248
        have hn1257 := ref51 v1 p1246 p1234 p1247 p1248
        have hn1258 := ref52 v1 p1246 p1234 p1247 p1248
        have hn1259 := ref53 v1 p1246 p1234 p1247 p1248
        rw [op_free hn1256 hn1257 hn1258 hn1259]
        have hn1260 := ref54 p1247 p1248 p1246 v1 p1234
        have hn1261 := ref55 p1247 p1248 p1246 v1 p1234
        have hn1262 := ref56 p1247 p1248 p1246 v1 p1234
        have hn1263 := ref57 p1247 p1248 p1246 v1 p1234
        rw [op_free hn1260 hn1261 hn1262 hn1263]
        have hn1264 := ref58 v1 p1247 p1248 p1246 p1234
        have hn1265 := ref59 v1 p1247 p1248 p1246 p1234
        have hn1266 := ref60 v1 p1247 p1248 p1246 p1234
        rw [op_c4 v1 (node p1247 (node p1248 (node p1246 (node p1248 p1248)))) p1246 p1234 hn1264 hn1265 hn1266]
      rw [op_free hm1187 hm1207 hm1227 hm1247]
      rw [op_free (nf_c1 (nf_r (nf_r (nf_r (nf_r (nf_l hv2)))))) (nf_c2 (nf_r (nf_r (nf_r (nf_r (nf_l hv2)))))) (nf_c3 (nf_r (nf_r (nf_r (nf_r (nf_l hv2)))))) (nf_c4 (nf_r (nf_r (nf_r (nf_r (nf_l hv2))))))]
      have hn1267 := ref61 v0 v1
      have hn1268 := ref62 v0 v1
      have hn1269 := ref63 v0 v1
      have hn1270 := ref64 v0 v1
      rw [op_free hn1267 hn1268 hn1269 hn1270]
      have hn1271 := ref65 v1 v0
      have hn1272 := ref66 v1 v0
      have hn1273 := ref67 v1 v0
      have hn1274 := ref68 v1 v0
      rw [op_free hn1271 hn1272 hn1273 hn1274]
      have hn1275 := ref69 p1234 v0 v1
      have hn1276 := ref70 p1234 v0 v1
      have hn1277 := ref71 p1234 v0 v1
      have hn1278 := ref72 p1234 v0 v1
      rw [op_free hn1275 hn1276 hn1277 hn1278]
      by_cases hm1279 : c1 v1 (node (node p1234 v0) (node v1 (node v0 (node v1 v1))))
      · obtain ⟨p1249, p1250, p1251, ea1280, eb1281⟩ := c1_elim hm1279
        have e1282 := ea1280
        subst e1282
        have e1283 := Tr.node.inj eb1281
        have e1284 := Tr.node.inj e1283.1
        have e1285 := (e1284.1).symm
        subst e1285
        have e1286 := e1284.2
        subst e1286
        rw [op_c1 v1 v0 p1251]
      by_cases hm1287 : c2 v1 (node (node p1234 v0) (node v1 (node v0 (node v1 v1))))
      · obtain ⟨p1252, p1253, p1254, ea1288, eb1289⟩ := c2_elim hm1287
        have e1290 := ea1288
        subst e1290
        have e1291 := Tr.node.inj eb1289
        have e1292 := Tr.node.inj e1291.1
        have e1293 := (e1292.1).symm
        subst e1293
        have e1294 := e1292.2
        subst e1294
        rw [op_c2 v1 p1253 v0 hm1279]
      rw [op_c3 v1 p1234 v0 hm1279 hm1287]
    by_cases hm1295 : c2 v1 p1232
    · obtain ⟨p1255, p1256, p1257, ea1296, eb1297⟩ := c2_elim hm1295
      have e1298 := ea1296
      subst e1298
      have e1299 := (eb1297).symm
      subst e1299
      rw [op_c2 v1 p1256 p1257 hm1182]
      by_cases hm1300 : c1 p1257 v0
      · obtain ⟨p1258, p1259, p1260, ea1301, eb1302⟩ := c1_elim hm1300
        have e1303 := ea1301
        subst e1303
        have e1304 := (eb1302).symm
        subst e1304
        rw [op_c1 p1257 p1259 p1260]
        rw [op_free (nf_c1 (nf_r (nf_r (nf_r (nf_r (nf_l hv2)))))) (nf_c2 (nf_r (nf_r (nf_r (nf_r (nf_l hv2)))))) (nf_c3 (nf_r (nf_r (nf_r (nf_r (nf_l hv2)))))) (nf_c4 (nf_r (nf_r (nf_r (nf_r (nf_l hv2))))))]
        have hn1305 := ref1 p1257 p1259 p1260 v1
        have hn1306 := ref2 p1257 p1259 p1260 v1
        have hn1307 := ref3 p1257 p1259 p1260 v1
        have hn1308 := ref4 p1257 p1259 p1260 v1
        rw [op_free hn1305 hn1306 hn1307 hn1308]
        have hn1309 := ref5 v1 p1257 p1259 p1260
        have hn1310 := ref6 v1 p1257 p1259 p1260
        have hn1311 := ref7 v1 p1257 p1259 p1260
        have hn1312 := ref8 v1 p1257 p1259 p1260
        rw [op_free hn1309 hn1310 hn1311 hn1312]
        have hn1313 := ref9 p1259 v1 p1257 p1260
        have hn1314 := ref10 p1259 v1 p1257 p1260
        have hn1315 := ref11 p1259 v1 p1257 p1260
        have hn1316 := ref12 p1259 v1 p1257 p1260
        rw [op_free hn1313 hn1314 hn1315 hn1316]
        have hn1317 := ref13 v1 p1259 p1257 p1260
        have hn1318 := ref14 v1 p1259 p1257 p1260
        have hn1319 := ref15 v1 p1259 p1257 p1260
        rw [op_c4 v1 p1259 (node (node p1257 (node p1259 p1260)) p1259) p1257 hn1317 hn1318 hn1319]
      by_cases hm1320 : c2 p1257 v0
      · obtain ⟨p1261, p1262, p1263, ea1321, eb1322⟩ := c2_elim hm1320
        have e1323 := ea1321
        subst e1323
        have e1324 := (eb1322).symm
        subst e1324
        rw [op_c2 p1257 p1262 p1263 hm1300]
        rw [op_free (nf_c1 (nf_r (nf_r (nf_r (nf_r (nf_l hv2)))))) (nf_c2 (nf_r (nf_r (nf_r (nf_r (nf_l hv2)))))) (nf_c3 (nf_r (nf_r (nf_r (nf_r (nf_l hv2)))))) (nf_c4 (nf_r (nf_r (nf_r (nf_r (nf_l hv2))))))]
        have hn1325 := ref16 p1257 p1262 p1263 v1
        have hn1326 := ref17 p1257 p1262 p1263 v1
        have hn1327 := ref18 p1257 p1262 p1263 v1
        have hn1328 := ref19 p1257 p1262 p1263 v1
        rw [op_free hn1325 hn1326 hn1327 hn1328]
        have hn1329 := ref20 v1 p1257 p1262 p1263
        have hn1330 := ref21 v1 p1257 p1262 p1263
        have hn1331 := ref22 v1 p1257 p1262 p1263
        have hn1332 := ref23 v1 p1257 p1262 p1263
        rw [op_free hn1329 hn1330 hn1331 hn1332]
        have hn1333 := ref24 p1263 v1 p1257 p1262
        have hn1334 := ref25 p1263 v1 p1257 p1262
        have hn1335 := ref26 p1263 v1 p1257 p1262
        have hn1336 := ref27 p1263 v1 p1257 p1262
        rw [op_free hn1333 hn1334 hn1335 hn1336]
        have hn1337 := ref28 v1 p1263 p1257 p1262
        have hn1338 := ref29 v1 p1263 p1257 p1262
        have hn1339 := ref30 v1 p1263 p1257 p1262
        rw [op_c4 v1 p1263 (node (node p1257 p1262) p1263) p1257 hn1337 hn1338 hn1339]
      by_cases hm1340 : c3 p1257 v0
      · obtain ⟨p1264, p1265, p1266, ea1341, eb1342⟩ := c3_elim hm1340
        have e1343 := ea1341
        subst e1343
        have e1344 := (eb1342).symm
        subst e1344
        rw [op_c3 p1257 p1265 p1266 hm1300 hm1320]
        rw [op_free (nf_c1 (nf_r (nf_r (nf_r (nf_r (nf_l hv2)))))) (nf_c2 (nf_r (nf_r (nf_r (nf_r (nf_l hv2)))))) (nf_c3 (nf_r (nf_r (nf_r (nf_r (nf_l hv2)))))) (nf_c4 (nf_r (nf_r (nf_r (nf_r (nf_l hv2))))))]
        have hn1345 := ref31 p1265 p1266 p1257 v1
        have hn1346 := ref32 p1265 p1266 p1257 v1
        have hn1347 := ref33 p1265 p1266 p1257 v1
        have hn1348 := ref34 p1265 p1266 p1257 v1
        rw [op_free hn1345 hn1346 hn1347 hn1348]
        have hn1349 := ref35 v1 p1265 p1266 p1257
        have hn1350 := ref36 v1 p1265 p1266 p1257
        have hn1351 := ref37 v1 p1265 p1266 p1257
        have hn1352 := ref38 v1 p1265 p1266 p1257
        rw [op_free hn1349 hn1350 hn1351 hn1352]
        have hn1353 := ref39 p1266 v1 p1265 p1257
        have hn1354 := ref40 p1266 v1 p1265 p1257
        have hn1355 := ref41 p1266 v1 p1265 p1257
        have hn1356 := ref42 p1266 v1 p1265 p1257
        rw [op_free hn1353 hn1354 hn1355 hn1356]
        have hn1357 := ref43 v1 p1266 p1265 p1257
        have hn1358 := ref44 v1 p1266 p1265 p1257
        have hn1359 := ref45 v1 p1266 p1265 p1257
        rw [op_c4 v1 p1266 (node p1265 p1266) p1257 hn1357 hn1358 hn1359]
      by_cases hm1360 : c4 p1257 v0
      · obtain ⟨p1267, p1268, p1269, p1270, ea1361, eb1362⟩ := c4_elim hm1360
        have e1363 := ea1361
        subst e1363
        have e1364 := (eb1362).symm
        subst e1364
        rw [op_c4 p1257 p1268 p1269 p1270 hm1300 hm1320 hm1340]
        rw [op_free (nf_c1 (nf_r (nf_r (nf_r (nf_r (nf_l hv2)))))) (nf_c2 (nf_r (nf_r (nf_r (nf_r (nf_l hv2)))))) (nf_c3 (nf_r (nf_r (nf_r (nf_r (nf_l hv2)))))) (nf_c4 (nf_r (nf_r (nf_r (nf_r (nf_l hv2))))))]
        have hn1365 := ref46 p1268 p1257 p1269 p1270 v1
        have hn1366 := ref47 p1268 p1257 p1269 p1270 v1
        have hn1367 := ref48 p1268 p1257 p1269 p1270 v1
        have hn1368 := ref49 p1268 p1257 p1269 p1270 v1
        rw [op_free hn1365 hn1366 hn1367 hn1368]
        have hn1369 := ref50 v1 p1268 p1257 p1269 p1270
        have hn1370 := ref51 v1 p1268 p1257 p1269 p1270
        have hn1371 := ref52 v1 p1268 p1257 p1269 p1270
        have hn1372 := ref53 v1 p1268 p1257 p1269 p1270
        rw [op_free hn1369 hn1370 hn1371 hn1372]
        have hn1373 := ref54 p1269 p1270 p1268 v1 p1257
        have hn1374 := ref55 p1269 p1270 p1268 v1 p1257
        have hn1375 := ref56 p1269 p1270 p1268 v1 p1257
        have hn1376 := ref57 p1269 p1270 p1268 v1 p1257
        rw [op_free hn1373 hn1374 hn1375 hn1376]
        have hn1377 := ref58 v1 p1269 p1270 p1268 p1257
        have hn1378 := ref59 v1 p1269 p1270 p1268 p1257
        have hn1379 := ref60 v1 p1269 p1270 p1268 p1257
        rw [op_c4 v1 (node p1269 (node p1270 (node p1268 (node p1270 p1270)))) p1268 p1257 hn1377 hn1378 hn1379]
      rw [op_free hm1300 hm1320 hm1340 hm1360]
      rw [op_free (nf_c1 (nf_r (nf_r (nf_r (nf_r (nf_l hv2)))))) (nf_c2 (nf_r (nf_r (nf_r (nf_r (nf_l hv2)))))) (nf_c3 (nf_r (nf_r (nf_r (nf_r (nf_l hv2)))))) (nf_c4 (nf_r (nf_r (nf_r (nf_r (nf_l hv2))))))]
      have hn1380 := ref61 v0 v1
      have hn1381 := ref62 v0 v1
      have hn1382 := ref63 v0 v1
      have hn1383 := ref64 v0 v1
      rw [op_free hn1380 hn1381 hn1382 hn1383]
      have hn1384 := ref65 v1 v0
      have hn1385 := ref66 v1 v0
      have hn1386 := ref67 v1 v0
      have hn1387 := ref68 v1 v0
      rw [op_free hn1384 hn1385 hn1386 hn1387]
      have hn1388 := ref69 p1257 v0 v1
      have hn1389 := ref70 p1257 v0 v1
      have hn1390 := ref71 p1257 v0 v1
      have hn1391 := ref72 p1257 v0 v1
      rw [op_free hn1388 hn1389 hn1390 hn1391]
      by_cases hm1392 : c1 v1 (node (node p1257 v0) (node v1 (node v0 (node v1 v1))))
      · obtain ⟨p1271, p1272, p1273, ea1393, eb1394⟩ := c1_elim hm1392
        have e1395 := ea1393
        subst e1395
        have e1396 := Tr.node.inj eb1394
        have e1397 := Tr.node.inj e1396.1
        have e1398 := (e1397.1).symm
        subst e1398
        have e1399 := e1397.2
        subst e1399
        rw [op_c1 v1 v0 p1273]
      by_cases hm1400 : c2 v1 (node (node p1257 v0) (node v1 (node v0 (node v1 v1))))
      · obtain ⟨p1274, p1275, p1276, ea1401, eb1402⟩ := c2_elim hm1400
        have e1403 := ea1401
        subst e1403
        have e1404 := Tr.node.inj eb1402
        have e1405 := Tr.node.inj e1404.1
        have e1406 := (e1405.1).symm
        subst e1406
        have e1407 := e1405.2
        subst e1407
        rw [op_c2 v1 p1275 v0 hm1392]
      rw [op_c3 v1 p1257 v0 hm1392 hm1400]
    by_cases hm1408 : c3 v1 p1232
    · obtain ⟨p1277, p1278, p1279, ea1409, eb1410⟩ := c3_elim hm1408
      have e1411 := ea1409
      subst e1411
      have e1412 := (eb1410).symm
      subst e1412
      rw [op_c3 v1 p1278 p1279 hm1182 hm1295]
      by_cases hm1413 : c1 p1279 v0
      · obtain ⟨p1280, p1281, p1282, ea1414, eb1415⟩ := c1_elim hm1413
        have e1416 := ea1414
        subst e1416
        have e1417 := (eb1415).symm
        subst e1417
        rw [op_c1 p1279 p1281 p1282]
        rw [op_free (nf_c1 (nf_r (nf_r (nf_r (nf_r (nf_l hv2)))))) (nf_c2 (nf_r (nf_r (nf_r (nf_r (nf_l hv2)))))) (nf_c3 (nf_r (nf_r (nf_r (nf_r (nf_l hv2)))))) (nf_c4 (nf_r (nf_r (nf_r (nf_r (nf_l hv2))))))]
        have hn1418 := ref1 p1279 p1281 p1282 v1
        have hn1419 := ref2 p1279 p1281 p1282 v1
        have hn1420 := ref3 p1279 p1281 p1282 v1
        have hn1421 := ref4 p1279 p1281 p1282 v1
        rw [op_free hn1418 hn1419 hn1420 hn1421]
        have hn1422 := ref5 v1 p1279 p1281 p1282
        have hn1423 := ref6 v1 p1279 p1281 p1282
        have hn1424 := ref7 v1 p1279 p1281 p1282
        have hn1425 := ref8 v1 p1279 p1281 p1282
        rw [op_free hn1422 hn1423 hn1424 hn1425]
        have hn1426 := ref9 p1281 v1 p1279 p1282
        have hn1427 := ref10 p1281 v1 p1279 p1282
        have hn1428 := ref11 p1281 v1 p1279 p1282
        have hn1429 := ref12 p1281 v1 p1279 p1282
        rw [op_free hn1426 hn1427 hn1428 hn1429]
        have hn1430 := ref13 v1 p1281 p1279 p1282
        have hn1431 := ref14 v1 p1281 p1279 p1282
        have hn1432 := ref15 v1 p1281 p1279 p1282
        rw [op_c4 v1 p1281 (node (node p1279 (node p1281 p1282)) p1281) p1279 hn1430 hn1431 hn1432]
      by_cases hm1433 : c2 p1279 v0
      · obtain ⟨p1283, p1284, p1285, ea1434, eb1435⟩ := c2_elim hm1433
        have e1436 := ea1434
        subst e1436
        have e1437 := (eb1435).symm
        subst e1437
        rw [op_c2 p1279 p1284 p1285 hm1413]
        rw [op_free (nf_c1 (nf_r (nf_r (nf_r (nf_r (nf_l hv2)))))) (nf_c2 (nf_r (nf_r (nf_r (nf_r (nf_l hv2)))))) (nf_c3 (nf_r (nf_r (nf_r (nf_r (nf_l hv2)))))) (nf_c4 (nf_r (nf_r (nf_r (nf_r (nf_l hv2))))))]
        have hn1438 := ref16 p1279 p1284 p1285 v1
        have hn1439 := ref17 p1279 p1284 p1285 v1
        have hn1440 := ref18 p1279 p1284 p1285 v1
        have hn1441 := ref19 p1279 p1284 p1285 v1
        rw [op_free hn1438 hn1439 hn1440 hn1441]
        have hn1442 := ref20 v1 p1279 p1284 p1285
        have hn1443 := ref21 v1 p1279 p1284 p1285
        have hn1444 := ref22 v1 p1279 p1284 p1285
        have hn1445 := ref23 v1 p1279 p1284 p1285
        rw [op_free hn1442 hn1443 hn1444 hn1445]
        have hn1446 := ref24 p1285 v1 p1279 p1284
        have hn1447 := ref25 p1285 v1 p1279 p1284
        have hn1448 := ref26 p1285 v1 p1279 p1284
        have hn1449 := ref27 p1285 v1 p1279 p1284
        rw [op_free hn1446 hn1447 hn1448 hn1449]
        have hn1450 := ref28 v1 p1285 p1279 p1284
        have hn1451 := ref29 v1 p1285 p1279 p1284
        have hn1452 := ref30 v1 p1285 p1279 p1284
        rw [op_c4 v1 p1285 (node (node p1279 p1284) p1285) p1279 hn1450 hn1451 hn1452]
      by_cases hm1453 : c3 p1279 v0
      · obtain ⟨p1286, p1287, p1288, ea1454, eb1455⟩ := c3_elim hm1453
        have e1456 := ea1454
        subst e1456
        have e1457 := (eb1455).symm
        subst e1457
        rw [op_c3 p1279 p1287 p1288 hm1413 hm1433]
        rw [op_free (nf_c1 (nf_r (nf_r (nf_r (nf_r (nf_l hv2)))))) (nf_c2 (nf_r (nf_r (nf_r (nf_r (nf_l hv2)))))) (nf_c3 (nf_r (nf_r (nf_r (nf_r (nf_l hv2)))))) (nf_c4 (nf_r (nf_r (nf_r (nf_r (nf_l hv2))))))]
        have hn1458 := ref31 p1287 p1288 p1279 v1
        have hn1459 := ref32 p1287 p1288 p1279 v1
        have hn1460 := ref33 p1287 p1288 p1279 v1
        have hn1461 := ref34 p1287 p1288 p1279 v1
        rw [op_free hn1458 hn1459 hn1460 hn1461]
        have hn1462 := ref35 v1 p1287 p1288 p1279
        have hn1463 := ref36 v1 p1287 p1288 p1279
        have hn1464 := ref37 v1 p1287 p1288 p1279
        have hn1465 := ref38 v1 p1287 p1288 p1279
        rw [op_free hn1462 hn1463 hn1464 hn1465]
        have hn1466 := ref39 p1288 v1 p1287 p1279
        have hn1467 := ref40 p1288 v1 p1287 p1279
        have hn1468 := ref41 p1288 v1 p1287 p1279
        have hn1469 := ref42 p1288 v1 p1287 p1279
        rw [op_free hn1466 hn1467 hn1468 hn1469]
        have hn1470 := ref43 v1 p1288 p1287 p1279
        have hn1471 := ref44 v1 p1288 p1287 p1279
        have hn1472 := ref45 v1 p1288 p1287 p1279
        rw [op_c4 v1 p1288 (node p1287 p1288) p1279 hn1470 hn1471 hn1472]
      by_cases hm1473 : c4 p1279 v0
      · obtain ⟨p1289, p1290, p1291, p1292, ea1474, eb1475⟩ := c4_elim hm1473
        have e1476 := ea1474
        subst e1476
        have e1477 := (eb1475).symm
        subst e1477
        rw [op_c4 p1279 p1290 p1291 p1292 hm1413 hm1433 hm1453]
        rw [op_free (nf_c1 (nf_r (nf_r (nf_r (nf_r (nf_l hv2)))))) (nf_c2 (nf_r (nf_r (nf_r (nf_r (nf_l hv2)))))) (nf_c3 (nf_r (nf_r (nf_r (nf_r (nf_l hv2)))))) (nf_c4 (nf_r (nf_r (nf_r (nf_r (nf_l hv2))))))]
        have hn1478 := ref46 p1290 p1279 p1291 p1292 v1
        have hn1479 := ref47 p1290 p1279 p1291 p1292 v1
        have hn1480 := ref48 p1290 p1279 p1291 p1292 v1
        have hn1481 := ref49 p1290 p1279 p1291 p1292 v1
        rw [op_free hn1478 hn1479 hn1480 hn1481]
        have hn1482 := ref50 v1 p1290 p1279 p1291 p1292
        have hn1483 := ref51 v1 p1290 p1279 p1291 p1292
        have hn1484 := ref52 v1 p1290 p1279 p1291 p1292
        have hn1485 := ref53 v1 p1290 p1279 p1291 p1292
        rw [op_free hn1482 hn1483 hn1484 hn1485]
        have hn1486 := ref54 p1291 p1292 p1290 v1 p1279
        have hn1487 := ref55 p1291 p1292 p1290 v1 p1279
        have hn1488 := ref56 p1291 p1292 p1290 v1 p1279
        have hn1489 := ref57 p1291 p1292 p1290 v1 p1279
        rw [op_free hn1486 hn1487 hn1488 hn1489]
        have hn1490 := ref58 v1 p1291 p1292 p1290 p1279
        have hn1491 := ref59 v1 p1291 p1292 p1290 p1279
        have hn1492 := ref60 v1 p1291 p1292 p1290 p1279
        rw [op_c4 v1 (node p1291 (node p1292 (node p1290 (node p1292 p1292)))) p1290 p1279 hn1490 hn1491 hn1492]
      rw [op_free hm1413 hm1433 hm1453 hm1473]
      rw [op_free (nf_c1 (nf_r (nf_r (nf_r (nf_r (nf_l hv2)))))) (nf_c2 (nf_r (nf_r (nf_r (nf_r (nf_l hv2)))))) (nf_c3 (nf_r (nf_r (nf_r (nf_r (nf_l hv2)))))) (nf_c4 (nf_r (nf_r (nf_r (nf_r (nf_l hv2))))))]
      have hn1493 := ref61 v0 v1
      have hn1494 := ref62 v0 v1
      have hn1495 := ref63 v0 v1
      have hn1496 := ref64 v0 v1
      rw [op_free hn1493 hn1494 hn1495 hn1496]
      have hn1497 := ref65 v1 v0
      have hn1498 := ref66 v1 v0
      have hn1499 := ref67 v1 v0
      have hn1500 := ref68 v1 v0
      rw [op_free hn1497 hn1498 hn1499 hn1500]
      have hn1501 := ref69 p1279 v0 v1
      have hn1502 := ref70 p1279 v0 v1
      have hn1503 := ref71 p1279 v0 v1
      have hn1504 := ref72 p1279 v0 v1
      rw [op_free hn1501 hn1502 hn1503 hn1504]
      by_cases hm1505 : c1 v1 (node (node p1279 v0) (node v1 (node v0 (node v1 v1))))
      · obtain ⟨p1293, p1294, p1295, ea1506, eb1507⟩ := c1_elim hm1505
        have e1508 := ea1506
        subst e1508
        have e1509 := Tr.node.inj eb1507
        have e1510 := Tr.node.inj e1509.1
        have e1511 := (e1510.1).symm
        subst e1511
        have e1512 := e1510.2
        subst e1512
        rw [op_c1 v1 v0 p1295]
      by_cases hm1513 : c2 v1 (node (node p1279 v0) (node v1 (node v0 (node v1 v1))))
      · obtain ⟨p1296, p1297, p1298, ea1514, eb1515⟩ := c2_elim hm1513
        have e1516 := ea1514
        subst e1516
        have e1517 := Tr.node.inj eb1515
        have e1518 := Tr.node.inj e1517.1
        have e1519 := (e1518.1).symm
        subst e1519
        have e1520 := e1518.2
        subst e1520
        rw [op_c2 v1 p1297 v0 hm1505]
      rw [op_c3 v1 p1279 v0 hm1505 hm1513]
    by_cases hm1521 : c4 v1 p1232
    · obtain ⟨p1299, p1300, p1301, p1302, ea1522, eb1523⟩ := c4_elim hm1521
      have e1524 := ea1522
      subst e1524
      have e1525 := (eb1523).symm
      subst e1525
      rw [op_c4 v1 p1300 p1301 p1302 hm1182 hm1295 hm1408]
      by_cases hm1526 : c1 (node p1301 (node p1302 (node p1300 (node p1302 p1302)))) v0
      · obtain ⟨p1303, p1304, p1305, ea1527, eb1528⟩ := c1_elim hm1526
        have e1529 := ea1527
        subst e1529
        have e1530 := (eb1528).symm
        subst e1530
        rw [op_c1 (node p1301 (node p1302 (node p1300 (node p1302 p1302)))) p1304 p1305]
        rw [op_free (nf_c1 (nf_r (nf_r (nf_r (nf_r (nf_l hv2)))))) (nf_c2 (nf_r (nf_r (nf_r (nf_r (nf_l hv2)))))) (nf_c3 (nf_r (nf_r (nf_r (nf_r (nf_l hv2)))))) (nf_c4 (nf_r (nf_r (nf_r (nf_r (nf_l hv2))))))]
        have hn1531 := ref73 p1301 p1302 p1300 p1304 p1305 v1
        have hn1532 := ref74 p1301 p1302 p1300 p1304 p1305 v1
        have hn1533 := ref75 p1301 p1302 p1300 p1304 p1305 v1
        have hn1534 := ref76 p1301 p1302 p1300 p1304 p1305 v1
        rw [op_free hn1531 hn1532 hn1533 hn1534]
        have hn1535 := ref77 v1 p1301 p1302 p1300 p1304 p1305
        have hn1536 := ref78 v1 p1301 p1302 p1300 p1304 p1305
        have hn1537 := ref79 v1 p1301 p1302 p1300 p1304 p1305
        have hn1538 := ref80 v1 p1301 p1302 p1300 p1304 p1305
        rw [op_free hn1535 hn1536 hn1537 hn1538]
        have hn1539 := ref81 p1304 v1 p1301 p1302 p1300 p1305
        have hn1540 := ref82 p1304 v1 p1301 p1302 p1300 p1305
        have hn1541 := ref83 p1304 v1 p1301 p1302 p1300 p1305
        have hn1542 := ref84 p1304 v1 p1301 p1302 p1300 p1305
        rw [op_free hn1539 hn1540 hn1541 hn1542]
        have hn1543 := ref85 v1 p1304 p1301 p1302 p1300 p1305
        have hn1544 := ref86 v1 p1304 p1301 p1302 p1300 p1305
        have hn1545 := ref87 v1 p1304 p1301 p1302 p1300 p1305
        rw [op_c4 v1 p1304 (node (node (node p1301 (node p1302 (node p1300 (node p1302 p1302)))) (node p1304 p1305)) p1304) (node p1301 (node p1302 (node p1300 (node p1302 p1302)))) hn1543 hn1544 hn1545]
      by_cases hm1546 : c2 (node p1301 (node p1302 (node p1300 (node p1302 p1302)))) v0
      · obtain ⟨p1306, p1307, p1308, ea1547, eb1548⟩ := c2_elim hm1546
        have e1549 := ea1547
        subst e1549
        have e1550 := (eb1548).symm
        subst e1550
        rw [op_c2 (node p1301 (node p1302 (node p1300 (node p1302 p1302)))) p1307 p1308 hm1526]
        rw [op_free (nf_c1 (nf_r (nf_r (nf_r (nf_r (nf_l hv2)))))) (nf_c2 (nf_r (nf_r (nf_r (nf_r (nf_l hv2)))))) (nf_c3 (nf_r (nf_r (nf_r (nf_r (nf_l hv2)))))) (nf_c4 (nf_r (nf_r (nf_r (nf_r (nf_l hv2))))))]
        have hn1551 := ref88 p1301 p1302 p1300 p1307 p1308 v1
        have hn1552 := ref89 p1301 p1302 p1300 p1307 p1308 v1
        have hn1553 := ref90 p1301 p1302 p1300 p1307 p1308 v1
        have hn1554 := ref91 p1301 p1302 p1300 p1307 p1308 v1
        rw [op_free hn1551 hn1552 hn1553 hn1554]
        have hn1555 := ref92 v1 p1301 p1302 p1300 p1307 p1308
        have hn1556 := ref93 v1 p1301 p1302 p1300 p1307 p1308
        have hn1557 := ref94 v1 p1301 p1302 p1300 p1307 p1308
        have hn1558 := ref95 v1 p1301 p1302 p1300 p1307 p1308
        rw [op_free hn1555 hn1556 hn1557 hn1558]
        have hn1559 := ref96 p1308 v1 p1301 p1302 p1300 p1307
        have hn1560 := ref97 p1308 v1 p1301 p1302 p1300 p1307
        have hn1561 := ref98 p1308 v1 p1301 p1302 p1300 p1307
        have hn1562 := ref99 p1308 v1 p1301 p1302 p1300 p1307
        rw [op_free hn1559 hn1560 hn1561 hn1562]
        have hn1563 := ref100 v1 p1308 p1301 p1302 p1300 p1307
        have hn1564 := ref101 v1 p1308 p1301 p1302 p1300 p1307
        have hn1565 := ref102 v1 p1308 p1301 p1302 p1300 p1307
        rw [op_c4 v1 p1308 (node (node (node p1301 (node p1302 (node p1300 (node p1302 p1302)))) p1307) p1308) (node p1301 (node p1302 (node p1300 (node p1302 p1302)))) hn1563 hn1564 hn1565]
      by_cases hm1566 : c3 (node p1301 (node p1302 (node p1300 (node p1302 p1302)))) v0
      · obtain ⟨p1309, p1310, p1311, ea1567, eb1568⟩ := c3_elim hm1566
        have e1569 := ea1567
        subst e1569
        have e1570 := (eb1568).symm
        subst e1570
        rw [op_c3 (node p1301 (node p1302 (node p1300 (node p1302 p1302)))) p1310 p1311 hm1526 hm1546]
        rw [op_free (nf_c1 (nf_r (nf_r (nf_r (nf_r (nf_l hv2)))))) (nf_c2 (nf_r (nf_r (nf_r (nf_r (nf_l hv2)))))) (nf_c3 (nf_r (nf_r (nf_r (nf_r (nf_l hv2)))))) (nf_c4 (nf_r (nf_r (nf_r (nf_r (nf_l hv2))))))]
        have hn1571 := ref103 p1310 p1311 p1301 p1302 p1300 v1
        have hn1572 := ref104 p1310 p1311 p1301 p1302 p1300 v1
        have hn1573 := ref105 p1310 p1311 p1301 p1302 p1300 v1
        have hn1574 := ref106 p1310 p1311 p1301 p1302 p1300 v1
        rw [op_free hn1571 hn1572 hn1573 hn1574]
        have hn1575 := ref107 v1 p1310 p1311 p1301 p1302 p1300
        have hn1576 := ref108 v1 p1310 p1311 p1301 p1302 p1300
        have hn1577 := ref109 v1 p1310 p1311 p1301 p1302 p1300
        have hn1578 := ref110 v1 p1310 p1311 p1301 p1302 p1300
        rw [op_free hn1575 hn1576 hn1577 hn1578]
        have hn1579 := ref111 p1311 v1 p1310 p1301 p1302 p1300
        have hn1580 := ref112 p1311 v1 p1310 p1301 p1302 p1300
        have hn1581 := ref113 p1311 v1 p1310 p1301 p1302 p1300
        have hn1582 := ref114 p1311 v1 p1310 p1301 p1302 p1300
        rw [op_free hn1579 hn1580 hn1581 hn1582]
        have hn1583 := ref115 v1 p1311 p1310 p1301 p1302 p1300
        have hn1584 := ref116 v1 p1311 p1310 p1301 p1302 p1300
        have hn1585 := ref117 v1 p1311 p1310 p1301 p1302 p1300
        rw [op_c4 v1 p1311 (node p1310 p1311) (node p1301 (node p1302 (node p1300 (node p1302 p1302)))) hn1583 hn1584 hn1585]
      by_cases hm1586 : c4 (node p1301 (node p1302 (node p1300 (node p1302 p1302)))) v0
      · obtain ⟨p1312, p1313, p1314, p1315, ea1587, eb1588⟩ := c4_elim hm1586
        have e1589 := ea1587
        subst e1589
        have e1590 := (eb1588).symm
        subst e1590
        rw [op_c4 (node p1301 (node p1302 (node p1300 (node p1302 p1302)))) p1313 p1314 p1315 hm1526 hm1546 hm1566]
        rw [op_free (nf_c1 (nf_r (nf_r (nf_r (nf_r (nf_l hv2)))))) (nf_c2 (nf_r (nf_r (nf_r (nf_r (nf_l hv2)))))) (nf_c3 (nf_r (nf_r (nf_r (nf_r (nf_l hv2)))))) (nf_c4 (nf_r (nf_r (nf_r (nf_r (nf_l hv2))))))]
        have hn1591 := ref118 p1313 p1301 p1302 p1300 p1314 p1315 v1
        have hn1592 := ref119 p1313 p1301 p1302 p1300 p1314 p1315 v1
        have hn1593 := ref120 p1313 p1301 p1302 p1300 p1314 p1315 v1
        have hn1594 := ref121 p1313 p1301 p1302 p1300 p1314 p1315 v1
        rw [op_free hn1591 hn1592 hn1593 hn1594]
        have hn1595 := ref122 v1 p1313 p1301 p1302 p1300 p1314 p1315
        have hn1596 := ref123 v1 p1313 p1301 p1302 p1300 p1314 p1315
        have hn1597 := ref124 v1 p1313 p1301 p1302 p1300 p1314 p1315
        have hn1598 := ref125 v1 p1313 p1301 p1302 p1300 p1314 p1315
        rw [op_free hn1595 hn1596 hn1597 hn1598]
        have hn1599 := ref126 p1314 p1315 p1313 v1 p1301 p1302 p1300
        have hn1600 := ref127 p1314 p1315 p1313 v1 p1301 p1302 p1300
        have hn1601 := ref128 p1314 p1315 p1313 v1 p1301 p1302 p1300
        have hn1602 := ref129 p1314 p1315 p1313 v1 p1301 p1302 p1300
        rw [op_free hn1599 hn1600 hn1601 hn1602]
        have hn1603 := ref130 v1 p1314 p1315 p1313 p1301 p1302 p1300
        have hn1604 := ref131 v1 p1314 p1315 p1313 p1301 p1302 p1300
        have hn1605 := ref132 v1 p1314 p1315 p1313 p1301 p1302 p1300
        rw [op_c4 v1 (node p1314 (node p1315 (node p1313 (node p1315 p1315)))) p1313 (node p1301 (node p1302 (node p1300 (node p1302 p1302)))) hn1603 hn1604 hn1605]
      rw [op_free hm1526 hm1546 hm1566 hm1586]
      rw [op_free (nf_c1 (nf_r (nf_r (nf_r (nf_r (nf_l hv2)))))) (nf_c2 (nf_r (nf_r (nf_r (nf_r (nf_l hv2)))))) (nf_c3 (nf_r (nf_r (nf_r (nf_r (nf_l hv2)))))) (nf_c4 (nf_r (nf_r (nf_r (nf_r (nf_l hv2))))))]
      have hn1606 := ref61 v0 v1
      have hn1607 := ref62 v0 v1
      have hn1608 := ref63 v0 v1
      have hn1609 := ref64 v0 v1
      rw [op_free hn1606 hn1607 hn1608 hn1609]
      have hn1610 := ref65 v1 v0
      have hn1611 := ref66 v1 v0
      have hn1612 := ref67 v1 v0
      have hn1613 := ref68 v1 v0
      rw [op_free hn1610 hn1611 hn1612 hn1613]
      have hn1614 := ref133 p1301 p1302 p1300 v0 v1
      have hn1615 := ref134 p1301 p1302 p1300 v0 v1
      have hn1616 := ref135 p1301 p1302 p1300 v0 v1
      have hn1617 := ref136 p1301 p1302 p1300 v0 v1
      rw [op_free hn1614 hn1615 hn1616 hn1617]
      by_cases hm1618 : c1 v1 (node (node (node p1301 (node p1302 (node p1300 (node p1302 p1302)))) v0) (node v1 (node v0 (node v1 v1))))
      · obtain ⟨p1316, p1317, p1318, ea1619, eb1620⟩ := c1_elim hm1618
        have e1621 := ea1619
        subst e1621
        have e1622 := Tr.node.inj eb1620
        have e1623 := Tr.node.inj e1622.1
        have e1624 := Tr.node.inj e1623.1
        have e1625 := (e1624.1).symm
        subst e1625
        have e1626 := Tr.node.inj e1624.2
        have e1627 := e1626.1
        subst e1627
        have e1628 := e1626.2
        subst e1628
        have e1629 := e1623.2
        subst e1629
        rw [op_c1 v1 v0 (node p1300 (node v0 v0))]
      by_cases hm1630 : c2 v1 (node (node (node p1301 (node p1302 (node p1300 (node p1302 p1302)))) v0) (node v1 (node v0 (node v1 v1))))
      · obtain ⟨p1319, p1320, p1321, ea1631, eb1632⟩ := c2_elim hm1630
        have e1633 := ea1631
        subst e1633
        have e1634 := Tr.node.inj eb1632
        have e1635 := Tr.node.inj e1634.1
        have e1636 := Tr.node.inj e1635.1
        have e1637 := (e1636.1).symm
        subst e1637
        have e1638 := e1636.2
        subst e1638
        have e1639 := e1635.2
        subst e1639
        rw [op_c2 v1 (node p1302 (node p1300 (node p1302 p1302))) v0 hm1618]
      rw [op_c3 v1 (node p1301 (node p1302 (node p1300 (node p1302 p1302)))) v0 hm1618 hm1630]
    rw [op_free hm1182 hm1295 hm1408 hm1521]
    by_cases hm1640 : c1 (node v1 p1232) v0
    · obtain ⟨p1322, p1323, p1324, ea1641, eb1642⟩ := c1_elim hm1640
      have e1643 := ea1641
      subst e1643
      have e1644 := (eb1642).symm
      subst e1644
      rw [op_c1 (node v1 p1232) p1323 p1324]
      have hn1645 := ref137 v1
      have hn1646 := ref138 v1
      have hn1647 := ref139 v1
      have hn1648 := ref140 v1
      rw [op_free hn1645 hn1646 hn1647 hn1648]
      have hn1649 := ref141 v1 p1232 p1323 p1324
      have hn1650 := ref142 v1 p1232 p1323 p1324
      have hn1651 := ref143 v1 p1232 p1323 p1324
      have hn1652 := ref144 v1 p1232 p1323 p1324
      rw [op_free hn1649 hn1650 hn1651 hn1652]
      have hn1653 := ref145 v1 p1232 p1323 p1324
      have hn1654 := ref146 v1 p1232 p1323 p1324
      have hn1655 := ref147 v1 p1232 p1323 p1324
      have hn1656 := ref148 v1 p1232 p1323 p1324
      rw [op_free hn1653 hn1654 hn1655 hn1656]
      have hn1657 := ref149 p1323 v1 p1232 p1324
      have hn1658 := ref150 p1323 v1 p1232 p1324
      have hn1659 := ref151 p1323 v1 p1232 p1324
      have hn1660 := ref152 p1323 v1 p1232 p1324
      rw [op_free hn1657 hn1658 hn1659 hn1660]
      have hn1661 := ref153 v1 p1323 p1232 p1324
      have hn1662 := ref154 v1 p1323 p1232 p1324
      have hn1663 := ref155 v1 p1323 p1232 p1324
      rw [op_c4 v1 p1323 (node (node (node v1 p1232) (node p1323 p1324)) p1323) (node v1 p1232) hn1661 hn1662 hn1663]
    by_cases hm1664 : c2 (node v1 p1232) v0
    · obtain ⟨p1325, p1326, p1327, ea1665, eb1666⟩ := c2_elim hm1664
      have e1667 := ea1665
      subst e1667
      have e1668 := (eb1666).symm
      subst e1668
      rw [op_c2 (node v1 p1232) p1326 p1327 hm1640]
      have hn1669 := ref137 v1
      have hn1670 := ref138 v1
      have hn1671 := ref139 v1
      have hn1672 := ref140 v1
      rw [op_free hn1669 hn1670 hn1671 hn1672]
      have hn1673 := ref156 v1 p1232 p1326 p1327
      have hn1674 := ref157 v1 p1232 p1326 p1327
      have hn1675 := ref158 v1 p1232 p1326 p1327
      have hn1676 := ref159 v1 p1232 p1326 p1327
      rw [op_free hn1673 hn1674 hn1675 hn1676]
      have hn1677 := ref160 v1 p1232 p1326 p1327
      have hn1678 := ref161 v1 p1232 p1326 p1327
      have hn1679 := ref162 v1 p1232 p1326 p1327
      have hn1680 := ref163 v1 p1232 p1326 p1327
      rw [op_free hn1677 hn1678 hn1679 hn1680]
      have hn1681 := ref164 p1327 v1 p1232 p1326
      have hn1682 := ref165 p1327 v1 p1232 p1326
      have hn1683 := ref166 p1327 v1 p1232 p1326
      have hn1684 := ref167 p1327 v1 p1232 p1326
      rw [op_free hn1681 hn1682 hn1683 hn1684]
      have hn1685 := ref168 v1 p1327 p1232 p1326
      have hn1686 := ref169 v1 p1327 p1232 p1326
      have hn1687 := ref170 v1 p1327 p1232 p1326
      rw [op_c4 v1 p1327 (node (node (node v1 p1232) p1326) p1327) (node v1 p1232) hn1685 hn1686 hn1687]
    by_cases hm1688 : c3 (node v1 p1232) v0
    · obtain ⟨p1328, p1329, p1330, ea1689, eb1690⟩ := c3_elim hm1688
      have e1691 := ea1689
      subst e1691
      have e1692 := (eb1690).symm
      subst e1692
      rw [op_c3 (node v1 p1232) p1329 p1330 hm1640 hm1664]
      have hn1693 := ref137 v1
      have hn1694 := ref138 v1
      have hn1695 := ref139 v1
      have hn1696 := ref140 v1
      rw [op_free hn1693 hn1694 hn1695 hn1696]
      have hn1697 := ref171 p1329 p1330 v1 p1232
      have hn1698 := ref172 p1329 p1330 v1 p1232
      have hn1699 := ref173 p1329 p1330 v1 p1232
      have hn1700 := ref174 p1329 p1330 v1 p1232
      rw [op_free hn1697 hn1698 hn1699 hn1700]
      have hn1701 := ref175 v1 p1329 p1330 p1232
      have hn1702 := ref176 v1 p1329 p1330 p1232
      have hn1703 := ref177 v1 p1329 p1330 p1232
      have hn1704 := ref178 v1 p1329 p1330 p1232
      rw [op_free hn1701 hn1702 hn1703 hn1704]
      have hn1705 := ref179 p1330 v1 p1329 p1232
      have hn1706 := ref180 p1330 v1 p1329 p1232
      have hn1707 := ref181 p1330 v1 p1329 p1232
      have hn1708 := ref182 p1330 v1 p1329 p1232
      rw [op_free hn1705 hn1706 hn1707 hn1708]
      have hn1709 := ref183 v1 p1330 p1329 p1232
      have hn1710 := ref184 v1 p1330 p1329 p1232
      have hn1711 := ref185 v1 p1330 p1329 p1232
      rw [op_c4 v1 p1330 (node p1329 p1330) (node v1 p1232) hn1709 hn1710 hn1711]
    by_cases hm1712 : c4 (node v1 p1232) v0
    · obtain ⟨p1331, p1332, p1333, p1334, ea1713, eb1714⟩ := c4_elim hm1712
      have e1715 := ea1713
      subst e1715
      have e1716 := (eb1714).symm
      subst e1716
      rw [op_c4 (node v1 p1232) p1332 p1333 p1334 hm1640 hm1664 hm1688]
      have hn1717 := ref137 v1
      have hn1718 := ref138 v1
      have hn1719 := ref139 v1
      have hn1720 := ref140 v1
      rw [op_free hn1717 hn1718 hn1719 hn1720]
      have hn1721 := ref186 p1332 v1 p1232 p1333 p1334
      have hn1722 := ref187 p1332 v1 p1232 p1333 p1334
      have hn1723 := ref188 p1332 v1 p1232 p1333 p1334
      have hn1724 := ref189 p1332 v1 p1232 p1333 p1334
      rw [op_free hn1721 hn1722 hn1723 hn1724]
      have hn1725 := ref190 v1 p1332 p1232 p1333 p1334
      have hn1726 := ref191 v1 p1332 p1232 p1333 p1334
      have hn1727 := ref192 v1 p1332 p1232 p1333 p1334
      have hn1728 := ref193 v1 p1332 p1232 p1333 p1334
      rw [op_free hn1725 hn1726 hn1727 hn1728]
      have hn1729 := ref194 p1333 p1334 p1332 v1 p1232
      have hn1730 := ref195 p1333 p1334 p1332 v1 p1232
      have hn1731 := ref196 p1333 p1334 p1332 v1 p1232
      have hn1732 := ref197 p1333 p1334 p1332 v1 p1232
      rw [op_free hn1729 hn1730 hn1731 hn1732]
      have hn1733 := ref198 v1 p1333 p1334 p1332 p1232
      have hn1734 := ref199 v1 p1333 p1334 p1332 p1232
      have hn1735 := ref200 v1 p1333 p1334 p1332 p1232
      rw [op_c4 v1 (node p1333 (node p1334 (node p1332 (node p1334 p1334)))) p1332 (node v1 p1232) hn1733 hn1734 hn1735]
    rw [op_free hm1640 hm1664 hm1688 hm1712]
    have hn1736 := ref137 v1
    have hn1737 := ref138 v1
    have hn1738 := ref139 v1
    have hn1739 := ref140 v1
    rw [op_free hn1736 hn1737 hn1738 hn1739]
    have hn1740 := ref61 v0 v1
    have hn1741 := ref62 v0 v1
    have hn1742 := ref63 v0 v1
    have hn1743 := ref64 v0 v1
    rw [op_free hn1740 hn1741 hn1742 hn1743]
    have hn1744 := ref65 v1 v0
    have hn1745 := ref66 v1 v0
    have hn1746 := ref67 v1 v0
    have hn1747 := ref68 v1 v0
    rw [op_free hn1744 hn1745 hn1746 hn1747]
    have hn1748 := ref201 v1 p1232 v0
    have hn1749 := ref202 v1 p1232 v0
    have hn1750 := ref203 v1 p1232 v0
    have hn1751 := ref204 v1 p1232 v0
    rw [op_free hn1748 hn1749 hn1750 hn1751]
    by_cases hm1752 : c1 v1 (node (node (node v1 p1232) v0) (node v1 (node v0 (node v1 v1))))
    · obtain ⟨p1335, p1336, p1337, ea1753, eb1754⟩ := c1_elim hm1752
      have e1755 := ea1753
      subst e1755
      have e1756 := Tr.node.inj eb1754
      have e1757 := Tr.node.inj e1756.1
      have e1758 := Tr.node.inj e1757.1
      have e1759 := (e1758.2).symm
      subst e1759
      have e1760 := e1757.2
      subst e1760
      rw [op_c1 v1 v0 p1337]
    rw [op_c2 v1 p1232 v0 hm1752]
  by_cases hm1761 : c4 v0 v2
  · obtain ⟨p1338, p1339, p1340, p1341, ea1762, eb1763⟩ := c4_elim hm1761
    have e1764 := ea1762
    subst e1764
    have e1765 := (eb1763).symm
    subst e1765
    rw [op_c4 v0 p1339 p1340 p1341 hm9 hm593 hm1177]
    by_cases hm1766 : c1 v1 (node p1340 (node p1341 (node p1339 (node p1341 p1341))))
    · obtain ⟨p1342, p1343, p1344, ea1767, eb1768⟩ := c1_elim hm1766
      have e1769 := ea1767
      subst e1769
      have e1770 := Tr.node.inj eb1768
      have e1771 := (e1770.1).symm
      subst e1771
      have e1772 := Tr.node.inj e1770.2
      have e1773 := (e1772.1).symm
      subst e1773
      have e1774 := Tr.node.inj e1772.2
      have e1775 := e1774.1
      subst e1775
      rw [op_c1 v1 p1339 p1344]
      by_cases hm1776 : c1 p1339 v0
      · obtain ⟨p1345, p1346, p1347, ea1777, eb1778⟩ := c1_elim hm1776
        have e1779 := ea1777
        subst e1779
        have e1780 := (eb1778).symm
        subst e1780
        rw [op_c1 p1339 p1346 p1347]
        rw [op_free (nf_c1 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r hv2))))))) (nf_c2 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r hv2))))))) (nf_c3 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r hv2))))))) (nf_c4 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r hv2)))))))]
        have hn1781 := ref1 p1339 p1346 p1347 v1
        have hn1782 := ref2 p1339 p1346 p1347 v1
        have hn1783 := ref3 p1339 p1346 p1347 v1
        have hn1784 := ref4 p1339 p1346 p1347 v1
        rw [op_free hn1781 hn1782 hn1783 hn1784]
        have hn1785 := ref5 v1 p1339 p1346 p1347
        have hn1786 := ref6 v1 p1339 p1346 p1347
        have hn1787 := ref7 v1 p1339 p1346 p1347
        have hn1788 := ref8 v1 p1339 p1346 p1347
        rw [op_free hn1785 hn1786 hn1787 hn1788]
        have hn1789 := ref9 p1346 v1 p1339 p1347
        have hn1790 := ref10 p1346 v1 p1339 p1347
        have hn1791 := ref11 p1346 v1 p1339 p1347
        have hn1792 := ref12 p1346 v1 p1339 p1347
        rw [op_free hn1789 hn1790 hn1791 hn1792]
        have hn1793 := ref13 v1 p1346 p1339 p1347
        have hn1794 := ref14 v1 p1346 p1339 p1347
        have hn1795 := ref15 v1 p1346 p1339 p1347
        rw [op_c4 v1 p1346 (node (node p1339 (node p1346 p1347)) p1346) p1339 hn1793 hn1794 hn1795]
      by_cases hm1796 : c2 p1339 v0
      · obtain ⟨p1348, p1349, p1350, ea1797, eb1798⟩ := c2_elim hm1796
        have e1799 := ea1797
        subst e1799
        have e1800 := (eb1798).symm
        subst e1800
        rw [op_c2 p1339 p1349 p1350 hm1776]
        rw [op_free (nf_c1 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r hv2))))))) (nf_c2 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r hv2))))))) (nf_c3 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r hv2))))))) (nf_c4 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r hv2)))))))]
        have hn1801 := ref16 p1339 p1349 p1350 v1
        have hn1802 := ref17 p1339 p1349 p1350 v1
        have hn1803 := ref18 p1339 p1349 p1350 v1
        have hn1804 := ref19 p1339 p1349 p1350 v1
        rw [op_free hn1801 hn1802 hn1803 hn1804]
        have hn1805 := ref20 v1 p1339 p1349 p1350
        have hn1806 := ref21 v1 p1339 p1349 p1350
        have hn1807 := ref22 v1 p1339 p1349 p1350
        have hn1808 := ref23 v1 p1339 p1349 p1350
        rw [op_free hn1805 hn1806 hn1807 hn1808]
        have hn1809 := ref24 p1350 v1 p1339 p1349
        have hn1810 := ref25 p1350 v1 p1339 p1349
        have hn1811 := ref26 p1350 v1 p1339 p1349
        have hn1812 := ref27 p1350 v1 p1339 p1349
        rw [op_free hn1809 hn1810 hn1811 hn1812]
        have hn1813 := ref28 v1 p1350 p1339 p1349
        have hn1814 := ref29 v1 p1350 p1339 p1349
        have hn1815 := ref30 v1 p1350 p1339 p1349
        rw [op_c4 v1 p1350 (node (node p1339 p1349) p1350) p1339 hn1813 hn1814 hn1815]
      by_cases hm1816 : c3 p1339 v0
      · obtain ⟨p1351, p1352, p1353, ea1817, eb1818⟩ := c3_elim hm1816
        have e1819 := ea1817
        subst e1819
        have e1820 := (eb1818).symm
        subst e1820
        rw [op_c3 p1339 p1352 p1353 hm1776 hm1796]
        rw [op_free (nf_c1 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r hv2))))))) (nf_c2 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r hv2))))))) (nf_c3 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r hv2))))))) (nf_c4 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r hv2)))))))]
        have hn1821 := ref31 p1352 p1353 p1339 v1
        have hn1822 := ref32 p1352 p1353 p1339 v1
        have hn1823 := ref33 p1352 p1353 p1339 v1
        have hn1824 := ref34 p1352 p1353 p1339 v1
        rw [op_free hn1821 hn1822 hn1823 hn1824]
        have hn1825 := ref35 v1 p1352 p1353 p1339
        have hn1826 := ref36 v1 p1352 p1353 p1339
        have hn1827 := ref37 v1 p1352 p1353 p1339
        have hn1828 := ref38 v1 p1352 p1353 p1339
        rw [op_free hn1825 hn1826 hn1827 hn1828]
        have hn1829 := ref39 p1353 v1 p1352 p1339
        have hn1830 := ref40 p1353 v1 p1352 p1339
        have hn1831 := ref41 p1353 v1 p1352 p1339
        have hn1832 := ref42 p1353 v1 p1352 p1339
        rw [op_free hn1829 hn1830 hn1831 hn1832]
        have hn1833 := ref43 v1 p1353 p1352 p1339
        have hn1834 := ref44 v1 p1353 p1352 p1339
        have hn1835 := ref45 v1 p1353 p1352 p1339
        rw [op_c4 v1 p1353 (node p1352 p1353) p1339 hn1833 hn1834 hn1835]
      by_cases hm1836 : c4 p1339 v0
      · obtain ⟨p1354, p1355, p1356, p1357, ea1837, eb1838⟩ := c4_elim hm1836
        have e1839 := ea1837
        subst e1839
        have e1840 := (eb1838).symm
        subst e1840
        rw [op_c4 p1339 p1355 p1356 p1357 hm1776 hm1796 hm1816]
        rw [op_free (nf_c1 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r hv2))))))) (nf_c2 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r hv2))))))) (nf_c3 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r hv2))))))) (nf_c4 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r hv2)))))))]
        have hn1841 := ref46 p1355 p1339 p1356 p1357 v1
        have hn1842 := ref47 p1355 p1339 p1356 p1357 v1
        have hn1843 := ref48 p1355 p1339 p1356 p1357 v1
        have hn1844 := ref49 p1355 p1339 p1356 p1357 v1
        rw [op_free hn1841 hn1842 hn1843 hn1844]
        have hn1845 := ref50 v1 p1355 p1339 p1356 p1357
        have hn1846 := ref51 v1 p1355 p1339 p1356 p1357
        have hn1847 := ref52 v1 p1355 p1339 p1356 p1357
        have hn1848 := ref53 v1 p1355 p1339 p1356 p1357
        rw [op_free hn1845 hn1846 hn1847 hn1848]
        have hn1849 := ref54 p1356 p1357 p1355 v1 p1339
        have hn1850 := ref55 p1356 p1357 p1355 v1 p1339
        have hn1851 := ref56 p1356 p1357 p1355 v1 p1339
        have hn1852 := ref57 p1356 p1357 p1355 v1 p1339
        rw [op_free hn1849 hn1850 hn1851 hn1852]
        have hn1853 := ref58 v1 p1356 p1357 p1355 p1339
        have hn1854 := ref59 v1 p1356 p1357 p1355 p1339
        have hn1855 := ref60 v1 p1356 p1357 p1355 p1339
        rw [op_c4 v1 (node p1356 (node p1357 (node p1355 (node p1357 p1357)))) p1355 p1339 hn1853 hn1854 hn1855]
      rw [op_free hm1776 hm1796 hm1816 hm1836]
      rw [op_free (nf_c1 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r hv2))))))) (nf_c2 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r hv2))))))) (nf_c3 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r hv2))))))) (nf_c4 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r hv2)))))))]
      have hn1856 := ref61 v0 v1
      have hn1857 := ref62 v0 v1
      have hn1858 := ref63 v0 v1
      have hn1859 := ref64 v0 v1
      rw [op_free hn1856 hn1857 hn1858 hn1859]
      have hn1860 := ref65 v1 v0
      have hn1861 := ref66 v1 v0
      have hn1862 := ref67 v1 v0
      have hn1863 := ref68 v1 v0
      rw [op_free hn1860 hn1861 hn1862 hn1863]
      have hn1864 := ref69 p1339 v0 v1
      have hn1865 := ref70 p1339 v0 v1
      have hn1866 := ref71 p1339 v0 v1
      have hn1867 := ref72 p1339 v0 v1
      rw [op_free hn1864 hn1865 hn1866 hn1867]
      by_cases hm1868 : c1 v1 (node (node p1339 v0) (node v1 (node v0 (node v1 v1))))
      · obtain ⟨p1358, p1359, p1360, ea1869, eb1870⟩ := c1_elim hm1868
        have e1871 := ea1869
        subst e1871
        have e1872 := Tr.node.inj eb1870
        have e1873 := Tr.node.inj e1872.1
        have e1874 := (e1873.1).symm
        subst e1874
        have e1875 := e1873.2
        subst e1875
        rw [op_c1 v1 v0 p1360]
      by_cases hm1876 : c2 v1 (node (node p1339 v0) (node v1 (node v0 (node v1 v1))))
      · obtain ⟨p1361, p1362, p1363, ea1877, eb1878⟩ := c2_elim hm1876
        have e1879 := ea1877
        subst e1879
        have e1880 := Tr.node.inj eb1878
        have e1881 := Tr.node.inj e1880.1
        have e1882 := (e1881.1).symm
        subst e1882
        have e1883 := e1881.2
        subst e1883
        rw [op_c2 v1 p1362 v0 hm1868]
      rw [op_c3 v1 p1339 v0 hm1868 hm1876]
    by_cases hm1884 : c2 v1 (node p1340 (node p1341 (node p1339 (node p1341 p1341))))
    · obtain ⟨p1364, p1365, p1366, ea1885, eb1886⟩ := c2_elim hm1884
      have e1887 := ea1885
      subst e1887
      have e1888 := Tr.node.inj eb1886
      have e1889 := (e1888.1).symm
      subst e1889
      have e1890 := Tr.node.inj e1888.2
      have e1891 := (e1890.1).symm
      subst e1891
      have e1892 := Tr.node.inj e1890.2
      have e1893 := e1892.1
      subst e1893
      rw [op_c2 v1 p1365 p1339 hm1766]
      by_cases hm1894 : c1 p1339 v0
      · obtain ⟨p1367, p1368, p1369, ea1895, eb1896⟩ := c1_elim hm1894
        have e1897 := ea1895
        subst e1897
        have e1898 := (eb1896).symm
        subst e1898
        rw [op_c1 p1339 p1368 p1369]
        rw [op_free (nf_c1 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r hv2))))))) (nf_c2 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r hv2))))))) (nf_c3 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r hv2))))))) (nf_c4 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r hv2)))))))]
        have hn1899 := ref1 p1339 p1368 p1369 v1
        have hn1900 := ref2 p1339 p1368 p1369 v1
        have hn1901 := ref3 p1339 p1368 p1369 v1
        have hn1902 := ref4 p1339 p1368 p1369 v1
        rw [op_free hn1899 hn1900 hn1901 hn1902]
        have hn1903 := ref5 v1 p1339 p1368 p1369
        have hn1904 := ref6 v1 p1339 p1368 p1369
        have hn1905 := ref7 v1 p1339 p1368 p1369
        have hn1906 := ref8 v1 p1339 p1368 p1369
        rw [op_free hn1903 hn1904 hn1905 hn1906]
        have hn1907 := ref9 p1368 v1 p1339 p1369
        have hn1908 := ref10 p1368 v1 p1339 p1369
        have hn1909 := ref11 p1368 v1 p1339 p1369
        have hn1910 := ref12 p1368 v1 p1339 p1369
        rw [op_free hn1907 hn1908 hn1909 hn1910]
        have hn1911 := ref13 v1 p1368 p1339 p1369
        have hn1912 := ref14 v1 p1368 p1339 p1369
        have hn1913 := ref15 v1 p1368 p1339 p1369
        rw [op_c4 v1 p1368 (node (node p1339 (node p1368 p1369)) p1368) p1339 hn1911 hn1912 hn1913]
      by_cases hm1914 : c2 p1339 v0
      · obtain ⟨p1370, p1371, p1372, ea1915, eb1916⟩ := c2_elim hm1914
        have e1917 := ea1915
        subst e1917
        have e1918 := (eb1916).symm
        subst e1918
        rw [op_c2 p1339 p1371 p1372 hm1894]
        rw [op_free (nf_c1 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r hv2))))))) (nf_c2 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r hv2))))))) (nf_c3 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r hv2))))))) (nf_c4 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r hv2)))))))]
        have hn1919 := ref16 p1339 p1371 p1372 v1
        have hn1920 := ref17 p1339 p1371 p1372 v1
        have hn1921 := ref18 p1339 p1371 p1372 v1
        have hn1922 := ref19 p1339 p1371 p1372 v1
        rw [op_free hn1919 hn1920 hn1921 hn1922]
        have hn1923 := ref20 v1 p1339 p1371 p1372
        have hn1924 := ref21 v1 p1339 p1371 p1372
        have hn1925 := ref22 v1 p1339 p1371 p1372
        have hn1926 := ref23 v1 p1339 p1371 p1372
        rw [op_free hn1923 hn1924 hn1925 hn1926]
        have hn1927 := ref24 p1372 v1 p1339 p1371
        have hn1928 := ref25 p1372 v1 p1339 p1371
        have hn1929 := ref26 p1372 v1 p1339 p1371
        have hn1930 := ref27 p1372 v1 p1339 p1371
        rw [op_free hn1927 hn1928 hn1929 hn1930]
        have hn1931 := ref28 v1 p1372 p1339 p1371
        have hn1932 := ref29 v1 p1372 p1339 p1371
        have hn1933 := ref30 v1 p1372 p1339 p1371
        rw [op_c4 v1 p1372 (node (node p1339 p1371) p1372) p1339 hn1931 hn1932 hn1933]
      by_cases hm1934 : c3 p1339 v0
      · obtain ⟨p1373, p1374, p1375, ea1935, eb1936⟩ := c3_elim hm1934
        have e1937 := ea1935
        subst e1937
        have e1938 := (eb1936).symm
        subst e1938
        rw [op_c3 p1339 p1374 p1375 hm1894 hm1914]
        rw [op_free (nf_c1 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r hv2))))))) (nf_c2 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r hv2))))))) (nf_c3 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r hv2))))))) (nf_c4 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r hv2)))))))]
        have hn1939 := ref31 p1374 p1375 p1339 v1
        have hn1940 := ref32 p1374 p1375 p1339 v1
        have hn1941 := ref33 p1374 p1375 p1339 v1
        have hn1942 := ref34 p1374 p1375 p1339 v1
        rw [op_free hn1939 hn1940 hn1941 hn1942]
        have hn1943 := ref35 v1 p1374 p1375 p1339
        have hn1944 := ref36 v1 p1374 p1375 p1339
        have hn1945 := ref37 v1 p1374 p1375 p1339
        have hn1946 := ref38 v1 p1374 p1375 p1339
        rw [op_free hn1943 hn1944 hn1945 hn1946]
        have hn1947 := ref39 p1375 v1 p1374 p1339
        have hn1948 := ref40 p1375 v1 p1374 p1339
        have hn1949 := ref41 p1375 v1 p1374 p1339
        have hn1950 := ref42 p1375 v1 p1374 p1339
        rw [op_free hn1947 hn1948 hn1949 hn1950]
        have hn1951 := ref43 v1 p1375 p1374 p1339
        have hn1952 := ref44 v1 p1375 p1374 p1339
        have hn1953 := ref45 v1 p1375 p1374 p1339
        rw [op_c4 v1 p1375 (node p1374 p1375) p1339 hn1951 hn1952 hn1953]
      by_cases hm1954 : c4 p1339 v0
      · obtain ⟨p1376, p1377, p1378, p1379, ea1955, eb1956⟩ := c4_elim hm1954
        have e1957 := ea1955
        subst e1957
        have e1958 := (eb1956).symm
        subst e1958
        rw [op_c4 p1339 p1377 p1378 p1379 hm1894 hm1914 hm1934]
        rw [op_free (nf_c1 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r hv2))))))) (nf_c2 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r hv2))))))) (nf_c3 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r hv2))))))) (nf_c4 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r hv2)))))))]
        have hn1959 := ref46 p1377 p1339 p1378 p1379 v1
        have hn1960 := ref47 p1377 p1339 p1378 p1379 v1
        have hn1961 := ref48 p1377 p1339 p1378 p1379 v1
        have hn1962 := ref49 p1377 p1339 p1378 p1379 v1
        rw [op_free hn1959 hn1960 hn1961 hn1962]
        have hn1963 := ref50 v1 p1377 p1339 p1378 p1379
        have hn1964 := ref51 v1 p1377 p1339 p1378 p1379
        have hn1965 := ref52 v1 p1377 p1339 p1378 p1379
        have hn1966 := ref53 v1 p1377 p1339 p1378 p1379
        rw [op_free hn1963 hn1964 hn1965 hn1966]
        have hn1967 := ref54 p1378 p1379 p1377 v1 p1339
        have hn1968 := ref55 p1378 p1379 p1377 v1 p1339
        have hn1969 := ref56 p1378 p1379 p1377 v1 p1339
        have hn1970 := ref57 p1378 p1379 p1377 v1 p1339
        rw [op_free hn1967 hn1968 hn1969 hn1970]
        have hn1971 := ref58 v1 p1378 p1379 p1377 p1339
        have hn1972 := ref59 v1 p1378 p1379 p1377 p1339
        have hn1973 := ref60 v1 p1378 p1379 p1377 p1339
        rw [op_c4 v1 (node p1378 (node p1379 (node p1377 (node p1379 p1379)))) p1377 p1339 hn1971 hn1972 hn1973]
      rw [op_free hm1894 hm1914 hm1934 hm1954]
      rw [op_free (nf_c1 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r hv2))))))) (nf_c2 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r hv2))))))) (nf_c3 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r hv2))))))) (nf_c4 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r hv2)))))))]
      have hn1974 := ref61 v0 v1
      have hn1975 := ref62 v0 v1
      have hn1976 := ref63 v0 v1
      have hn1977 := ref64 v0 v1
      rw [op_free hn1974 hn1975 hn1976 hn1977]
      have hn1978 := ref65 v1 v0
      have hn1979 := ref66 v1 v0
      have hn1980 := ref67 v1 v0
      have hn1981 := ref68 v1 v0
      rw [op_free hn1978 hn1979 hn1980 hn1981]
      have hn1982 := ref69 p1339 v0 v1
      have hn1983 := ref70 p1339 v0 v1
      have hn1984 := ref71 p1339 v0 v1
      have hn1985 := ref72 p1339 v0 v1
      rw [op_free hn1982 hn1983 hn1984 hn1985]
      by_cases hm1986 : c1 v1 (node (node p1339 v0) (node v1 (node v0 (node v1 v1))))
      · obtain ⟨p1380, p1381, p1382, ea1987, eb1988⟩ := c1_elim hm1986
        have e1989 := ea1987
        subst e1989
        have e1990 := Tr.node.inj eb1988
        have e1991 := Tr.node.inj e1990.1
        have e1992 := (e1991.1).symm
        subst e1992
        have e1993 := e1991.2
        subst e1993
        rw [op_c1 v1 v0 p1382]
      by_cases hm1994 : c2 v1 (node (node p1339 v0) (node v1 (node v0 (node v1 v1))))
      · obtain ⟨p1383, p1384, p1385, ea1995, eb1996⟩ := c2_elim hm1994
        have e1997 := ea1995
        subst e1997
        have e1998 := Tr.node.inj eb1996
        have e1999 := Tr.node.inj e1998.1
        have e2000 := (e1999.1).symm
        subst e2000
        have e2001 := e1999.2
        subst e2001
        rw [op_c2 v1 p1384 v0 hm1986]
      rw [op_c3 v1 p1339 v0 hm1986 hm1994]
    by_cases hm2002 : c3 v1 (node p1340 (node p1341 (node p1339 (node p1341 p1341))))
    · obtain ⟨p1386, p1387, p1388, ea2003, eb2004⟩ := c3_elim hm2002
      have e2005 := ea2003
      subst e2005
      have e2006 := Tr.node.inj eb2004
      have e2007 := (e2006.1).symm
      subst e2007
      have e2008 := Tr.node.inj e2006.2
      have e2009 := (e2008.1).symm
      subst e2009
      have e2010 := Tr.node.inj e2008.2
      have e2011 := e2010.1
      subst e2011
      rw [op_c3 v1 p1387 p1339 hm1766 hm1884]
      by_cases hm2012 : c1 p1339 v0
      · obtain ⟨p1389, p1390, p1391, ea2013, eb2014⟩ := c1_elim hm2012
        have e2015 := ea2013
        subst e2015
        have e2016 := (eb2014).symm
        subst e2016
        rw [op_c1 p1339 p1390 p1391]
        rw [op_free (nf_c1 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r hv2))))))) (nf_c2 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r hv2))))))) (nf_c3 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r hv2))))))) (nf_c4 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r hv2)))))))]
        have hn2017 := ref1 p1339 p1390 p1391 v1
        have hn2018 := ref2 p1339 p1390 p1391 v1
        have hn2019 := ref3 p1339 p1390 p1391 v1
        have hn2020 := ref4 p1339 p1390 p1391 v1
        rw [op_free hn2017 hn2018 hn2019 hn2020]
        have hn2021 := ref5 v1 p1339 p1390 p1391
        have hn2022 := ref6 v1 p1339 p1390 p1391
        have hn2023 := ref7 v1 p1339 p1390 p1391
        have hn2024 := ref8 v1 p1339 p1390 p1391
        rw [op_free hn2021 hn2022 hn2023 hn2024]
        have hn2025 := ref9 p1390 v1 p1339 p1391
        have hn2026 := ref10 p1390 v1 p1339 p1391
        have hn2027 := ref11 p1390 v1 p1339 p1391
        have hn2028 := ref12 p1390 v1 p1339 p1391
        rw [op_free hn2025 hn2026 hn2027 hn2028]
        have hn2029 := ref13 v1 p1390 p1339 p1391
        have hn2030 := ref14 v1 p1390 p1339 p1391
        have hn2031 := ref15 v1 p1390 p1339 p1391
        rw [op_c4 v1 p1390 (node (node p1339 (node p1390 p1391)) p1390) p1339 hn2029 hn2030 hn2031]
      by_cases hm2032 : c2 p1339 v0
      · obtain ⟨p1392, p1393, p1394, ea2033, eb2034⟩ := c2_elim hm2032
        have e2035 := ea2033
        subst e2035
        have e2036 := (eb2034).symm
        subst e2036
        rw [op_c2 p1339 p1393 p1394 hm2012]
        rw [op_free (nf_c1 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r hv2))))))) (nf_c2 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r hv2))))))) (nf_c3 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r hv2))))))) (nf_c4 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r hv2)))))))]
        have hn2037 := ref16 p1339 p1393 p1394 v1
        have hn2038 := ref17 p1339 p1393 p1394 v1
        have hn2039 := ref18 p1339 p1393 p1394 v1
        have hn2040 := ref19 p1339 p1393 p1394 v1
        rw [op_free hn2037 hn2038 hn2039 hn2040]
        have hn2041 := ref20 v1 p1339 p1393 p1394
        have hn2042 := ref21 v1 p1339 p1393 p1394
        have hn2043 := ref22 v1 p1339 p1393 p1394
        have hn2044 := ref23 v1 p1339 p1393 p1394
        rw [op_free hn2041 hn2042 hn2043 hn2044]
        have hn2045 := ref24 p1394 v1 p1339 p1393
        have hn2046 := ref25 p1394 v1 p1339 p1393
        have hn2047 := ref26 p1394 v1 p1339 p1393
        have hn2048 := ref27 p1394 v1 p1339 p1393
        rw [op_free hn2045 hn2046 hn2047 hn2048]
        have hn2049 := ref28 v1 p1394 p1339 p1393
        have hn2050 := ref29 v1 p1394 p1339 p1393
        have hn2051 := ref30 v1 p1394 p1339 p1393
        rw [op_c4 v1 p1394 (node (node p1339 p1393) p1394) p1339 hn2049 hn2050 hn2051]
      by_cases hm2052 : c3 p1339 v0
      · obtain ⟨p1395, p1396, p1397, ea2053, eb2054⟩ := c3_elim hm2052
        have e2055 := ea2053
        subst e2055
        have e2056 := (eb2054).symm
        subst e2056
        rw [op_c3 p1339 p1396 p1397 hm2012 hm2032]
        rw [op_free (nf_c1 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r hv2))))))) (nf_c2 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r hv2))))))) (nf_c3 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r hv2))))))) (nf_c4 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r hv2)))))))]
        have hn2057 := ref31 p1396 p1397 p1339 v1
        have hn2058 := ref32 p1396 p1397 p1339 v1
        have hn2059 := ref33 p1396 p1397 p1339 v1
        have hn2060 := ref34 p1396 p1397 p1339 v1
        rw [op_free hn2057 hn2058 hn2059 hn2060]
        have hn2061 := ref35 v1 p1396 p1397 p1339
        have hn2062 := ref36 v1 p1396 p1397 p1339
        have hn2063 := ref37 v1 p1396 p1397 p1339
        have hn2064 := ref38 v1 p1396 p1397 p1339
        rw [op_free hn2061 hn2062 hn2063 hn2064]
        have hn2065 := ref39 p1397 v1 p1396 p1339
        have hn2066 := ref40 p1397 v1 p1396 p1339
        have hn2067 := ref41 p1397 v1 p1396 p1339
        have hn2068 := ref42 p1397 v1 p1396 p1339
        rw [op_free hn2065 hn2066 hn2067 hn2068]
        have hn2069 := ref43 v1 p1397 p1396 p1339
        have hn2070 := ref44 v1 p1397 p1396 p1339
        have hn2071 := ref45 v1 p1397 p1396 p1339
        rw [op_c4 v1 p1397 (node p1396 p1397) p1339 hn2069 hn2070 hn2071]
      by_cases hm2072 : c4 p1339 v0
      · obtain ⟨p1398, p1399, p1400, p1401, ea2073, eb2074⟩ := c4_elim hm2072
        have e2075 := ea2073
        subst e2075
        have e2076 := (eb2074).symm
        subst e2076
        rw [op_c4 p1339 p1399 p1400 p1401 hm2012 hm2032 hm2052]
        rw [op_free (nf_c1 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r hv2))))))) (nf_c2 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r hv2))))))) (nf_c3 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r hv2))))))) (nf_c4 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r hv2)))))))]
        have hn2077 := ref46 p1399 p1339 p1400 p1401 v1
        have hn2078 := ref47 p1399 p1339 p1400 p1401 v1
        have hn2079 := ref48 p1399 p1339 p1400 p1401 v1
        have hn2080 := ref49 p1399 p1339 p1400 p1401 v1
        rw [op_free hn2077 hn2078 hn2079 hn2080]
        have hn2081 := ref50 v1 p1399 p1339 p1400 p1401
        have hn2082 := ref51 v1 p1399 p1339 p1400 p1401
        have hn2083 := ref52 v1 p1399 p1339 p1400 p1401
        have hn2084 := ref53 v1 p1399 p1339 p1400 p1401
        rw [op_free hn2081 hn2082 hn2083 hn2084]
        have hn2085 := ref54 p1400 p1401 p1399 v1 p1339
        have hn2086 := ref55 p1400 p1401 p1399 v1 p1339
        have hn2087 := ref56 p1400 p1401 p1399 v1 p1339
        have hn2088 := ref57 p1400 p1401 p1399 v1 p1339
        rw [op_free hn2085 hn2086 hn2087 hn2088]
        have hn2089 := ref58 v1 p1400 p1401 p1399 p1339
        have hn2090 := ref59 v1 p1400 p1401 p1399 p1339
        have hn2091 := ref60 v1 p1400 p1401 p1399 p1339
        rw [op_c4 v1 (node p1400 (node p1401 (node p1399 (node p1401 p1401)))) p1399 p1339 hn2089 hn2090 hn2091]
      rw [op_free hm2012 hm2032 hm2052 hm2072]
      rw [op_free (nf_c1 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r hv2))))))) (nf_c2 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r hv2))))))) (nf_c3 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r hv2))))))) (nf_c4 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r hv2)))))))]
      have hn2092 := ref61 v0 v1
      have hn2093 := ref62 v0 v1
      have hn2094 := ref63 v0 v1
      have hn2095 := ref64 v0 v1
      rw [op_free hn2092 hn2093 hn2094 hn2095]
      have hn2096 := ref65 v1 v0
      have hn2097 := ref66 v1 v0
      have hn2098 := ref67 v1 v0
      have hn2099 := ref68 v1 v0
      rw [op_free hn2096 hn2097 hn2098 hn2099]
      have hn2100 := ref69 p1339 v0 v1
      have hn2101 := ref70 p1339 v0 v1
      have hn2102 := ref71 p1339 v0 v1
      have hn2103 := ref72 p1339 v0 v1
      rw [op_free hn2100 hn2101 hn2102 hn2103]
      by_cases hm2104 : c1 v1 (node (node p1339 v0) (node v1 (node v0 (node v1 v1))))
      · obtain ⟨p1402, p1403, p1404, ea2105, eb2106⟩ := c1_elim hm2104
        have e2107 := ea2105
        subst e2107
        have e2108 := Tr.node.inj eb2106
        have e2109 := Tr.node.inj e2108.1
        have e2110 := (e2109.1).symm
        subst e2110
        have e2111 := e2109.2
        subst e2111
        rw [op_c1 v1 v0 p1404]
      by_cases hm2112 : c2 v1 (node (node p1339 v0) (node v1 (node v0 (node v1 v1))))
      · obtain ⟨p1405, p1406, p1407, ea2113, eb2114⟩ := c2_elim hm2112
        have e2115 := ea2113
        subst e2115
        have e2116 := Tr.node.inj eb2114
        have e2117 := Tr.node.inj e2116.1
        have e2118 := (e2117.1).symm
        subst e2118
        have e2119 := e2117.2
        subst e2119
        rw [op_c2 v1 p1406 v0 hm2104]
      rw [op_c3 v1 p1339 v0 hm2104 hm2112]
    by_cases hm2120 : c4 v1 (node p1340 (node p1341 (node p1339 (node p1341 p1341))))
    · obtain ⟨p1408, p1409, p1410, p1411, ea2121, eb2122⟩ := c4_elim hm2120
      have e2123 := ea2121
      subst e2123
      have e2124 := Tr.node.inj eb2122
      have e2125 := e2124.1
      subst e2125
      have e2126 := Tr.node.inj e2124.2
      have e2127 := (e2126.1).symm
      subst e2127
      have e2128 := Tr.node.inj e2126.2
      have e2129 := (e2128.1).symm
      subst e2129
      rw [op_c4 v1 p1340 p1410 p1411 hm1766 hm1884 hm2002]
      by_cases hm2130 : c1 (node p1410 (node p1411 (node p1340 (node p1411 p1411)))) v0
      · obtain ⟨p1412, p1413, p1414, ea2131, eb2132⟩ := c1_elim hm2130
        have e2133 := ea2131
        subst e2133
        have e2134 := (eb2132).symm
        subst e2134
        rw [op_c1 (node p1410 (node p1411 (node p1340 (node p1411 p1411)))) p1413 p1414]
        rw [op_free (nf_c1 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r hv2))))))) (nf_c2 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r hv2))))))) (nf_c3 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r hv2))))))) (nf_c4 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r hv2)))))))]
        have hn2135 := ref73 p1410 p1411 p1340 p1413 p1414 v1
        have hn2136 := ref74 p1410 p1411 p1340 p1413 p1414 v1
        have hn2137 := ref75 p1410 p1411 p1340 p1413 p1414 v1
        have hn2138 := ref76 p1410 p1411 p1340 p1413 p1414 v1
        rw [op_free hn2135 hn2136 hn2137 hn2138]
        have hn2139 := ref77 v1 p1410 p1411 p1340 p1413 p1414
        have hn2140 := ref78 v1 p1410 p1411 p1340 p1413 p1414
        have hn2141 := ref79 v1 p1410 p1411 p1340 p1413 p1414
        have hn2142 := ref80 v1 p1410 p1411 p1340 p1413 p1414
        rw [op_free hn2139 hn2140 hn2141 hn2142]
        have hn2143 := ref81 p1413 v1 p1410 p1411 p1340 p1414
        have hn2144 := ref82 p1413 v1 p1410 p1411 p1340 p1414
        have hn2145 := ref83 p1413 v1 p1410 p1411 p1340 p1414
        have hn2146 := ref84 p1413 v1 p1410 p1411 p1340 p1414
        rw [op_free hn2143 hn2144 hn2145 hn2146]
        have hn2147 := ref85 v1 p1413 p1410 p1411 p1340 p1414
        have hn2148 := ref86 v1 p1413 p1410 p1411 p1340 p1414
        have hn2149 := ref87 v1 p1413 p1410 p1411 p1340 p1414
        rw [op_c4 v1 p1413 (node (node (node p1410 (node p1411 (node p1340 (node p1411 p1411)))) (node p1413 p1414)) p1413) (node p1410 (node p1411 (node p1340 (node p1411 p1411)))) hn2147 hn2148 hn2149]
      by_cases hm2150 : c2 (node p1410 (node p1411 (node p1340 (node p1411 p1411)))) v0
      · obtain ⟨p1415, p1416, p1417, ea2151, eb2152⟩ := c2_elim hm2150
        have e2153 := ea2151
        subst e2153
        have e2154 := (eb2152).symm
        subst e2154
        rw [op_c2 (node p1410 (node p1411 (node p1340 (node p1411 p1411)))) p1416 p1417 hm2130]
        rw [op_free (nf_c1 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r hv2))))))) (nf_c2 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r hv2))))))) (nf_c3 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r hv2))))))) (nf_c4 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r hv2)))))))]
        have hn2155 := ref88 p1410 p1411 p1340 p1416 p1417 v1
        have hn2156 := ref89 p1410 p1411 p1340 p1416 p1417 v1
        have hn2157 := ref90 p1410 p1411 p1340 p1416 p1417 v1
        have hn2158 := ref91 p1410 p1411 p1340 p1416 p1417 v1
        rw [op_free hn2155 hn2156 hn2157 hn2158]
        have hn2159 := ref92 v1 p1410 p1411 p1340 p1416 p1417
        have hn2160 := ref93 v1 p1410 p1411 p1340 p1416 p1417
        have hn2161 := ref94 v1 p1410 p1411 p1340 p1416 p1417
        have hn2162 := ref95 v1 p1410 p1411 p1340 p1416 p1417
        rw [op_free hn2159 hn2160 hn2161 hn2162]
        have hn2163 := ref96 p1417 v1 p1410 p1411 p1340 p1416
        have hn2164 := ref97 p1417 v1 p1410 p1411 p1340 p1416
        have hn2165 := ref98 p1417 v1 p1410 p1411 p1340 p1416
        have hn2166 := ref99 p1417 v1 p1410 p1411 p1340 p1416
        rw [op_free hn2163 hn2164 hn2165 hn2166]
        have hn2167 := ref100 v1 p1417 p1410 p1411 p1340 p1416
        have hn2168 := ref101 v1 p1417 p1410 p1411 p1340 p1416
        have hn2169 := ref102 v1 p1417 p1410 p1411 p1340 p1416
        rw [op_c4 v1 p1417 (node (node (node p1410 (node p1411 (node p1340 (node p1411 p1411)))) p1416) p1417) (node p1410 (node p1411 (node p1340 (node p1411 p1411)))) hn2167 hn2168 hn2169]
      by_cases hm2170 : c3 (node p1410 (node p1411 (node p1340 (node p1411 p1411)))) v0
      · obtain ⟨p1418, p1419, p1420, ea2171, eb2172⟩ := c3_elim hm2170
        have e2173 := ea2171
        subst e2173
        have e2174 := (eb2172).symm
        subst e2174
        rw [op_c3 (node p1410 (node p1411 (node p1340 (node p1411 p1411)))) p1419 p1420 hm2130 hm2150]
        rw [op_free (nf_c1 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r hv2))))))) (nf_c2 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r hv2))))))) (nf_c3 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r hv2))))))) (nf_c4 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r hv2)))))))]
        have hn2175 := ref103 p1419 p1420 p1410 p1411 p1340 v1
        have hn2176 := ref104 p1419 p1420 p1410 p1411 p1340 v1
        have hn2177 := ref105 p1419 p1420 p1410 p1411 p1340 v1
        have hn2178 := ref106 p1419 p1420 p1410 p1411 p1340 v1
        rw [op_free hn2175 hn2176 hn2177 hn2178]
        have hn2179 := ref107 v1 p1419 p1420 p1410 p1411 p1340
        have hn2180 := ref108 v1 p1419 p1420 p1410 p1411 p1340
        have hn2181 := ref109 v1 p1419 p1420 p1410 p1411 p1340
        have hn2182 := ref110 v1 p1419 p1420 p1410 p1411 p1340
        rw [op_free hn2179 hn2180 hn2181 hn2182]
        have hn2183 := ref111 p1420 v1 p1419 p1410 p1411 p1340
        have hn2184 := ref112 p1420 v1 p1419 p1410 p1411 p1340
        have hn2185 := ref113 p1420 v1 p1419 p1410 p1411 p1340
        have hn2186 := ref114 p1420 v1 p1419 p1410 p1411 p1340
        rw [op_free hn2183 hn2184 hn2185 hn2186]
        have hn2187 := ref115 v1 p1420 p1419 p1410 p1411 p1340
        have hn2188 := ref116 v1 p1420 p1419 p1410 p1411 p1340
        have hn2189 := ref117 v1 p1420 p1419 p1410 p1411 p1340
        rw [op_c4 v1 p1420 (node p1419 p1420) (node p1410 (node p1411 (node p1340 (node p1411 p1411)))) hn2187 hn2188 hn2189]
      by_cases hm2190 : c4 (node p1410 (node p1411 (node p1340 (node p1411 p1411)))) v0
      · obtain ⟨p1421, p1422, p1423, p1424, ea2191, eb2192⟩ := c4_elim hm2190
        have e2193 := ea2191
        subst e2193
        have e2194 := (eb2192).symm
        subst e2194
        rw [op_c4 (node p1410 (node p1411 (node p1340 (node p1411 p1411)))) p1422 p1423 p1424 hm2130 hm2150 hm2170]
        rw [op_free (nf_c1 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r hv2))))))) (nf_c2 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r hv2))))))) (nf_c3 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r hv2))))))) (nf_c4 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r hv2)))))))]
        have hn2195 := ref118 p1422 p1410 p1411 p1340 p1423 p1424 v1
        have hn2196 := ref119 p1422 p1410 p1411 p1340 p1423 p1424 v1
        have hn2197 := ref120 p1422 p1410 p1411 p1340 p1423 p1424 v1
        have hn2198 := ref121 p1422 p1410 p1411 p1340 p1423 p1424 v1
        rw [op_free hn2195 hn2196 hn2197 hn2198]
        have hn2199 := ref122 v1 p1422 p1410 p1411 p1340 p1423 p1424
        have hn2200 := ref123 v1 p1422 p1410 p1411 p1340 p1423 p1424
        have hn2201 := ref124 v1 p1422 p1410 p1411 p1340 p1423 p1424
        have hn2202 := ref125 v1 p1422 p1410 p1411 p1340 p1423 p1424
        rw [op_free hn2199 hn2200 hn2201 hn2202]
        have hn2203 := ref126 p1423 p1424 p1422 v1 p1410 p1411 p1340
        have hn2204 := ref127 p1423 p1424 p1422 v1 p1410 p1411 p1340
        have hn2205 := ref128 p1423 p1424 p1422 v1 p1410 p1411 p1340
        have hn2206 := ref129 p1423 p1424 p1422 v1 p1410 p1411 p1340
        rw [op_free hn2203 hn2204 hn2205 hn2206]
        have hn2207 := ref130 v1 p1423 p1424 p1422 p1410 p1411 p1340
        have hn2208 := ref131 v1 p1423 p1424 p1422 p1410 p1411 p1340
        have hn2209 := ref132 v1 p1423 p1424 p1422 p1410 p1411 p1340
        rw [op_c4 v1 (node p1423 (node p1424 (node p1422 (node p1424 p1424)))) p1422 (node p1410 (node p1411 (node p1340 (node p1411 p1411)))) hn2207 hn2208 hn2209]
      rw [op_free hm2130 hm2150 hm2170 hm2190]
      rw [op_free (nf_c1 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r hv2))))))) (nf_c2 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r hv2))))))) (nf_c3 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r hv2))))))) (nf_c4 (nf_r (nf_r (nf_r (nf_l (nf_r (nf_r hv2)))))))]
      have hn2210 := ref61 v0 v1
      have hn2211 := ref62 v0 v1
      have hn2212 := ref63 v0 v1
      have hn2213 := ref64 v0 v1
      rw [op_free hn2210 hn2211 hn2212 hn2213]
      have hn2214 := ref65 v1 v0
      have hn2215 := ref66 v1 v0
      have hn2216 := ref67 v1 v0
      have hn2217 := ref68 v1 v0
      rw [op_free hn2214 hn2215 hn2216 hn2217]
      have hn2218 := ref133 p1410 p1411 p1340 v0 v1
      have hn2219 := ref134 p1410 p1411 p1340 v0 v1
      have hn2220 := ref135 p1410 p1411 p1340 v0 v1
      have hn2221 := ref136 p1410 p1411 p1340 v0 v1
      rw [op_free hn2218 hn2219 hn2220 hn2221]
      by_cases hm2222 : c1 v1 (node (node (node p1410 (node p1411 (node p1340 (node p1411 p1411)))) v0) (node v1 (node v0 (node v1 v1))))
      · obtain ⟨p1425, p1426, p1427, ea2223, eb2224⟩ := c1_elim hm2222
        have e2225 := ea2223
        subst e2225
        have e2226 := Tr.node.inj eb2224
        have e2227 := Tr.node.inj e2226.1
        have e2228 := Tr.node.inj e2227.1
        have e2229 := (e2228.1).symm
        subst e2229
        have e2230 := Tr.node.inj e2228.2
        have e2231 := e2230.1
        subst e2231
        have e2232 := e2230.2
        subst e2232
        have e2233 := e2227.2
        subst e2233
        rw [op_c1 v1 v0 (node p1340 (node v0 v0))]
      by_cases hm2234 : c2 v1 (node (node (node p1410 (node p1411 (node p1340 (node p1411 p1411)))) v0) (node v1 (node v0 (node v1 v1))))
      · obtain ⟨p1428, p1429, p1430, ea2235, eb2236⟩ := c2_elim hm2234
        have e2237 := ea2235
        subst e2237
        have e2238 := Tr.node.inj eb2236
        have e2239 := Tr.node.inj e2238.1
        have e2240 := Tr.node.inj e2239.1
        have e2241 := (e2240.1).symm
        subst e2241
        have e2242 := e2240.2
        subst e2242
        have e2243 := e2239.2
        subst e2243
        rw [op_c2 v1 (node p1411 (node p1340 (node p1411 p1411))) v0 hm2222]
      rw [op_c3 v1 (node p1410 (node p1411 (node p1340 (node p1411 p1411)))) v0 hm2222 hm2234]
    rw [op_free hm1766 hm1884 hm2002 hm2120]
    by_cases hm2244 : c1 (node v1 (node p1340 (node p1341 (node p1339 (node p1341 p1341))))) v0
    · obtain ⟨p1431, p1432, p1433, ea2245, eb2246⟩ := c1_elim hm2244
      have e2247 := ea2245
      subst e2247
      have e2248 := (eb2246).symm
      subst e2248
      rw [op_c1 (node v1 (node p1340 (node p1341 (node p1339 (node p1341 p1341))))) p1432 p1433]
      have hn2249 := ref137 v1
      have hn2250 := ref138 v1
      have hn2251 := ref139 v1
      have hn2252 := ref140 v1
      rw [op_free hn2249 hn2250 hn2251 hn2252]
      have hn2253 := ref205 v1 p1340 p1341 p1339 p1432 p1433
      have hn2254 := ref206 v1 p1340 p1341 p1339 p1432 p1433
      have hn2255 := ref207 v1 p1340 p1341 p1339 p1432 p1433
      have hn2256 := ref208 v1 p1340 p1341 p1339 p1432 p1433
      rw [op_free hn2253 hn2254 hn2255 hn2256]
      have hn2257 := ref209 v1 p1340 p1341 p1339 p1432 p1433
      have hn2258 := ref210 v1 p1340 p1341 p1339 p1432 p1433
      have hn2259 := ref211 v1 p1340 p1341 p1339 p1432 p1433
      have hn2260 := ref212 v1 p1340 p1341 p1339 p1432 p1433
      rw [op_free hn2257 hn2258 hn2259 hn2260]
      have hn2261 := ref213 p1432 v1 p1340 p1341 p1339 p1433
      have hn2262 := ref214 p1432 v1 p1340 p1341 p1339 p1433
      have hn2263 := ref215 p1432 v1 p1340 p1341 p1339 p1433
      have hn2264 := ref216 p1432 v1 p1340 p1341 p1339 p1433
      rw [op_free hn2261 hn2262 hn2263 hn2264]
      have hn2265 := ref217 v1 p1432 p1340 p1341 p1339 p1433
      have hn2266 := ref218 v1 p1432 p1340 p1341 p1339 p1433
      have hn2267 := ref219 v1 p1432 p1340 p1341 p1339 p1433
      rw [op_c4 v1 p1432 (node (node (node v1 (node p1340 (node p1341 (node p1339 (node p1341 p1341))))) (node p1432 p1433)) p1432) (node v1 (node p1340 (node p1341 (node p1339 (node p1341 p1341))))) hn2265 hn2266 hn2267]
    by_cases hm2268 : c2 (node v1 (node p1340 (node p1341 (node p1339 (node p1341 p1341))))) v0
    · obtain ⟨p1434, p1435, p1436, ea2269, eb2270⟩ := c2_elim hm2268
      have e2271 := ea2269
      subst e2271
      have e2272 := (eb2270).symm
      subst e2272
      rw [op_c2 (node v1 (node p1340 (node p1341 (node p1339 (node p1341 p1341))))) p1435 p1436 hm2244]
      have hn2273 := ref137 v1
      have hn2274 := ref138 v1
      have hn2275 := ref139 v1
      have hn2276 := ref140 v1
      rw [op_free hn2273 hn2274 hn2275 hn2276]
      have hn2277 := ref220 v1 p1340 p1341 p1339 p1435 p1436
      have hn2278 := ref221 v1 p1340 p1341 p1339 p1435 p1436
      have hn2279 := ref222 v1 p1340 p1341 p1339 p1435 p1436
      have hn2280 := ref223 v1 p1340 p1341 p1339 p1435 p1436
      rw [op_free hn2277 hn2278 hn2279 hn2280]
      have hn2281 := ref224 v1 p1340 p1341 p1339 p1435 p1436
      have hn2282 := ref225 v1 p1340 p1341 p1339 p1435 p1436
      have hn2283 := ref226 v1 p1340 p1341 p1339 p1435 p1436
      have hn2284 := ref227 v1 p1340 p1341 p1339 p1435 p1436
      rw [op_free hn2281 hn2282 hn2283 hn2284]
      have hn2285 := ref228 p1436 v1 p1340 p1341 p1339 p1435
      have hn2286 := ref229 p1436 v1 p1340 p1341 p1339 p1435
      have hn2287 := ref230 p1436 v1 p1340 p1341 p1339 p1435
      have hn2288 := ref231 p1436 v1 p1340 p1341 p1339 p1435
      rw [op_free hn2285 hn2286 hn2287 hn2288]
      have hn2289 := ref232 v1 p1436 p1340 p1341 p1339 p1435
      have hn2290 := ref233 v1 p1436 p1340 p1341 p1339 p1435
      have hn2291 := ref234 v1 p1436 p1340 p1341 p1339 p1435
      rw [op_c4 v1 p1436 (node (node (node v1 (node p1340 (node p1341 (node p1339 (node p1341 p1341))))) p1435) p1436) (node v1 (node p1340 (node p1341 (node p1339 (node p1341 p1341))))) hn2289 hn2290 hn2291]
    by_cases hm2292 : c3 (node v1 (node p1340 (node p1341 (node p1339 (node p1341 p1341))))) v0
    · obtain ⟨p1437, p1438, p1439, ea2293, eb2294⟩ := c3_elim hm2292
      have e2295 := ea2293
      subst e2295
      have e2296 := (eb2294).symm
      subst e2296
      rw [op_c3 (node v1 (node p1340 (node p1341 (node p1339 (node p1341 p1341))))) p1438 p1439 hm2244 hm2268]
      have hn2297 := ref137 v1
      have hn2298 := ref138 v1
      have hn2299 := ref139 v1
      have hn2300 := ref140 v1
      rw [op_free hn2297 hn2298 hn2299 hn2300]
      have hn2301 := ref235 p1438 p1439 v1 p1340 p1341 p1339
      have hn2302 := ref236 p1438 p1439 v1 p1340 p1341 p1339
      have hn2303 := ref237 p1438 p1439 v1 p1340 p1341 p1339
      have hn2304 := ref238 p1438 p1439 v1 p1340 p1341 p1339
      rw [op_free hn2301 hn2302 hn2303 hn2304]
      have hn2305 := ref239 v1 p1438 p1439 p1340 p1341 p1339
      have hn2306 := ref240 v1 p1438 p1439 p1340 p1341 p1339
      have hn2307 := ref241 v1 p1438 p1439 p1340 p1341 p1339
      have hn2308 := ref242 v1 p1438 p1439 p1340 p1341 p1339
      rw [op_free hn2305 hn2306 hn2307 hn2308]
      have hn2309 := ref243 p1439 v1 p1438 p1340 p1341 p1339
      have hn2310 := ref244 p1439 v1 p1438 p1340 p1341 p1339
      have hn2311 := ref245 p1439 v1 p1438 p1340 p1341 p1339
      have hn2312 := ref246 p1439 v1 p1438 p1340 p1341 p1339
      rw [op_free hn2309 hn2310 hn2311 hn2312]
      have hn2313 := ref247 v1 p1439 p1438 p1340 p1341 p1339
      have hn2314 := ref248 v1 p1439 p1438 p1340 p1341 p1339
      have hn2315 := ref249 v1 p1439 p1438 p1340 p1341 p1339
      rw [op_c4 v1 p1439 (node p1438 p1439) (node v1 (node p1340 (node p1341 (node p1339 (node p1341 p1341))))) hn2313 hn2314 hn2315]
    by_cases hm2316 : c4 (node v1 (node p1340 (node p1341 (node p1339 (node p1341 p1341))))) v0
    · obtain ⟨p1440, p1441, p1442, p1443, ea2317, eb2318⟩ := c4_elim hm2316
      have e2319 := ea2317
      subst e2319
      have e2320 := (eb2318).symm
      subst e2320
      rw [op_c4 (node v1 (node p1340 (node p1341 (node p1339 (node p1341 p1341))))) p1441 p1442 p1443 hm2244 hm2268 hm2292]
      have hn2321 := ref137 v1
      have hn2322 := ref138 v1
      have hn2323 := ref139 v1
      have hn2324 := ref140 v1
      rw [op_free hn2321 hn2322 hn2323 hn2324]
      have hn2325 := ref250 p1441 v1 p1340 p1341 p1339 p1442 p1443
      have hn2326 := ref251 p1441 v1 p1340 p1341 p1339 p1442 p1443
      have hn2327 := ref252 p1441 v1 p1340 p1341 p1339 p1442 p1443
      have hn2328 := ref253 p1441 v1 p1340 p1341 p1339 p1442 p1443
      rw [op_free hn2325 hn2326 hn2327 hn2328]
      have hn2329 := ref254 v1 p1441 p1340 p1341 p1339 p1442 p1443
      have hn2330 := ref255 v1 p1441 p1340 p1341 p1339 p1442 p1443
      have hn2331 := ref256 v1 p1441 p1340 p1341 p1339 p1442 p1443
      have hn2332 := ref257 v1 p1441 p1340 p1341 p1339 p1442 p1443
      rw [op_free hn2329 hn2330 hn2331 hn2332]
      have hn2333 := ref258 p1442 p1443 p1441 v1 p1340 p1341 p1339
      have hn2334 := ref259 p1442 p1443 p1441 v1 p1340 p1341 p1339
      have hn2335 := ref260 p1442 p1443 p1441 v1 p1340 p1341 p1339
      have hn2336 := ref261 p1442 p1443 p1441 v1 p1340 p1341 p1339
      rw [op_free hn2333 hn2334 hn2335 hn2336]
      have hn2337 := ref262 v1 p1442 p1443 p1441 p1340 p1341 p1339
      have hn2338 := ref263 v1 p1442 p1443 p1441 p1340 p1341 p1339
      have hn2339 := ref264 v1 p1442 p1443 p1441 p1340 p1341 p1339
      rw [op_c4 v1 (node p1442 (node p1443 (node p1441 (node p1443 p1443)))) p1441 (node v1 (node p1340 (node p1341 (node p1339 (node p1341 p1341))))) hn2337 hn2338 hn2339]
    rw [op_free hm2244 hm2268 hm2292 hm2316]
    have hn2340 := ref137 v1
    have hn2341 := ref138 v1
    have hn2342 := ref139 v1
    have hn2343 := ref140 v1
    rw [op_free hn2340 hn2341 hn2342 hn2343]
    have hn2344 := ref61 v0 v1
    have hn2345 := ref62 v0 v1
    have hn2346 := ref63 v0 v1
    have hn2347 := ref64 v0 v1
    rw [op_free hn2344 hn2345 hn2346 hn2347]
    have hn2348 := ref65 v1 v0
    have hn2349 := ref66 v1 v0
    have hn2350 := ref67 v1 v0
    have hn2351 := ref68 v1 v0
    rw [op_free hn2348 hn2349 hn2350 hn2351]
    have hn2352 := ref265 v1 p1340 p1341 p1339 v0
    have hn2353 := ref266 v1 p1340 p1341 p1339 v0
    have hn2354 := ref267 v1 p1340 p1341 p1339 v0
    have hn2355 := ref268 v1 p1340 p1341 p1339 v0
    rw [op_free hn2352 hn2353 hn2354 hn2355]
    by_cases hm2356 : c1 v1 (node (node (node v1 (node p1340 (node p1341 (node p1339 (node p1341 p1341))))) v0) (node v1 (node v0 (node v1 v1))))
    · obtain ⟨p1444, p1445, p1446, ea2357, eb2358⟩ := c1_elim hm2356
      have e2359 := ea2357
      subst e2359
      have e2360 := Tr.node.inj eb2358
      have e2361 := Tr.node.inj e2360.1
      have e2362 := Tr.node.inj e2361.1
      have e2363 := Tr.node.inj e2362.2
      have e2364 := e2363.1
      subst e2364
      have e2365 := e2363.2
      subst e2365
      have e2366 := e2361.2
      subst e2366
      rw [op_c1 v1 v0 (node p1341 (node p1339 (node p1341 p1341)))]
    rw [op_c2 v1 (node p1340 (node p1341 (node p1339 (node p1341 p1341)))) v0 hm2356]
  rw [op_free hm9 hm593 hm1177 hm1761]
  by_cases hm2367 : c1 v1 (node v0 v2)
  · obtain ⟨p1447, p1448, p1449, ea2368, eb2369⟩ := c1_elim hm2367
    have e2370 := ea2368
    subst e2370
    have e2371 := Tr.node.inj eb2369
    have e2372 := (e2371.1).symm
    subst e2372
    have e2373 := (e2371.2).symm
    subst e2373
    rw [op_c1 v1 p1448 p1449]
    have hn2374 := ref269 p1448 v1 p1449
    have hn2375 := ref270 p1448 v1 p1449
    have hn2376 := ref271 p1448 v1 p1449
    have hn2377 := ref272 p1448 v1 p1449
    rw [op_free hn2374 hn2375 hn2376 hn2377]
    rw [op_free (nf_c1 (nf_r (nf_r hv2))) (nf_c2 (nf_r (nf_r hv2))) (nf_c3 (nf_r (nf_r hv2))) (nf_c4 (nf_r (nf_r hv2)))]
    have hn2378 := ref273 v1 p1448 p1449
    have hn2379 := ref274 v1 p1448 p1449
    have hn2380 := ref275 v1 p1448 p1449
    have hn2381 := ref276 v1 p1448 p1449
    rw [op_free hn2378 hn2379 hn2380 hn2381]
    have hn2382 := ref277 v1 p1448 p1449
    have hn2383 := ref278 v1 p1448 p1449
    have hn2384 := ref279 v1 p1448 p1449
    have hn2385 := ref280 v1 p1448 p1449
    rw [op_free hn2382 hn2383 hn2384 hn2385]
    have hn2386 := ref281 p1448 v1 p1449
    have hn2387 := ref282 p1448 v1 p1449
    have hn2388 := ref283 p1448 v1 p1449
    have hn2389 := ref284 p1448 v1 p1449
    rw [op_free hn2386 hn2387 hn2388 hn2389]
    have hn2390 := ref285 v1 p1448 p1449
    by_cases hm2391 : c2 v1 (node (node p1448 (node (node v1 (node p1448 p1449)) p1448)) (node v1 (node (node (node v1 (node p1448 p1449)) p1448) (node v1 v1))))
    · obtain ⟨p1450, p1451, p1452, ea2392, eb2393⟩ := c2_elim hm2391
      have e2394 := ea2392
      subst e2394
      have e2395 := Tr.node.inj eb2393
      have e2396 := Tr.node.inj e2395.1
      have e2397 := (e2396.1).symm
      subst e2397
      have e2398 := e2396.2
      subst e2398
      rw [op_c2 v1 p1451 (node (node v1 (node (node v1 p1451) p1449)) (node v1 p1451)) hn2390]
    rw [op_c3 v1 p1448 (node (node v1 (node p1448 p1449)) p1448) hn2390 hm2391]
  by_cases hm2399 : c2 v1 (node v0 v2)
  · obtain ⟨p1453, p1454, p1455, ea2400, eb2401⟩ := c2_elim hm2399
    have e2402 := ea2400
    subst e2402
    have e2403 := Tr.node.inj eb2401
    have e2404 := (e2403.1).symm
    subst e2404
    have e2405 := (e2403.2).symm
    subst e2405
    rw [op_c2 v1 p1454 p1455 hm2367]
    have hn2406 := ref286 p1455 v1 p1454
    have hn2407 := ref287 p1455 v1 p1454
    have hn2408 := ref288 p1455 v1 p1454
    have hn2409 := ref289 p1455 v1 p1454
    rw [op_free hn2406 hn2407 hn2408 hn2409]
    rw [op_free (nf_c1 (nf_r (nf_r hv2))) (nf_c2 (nf_r (nf_r hv2))) (nf_c3 (nf_r (nf_r hv2))) (nf_c4 (nf_r (nf_r hv2)))]
    have hn2410 := ref290 v1 p1454 p1455
    have hn2411 := ref291 v1 p1454 p1455
    have hn2412 := ref292 v1 p1454 p1455
    have hn2413 := ref293 v1 p1454 p1455
    rw [op_free hn2410 hn2411 hn2412 hn2413]
    have hn2414 := ref294 v1 p1454 p1455
    have hn2415 := ref295 v1 p1454 p1455
    have hn2416 := ref296 v1 p1454 p1455
    have hn2417 := ref297 v1 p1454 p1455
    rw [op_free hn2414 hn2415 hn2416 hn2417]
    have hn2418 := ref298 p1455 v1 p1454
    have hn2419 := ref299 p1455 v1 p1454
    have hn2420 := ref300 p1455 v1 p1454
    have hn2421 := ref301 p1455 v1 p1454
    rw [op_free hn2418 hn2419 hn2420 hn2421]
    have hn2422 := ref302 v1 p1455 p1454
    by_cases hm2423 : c2 v1 (node (node p1455 (node (node v1 p1454) p1455)) (node v1 (node (node (node v1 p1454) p1455) (node v1 v1))))
    · obtain ⟨p1456, p1457, p1458, ea2424, eb2425⟩ := c2_elim hm2423
      have e2426 := ea2424
      subst e2426
      have e2427 := Tr.node.inj eb2425
      have e2428 := Tr.node.inj e2427.1
      have e2429 := (e2428.1).symm
      subst e2429
      have e2430 := e2428.2
      subst e2430
      rw [op_c2 v1 p1457 (node (node v1 p1454) (node v1 p1457)) hn2422]
    rw [op_c3 v1 p1455 (node (node v1 p1454) p1455) hn2422 hm2423]
  by_cases hm2431 : c3 v1 (node v0 v2)
  · obtain ⟨p1459, p1460, p1461, ea2432, eb2433⟩ := c3_elim hm2431
    have e2434 := ea2432
    subst e2434
    have e2435 := Tr.node.inj eb2433
    have e2436 := (e2435.1).symm
    subst e2436
    have e2437 := (e2435.2).symm
    subst e2437
    rw [op_c3 v1 p1460 p1461 hm2367 hm2399]
    have hn2438 := ref303 p1461 p1460
    have hn2439 := ref304 p1461 p1460
    have hn2440 := ref305 p1461 p1460
    have hn2441 := ref306 p1461 p1460
    rw [op_free hn2438 hn2439 hn2440 hn2441]
    rw [op_free (nf_c1 (nf_r (nf_r hv2))) (nf_c2 (nf_r (nf_r hv2))) (nf_c3 (nf_r (nf_r hv2))) (nf_c4 (nf_r (nf_r hv2)))]
    have hn2442 := ref307 p1460 p1461 v1
    have hn2443 := ref308 p1460 p1461 v1
    have hn2444 := ref309 p1460 p1461 v1
    have hn2445 := ref310 p1460 p1461 v1
    rw [op_free hn2442 hn2443 hn2444 hn2445]
    have hn2446 := ref311 v1 p1460 p1461
    have hn2447 := ref312 v1 p1460 p1461
    have hn2448 := ref313 v1 p1460 p1461
    have hn2449 := ref314 v1 p1460 p1461
    rw [op_free hn2446 hn2447 hn2448 hn2449]
    have hn2450 := ref315 p1461 p1460 v1
    have hn2451 := ref316 p1461 p1460 v1
    have hn2452 := ref317 p1461 p1460 v1
    have hn2453 := ref318 p1461 p1460 v1
    rw [op_free hn2450 hn2451 hn2452 hn2453]
    have hn2454 := ref319 v1 p1461 p1460
    by_cases hm2455 : c2 v1 (node (node p1461 (node p1460 p1461)) (node v1 (node (node p1460 p1461) (node v1 v1))))
    · obtain ⟨p1462, p1463, p1464, ea2456, eb2457⟩ := c2_elim hm2455
      have e2458 := ea2456
      subst e2458
      have e2459 := Tr.node.inj eb2457
      have e2460 := Tr.node.inj e2459.1
      have e2461 := (e2460.1).symm
      subst e2461
      have e2462 := e2460.2
      subst e2462
      rw [op_c2 v1 p1463 (node p1460 (node v1 p1463)) hn2454]
    rw [op_c3 v1 p1461 (node p1460 p1461) hn2454 hm2455]
  by_cases hm2463 : c4 v1 (node v0 v2)
  · obtain ⟨p1465, p1466, p1467, p1468, ea2464, eb2465⟩ := c4_elim hm2463
    have e2466 := ea2464
    subst e2466
    have e2467 := Tr.node.inj eb2465
    have e2468 := e2467.1
    subst e2468
    have e2469 := (e2467.2).symm
    subst e2469
    rw [op_c4 v1 v0 p1467 p1468 hm2367 hm2399 hm2431]
    have hn2470 := ref320 p1467 p1468 v0
    have hn2471 := ref321 p1467 p1468 v0
    have hn2472 := ref322 p1467 p1468 v0
    have hn2473 := ref323 p1467 p1468 v0
    rw [op_free hn2470 hn2471 hn2472 hn2473]
    rw [op_free (nf_c1 (nf_r (nf_r hv2))) (nf_c2 (nf_r (nf_r hv2))) (nf_c3 (nf_r (nf_r hv2))) (nf_c4 (nf_r (nf_r hv2)))]
    have hn2474 := ref61 v0 v1
    have hn2475 := ref62 v0 v1
    have hn2476 := ref63 v0 v1
    have hn2477 := ref64 v0 v1
    rw [op_free hn2474 hn2475 hn2476 hn2477]
    have hn2478 := ref65 v1 v0
    have hn2479 := ref66 v1 v0
    have hn2480 := ref67 v1 v0
    have hn2481 := ref68 v1 v0
    rw [op_free hn2478 hn2479 hn2480 hn2481]
    have hn2482 := ref324 p1467 p1468 v0 v1
    have hn2483 := ref325 p1467 p1468 v0 v1
    have hn2484 := ref326 p1467 p1468 v0 v1
    have hn2485 := ref327 p1467 p1468 v0 v1
    rw [op_free hn2482 hn2483 hn2484 hn2485]
    by_cases hm2486 : c1 v1 (node (node (node p1467 (node p1468 (node v0 (node p1468 p1468)))) v0) (node v1 (node v0 (node v1 v1))))
    · obtain ⟨p1469, p1470, p1471, ea2487, eb2488⟩ := c1_elim hm2486
      have e2489 := ea2487
      subst e2489
      have e2490 := Tr.node.inj eb2488
      have e2491 := Tr.node.inj e2490.1
      have e2492 := Tr.node.inj e2491.1
      have e2493 := (e2492.1).symm
      subst e2493
      have e2494 := Tr.node.inj e2492.2
      have e2495 := e2494.1
      subst e2495
      have e2496 := e2494.2
      subst e2496
      have e2497 := e2491.2
      subst e2497
      rw [op_c1 v1 v0 (node v0 (node v0 v0))]
    by_cases hm2498 : c2 v1 (node (node (node p1467 (node p1468 (node v0 (node p1468 p1468)))) v0) (node v1 (node v0 (node v1 v1))))
    · obtain ⟨p1472, p1473, p1474, ea2499, eb2500⟩ := c2_elim hm2498
      have e2501 := ea2499
      subst e2501
      have e2502 := Tr.node.inj eb2500
      have e2503 := Tr.node.inj e2502.1
      have e2504 := Tr.node.inj e2503.1
      have e2505 := (e2504.1).symm
      subst e2505
      have e2506 := e2504.2
      subst e2506
      have e2507 := e2503.2
      subst e2507
      rw [op_c2 v1 (node p1468 (node v0 (node p1468 p1468))) v0 hm2486]
    rw [op_c3 v1 (node p1467 (node p1468 (node v0 (node p1468 p1468)))) v0 hm2486 hm2498]
  rw [op_free hm2367 hm2399 hm2431 hm2463]
  have hn2508 := ref328 v1 v0 v2
  have hn2509 := ref329 v1 v0 v2
  have hn2510 := ref330 v1 v0 v2
  have hn2511 := ref331 v1 v0 v2
  rw [op_free hn2508 hn2509 hn2510 hn2511]
  have hn2512 := ref137 v1
  have hn2513 := ref138 v1
  have hn2514 := ref139 v1
  have hn2515 := ref140 v1
  rw [op_free hn2512 hn2513 hn2514 hn2515]
  have hn2516 := ref61 v0 v1
  have hn2517 := ref62 v0 v1
  have hn2518 := ref63 v0 v1
  have hn2519 := ref64 v0 v1
  rw [op_free hn2516 hn2517 hn2518 hn2519]
  have hn2520 := ref65 v1 v0
  have hn2521 := ref66 v1 v0
  have hn2522 := ref67 v1 v0
  have hn2523 := ref68 v1 v0
  rw [op_free hn2520 hn2521 hn2522 hn2523]
  have hn2524 := ref332 v1 v0 v2
  have hn2525 := ref333 v1 v0 v2
  have hn2526 := ref334 v1 v0 v2
  have hn2527 := ref335 v1 v0 v2
  rw [op_free hn2524 hn2525 hn2526 hn2527]
  rw [op_c1 v1 v0 v2]

abbrev M : Type := {t : Tr // NF t}
def mop (a b : M) : M := ⟨op a.1 b.1, op_nf a.2 b.2⟩
theorem law_M (v0 v1 v2 : M) : v0 = (mop v1 (mop (mop (mop v1 (mop v0 v2)) v0) (mop v1 (mop v0 (mop v1 v1))))) :=
  Subtype.ext (law v0.1 v1.1 v2.1 v0.2 v1.2 v2.2)

/-- the model: an infinite magma (a copy of Nat inside) in which  x = y*(((y*(x*z))*x)*(y*(x*(y*y))))  holds -/
theorem model : ∃ (M : Type) (f : M → M → M) (e : Nat → M), (∀ i j : Nat, e i = e j → i = j) ∧
    ∀ (v0 v1 v2 : M), v0 = (f v1 (f (f (f v1 (f v0 v2)) v0) (f v1 (f v0 (f v1 v1))))) :=
  ⟨M, mop, fun i => ⟨leaf i, trivial⟩, fun i j h => Tr.leaf.inj (congrArg Subtype.val h), law_M⟩

end MDLab.TM10.A614cd996c4

#print axioms MDLab.TM10.A614cd996c4.model
