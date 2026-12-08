/-!
# A term model for  x = y*(x*(y*(y*((x*(z*y))*(y*y)))))  (5 rules; mode nf; the law itself)

Written by p8/leanmodel10.py from an exact completion (p8/kb9.py).  Carrier: the binary trees in normal form (no subterm is an instance of a left side);
product: the first rule whose left side the pair matches, else the node.  Core Lean 4, no imports.
-/

set_option linter.unusedVariables false

namespace MDLab.TM10.Ab79340a621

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

/-- rule 1:  X0 * (node X1 (node X0 (node X0 (node (node X1 X2) (node X0 X0)))))  ->  X1 -/
def c1 (a b : Tr) : Prop := b = (node (l b) (node a (node a (node (node (l b) (r (l (r (r (r b)))))) (node a a)))))

instance (a b : Tr) : Decidable (c1 a b) := by unfold c1; exact inferInstance

theorem c1_elim {a b : Tr} (h : c1 a b) : ∃ X0 X1 X2, a = X0 ∧ b = (node X1 (node X0 (node X0 (node (node X1 X2) (node X0 X0))))) :=
  ⟨a, (l b), (r (l (r (r (r b))))), rfl, h⟩

theorem c1_intro (X0 X1 X2 : Tr) : c1 X0 (node X1 (node X0 (node X0 (node (node X1 X2) (node X0 X0))))) := by
  simp [c1, l, r]

/-- rule 2:  X0 * (node X1 (node X0 (node X0 (node X2 (node X0 X0)))))  ->  X1 -/
def c2 (a b : Tr) : Prop := b = (node (l b) (node a (node a (node (l (r (r (r b)))) (node a a)))))

instance (a b : Tr) : Decidable (c2 a b) := by unfold c2; exact inferInstance

theorem c2_elim {a b : Tr} (h : c2 a b) : ∃ X0 X1 X2, a = X0 ∧ b = (node X1 (node X0 (node X0 (node X2 (node X0 X0))))) :=
  ⟨a, (l b), (l (r (r (r b)))), rfl, h⟩

theorem c2_intro (X0 X1 X2 : Tr) : c2 X0 (node X1 (node X0 (node X0 (node X2 (node X0 X0))))) := by
  simp [c2, l, r]

/-- rule 3:  (node X0 (node X0 (node X1 (node X0 X0)))) * (node X2 (node (node X0 (node X0 (node X1 (node X0 X0)))) (node (node X0 (node X0 (node X1 (node X0 X0)))) (node X0 (node X0 (node X1 (node X0 X0)))))))  ->  X2 -/
def c3 (a b : Tr) : Prop := a = (node (l a) (node (l a) (node (l (r (r a))) (node (l a) (l a))))) ∧ b = (node (l b) (node (node (l a) (node (l a) (node (l (r (r a))) (node (l a) (l a))))) (node (node (l a) (node (l a) (node (l (r (r a))) (node (l a) (l a))))) (node (l a) (node (l a) (node (l (r (r a))) (node (l a) (l a))))))))

instance (a b : Tr) : Decidable (c3 a b) := by unfold c3; exact inferInstance

theorem c3_elim {a b : Tr} (h : c3 a b) : ∃ X0 X1 X2, a = (node X0 (node X0 (node X1 (node X0 X0)))) ∧ b = (node X2 (node (node X0 (node X0 (node X1 (node X0 X0)))) (node (node X0 (node X0 (node X1 (node X0 X0)))) (node X0 (node X0 (node X1 (node X0 X0))))))) :=
  ⟨(l a), (l (r (r a))), (l b), h.1, h.2⟩

theorem c3_intro (X0 X1 X2 : Tr) : c3 (node X0 (node X0 (node X1 (node X0 X0)))) (node X2 (node (node X0 (node X0 (node X1 (node X0 X0)))) (node (node X0 (node X0 (node X1 (node X0 X0)))) (node X0 (node X0 (node X1 (node X0 X0))))))) := by
  simp [c3, l, r]

/-- rule 4:  (node X0 (node X0 (node X1 (node X0 X0)))) * (node X0 (node X0 (node X0 (node X1 (node X0 X0)))))  ->  X0 -/
def c4 (a b : Tr) : Prop := a = (node (l a) (node (l a) (node (l (r (r a))) (node (l a) (l a))))) ∧ b = (node (l a) (node (l a) (node (l a) (node (l (r (r a))) (node (l a) (l a))))))

instance (a b : Tr) : Decidable (c4 a b) := by unfold c4; exact inferInstance

theorem c4_elim {a b : Tr} (h : c4 a b) : ∃ X0 X1, a = (node X0 (node X0 (node X1 (node X0 X0)))) ∧ b = (node X0 (node X0 (node X0 (node X1 (node X0 X0))))) :=
  ⟨(l a), (l (r (r a))), h.1, h.2⟩

theorem c4_intro (X0 X1 : Tr) : c4 (node X0 (node X0 (node X1 (node X0 X0)))) (node X0 (node X0 (node X0 (node X1 (node X0 X0))))) := by
  simp [c4, l, r]

/-- rule 5:  (node X0 (node X0 (node X1 (node X0 X0)))) * (node X2 (node X0 (node X0 (node X1 (node X0 X0)))))  ->  X2 -/
def c5 (a b : Tr) : Prop := a = (node (l a) (node (l a) (node (l (r (r a))) (node (l a) (l a))))) ∧ b = (node (l b) (node (l a) (node (l a) (node (l (r (r a))) (node (l a) (l a))))))

instance (a b : Tr) : Decidable (c5 a b) := by unfold c5; exact inferInstance

theorem c5_elim {a b : Tr} (h : c5 a b) : ∃ X0 X1 X2, a = (node X0 (node X0 (node X1 (node X0 X0)))) ∧ b = (node X2 (node X0 (node X0 (node X1 (node X0 X0))))) :=
  ⟨(l a), (l (r (r a))), (l b), h.1, h.2⟩

theorem c5_intro (X0 X1 X2 : Tr) : c5 (node X0 (node X0 (node X1 (node X0 X0)))) (node X2 (node X0 (node X0 (node X1 (node X0 X0))))) := by
  simp [c5, l, r]

def op (a b : Tr) : Tr := if c1 a b then (l b) else if c2 a b then (l b) else if c3 a b then (l b) else if c4 a b then (l a) else if c5 a b then (l b) else node a b

theorem op_free {a b : Tr} (h1 : ¬ c1 a b) (h2 : ¬ c2 a b) (h3 : ¬ c3 a b) (h4 : ¬ c4 a b) (h5 : ¬ c5 a b) : op a b = node a b := by
  rw [op, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_right h5]

theorem op_c1 (X0 X1 X2 : Tr)  : op X0 (node X1 (node X0 (node X0 (node (node X1 X2) (node X0 X0))))) = X1 := by
  rw [op, if_pos (c1_intro X0 X1 X2)] <;> rfl

theorem op_c2 (X0 X1 X2 : Tr) (h1 : ¬ c1 X0 (node X1 (node X0 (node X0 (node X2 (node X0 X0)))))) : op X0 (node X1 (node X0 (node X0 (node X2 (node X0 X0))))) = X1 := by
  rw [op, ite_eq_right h1, if_pos (c2_intro X0 X1 X2)] <;> rfl

theorem op_c3 (X0 X1 X2 : Tr) (h1 : ¬ c1 (node X0 (node X0 (node X1 (node X0 X0)))) (node X2 (node (node X0 (node X0 (node X1 (node X0 X0)))) (node (node X0 (node X0 (node X1 (node X0 X0)))) (node X0 (node X0 (node X1 (node X0 X0)))))))) (h2 : ¬ c2 (node X0 (node X0 (node X1 (node X0 X0)))) (node X2 (node (node X0 (node X0 (node X1 (node X0 X0)))) (node (node X0 (node X0 (node X1 (node X0 X0)))) (node X0 (node X0 (node X1 (node X0 X0)))))))) : op (node X0 (node X0 (node X1 (node X0 X0)))) (node X2 (node (node X0 (node X0 (node X1 (node X0 X0)))) (node (node X0 (node X0 (node X1 (node X0 X0)))) (node X0 (node X0 (node X1 (node X0 X0))))))) = X2 := by
  rw [op, ite_eq_right h1, ite_eq_right h2, if_pos (c3_intro X0 X1 X2)] <;> rfl

theorem op_c4 (X0 X1 : Tr) (h1 : ¬ c1 (node X0 (node X0 (node X1 (node X0 X0)))) (node X0 (node X0 (node X0 (node X1 (node X0 X0)))))) (h2 : ¬ c2 (node X0 (node X0 (node X1 (node X0 X0)))) (node X0 (node X0 (node X0 (node X1 (node X0 X0)))))) (h3 : ¬ c3 (node X0 (node X0 (node X1 (node X0 X0)))) (node X0 (node X0 (node X0 (node X1 (node X0 X0)))))) : op (node X0 (node X0 (node X1 (node X0 X0)))) (node X0 (node X0 (node X0 (node X1 (node X0 X0))))) = X0 := by
  rw [op, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, if_pos (c4_intro X0 X1)] <;> rfl

theorem op_c5 (X0 X1 X2 : Tr) (h1 : ¬ c1 (node X0 (node X0 (node X1 (node X0 X0)))) (node X2 (node X0 (node X0 (node X1 (node X0 X0)))))) (h2 : ¬ c2 (node X0 (node X0 (node X1 (node X0 X0)))) (node X2 (node X0 (node X0 (node X1 (node X0 X0)))))) (h3 : ¬ c3 (node X0 (node X0 (node X1 (node X0 X0)))) (node X2 (node X0 (node X0 (node X1 (node X0 X0)))))) (h4 : ¬ c4 (node X0 (node X0 (node X1 (node X0 X0)))) (node X2 (node X0 (node X0 (node X1 (node X0 X0)))))) : op (node X0 (node X0 (node X1 (node X0 X0)))) (node X2 (node X0 (node X0 (node X1 (node X0 X0))))) = X2 := by
  rw [op, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, if_pos (c5_intro X0 X1 X2)] <;> rfl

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

theorem ref1 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v3 (node v3 (node (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) v4) (node v3 v3))))) (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v3 (node v3 (node (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) v4) (node v3 v3))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref2 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v3 (node v3 (node (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) v4) (node v3 v3))))) (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v3 (node v3 (node (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) v4) (node v3 v3))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref3 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v3 (node v3 (node (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) v4) (node v3 v3))))) (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v3 (node v3 (node (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) v4) (node v3 v3))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := (e3.1).symm
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := e5.1
  subst e6
  have e7 := Tr.node.inj e5.2
  have e8 := Tr.node.inj e7.1
  exact absurd (congrArg sz e8.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref4 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v3 (node v3 (node (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) v4) (node v3 v3))))) (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v3 (node v3 (node (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) v4) (node v3 v3))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := (e3.1).symm
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := e5.1
  subst e6
  have e7 := Tr.node.inj e5.2
  have e8 := Tr.node.inj e7.1
  exact absurd (congrArg sz e8.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref5 (v0 v1 v2 v3 v4 : Tr) : ¬ c5 (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v3 (node v3 (node (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) v4) (node v3 v3))))) (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v3 (node v3 (node (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) v4) (node v3 v3))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := (e3.1).symm
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := e5.1
  subst e6
  have e7 := Tr.node.inj e5.2
  have e8 := Tr.node.inj e7.1
  exact absurd (congrArg sz e8.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref6 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 v0 (node (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v3 (node v3 (node (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) v4) (node v3 v3))))) (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v3 (node v3 (node (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) v4) (node v3 v3)))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref7 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 v0 (node (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v3 (node v3 (node (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) v4) (node v3 v3))))) (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v3 (node v3 (node (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) v4) (node v3 v3)))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref8 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 v0 (node (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v3 (node v3 (node (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) v4) (node v3 v3))))) (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v3 (node v3 (node (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) v4) (node v3 v3)))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  exact absurd (congrArg sz e5.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref9 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 v0 (node (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v3 (node v3 (node (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) v4) (node v3 v3))))) (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v3 (node v3 (node (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) v4) (node v3 v3)))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref10 (v0 v1 v2 v3 v4 : Tr) : ¬ c5 v0 (node (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v3 (node v3 (node (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) v4) (node v3 v3))))) (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v3 (node v3 (node (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) v4) (node v3 v3)))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c5_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref11 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v3 (node v3 (node (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) v4) (node v3 v3))))) (node v0 (node (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v3 (node v3 (node (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) v4) (node v3 v3))))) (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v3 (node v3 (node (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) v4) (node v3 v3))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.2
  have e6 := Tr.node.inj e5.1
  exact absurd (congrArg sz e6.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref12 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v3 (node v3 (node (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) v4) (node v3 v3))))) (node v0 (node (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v3 (node v3 (node (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) v4) (node v3 v3))))) (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v3 (node v3 (node (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) v4) (node v3 v3))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.2
  have e6 := Tr.node.inj e5.1
  exact absurd (congrArg sz e6.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref13 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v3 (node v3 (node (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) v4) (node v3 v3))))) (node v0 (node (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v3 (node v3 (node (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) v4) (node v3 v3))))) (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v3 (node v3 (node (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) v4) (node v3 v3))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := (e3.1).symm
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := e5.1
  subst e6
  have e7 := Tr.node.inj e5.2
  have e8 := Tr.node.inj e7.1
  exact absurd (congrArg sz e8.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref14 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v3 (node v3 (node (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) v4) (node v3 v3))))) (node v0 (node (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v3 (node v3 (node (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) v4) (node v3 v3))))) (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v3 (node v3 (node (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) v4) (node v3 v3))))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := (e3.1).symm
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := e5.1
  subst e6
  have e7 := Tr.node.inj e5.2
  have e8 := Tr.node.inj e7.1
  exact absurd (congrArg sz e8.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref15 (v0 v1 v2 v3 v4 : Tr) : ¬ c5 (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v3 (node v3 (node (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) v4) (node v3 v3))))) (node v0 (node (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v3 (node v3 (node (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) v4) (node v3 v3))))) (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v3 (node v3 (node (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) v4) (node v3 v3))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := (e3.1).symm
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := e5.1
  subst e6
  have e7 := Tr.node.inj e5.2
  have e8 := Tr.node.inj e7.1
  exact absurd (congrArg sz e8.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref16 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v3 (node v3 (node (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) v4) (node v3 v3))))) (node (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v3 (node v3 (node (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) v4) (node v3 v3))))) (node v0 (node (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v3 (node v3 (node (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) v4) (node v3 v3))))) (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v3 (node v3 (node (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) v4) (node v3 v3)))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref17 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v3 (node v3 (node (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) v4) (node v3 v3))))) (node (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v3 (node v3 (node (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) v4) (node v3 v3))))) (node v0 (node (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v3 (node v3 (node (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) v4) (node v3 v3))))) (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v3 (node v3 (node (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) v4) (node v3 v3)))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref18 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v3 (node v3 (node (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) v4) (node v3 v3))))) (node (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v3 (node v3 (node (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) v4) (node v3 v3))))) (node v0 (node (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v3 (node v3 (node (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) v4) (node v3 v3))))) (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v3 (node v3 (node (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) v4) (node v3 v3)))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := (e3.1).symm
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := e5.1
  subst e6
  have e7 := Tr.node.inj e5.2
  have e8 := Tr.node.inj e7.1
  exact absurd (congrArg sz e8.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref19 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v3 (node v3 (node (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) v4) (node v3 v3))))) (node (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v3 (node v3 (node (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) v4) (node v3 v3))))) (node v0 (node (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v3 (node v3 (node (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) v4) (node v3 v3))))) (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v3 (node v3 (node (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) v4) (node v3 v3)))))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := (e3.1).symm
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := e5.1
  subst e6
  have e7 := Tr.node.inj e5.2
  have e8 := Tr.node.inj e7.1
  exact absurd (congrArg sz e8.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref20 (v0 v1 v2 v3 v4 : Tr) : ¬ c5 (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v3 (node v3 (node (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) v4) (node v3 v3))))) (node (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v3 (node v3 (node (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) v4) (node v3 v3))))) (node v0 (node (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v3 (node v3 (node (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) v4) (node v3 v3))))) (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v3 (node v3 (node (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) v4) (node v3 v3)))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := (e3.1).symm
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := e5.1
  subst e6
  have e7 := Tr.node.inj e5.2
  have e8 := Tr.node.inj e7.1
  exact absurd (congrArg sz e8.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref21 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 v0 (node (node (node v1 (node v0 (node v0 (node (node v1 v2) (node v0 v0))))) (node v3 (node v3 (node (node (node v1 (node v0 (node v0 (node (node v1 v2) (node v0 v0))))) v4) (node v3 v3))))) (node (node (node v1 (node v0 (node v0 (node (node v1 v2) (node v0 v0))))) (node v3 (node v3 (node (node (node v1 (node v0 (node v0 (node (node v1 v2) (node v0 v0))))) v4) (node v3 v3))))) (node v1 (node (node (node v1 (node v0 (node v0 (node (node v1 v2) (node v0 v0))))) (node v3 (node v3 (node (node (node v1 (node v0 (node v0 (node (node v1 v2) (node v0 v0))))) v4) (node v3 v3))))) (node (node v1 (node v0 (node v0 (node (node v1 v2) (node v0 v0))))) (node v3 (node v3 (node (node (node v1 (node v0 (node v0 (node (node v1 v2) (node v0 v0))))) v4) (node v3 v3))))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.l _ _)))))

theorem ref22 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 v0 (node (node (node v1 (node v0 (node v0 (node (node v1 v2) (node v0 v0))))) (node v3 (node v3 (node (node (node v1 (node v0 (node v0 (node (node v1 v2) (node v0 v0))))) v4) (node v3 v3))))) (node (node (node v1 (node v0 (node v0 (node (node v1 v2) (node v0 v0))))) (node v3 (node v3 (node (node (node v1 (node v0 (node v0 (node (node v1 v2) (node v0 v0))))) v4) (node v3 v3))))) (node v1 (node (node (node v1 (node v0 (node v0 (node (node v1 v2) (node v0 v0))))) (node v3 (node v3 (node (node (node v1 (node v0 (node v0 (node (node v1 v2) (node v0 v0))))) v4) (node v3 v3))))) (node (node v1 (node v0 (node v0 (node (node v1 v2) (node v0 v0))))) (node v3 (node v3 (node (node (node v1 (node v0 (node v0 (node (node v1 v2) (node v0 v0))))) v4) (node v3 v3))))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.l _ _)))))

theorem ref23 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 v0 (node (node (node v1 (node v0 (node v0 (node (node v1 v2) (node v0 v0))))) (node v3 (node v3 (node (node (node v1 (node v0 (node v0 (node (node v1 v2) (node v0 v0))))) v4) (node v3 v3))))) (node (node (node v1 (node v0 (node v0 (node (node v1 v2) (node v0 v0))))) (node v3 (node v3 (node (node (node v1 (node v0 (node v0 (node (node v1 v2) (node v0 v0))))) v4) (node v3 v3))))) (node v1 (node (node (node v1 (node v0 (node v0 (node (node v1 v2) (node v0 v0))))) (node v3 (node v3 (node (node (node v1 (node v0 (node v0 (node (node v1 v2) (node v0 v0))))) v4) (node v3 v3))))) (node (node v1 (node v0 (node v0 (node (node v1 v2) (node v0 v0))))) (node v3 (node v3 (node (node (node v1 (node v0 (node v0 (node (node v1 v2) (node v0 v0))))) v4) (node v3 v3))))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  exact absurd (congrArg sz e5.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.l _ _)))))

theorem ref24 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 v0 (node (node (node v1 (node v0 (node v0 (node (node v1 v2) (node v0 v0))))) (node v3 (node v3 (node (node (node v1 (node v0 (node v0 (node (node v1 v2) (node v0 v0))))) v4) (node v3 v3))))) (node (node (node v1 (node v0 (node v0 (node (node v1 v2) (node v0 v0))))) (node v3 (node v3 (node (node (node v1 (node v0 (node v0 (node (node v1 v2) (node v0 v0))))) v4) (node v3 v3))))) (node v1 (node (node (node v1 (node v0 (node v0 (node (node v1 v2) (node v0 v0))))) (node v3 (node v3 (node (node (node v1 (node v0 (node v0 (node (node v1 v2) (node v0 v0))))) v4) (node v3 v3))))) (node (node v1 (node v0 (node v0 (node (node v1 v2) (node v0 v0))))) (node v3 (node v3 (node (node (node v1 (node v0 (node v0 (node (node v1 v2) (node v0 v0))))) v4) (node v3 v3))))))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref25 (v0 v1 v2 v3 v4 : Tr) : ¬ c5 v0 (node (node (node v1 (node v0 (node v0 (node (node v1 v2) (node v0 v0))))) (node v3 (node v3 (node (node (node v1 (node v0 (node v0 (node (node v1 v2) (node v0 v0))))) v4) (node v3 v3))))) (node (node (node v1 (node v0 (node v0 (node (node v1 v2) (node v0 v0))))) (node v3 (node v3 (node (node (node v1 (node v0 (node v0 (node (node v1 v2) (node v0 v0))))) v4) (node v3 v3))))) (node v1 (node (node (node v1 (node v0 (node v0 (node (node v1 v2) (node v0 v0))))) (node v3 (node v3 (node (node (node v1 (node v0 (node v0 (node (node v1 v2) (node v0 v0))))) v4) (node v3 v3))))) (node (node v1 (node v0 (node v0 (node (node v1 v2) (node v0 v0))))) (node v3 (node v3 (node (node (node v1 (node v0 (node v0 (node (node v1 v2) (node v0 v0))))) v4) (node v3 v3))))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c5_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref26 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v3 (node v3 (node (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) v4) (node v3 v3))))) (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v3 (node v3 (node (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) v4) (node v3 v3))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref27 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v3 (node v3 (node (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) v4) (node v3 v3))))) (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v3 (node v3 (node (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) v4) (node v3 v3))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref28 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v3 (node v3 (node (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) v4) (node v3 v3))))) (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v3 (node v3 (node (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) v4) (node v3 v3))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := (e3.1).symm
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := e5.1
  subst e6
  have e7 := Tr.node.inj e5.2
  have e8 := Tr.node.inj e7.1
  exact absurd (congrArg sz e8.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref29 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v3 (node v3 (node (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) v4) (node v3 v3))))) (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v3 (node v3 (node (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) v4) (node v3 v3))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := (e3.1).symm
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := e5.1
  subst e6
  have e7 := Tr.node.inj e5.2
  have e8 := Tr.node.inj e7.1
  exact absurd (congrArg sz e8.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref30 (v0 v1 v2 v3 v4 : Tr) : ¬ c5 (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v3 (node v3 (node (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) v4) (node v3 v3))))) (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v3 (node v3 (node (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) v4) (node v3 v3))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := (e3.1).symm
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := e5.1
  subst e6
  have e7 := Tr.node.inj e5.2
  have e8 := Tr.node.inj e7.1
  exact absurd (congrArg sz e8.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref31 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 v0 (node (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v3 (node v3 (node (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) v4) (node v3 v3))))) (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v3 (node v3 (node (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) v4) (node v3 v3)))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref32 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 v0 (node (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v3 (node v3 (node (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) v4) (node v3 v3))))) (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v3 (node v3 (node (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) v4) (node v3 v3)))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref33 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 v0 (node (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v3 (node v3 (node (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) v4) (node v3 v3))))) (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v3 (node v3 (node (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) v4) (node v3 v3)))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  exact absurd (congrArg sz e5.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref34 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 v0 (node (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v3 (node v3 (node (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) v4) (node v3 v3))))) (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v3 (node v3 (node (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) v4) (node v3 v3)))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref35 (v0 v1 v2 v3 v4 : Tr) : ¬ c5 v0 (node (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v3 (node v3 (node (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) v4) (node v3 v3))))) (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v3 (node v3 (node (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) v4) (node v3 v3)))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c5_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref36 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v3 (node v3 (node (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) v4) (node v3 v3))))) (node v0 (node (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v3 (node v3 (node (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) v4) (node v3 v3))))) (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v3 (node v3 (node (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) v4) (node v3 v3))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.2
  have e6 := Tr.node.inj e5.1
  exact absurd (congrArg sz e6.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref37 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v3 (node v3 (node (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) v4) (node v3 v3))))) (node v0 (node (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v3 (node v3 (node (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) v4) (node v3 v3))))) (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v3 (node v3 (node (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) v4) (node v3 v3))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.2
  have e6 := Tr.node.inj e5.1
  exact absurd (congrArg sz e6.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref38 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v3 (node v3 (node (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) v4) (node v3 v3))))) (node v0 (node (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v3 (node v3 (node (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) v4) (node v3 v3))))) (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v3 (node v3 (node (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) v4) (node v3 v3))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := (e3.1).symm
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := e5.1
  subst e6
  have e7 := Tr.node.inj e5.2
  have e8 := Tr.node.inj e7.1
  exact absurd (congrArg sz e8.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref39 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v3 (node v3 (node (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) v4) (node v3 v3))))) (node v0 (node (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v3 (node v3 (node (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) v4) (node v3 v3))))) (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v3 (node v3 (node (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) v4) (node v3 v3))))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := (e3.1).symm
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := e5.1
  subst e6
  have e7 := Tr.node.inj e5.2
  have e8 := Tr.node.inj e7.1
  exact absurd (congrArg sz e8.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref40 (v0 v1 v2 v3 v4 : Tr) : ¬ c5 (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v3 (node v3 (node (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) v4) (node v3 v3))))) (node v0 (node (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v3 (node v3 (node (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) v4) (node v3 v3))))) (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v3 (node v3 (node (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) v4) (node v3 v3))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := (e3.1).symm
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := e5.1
  subst e6
  have e7 := Tr.node.inj e5.2
  have e8 := Tr.node.inj e7.1
  exact absurd (congrArg sz e8.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref41 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v3 (node v3 (node (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) v4) (node v3 v3))))) (node (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v3 (node v3 (node (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) v4) (node v3 v3))))) (node v0 (node (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v3 (node v3 (node (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) v4) (node v3 v3))))) (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v3 (node v3 (node (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) v4) (node v3 v3)))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref42 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v3 (node v3 (node (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) v4) (node v3 v3))))) (node (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v3 (node v3 (node (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) v4) (node v3 v3))))) (node v0 (node (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v3 (node v3 (node (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) v4) (node v3 v3))))) (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v3 (node v3 (node (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) v4) (node v3 v3)))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref43 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v3 (node v3 (node (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) v4) (node v3 v3))))) (node (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v3 (node v3 (node (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) v4) (node v3 v3))))) (node v0 (node (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v3 (node v3 (node (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) v4) (node v3 v3))))) (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v3 (node v3 (node (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) v4) (node v3 v3)))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := (e3.1).symm
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := e5.1
  subst e6
  have e7 := Tr.node.inj e5.2
  have e8 := Tr.node.inj e7.1
  exact absurd (congrArg sz e8.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref44 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v3 (node v3 (node (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) v4) (node v3 v3))))) (node (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v3 (node v3 (node (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) v4) (node v3 v3))))) (node v0 (node (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v3 (node v3 (node (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) v4) (node v3 v3))))) (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v3 (node v3 (node (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) v4) (node v3 v3)))))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := (e3.1).symm
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := e5.1
  subst e6
  have e7 := Tr.node.inj e5.2
  have e8 := Tr.node.inj e7.1
  exact absurd (congrArg sz e8.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref45 (v0 v1 v2 v3 v4 : Tr) : ¬ c5 (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v3 (node v3 (node (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) v4) (node v3 v3))))) (node (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v3 (node v3 (node (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) v4) (node v3 v3))))) (node v0 (node (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v3 (node v3 (node (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) v4) (node v3 v3))))) (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v3 (node v3 (node (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) v4) (node v3 v3)))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := (e3.1).symm
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := e5.1
  subst e6
  have e7 := Tr.node.inj e5.2
  have e8 := Tr.node.inj e7.1
  exact absurd (congrArg sz e8.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref46 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 v0 (node (node (node v1 (node v0 (node v0 (node v2 (node v0 v0))))) (node v3 (node v3 (node (node (node v1 (node v0 (node v0 (node v2 (node v0 v0))))) v4) (node v3 v3))))) (node (node (node v1 (node v0 (node v0 (node v2 (node v0 v0))))) (node v3 (node v3 (node (node (node v1 (node v0 (node v0 (node v2 (node v0 v0))))) v4) (node v3 v3))))) (node v1 (node (node (node v1 (node v0 (node v0 (node v2 (node v0 v0))))) (node v3 (node v3 (node (node (node v1 (node v0 (node v0 (node v2 (node v0 v0))))) v4) (node v3 v3))))) (node (node v1 (node v0 (node v0 (node v2 (node v0 v0))))) (node v3 (node v3 (node (node (node v1 (node v0 (node v0 (node v2 (node v0 v0))))) v4) (node v3 v3))))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.l _ _)))))

theorem ref47 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 v0 (node (node (node v1 (node v0 (node v0 (node v2 (node v0 v0))))) (node v3 (node v3 (node (node (node v1 (node v0 (node v0 (node v2 (node v0 v0))))) v4) (node v3 v3))))) (node (node (node v1 (node v0 (node v0 (node v2 (node v0 v0))))) (node v3 (node v3 (node (node (node v1 (node v0 (node v0 (node v2 (node v0 v0))))) v4) (node v3 v3))))) (node v1 (node (node (node v1 (node v0 (node v0 (node v2 (node v0 v0))))) (node v3 (node v3 (node (node (node v1 (node v0 (node v0 (node v2 (node v0 v0))))) v4) (node v3 v3))))) (node (node v1 (node v0 (node v0 (node v2 (node v0 v0))))) (node v3 (node v3 (node (node (node v1 (node v0 (node v0 (node v2 (node v0 v0))))) v4) (node v3 v3))))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.l _ _)))))

theorem ref48 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 v0 (node (node (node v1 (node v0 (node v0 (node v2 (node v0 v0))))) (node v3 (node v3 (node (node (node v1 (node v0 (node v0 (node v2 (node v0 v0))))) v4) (node v3 v3))))) (node (node (node v1 (node v0 (node v0 (node v2 (node v0 v0))))) (node v3 (node v3 (node (node (node v1 (node v0 (node v0 (node v2 (node v0 v0))))) v4) (node v3 v3))))) (node v1 (node (node (node v1 (node v0 (node v0 (node v2 (node v0 v0))))) (node v3 (node v3 (node (node (node v1 (node v0 (node v0 (node v2 (node v0 v0))))) v4) (node v3 v3))))) (node (node v1 (node v0 (node v0 (node v2 (node v0 v0))))) (node v3 (node v3 (node (node (node v1 (node v0 (node v0 (node v2 (node v0 v0))))) v4) (node v3 v3))))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  exact absurd (congrArg sz e5.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.l _ _)))))

theorem ref49 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 v0 (node (node (node v1 (node v0 (node v0 (node v2 (node v0 v0))))) (node v3 (node v3 (node (node (node v1 (node v0 (node v0 (node v2 (node v0 v0))))) v4) (node v3 v3))))) (node (node (node v1 (node v0 (node v0 (node v2 (node v0 v0))))) (node v3 (node v3 (node (node (node v1 (node v0 (node v0 (node v2 (node v0 v0))))) v4) (node v3 v3))))) (node v1 (node (node (node v1 (node v0 (node v0 (node v2 (node v0 v0))))) (node v3 (node v3 (node (node (node v1 (node v0 (node v0 (node v2 (node v0 v0))))) v4) (node v3 v3))))) (node (node v1 (node v0 (node v0 (node v2 (node v0 v0))))) (node v3 (node v3 (node (node (node v1 (node v0 (node v0 (node v2 (node v0 v0))))) v4) (node v3 v3))))))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref50 (v0 v1 v2 v3 v4 : Tr) : ¬ c5 v0 (node (node (node v1 (node v0 (node v0 (node v2 (node v0 v0))))) (node v3 (node v3 (node (node (node v1 (node v0 (node v0 (node v2 (node v0 v0))))) v4) (node v3 v3))))) (node (node (node v1 (node v0 (node v0 (node v2 (node v0 v0))))) (node v3 (node v3 (node (node (node v1 (node v0 (node v0 (node v2 (node v0 v0))))) v4) (node v3 v3))))) (node v1 (node (node (node v1 (node v0 (node v0 (node v2 (node v0 v0))))) (node v3 (node v3 (node (node (node v1 (node v0 (node v0 (node v2 (node v0 v0))))) v4) (node v3 v3))))) (node (node v1 (node v0 (node v0 (node v2 (node v0 v0))))) (node v3 (node v3 (node (node (node v1 (node v0 (node v0 (node v2 (node v0 v0))))) v4) (node v3 v3))))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c5_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref51 (v0 v1 v2 v3 : Tr) (hv : NF (node v1 (node v2 (node v2 (node (node v1 v3) (node v2 v2)))))) : ¬ c3 v0 v1 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := (eb).symm
  subst e2
  exact nf_c5 (nf_r (nf_l hv)) (c5_intro p1501 p1502 (node p1501 (node p1501 (node p1502 (node p1501 p1501)))))

theorem ref52 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node v2 (node (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) v3) (node v2 v2))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node v2 (node (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) v3) (node v2 v2))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref53 (v0 v1 v2 v3 : Tr) : ¬ c2 (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node v2 (node (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) v3) (node v2 v2))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node v2 (node (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) v3) (node v2 v2))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref54 (v0 v1 v2 v3 : Tr) : ¬ c3 (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node v2 (node (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) v3) (node v2 v2))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node v2 (node (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) v3) (node v2 v2))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := (e3.1).symm
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := e5.1
  subst e6
  have e7 := Tr.node.inj e5.2
  have e8 := Tr.node.inj e7.1
  exact absurd (congrArg sz e8.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref55 (v0 v1 v2 v3 : Tr) : ¬ c4 (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node v2 (node (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) v3) (node v2 v2))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node v2 (node (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) v3) (node v2 v2))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := (e3.1).symm
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := e5.1
  subst e6
  have e7 := Tr.node.inj e5.2
  have e8 := Tr.node.inj e7.1
  exact absurd (congrArg sz e8.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref56 (v0 v1 v2 v3 : Tr) : ¬ c5 (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node v2 (node (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) v3) (node v2 v2))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node v2 (node (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) v3) (node v2 v2))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := (e3.1).symm
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := e5.1
  subst e6
  have e7 := Tr.node.inj e5.2
  have e8 := Tr.node.inj e7.1
  exact absurd (congrArg sz e8.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref57 (v0 v1 v2 v3 : Tr) : ¬ c1 v0 (node (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node v2 (node (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) v3) (node v2 v2))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node v2 (node (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) v3) (node v2 v2)))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref58 (v0 v1 v2 v3 : Tr) : ¬ c2 v0 (node (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node v2 (node (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) v3) (node v2 v2))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node v2 (node (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) v3) (node v2 v2)))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref59 (v0 v1 v2 v3 : Tr) : ¬ c3 v0 (node (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node v2 (node (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) v3) (node v2 v2))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node v2 (node (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) v3) (node v2 v2)))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  exact absurd (congrArg sz e5.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref60 (v0 v1 v2 v3 : Tr) : ¬ c4 v0 (node (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node v2 (node (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) v3) (node v2 v2))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node v2 (node (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) v3) (node v2 v2)))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref61 (v0 v1 v2 v3 : Tr) : ¬ c5 v0 (node (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node v2 (node (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) v3) (node v2 v2))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node v2 (node (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) v3) (node v2 v2)))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c5_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref62 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node v2 (node (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) v3) (node v2 v2))))) (node v0 (node (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node v2 (node (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) v3) (node v2 v2))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node v2 (node (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) v3) (node v2 v2))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.2
  have e6 := Tr.node.inj e5.1
  exact absurd (congrArg sz e6.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref63 (v0 v1 v2 v3 : Tr) : ¬ c2 (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node v2 (node (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) v3) (node v2 v2))))) (node v0 (node (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node v2 (node (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) v3) (node v2 v2))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node v2 (node (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) v3) (node v2 v2))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.2
  have e6 := Tr.node.inj e5.1
  exact absurd (congrArg sz e6.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref64 (v0 v1 v2 v3 : Tr) : ¬ c3 (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node v2 (node (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) v3) (node v2 v2))))) (node v0 (node (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node v2 (node (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) v3) (node v2 v2))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node v2 (node (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) v3) (node v2 v2))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := (e3.1).symm
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := e5.1
  subst e6
  have e7 := Tr.node.inj e5.2
  have e8 := Tr.node.inj e7.1
  exact absurd (congrArg sz e8.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref65 (v0 v1 v2 v3 : Tr) : ¬ c4 (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node v2 (node (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) v3) (node v2 v2))))) (node v0 (node (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node v2 (node (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) v3) (node v2 v2))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node v2 (node (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) v3) (node v2 v2))))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := (e3.1).symm
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := e5.1
  subst e6
  have e7 := Tr.node.inj e5.2
  have e8 := Tr.node.inj e7.1
  exact absurd (congrArg sz e8.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref66 (v0 v1 v2 v3 : Tr) : ¬ c5 (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node v2 (node (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) v3) (node v2 v2))))) (node v0 (node (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node v2 (node (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) v3) (node v2 v2))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node v2 (node (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) v3) (node v2 v2))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := (e3.1).symm
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := e5.1
  subst e6
  have e7 := Tr.node.inj e5.2
  have e8 := Tr.node.inj e7.1
  exact absurd (congrArg sz e8.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref67 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node v2 (node (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) v3) (node v2 v2))))) (node (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node v2 (node (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) v3) (node v2 v2))))) (node v0 (node (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node v2 (node (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) v3) (node v2 v2))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node v2 (node (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) v3) (node v2 v2)))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref68 (v0 v1 v2 v3 : Tr) : ¬ c2 (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node v2 (node (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) v3) (node v2 v2))))) (node (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node v2 (node (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) v3) (node v2 v2))))) (node v0 (node (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node v2 (node (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) v3) (node v2 v2))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node v2 (node (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) v3) (node v2 v2)))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref69 (v0 v1 v2 v3 : Tr) : ¬ c3 (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node v2 (node (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) v3) (node v2 v2))))) (node (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node v2 (node (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) v3) (node v2 v2))))) (node v0 (node (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node v2 (node (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) v3) (node v2 v2))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node v2 (node (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) v3) (node v2 v2)))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := (e3.1).symm
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := e5.1
  subst e6
  have e7 := Tr.node.inj e5.2
  have e8 := Tr.node.inj e7.1
  exact absurd (congrArg sz e8.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref70 (v0 v1 v2 v3 : Tr) : ¬ c4 (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node v2 (node (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) v3) (node v2 v2))))) (node (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node v2 (node (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) v3) (node v2 v2))))) (node v0 (node (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node v2 (node (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) v3) (node v2 v2))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node v2 (node (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) v3) (node v2 v2)))))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := (e3.1).symm
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := e5.1
  subst e6
  have e7 := Tr.node.inj e5.2
  have e8 := Tr.node.inj e7.1
  exact absurd (congrArg sz e8.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref71 (v0 v1 v2 v3 : Tr) : ¬ c5 (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node v2 (node (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) v3) (node v2 v2))))) (node (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node v2 (node (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) v3) (node v2 v2))))) (node v0 (node (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node v2 (node (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) v3) (node v2 v2))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node v2 (node (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) v3) (node v2 v2)))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := (e3.1).symm
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := e5.1
  subst e6
  have e7 := Tr.node.inj e5.2
  have e8 := Tr.node.inj e7.1
  exact absurd (congrArg sz e8.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref72 (v0 v1 v2 v3 : Tr) : ¬ c1 (node v0 (node v0 (node v1 (node v0 v0)))) (node (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node v2 (node (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) v3) (node v2 v2))))) (node (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node v2 (node (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) v3) (node v2 v2))))) (node v0 (node (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node v2 (node (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) v3) (node v2 v2))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node v2 (node (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) v3) (node v2 v2))))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  exact absurd (congrArg sz e5.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref73 (v0 v1 v2 v3 : Tr) : ¬ c2 (node v0 (node v0 (node v1 (node v0 v0)))) (node (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node v2 (node (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) v3) (node v2 v2))))) (node (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node v2 (node (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) v3) (node v2 v2))))) (node v0 (node (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node v2 (node (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) v3) (node v2 v2))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node v2 (node (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) v3) (node v2 v2))))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  exact absurd (congrArg sz e5.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref74 (v0 v1 v2 v3 : Tr) : ¬ c3 (node v0 (node v0 (node v1 (node v0 v0)))) (node (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node v2 (node (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) v3) (node v2 v2))))) (node (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node v2 (node (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) v3) (node v2 v2))))) (node v0 (node (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node v2 (node (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) v3) (node v2 v2))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node v2 (node (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) v3) (node v2 v2))))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.2
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj eb
  have e7 := e6.1
  subst e7
  have e8 := Tr.node.inj e6.2
  have e9 := Tr.node.inj e8.1
  exact absurd (congrArg sz e9.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref75 (v0 v1 v2 v3 : Tr) : ¬ c4 (node v0 (node v0 (node v1 (node v0 v0)))) (node (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node v2 (node (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) v3) (node v2 v2))))) (node (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node v2 (node (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) v3) (node v2 v2))))) (node v0 (node (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node v2 (node (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) v3) (node v2 v2))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node v2 (node (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) v3) (node v2 v2))))))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.2
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj eb
  exact absurd (congrArg sz e6.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref76 (v0 v1 v2 v3 : Tr) : ¬ c5 (node v0 (node v0 (node v1 (node v0 v0)))) (node (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node v2 (node (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) v3) (node v2 v2))))) (node (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node v2 (node (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) v3) (node v2 v2))))) (node v0 (node (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node v2 (node (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) v3) (node v2 v2))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node v2 (node (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) v3) (node v2 v2))))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.2
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj eb
  have e7 := e6.1
  subst e7
  have e8 := Tr.node.inj e6.2
  exact absurd (congrArg sz e8.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref77 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node v2 (node (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) v3) (node v2 v2))))) (node (node v0 (node v0 (node v1 (node v0 v0)))) (node (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node v2 (node (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) v3) (node v2 v2))))) (node (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node v2 (node (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) v3) (node v2 v2))))) (node v0 (node (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node v2 (node (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) v3) (node v2 v2))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node v2 (node (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) v3) (node v2 v2)))))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.2
  have e6 := Tr.node.inj e5.2
  exact absurd (congrArg sz e6.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref78 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node v0 (node v0 (node v1 (node v0 v0)))) (node (node (node v2 (node v0 (node v0 (node v1 (node v0 v0))))) (node v3 (node v3 (node (node (node v2 (node v0 (node v0 (node v1 (node v0 v0))))) v4) (node v3 v3))))) (node (node (node v2 (node v0 (node v0 (node v1 (node v0 v0))))) (node v3 (node v3 (node (node (node v2 (node v0 (node v0 (node v1 (node v0 v0))))) v4) (node v3 v3))))) (node v2 (node (node (node v2 (node v0 (node v0 (node v1 (node v0 v0))))) (node v3 (node v3 (node (node (node v2 (node v0 (node v0 (node v1 (node v0 v0))))) v4) (node v3 v3))))) (node (node v2 (node v0 (node v0 (node v1 (node v0 v0))))) (node v3 (node v3 (node (node (node v2 (node v0 (node v0 (node v1 (node v0 v0))))) v4) (node v3 v3))))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  exact absurd (congrArg sz e5.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref79 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node v0 (node v0 (node v1 (node v0 v0)))) (node (node (node v2 (node v0 (node v0 (node v1 (node v0 v0))))) (node v3 (node v3 (node (node (node v2 (node v0 (node v0 (node v1 (node v0 v0))))) v4) (node v3 v3))))) (node (node (node v2 (node v0 (node v0 (node v1 (node v0 v0))))) (node v3 (node v3 (node (node (node v2 (node v0 (node v0 (node v1 (node v0 v0))))) v4) (node v3 v3))))) (node v2 (node (node (node v2 (node v0 (node v0 (node v1 (node v0 v0))))) (node v3 (node v3 (node (node (node v2 (node v0 (node v0 (node v1 (node v0 v0))))) v4) (node v3 v3))))) (node (node v2 (node v0 (node v0 (node v1 (node v0 v0))))) (node v3 (node v3 (node (node (node v2 (node v0 (node v0 (node v1 (node v0 v0))))) v4) (node v3 v3))))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  exact absurd (congrArg sz e5.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref80 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node v0 (node v0 (node v1 (node v0 v0)))) (node (node (node v2 (node v0 (node v0 (node v1 (node v0 v0))))) (node v3 (node v3 (node (node (node v2 (node v0 (node v0 (node v1 (node v0 v0))))) v4) (node v3 v3))))) (node (node (node v2 (node v0 (node v0 (node v1 (node v0 v0))))) (node v3 (node v3 (node (node (node v2 (node v0 (node v0 (node v1 (node v0 v0))))) v4) (node v3 v3))))) (node v2 (node (node (node v2 (node v0 (node v0 (node v1 (node v0 v0))))) (node v3 (node v3 (node (node (node v2 (node v0 (node v0 (node v1 (node v0 v0))))) v4) (node v3 v3))))) (node (node v2 (node v0 (node v0 (node v1 (node v0 v0))))) (node v3 (node v3 (node (node (node v2 (node v0 (node v0 (node v1 (node v0 v0))))) v4) (node v3 v3))))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.2
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj eb
  have e7 := e6.1
  subst e7
  have e8 := Tr.node.inj e6.2
  have e9 := Tr.node.inj e8.1
  exact absurd (congrArg sz e9.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref81 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node v0 (node v0 (node v1 (node v0 v0)))) (node (node (node v2 (node v0 (node v0 (node v1 (node v0 v0))))) (node v3 (node v3 (node (node (node v2 (node v0 (node v0 (node v1 (node v0 v0))))) v4) (node v3 v3))))) (node (node (node v2 (node v0 (node v0 (node v1 (node v0 v0))))) (node v3 (node v3 (node (node (node v2 (node v0 (node v0 (node v1 (node v0 v0))))) v4) (node v3 v3))))) (node v2 (node (node (node v2 (node v0 (node v0 (node v1 (node v0 v0))))) (node v3 (node v3 (node (node (node v2 (node v0 (node v0 (node v1 (node v0 v0))))) v4) (node v3 v3))))) (node (node v2 (node v0 (node v0 (node v1 (node v0 v0))))) (node v3 (node v3 (node (node (node v2 (node v0 (node v0 (node v1 (node v0 v0))))) v4) (node v3 v3))))))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.2
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj eb
  exact absurd (congrArg sz e6.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.l _ _)))))

theorem ref82 (v0 v1 v2 v3 v4 : Tr) : ¬ c5 (node v0 (node v0 (node v1 (node v0 v0)))) (node (node (node v2 (node v0 (node v0 (node v1 (node v0 v0))))) (node v3 (node v3 (node (node (node v2 (node v0 (node v0 (node v1 (node v0 v0))))) v4) (node v3 v3))))) (node (node (node v2 (node v0 (node v0 (node v1 (node v0 v0))))) (node v3 (node v3 (node (node (node v2 (node v0 (node v0 (node v1 (node v0 v0))))) v4) (node v3 v3))))) (node v2 (node (node (node v2 (node v0 (node v0 (node v1 (node v0 v0))))) (node v3 (node v3 (node (node (node v2 (node v0 (node v0 (node v1 (node v0 v0))))) v4) (node v3 v3))))) (node (node v2 (node v0 (node v0 (node v1 (node v0 v0))))) (node v3 (node v3 (node (node (node v2 (node v0 (node v0 (node v1 (node v0 v0))))) v4) (node v3 v3))))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.2
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj eb
  have e7 := e6.1
  subst e7
  have e8 := Tr.node.inj e6.2
  exact absurd (congrArg sz e8.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.l _ _)))))

theorem ref83 (v0 v1 v2 : Tr) : ¬ c1 (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref84 (v0 v1 v2 : Tr) : ¬ c2 (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref85 (v0 v1 v2 : Tr) : ¬ c3 (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := (e3.1).symm
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := e5.1
  subst e6
  have e7 := Tr.node.inj e5.2
  exact absurd (congrArg sz e7.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref86 (v0 v1 v2 : Tr) : ¬ c4 (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := (e3.1).symm
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := e5.1
  subst e6
  have e7 := Tr.node.inj e5.2
  exact absurd (congrArg sz e7.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref87 (v0 v1 v2 : Tr) : ¬ c5 (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := (e3.1).symm
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := e5.1
  subst e6
  have e7 := Tr.node.inj e5.2
  exact absurd (congrArg sz e7.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref88 (v0 v1 v2 v3 : Tr) : ¬ c1 (node v0 v1) (node (node v1 (node v2 (node v2 (node (node v1 v3) (node v2 v2))))) (node v1 (node v2 (node v2 (node (node v1 v3) (node v2 v2)))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.r _ _)))

theorem ref89 (v0 v1 v2 v3 : Tr) : ¬ c2 (node v0 v1) (node (node v1 (node v2 (node v2 (node (node v1 v3) (node v2 v2))))) (node v1 (node v2 (node v2 (node (node v1 v3) (node v2 v2)))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.r _ _)))

theorem ref90 (v0 v1 v2 v3 : Tr) : ¬ c3 (node v0 v1) (node (node v1 (node v2 (node v2 (node (node v1 v3) (node v2 v2))))) (node v1 (node v2 (node v2 (node (node v1 v3) (node v2 v2)))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := (e1.2).symm
  subst e3
  have e4 := Tr.node.inj eb
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := Tr.node.inj e6.1
  have e8 := Tr.node.inj e7.2
  have e9 := (e8.1).symm
  subst e9
  have e10 := Tr.node.inj e8.2
  exact absurd (congrArg sz e10.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref91 (v0 v1 v2 v3 : Tr) : ¬ c4 (node v0 v1) (node (node v1 (node v2 (node v2 (node (node v1 v3) (node v2 v2))))) (node v1 (node v2 (node v2 (node (node v1 v3) (node v2 v2)))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := (e1.2).symm
  subst e3
  have e4 := Tr.node.inj eb
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref92 (v0 v1 v2 v3 : Tr) : ¬ c5 (node v0 v1) (node (node v1 (node v2 (node v2 (node (node v1 v3) (node v2 v2))))) (node v1 (node v2 (node v2 (node (node v1 v3) (node v2 v2)))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := (e1.2).symm
  subst e3
  have e4 := Tr.node.inj eb
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  exact absurd (congrArg sz e6.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref93 (v0 v1 v2 v3 : Tr) : ¬ c1 (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node (node v3 v0) (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.2
  exact absurd (congrArg sz e5.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref94 (v0 v1 v2 v3 : Tr) : ¬ c2 (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node (node v3 v0) (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.2
  exact absurd (congrArg sz e5.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref95 (v0 v1 v2 v3 : Tr) : ¬ c3 (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node (node v3 v0) (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := (e3.1).symm
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := e5.1
  subst e6
  have e7 := Tr.node.inj e5.2
  exact absurd (congrArg sz e7.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref96 (v0 v1 v2 v3 : Tr) : ¬ c4 (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node (node v3 v0) (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := (e3.1).symm
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := e5.1
  subst e6
  have e7 := Tr.node.inj e5.2
  exact absurd (congrArg sz e7.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref97 (v0 v1 v2 v3 : Tr) : ¬ c5 (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node (node v3 v0) (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := (e3.1).symm
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := e5.1
  subst e6
  have e7 := Tr.node.inj e5.2
  exact absurd (congrArg sz e7.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref98 (v0 v1 v2 v3 : Tr) : ¬ c1 (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node (node v3 v0) (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1)))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := (e5.1).symm
  subst e6
  exact absurd (congrArg sz e5.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref99 (v0 v1 v2 v3 : Tr) : ¬ c2 (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node (node v3 v0) (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1)))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := (e5.1).symm
  subst e6
  exact absurd (congrArg sz e5.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref100 (v0 v1 v2 v3 : Tr) : ¬ c3 (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node (node v3 v0) (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1)))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := (e3.1).symm
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := e5.1
  subst e6
  have e7 := Tr.node.inj e5.2
  exact absurd (congrArg sz e7.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref101 (v0 v1 v2 v3 : Tr) : ¬ c4 (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node (node v3 v0) (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1)))))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := (e3.1).symm
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := e5.1
  subst e6
  have e7 := Tr.node.inj e5.2
  exact absurd (congrArg sz e7.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref102 (v0 v1 v2 v3 : Tr) : ¬ c5 (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node (node v3 v0) (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1)))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := (e3.1).symm
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := e5.1
  subst e6
  have e7 := Tr.node.inj e5.2
  exact absurd (congrArg sz e7.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref103 (v0 v1 v2 v3 : Tr) : ¬ c1 v0 (node (node v1 (node v2 (node v2 (node (node v1 v3) (node v2 v2))))) (node (node v1 (node v2 (node v2 (node (node v1 v3) (node v2 v2))))) (node (node v0 v1) (node (node v1 (node v2 (node v2 (node (node v1 v3) (node v2 v2))))) (node v1 (node v2 (node v2 (node (node v1 v3) (node v2 v2))))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := Tr.node.inj e6.1
  exact absurd (congrArg sz e7.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref104 (v0 v1 v2 v3 : Tr) : ¬ c2 v0 (node (node v1 (node v2 (node v2 (node (node v1 v3) (node v2 v2))))) (node (node v1 (node v2 (node v2 (node (node v1 v3) (node v2 v2))))) (node (node v0 v1) (node (node v1 (node v2 (node v2 (node (node v1 v3) (node v2 v2))))) (node v1 (node v2 (node v2 (node (node v1 v3) (node v2 v2))))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := Tr.node.inj e6.1
  exact absurd (congrArg sz e7.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref105 (v0 v1 v2 v3 : Tr) : ¬ c3 v0 (node (node v1 (node v2 (node v2 (node (node v1 v3) (node v2 v2))))) (node (node v1 (node v2 (node v2 (node (node v1 v3) (node v2 v2))))) (node (node v0 v1) (node (node v1 (node v2 (node v2 (node (node v1 v3) (node v2 v2))))) (node v1 (node v2 (node v2 (node (node v1 v3) (node v2 v2))))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  have e7 := Tr.node.inj e5.2
  have e8 := (e7.1).symm
  subst e8
  have e9 := Tr.node.inj e7.2
  have e10 := e9.1
  subst e10
  have e11 := Tr.node.inj e9.2
  exact absurd (congrArg sz e11.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref106 (v0 v1 v2 v3 : Tr) : ¬ c4 v0 (node (node v1 (node v2 (node v2 (node (node v1 v3) (node v2 v2))))) (node (node v1 (node v2 (node v2 (node (node v1 v3) (node v2 v2))))) (node (node v0 v1) (node (node v1 (node v2 (node v2 (node (node v1 v3) (node v2 v2))))) (node v1 (node v2 (node v2 (node (node v1 v3) (node v2 v2))))))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.2
  have e6 := Tr.node.inj e5.1
  exact absurd (congrArg sz e6.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref107 (v0 v1 v2 v3 : Tr) : ¬ c5 v0 (node (node v1 (node v2 (node v2 (node (node v1 v3) (node v2 v2))))) (node (node v1 (node v2 (node v2 (node (node v1 v3) (node v2 v2))))) (node (node v0 v1) (node (node v1 (node v2 (node v2 (node (node v1 v3) (node v2 v2))))) (node v1 (node v2 (node v2 (node (node v1 v3) (node v2 v2))))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c5_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := Tr.node.inj e6.1
  exact absurd (congrArg sz e7.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref108 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v3 (node v3 (node v4 (node v3 v3))))) (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v3 (node v3 (node v4 (node v3 v3))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref109 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v3 (node v3 (node v4 (node v3 v3))))) (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v3 (node v3 (node v4 (node v3 v3))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref110 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v3 (node v3 (node v4 (node v3 v3))))) (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v3 (node v3 (node v4 (node v3 v3))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := (e3.1).symm
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := e5.1
  subst e6
  have e7 := Tr.node.inj e5.2
  have e8 := (e7.1).symm
  subst e8
  have e9 := Tr.node.inj e7.2
  exact absurd (congrArg sz e9.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref111 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v3 (node v3 (node v4 (node v3 v3))))) (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v3 (node v3 (node v4 (node v3 v3))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := (e3.1).symm
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := e5.1
  subst e6
  have e7 := Tr.node.inj e5.2
  have e8 := (e7.1).symm
  subst e8
  have e9 := Tr.node.inj e7.2
  exact absurd (congrArg sz e9.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref112 (v0 v1 v2 v3 v4 : Tr) : ¬ c5 (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v3 (node v3 (node v4 (node v3 v3))))) (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v3 (node v3 (node v4 (node v3 v3))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := (e3.1).symm
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := e5.1
  subst e6
  have e7 := Tr.node.inj e5.2
  have e8 := (e7.1).symm
  subst e8
  have e9 := Tr.node.inj e7.2
  exact absurd (congrArg sz e9.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref113 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 v0 (node (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v3 (node v3 (node v4 (node v3 v3))))) (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v3 (node v3 (node v4 (node v3 v3)))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref114 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 v0 (node (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v3 (node v3 (node v4 (node v3 v3))))) (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v3 (node v3 (node v4 (node v3 v3)))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref115 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 v0 (node (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v3 (node v3 (node v4 (node v3 v3))))) (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v3 (node v3 (node v4 (node v3 v3)))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  exact absurd (congrArg sz e5.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref116 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 v0 (node (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v3 (node v3 (node v4 (node v3 v3))))) (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v3 (node v3 (node v4 (node v3 v3)))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref117 (v0 v1 v2 v3 v4 : Tr) : ¬ c5 v0 (node (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v3 (node v3 (node v4 (node v3 v3))))) (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v3 (node v3 (node v4 (node v3 v3)))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c5_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref118 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v3 (node v3 (node v4 (node v3 v3))))) (node v0 (node (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v3 (node v3 (node v4 (node v3 v3))))) (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v3 (node v3 (node v4 (node v3 v3))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.2
  have e6 := Tr.node.inj e5.1
  exact absurd (congrArg sz e6.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref119 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v3 (node v3 (node v4 (node v3 v3))))) (node v0 (node (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v3 (node v3 (node v4 (node v3 v3))))) (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v3 (node v3 (node v4 (node v3 v3))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.2
  have e6 := Tr.node.inj e5.1
  exact absurd (congrArg sz e6.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref120 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v3 (node v3 (node v4 (node v3 v3))))) (node v0 (node (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v3 (node v3 (node v4 (node v3 v3))))) (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v3 (node v3 (node v4 (node v3 v3))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := (e3.1).symm
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := e5.1
  subst e6
  have e7 := Tr.node.inj e5.2
  have e8 := (e7.1).symm
  subst e8
  have e9 := Tr.node.inj e7.2
  exact absurd (congrArg sz e9.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref121 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v3 (node v3 (node v4 (node v3 v3))))) (node v0 (node (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v3 (node v3 (node v4 (node v3 v3))))) (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v3 (node v3 (node v4 (node v3 v3))))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := (e3.1).symm
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := e5.1
  subst e6
  have e7 := Tr.node.inj e5.2
  have e8 := (e7.1).symm
  subst e8
  have e9 := Tr.node.inj e7.2
  exact absurd (congrArg sz e9.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref122 (v0 v1 v2 v3 v4 : Tr) : ¬ c5 (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v3 (node v3 (node v4 (node v3 v3))))) (node v0 (node (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v3 (node v3 (node v4 (node v3 v3))))) (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v3 (node v3 (node v4 (node v3 v3))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := (e3.1).symm
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := e5.1
  subst e6
  have e7 := Tr.node.inj e5.2
  have e8 := (e7.1).symm
  subst e8
  have e9 := Tr.node.inj e7.2
  exact absurd (congrArg sz e9.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref123 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v3 (node v3 (node v4 (node v3 v3))))) (node (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v3 (node v3 (node v4 (node v3 v3))))) (node v0 (node (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v3 (node v3 (node v4 (node v3 v3))))) (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v3 (node v3 (node v4 (node v3 v3)))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref124 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v3 (node v3 (node v4 (node v3 v3))))) (node (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v3 (node v3 (node v4 (node v3 v3))))) (node v0 (node (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v3 (node v3 (node v4 (node v3 v3))))) (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v3 (node v3 (node v4 (node v3 v3)))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref125 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v3 (node v3 (node v4 (node v3 v3))))) (node (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v3 (node v3 (node v4 (node v3 v3))))) (node v0 (node (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v3 (node v3 (node v4 (node v3 v3))))) (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v3 (node v3 (node v4 (node v3 v3)))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := (e3.1).symm
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := e5.1
  subst e6
  have e7 := Tr.node.inj e5.2
  have e8 := (e7.1).symm
  subst e8
  have e9 := Tr.node.inj e7.2
  exact absurd (congrArg sz e9.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref126 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v3 (node v3 (node v4 (node v3 v3))))) (node (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v3 (node v3 (node v4 (node v3 v3))))) (node v0 (node (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v3 (node v3 (node v4 (node v3 v3))))) (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v3 (node v3 (node v4 (node v3 v3)))))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := (e3.1).symm
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := e5.1
  subst e6
  have e7 := Tr.node.inj e5.2
  have e8 := (e7.1).symm
  subst e8
  have e9 := Tr.node.inj e7.2
  exact absurd (congrArg sz e9.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref127 (v0 v1 v2 v3 v4 : Tr) : ¬ c5 (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v3 (node v3 (node v4 (node v3 v3))))) (node (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v3 (node v3 (node v4 (node v3 v3))))) (node v0 (node (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v3 (node v3 (node v4 (node v3 v3))))) (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v3 (node v3 (node v4 (node v3 v3)))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := (e3.1).symm
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := e5.1
  subst e6
  have e7 := Tr.node.inj e5.2
  have e8 := (e7.1).symm
  subst e8
  have e9 := Tr.node.inj e7.2
  exact absurd (congrArg sz e9.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref128 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 v0 (node (node (node v1 (node v0 (node v0 (node (node v1 v2) (node v0 v0))))) (node v3 (node v3 (node v4 (node v3 v3))))) (node (node (node v1 (node v0 (node v0 (node (node v1 v2) (node v0 v0))))) (node v3 (node v3 (node v4 (node v3 v3))))) (node v1 (node (node (node v1 (node v0 (node v0 (node (node v1 v2) (node v0 v0))))) (node v3 (node v3 (node v4 (node v3 v3))))) (node (node v1 (node v0 (node v0 (node (node v1 v2) (node v0 v0))))) (node v3 (node v3 (node v4 (node v3 v3))))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.l _ _)))))

theorem ref129 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 v0 (node (node (node v1 (node v0 (node v0 (node (node v1 v2) (node v0 v0))))) (node v3 (node v3 (node v4 (node v3 v3))))) (node (node (node v1 (node v0 (node v0 (node (node v1 v2) (node v0 v0))))) (node v3 (node v3 (node v4 (node v3 v3))))) (node v1 (node (node (node v1 (node v0 (node v0 (node (node v1 v2) (node v0 v0))))) (node v3 (node v3 (node v4 (node v3 v3))))) (node (node v1 (node v0 (node v0 (node (node v1 v2) (node v0 v0))))) (node v3 (node v3 (node v4 (node v3 v3))))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.l _ _)))))

theorem ref130 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 v0 (node (node (node v1 (node v0 (node v0 (node (node v1 v2) (node v0 v0))))) (node v3 (node v3 (node v4 (node v3 v3))))) (node (node (node v1 (node v0 (node v0 (node (node v1 v2) (node v0 v0))))) (node v3 (node v3 (node v4 (node v3 v3))))) (node v1 (node (node (node v1 (node v0 (node v0 (node (node v1 v2) (node v0 v0))))) (node v3 (node v3 (node v4 (node v3 v3))))) (node (node v1 (node v0 (node v0 (node (node v1 v2) (node v0 v0))))) (node v3 (node v3 (node v4 (node v3 v3))))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  exact absurd (congrArg sz e5.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.l _ _)))))

theorem ref131 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 v0 (node (node (node v1 (node v0 (node v0 (node (node v1 v2) (node v0 v0))))) (node v3 (node v3 (node v4 (node v3 v3))))) (node (node (node v1 (node v0 (node v0 (node (node v1 v2) (node v0 v0))))) (node v3 (node v3 (node v4 (node v3 v3))))) (node v1 (node (node (node v1 (node v0 (node v0 (node (node v1 v2) (node v0 v0))))) (node v3 (node v3 (node v4 (node v3 v3))))) (node (node v1 (node v0 (node v0 (node (node v1 v2) (node v0 v0))))) (node v3 (node v3 (node v4 (node v3 v3))))))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref132 (v0 v1 v2 v3 v4 : Tr) : ¬ c5 v0 (node (node (node v1 (node v0 (node v0 (node (node v1 v2) (node v0 v0))))) (node v3 (node v3 (node v4 (node v3 v3))))) (node (node (node v1 (node v0 (node v0 (node (node v1 v2) (node v0 v0))))) (node v3 (node v3 (node v4 (node v3 v3))))) (node v1 (node (node (node v1 (node v0 (node v0 (node (node v1 v2) (node v0 v0))))) (node v3 (node v3 (node v4 (node v3 v3))))) (node (node v1 (node v0 (node v0 (node (node v1 v2) (node v0 v0))))) (node v3 (node v3 (node v4 (node v3 v3))))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c5_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref133 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v3 (node v3 (node v4 (node v3 v3))))) (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v3 (node v3 (node v4 (node v3 v3))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref134 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v3 (node v3 (node v4 (node v3 v3))))) (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v3 (node v3 (node v4 (node v3 v3))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref135 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v3 (node v3 (node v4 (node v3 v3))))) (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v3 (node v3 (node v4 (node v3 v3))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := (e3.1).symm
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := e5.1
  subst e6
  have e7 := Tr.node.inj e5.2
  have e8 := (e7.1).symm
  subst e8
  have e9 := Tr.node.inj e7.2
  exact absurd (congrArg sz e9.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref136 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v3 (node v3 (node v4 (node v3 v3))))) (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v3 (node v3 (node v4 (node v3 v3))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := (e3.1).symm
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := e5.1
  subst e6
  have e7 := Tr.node.inj e5.2
  have e8 := (e7.1).symm
  subst e8
  have e9 := Tr.node.inj e7.2
  exact absurd (congrArg sz e9.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref137 (v0 v1 v2 v3 v4 : Tr) : ¬ c5 (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v3 (node v3 (node v4 (node v3 v3))))) (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v3 (node v3 (node v4 (node v3 v3))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := (e3.1).symm
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := e5.1
  subst e6
  have e7 := Tr.node.inj e5.2
  have e8 := (e7.1).symm
  subst e8
  have e9 := Tr.node.inj e7.2
  exact absurd (congrArg sz e9.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref138 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 v0 (node (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v3 (node v3 (node v4 (node v3 v3))))) (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v3 (node v3 (node v4 (node v3 v3)))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref139 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 v0 (node (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v3 (node v3 (node v4 (node v3 v3))))) (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v3 (node v3 (node v4 (node v3 v3)))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref140 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 v0 (node (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v3 (node v3 (node v4 (node v3 v3))))) (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v3 (node v3 (node v4 (node v3 v3)))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  exact absurd (congrArg sz e5.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref141 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 v0 (node (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v3 (node v3 (node v4 (node v3 v3))))) (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v3 (node v3 (node v4 (node v3 v3)))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref142 (v0 v1 v2 v3 v4 : Tr) : ¬ c5 v0 (node (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v3 (node v3 (node v4 (node v3 v3))))) (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v3 (node v3 (node v4 (node v3 v3)))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c5_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref143 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v3 (node v3 (node v4 (node v3 v3))))) (node v0 (node (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v3 (node v3 (node v4 (node v3 v3))))) (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v3 (node v3 (node v4 (node v3 v3))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.2
  have e6 := Tr.node.inj e5.1
  exact absurd (congrArg sz e6.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref144 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v3 (node v3 (node v4 (node v3 v3))))) (node v0 (node (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v3 (node v3 (node v4 (node v3 v3))))) (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v3 (node v3 (node v4 (node v3 v3))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.2
  have e6 := Tr.node.inj e5.1
  exact absurd (congrArg sz e6.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref145 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v3 (node v3 (node v4 (node v3 v3))))) (node v0 (node (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v3 (node v3 (node v4 (node v3 v3))))) (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v3 (node v3 (node v4 (node v3 v3))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := (e3.1).symm
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := e5.1
  subst e6
  have e7 := Tr.node.inj e5.2
  have e8 := (e7.1).symm
  subst e8
  have e9 := Tr.node.inj e7.2
  exact absurd (congrArg sz e9.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref146 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v3 (node v3 (node v4 (node v3 v3))))) (node v0 (node (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v3 (node v3 (node v4 (node v3 v3))))) (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v3 (node v3 (node v4 (node v3 v3))))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := (e3.1).symm
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := e5.1
  subst e6
  have e7 := Tr.node.inj e5.2
  have e8 := (e7.1).symm
  subst e8
  have e9 := Tr.node.inj e7.2
  exact absurd (congrArg sz e9.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref147 (v0 v1 v2 v3 v4 : Tr) : ¬ c5 (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v3 (node v3 (node v4 (node v3 v3))))) (node v0 (node (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v3 (node v3 (node v4 (node v3 v3))))) (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v3 (node v3 (node v4 (node v3 v3))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := (e3.1).symm
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := e5.1
  subst e6
  have e7 := Tr.node.inj e5.2
  have e8 := (e7.1).symm
  subst e8
  have e9 := Tr.node.inj e7.2
  exact absurd (congrArg sz e9.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref148 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v3 (node v3 (node v4 (node v3 v3))))) (node (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v3 (node v3 (node v4 (node v3 v3))))) (node v0 (node (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v3 (node v3 (node v4 (node v3 v3))))) (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v3 (node v3 (node v4 (node v3 v3)))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref149 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v3 (node v3 (node v4 (node v3 v3))))) (node (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v3 (node v3 (node v4 (node v3 v3))))) (node v0 (node (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v3 (node v3 (node v4 (node v3 v3))))) (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v3 (node v3 (node v4 (node v3 v3)))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref150 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v3 (node v3 (node v4 (node v3 v3))))) (node (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v3 (node v3 (node v4 (node v3 v3))))) (node v0 (node (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v3 (node v3 (node v4 (node v3 v3))))) (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v3 (node v3 (node v4 (node v3 v3)))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := (e3.1).symm
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := e5.1
  subst e6
  have e7 := Tr.node.inj e5.2
  have e8 := (e7.1).symm
  subst e8
  have e9 := Tr.node.inj e7.2
  exact absurd (congrArg sz e9.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref151 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v3 (node v3 (node v4 (node v3 v3))))) (node (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v3 (node v3 (node v4 (node v3 v3))))) (node v0 (node (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v3 (node v3 (node v4 (node v3 v3))))) (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v3 (node v3 (node v4 (node v3 v3)))))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := (e3.1).symm
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := e5.1
  subst e6
  have e7 := Tr.node.inj e5.2
  have e8 := (e7.1).symm
  subst e8
  have e9 := Tr.node.inj e7.2
  exact absurd (congrArg sz e9.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref152 (v0 v1 v2 v3 v4 : Tr) : ¬ c5 (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v3 (node v3 (node v4 (node v3 v3))))) (node (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v3 (node v3 (node v4 (node v3 v3))))) (node v0 (node (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v3 (node v3 (node v4 (node v3 v3))))) (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v3 (node v3 (node v4 (node v3 v3)))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := (e3.1).symm
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := e5.1
  subst e6
  have e7 := Tr.node.inj e5.2
  have e8 := (e7.1).symm
  subst e8
  have e9 := Tr.node.inj e7.2
  exact absurd (congrArg sz e9.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref153 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 v0 (node (node (node v1 (node v0 (node v0 (node v2 (node v0 v0))))) (node v3 (node v3 (node v4 (node v3 v3))))) (node (node (node v1 (node v0 (node v0 (node v2 (node v0 v0))))) (node v3 (node v3 (node v4 (node v3 v3))))) (node v1 (node (node (node v1 (node v0 (node v0 (node v2 (node v0 v0))))) (node v3 (node v3 (node v4 (node v3 v3))))) (node (node v1 (node v0 (node v0 (node v2 (node v0 v0))))) (node v3 (node v3 (node v4 (node v3 v3))))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.l _ _)))))

theorem ref154 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 v0 (node (node (node v1 (node v0 (node v0 (node v2 (node v0 v0))))) (node v3 (node v3 (node v4 (node v3 v3))))) (node (node (node v1 (node v0 (node v0 (node v2 (node v0 v0))))) (node v3 (node v3 (node v4 (node v3 v3))))) (node v1 (node (node (node v1 (node v0 (node v0 (node v2 (node v0 v0))))) (node v3 (node v3 (node v4 (node v3 v3))))) (node (node v1 (node v0 (node v0 (node v2 (node v0 v0))))) (node v3 (node v3 (node v4 (node v3 v3))))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.l _ _)))))

theorem ref155 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 v0 (node (node (node v1 (node v0 (node v0 (node v2 (node v0 v0))))) (node v3 (node v3 (node v4 (node v3 v3))))) (node (node (node v1 (node v0 (node v0 (node v2 (node v0 v0))))) (node v3 (node v3 (node v4 (node v3 v3))))) (node v1 (node (node (node v1 (node v0 (node v0 (node v2 (node v0 v0))))) (node v3 (node v3 (node v4 (node v3 v3))))) (node (node v1 (node v0 (node v0 (node v2 (node v0 v0))))) (node v3 (node v3 (node v4 (node v3 v3))))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  exact absurd (congrArg sz e5.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.l _ _)))))

theorem ref156 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 v0 (node (node (node v1 (node v0 (node v0 (node v2 (node v0 v0))))) (node v3 (node v3 (node v4 (node v3 v3))))) (node (node (node v1 (node v0 (node v0 (node v2 (node v0 v0))))) (node v3 (node v3 (node v4 (node v3 v3))))) (node v1 (node (node (node v1 (node v0 (node v0 (node v2 (node v0 v0))))) (node v3 (node v3 (node v4 (node v3 v3))))) (node (node v1 (node v0 (node v0 (node v2 (node v0 v0))))) (node v3 (node v3 (node v4 (node v3 v3))))))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref157 (v0 v1 v2 v3 v4 : Tr) : ¬ c5 v0 (node (node (node v1 (node v0 (node v0 (node v2 (node v0 v0))))) (node v3 (node v3 (node v4 (node v3 v3))))) (node (node (node v1 (node v0 (node v0 (node v2 (node v0 v0))))) (node v3 (node v3 (node v4 (node v3 v3))))) (node v1 (node (node (node v1 (node v0 (node v0 (node v2 (node v0 v0))))) (node v3 (node v3 (node v4 (node v3 v3))))) (node (node v1 (node v0 (node v0 (node v2 (node v0 v0))))) (node v3 (node v3 (node v4 (node v3 v3))))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c5_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref158 (v0 v1 v2 v3 : Tr) (hv : NF (node v1 (node v2 (node v2 (node v3 (node v2 v2)))))) : ¬ c3 v0 v1 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := (eb).symm
  subst e2
  exact nf_c5 (nf_r (nf_l hv)) (c5_intro p1501 p1502 (node p1501 (node p1501 (node p1502 (node p1501 p1501)))))

theorem ref159 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node v2 (node v3 (node v2 v2))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node v2 (node v3 (node v2 v2))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref160 (v0 v1 v2 v3 : Tr) : ¬ c2 (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node v2 (node v3 (node v2 v2))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node v2 (node v3 (node v2 v2))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref161 (v0 v1 v2 v3 : Tr) : ¬ c3 (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node v2 (node v3 (node v2 v2))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node v2 (node v3 (node v2 v2))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := (e3.1).symm
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := e5.1
  subst e6
  have e7 := Tr.node.inj e5.2
  have e8 := (e7.1).symm
  subst e8
  have e9 := Tr.node.inj e7.2
  exact absurd (congrArg sz e9.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref162 (v0 v1 v2 v3 : Tr) : ¬ c4 (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node v2 (node v3 (node v2 v2))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node v2 (node v3 (node v2 v2))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := (e3.1).symm
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := e5.1
  subst e6
  have e7 := Tr.node.inj e5.2
  have e8 := (e7.1).symm
  subst e8
  have e9 := Tr.node.inj e7.2
  exact absurd (congrArg sz e9.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref163 (v0 v1 v2 v3 : Tr) : ¬ c5 (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node v2 (node v3 (node v2 v2))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node v2 (node v3 (node v2 v2))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := (e3.1).symm
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := e5.1
  subst e6
  have e7 := Tr.node.inj e5.2
  have e8 := (e7.1).symm
  subst e8
  have e9 := Tr.node.inj e7.2
  exact absurd (congrArg sz e9.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref164 (v0 v1 v2 v3 : Tr) : ¬ c1 v0 (node (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node v2 (node v3 (node v2 v2))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node v2 (node v3 (node v2 v2)))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref165 (v0 v1 v2 v3 : Tr) : ¬ c2 v0 (node (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node v2 (node v3 (node v2 v2))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node v2 (node v3 (node v2 v2)))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref166 (v0 v1 v2 v3 : Tr) : ¬ c3 v0 (node (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node v2 (node v3 (node v2 v2))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node v2 (node v3 (node v2 v2)))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  exact absurd (congrArg sz e5.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref167 (v0 v1 v2 v3 : Tr) : ¬ c4 v0 (node (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node v2 (node v3 (node v2 v2))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node v2 (node v3 (node v2 v2)))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref168 (v0 v1 v2 v3 : Tr) : ¬ c5 v0 (node (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node v2 (node v3 (node v2 v2))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node v2 (node v3 (node v2 v2)))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c5_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref169 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node v2 (node v3 (node v2 v2))))) (node v0 (node (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node v2 (node v3 (node v2 v2))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node v2 (node v3 (node v2 v2))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.2
  have e6 := Tr.node.inj e5.1
  exact absurd (congrArg sz e6.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref170 (v0 v1 v2 v3 : Tr) : ¬ c2 (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node v2 (node v3 (node v2 v2))))) (node v0 (node (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node v2 (node v3 (node v2 v2))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node v2 (node v3 (node v2 v2))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.2
  have e6 := Tr.node.inj e5.1
  exact absurd (congrArg sz e6.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref171 (v0 v1 v2 v3 : Tr) : ¬ c3 (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node v2 (node v3 (node v2 v2))))) (node v0 (node (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node v2 (node v3 (node v2 v2))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node v2 (node v3 (node v2 v2))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := (e3.1).symm
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := e5.1
  subst e6
  have e7 := Tr.node.inj e5.2
  have e8 := (e7.1).symm
  subst e8
  have e9 := Tr.node.inj e7.2
  exact absurd (congrArg sz e9.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref172 (v0 v1 v2 v3 : Tr) : ¬ c4 (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node v2 (node v3 (node v2 v2))))) (node v0 (node (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node v2 (node v3 (node v2 v2))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node v2 (node v3 (node v2 v2))))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := (e3.1).symm
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := e5.1
  subst e6
  have e7 := Tr.node.inj e5.2
  have e8 := (e7.1).symm
  subst e8
  have e9 := Tr.node.inj e7.2
  exact absurd (congrArg sz e9.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref173 (v0 v1 v2 v3 : Tr) : ¬ c5 (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node v2 (node v3 (node v2 v2))))) (node v0 (node (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node v2 (node v3 (node v2 v2))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node v2 (node v3 (node v2 v2))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := (e3.1).symm
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := e5.1
  subst e6
  have e7 := Tr.node.inj e5.2
  have e8 := (e7.1).symm
  subst e8
  have e9 := Tr.node.inj e7.2
  exact absurd (congrArg sz e9.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref174 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node v2 (node v3 (node v2 v2))))) (node (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node v2 (node v3 (node v2 v2))))) (node v0 (node (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node v2 (node v3 (node v2 v2))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node v2 (node v3 (node v2 v2)))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref175 (v0 v1 v2 v3 : Tr) : ¬ c2 (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node v2 (node v3 (node v2 v2))))) (node (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node v2 (node v3 (node v2 v2))))) (node v0 (node (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node v2 (node v3 (node v2 v2))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node v2 (node v3 (node v2 v2)))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref176 (v0 v1 v2 v3 : Tr) : ¬ c3 (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node v2 (node v3 (node v2 v2))))) (node (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node v2 (node v3 (node v2 v2))))) (node v0 (node (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node v2 (node v3 (node v2 v2))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node v2 (node v3 (node v2 v2)))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := (e3.1).symm
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := e5.1
  subst e6
  have e7 := Tr.node.inj e5.2
  have e8 := (e7.1).symm
  subst e8
  have e9 := Tr.node.inj e7.2
  exact absurd (congrArg sz e9.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref177 (v0 v1 v2 v3 : Tr) : ¬ c4 (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node v2 (node v3 (node v2 v2))))) (node (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node v2 (node v3 (node v2 v2))))) (node v0 (node (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node v2 (node v3 (node v2 v2))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node v2 (node v3 (node v2 v2)))))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := (e3.1).symm
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := e5.1
  subst e6
  have e7 := Tr.node.inj e5.2
  have e8 := (e7.1).symm
  subst e8
  have e9 := Tr.node.inj e7.2
  exact absurd (congrArg sz e9.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref178 (v0 v1 v2 v3 : Tr) : ¬ c5 (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node v2 (node v3 (node v2 v2))))) (node (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node v2 (node v3 (node v2 v2))))) (node v0 (node (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node v2 (node v3 (node v2 v2))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node v2 (node v3 (node v2 v2)))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := (e3.1).symm
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := e5.1
  subst e6
  have e7 := Tr.node.inj e5.2
  have e8 := (e7.1).symm
  subst e8
  have e9 := Tr.node.inj e7.2
  exact absurd (congrArg sz e9.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref179 (v0 v1 v2 v3 : Tr) : ¬ c1 (node v0 (node v0 (node v1 (node v0 v0)))) (node (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node v2 (node v3 (node v2 v2))))) (node (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node v2 (node v3 (node v2 v2))))) (node v0 (node (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node v2 (node v3 (node v2 v2))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node v2 (node v3 (node v2 v2))))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  exact absurd (congrArg sz e5.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref180 (v0 v1 v2 v3 : Tr) : ¬ c2 (node v0 (node v0 (node v1 (node v0 v0)))) (node (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node v2 (node v3 (node v2 v2))))) (node (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node v2 (node v3 (node v2 v2))))) (node v0 (node (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node v2 (node v3 (node v2 v2))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node v2 (node v3 (node v2 v2))))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  exact absurd (congrArg sz e5.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref181 (v0 v1 v2 v3 : Tr) : ¬ c3 (node v0 (node v0 (node v1 (node v0 v0)))) (node (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node v2 (node v3 (node v2 v2))))) (node (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node v2 (node v3 (node v2 v2))))) (node v0 (node (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node v2 (node v3 (node v2 v2))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node v2 (node v3 (node v2 v2))))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.2
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj eb
  have e7 := e6.1
  subst e7
  have e8 := Tr.node.inj e6.2
  have e9 := Tr.node.inj e8.1
  exact absurd (congrArg sz e9.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref182 (v0 v1 v2 v3 : Tr) : ¬ c4 (node v0 (node v0 (node v1 (node v0 v0)))) (node (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node v2 (node v3 (node v2 v2))))) (node (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node v2 (node v3 (node v2 v2))))) (node v0 (node (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node v2 (node v3 (node v2 v2))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node v2 (node v3 (node v2 v2))))))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.2
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj eb
  exact absurd (congrArg sz e6.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref183 (v0 v1 v2 v3 : Tr) : ¬ c5 (node v0 (node v0 (node v1 (node v0 v0)))) (node (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node v2 (node v3 (node v2 v2))))) (node (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node v2 (node v3 (node v2 v2))))) (node v0 (node (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node v2 (node v3 (node v2 v2))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node v2 (node v3 (node v2 v2))))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.2
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj eb
  have e7 := e6.1
  subst e7
  have e8 := Tr.node.inj e6.2
  exact absurd (congrArg sz e8.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref184 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node v2 (node v3 (node v2 v2))))) (node (node v0 (node v0 (node v1 (node v0 v0)))) (node (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node v2 (node v3 (node v2 v2))))) (node (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node v2 (node v3 (node v2 v2))))) (node v0 (node (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node v2 (node v3 (node v2 v2))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node v2 (node v3 (node v2 v2)))))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.2
  have e6 := Tr.node.inj e5.2
  exact absurd (congrArg sz e6.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref185 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node v0 (node v0 (node v1 (node v0 v0)))) (node (node (node v2 (node v0 (node v0 (node v1 (node v0 v0))))) (node v3 (node v3 (node v4 (node v3 v3))))) (node (node (node v2 (node v0 (node v0 (node v1 (node v0 v0))))) (node v3 (node v3 (node v4 (node v3 v3))))) (node v2 (node (node (node v2 (node v0 (node v0 (node v1 (node v0 v0))))) (node v3 (node v3 (node v4 (node v3 v3))))) (node (node v2 (node v0 (node v0 (node v1 (node v0 v0))))) (node v3 (node v3 (node v4 (node v3 v3))))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  exact absurd (congrArg sz e5.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref186 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node v0 (node v0 (node v1 (node v0 v0)))) (node (node (node v2 (node v0 (node v0 (node v1 (node v0 v0))))) (node v3 (node v3 (node v4 (node v3 v3))))) (node (node (node v2 (node v0 (node v0 (node v1 (node v0 v0))))) (node v3 (node v3 (node v4 (node v3 v3))))) (node v2 (node (node (node v2 (node v0 (node v0 (node v1 (node v0 v0))))) (node v3 (node v3 (node v4 (node v3 v3))))) (node (node v2 (node v0 (node v0 (node v1 (node v0 v0))))) (node v3 (node v3 (node v4 (node v3 v3))))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  exact absurd (congrArg sz e5.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref187 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node v0 (node v0 (node v1 (node v0 v0)))) (node (node (node v2 (node v0 (node v0 (node v1 (node v0 v0))))) (node v3 (node v3 (node v4 (node v3 v3))))) (node (node (node v2 (node v0 (node v0 (node v1 (node v0 v0))))) (node v3 (node v3 (node v4 (node v3 v3))))) (node v2 (node (node (node v2 (node v0 (node v0 (node v1 (node v0 v0))))) (node v3 (node v3 (node v4 (node v3 v3))))) (node (node v2 (node v0 (node v0 (node v1 (node v0 v0))))) (node v3 (node v3 (node v4 (node v3 v3))))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.2
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj eb
  have e7 := e6.1
  subst e7
  have e8 := Tr.node.inj e6.2
  have e9 := Tr.node.inj e8.1
  exact absurd (congrArg sz e9.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref188 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 (node v0 (node v0 (node v1 (node v0 v0)))) (node (node (node v2 (node v0 (node v0 (node v1 (node v0 v0))))) (node v3 (node v3 (node v4 (node v3 v3))))) (node (node (node v2 (node v0 (node v0 (node v1 (node v0 v0))))) (node v3 (node v3 (node v4 (node v3 v3))))) (node v2 (node (node (node v2 (node v0 (node v0 (node v1 (node v0 v0))))) (node v3 (node v3 (node v4 (node v3 v3))))) (node (node v2 (node v0 (node v0 (node v1 (node v0 v0))))) (node v3 (node v3 (node v4 (node v3 v3))))))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.2
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj eb
  exact absurd (congrArg sz e6.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.l _ _)))))

theorem ref189 (v0 v1 v2 v3 v4 : Tr) : ¬ c5 (node v0 (node v0 (node v1 (node v0 v0)))) (node (node (node v2 (node v0 (node v0 (node v1 (node v0 v0))))) (node v3 (node v3 (node v4 (node v3 v3))))) (node (node (node v2 (node v0 (node v0 (node v1 (node v0 v0))))) (node v3 (node v3 (node v4 (node v3 v3))))) (node v2 (node (node (node v2 (node v0 (node v0 (node v1 (node v0 v0))))) (node v3 (node v3 (node v4 (node v3 v3))))) (node (node v2 (node v0 (node v0 (node v1 (node v0 v0))))) (node v3 (node v3 (node v4 (node v3 v3))))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.2
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj eb
  have e7 := e6.1
  subst e7
  have e8 := Tr.node.inj e6.2
  exact absurd (congrArg sz e8.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.l _ _)))))

theorem ref190 (v0 v1 v2 : Tr) : ¬ c1 (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref191 (v0 v1 v2 : Tr) : ¬ c2 (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref192 (v0 v1 v2 : Tr) : ¬ c3 (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := (e3.1).symm
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := e5.1
  subst e6
  have e7 := Tr.node.inj e5.2
  have e8 := (e7.1).symm
  subst e8
  exact absurd (congrArg sz e7.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref193 (v0 v1 v2 : Tr) : ¬ c4 (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := (e3.1).symm
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := e5.1
  subst e6
  have e7 := Tr.node.inj e5.2
  have e8 := (e7.1).symm
  subst e8
  exact absurd (congrArg sz e7.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref194 (v0 v1 v2 : Tr) : ¬ c5 (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := (e3.1).symm
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := e5.1
  subst e6
  have e7 := Tr.node.inj e5.2
  have e8 := (e7.1).symm
  subst e8
  exact absurd (congrArg sz e7.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref195 (v0 v1 v2 v3 : Tr) : ¬ c1 (node v0 v1) (node (node v1 (node v2 (node v2 (node v3 (node v2 v2))))) (node v1 (node v2 (node v2 (node v3 (node v2 v2)))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.r _ _)))

theorem ref196 (v0 v1 v2 v3 : Tr) : ¬ c2 (node v0 v1) (node (node v1 (node v2 (node v2 (node v3 (node v2 v2))))) (node v1 (node v2 (node v2 (node v3 (node v2 v2)))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.r _ _)))

theorem ref197 (v0 v1 v2 v3 : Tr) : ¬ c3 (node v0 v1) (node (node v1 (node v2 (node v2 (node v3 (node v2 v2))))) (node v1 (node v2 (node v2 (node v3 (node v2 v2)))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := (e1.2).symm
  subst e3
  have e4 := Tr.node.inj eb
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := Tr.node.inj e6.1
  have e8 := Tr.node.inj e7.2
  have e9 := (e8.1).symm
  subst e9
  have e10 := Tr.node.inj e8.2
  exact absurd (congrArg sz e10.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref198 (v0 v1 v2 v3 : Tr) : ¬ c4 (node v0 v1) (node (node v1 (node v2 (node v2 (node v3 (node v2 v2))))) (node v1 (node v2 (node v2 (node v3 (node v2 v2)))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := (e1.2).symm
  subst e3
  have e4 := Tr.node.inj eb
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref199 (v0 v1 v2 v3 : Tr) : ¬ c5 (node v0 v1) (node (node v1 (node v2 (node v2 (node v3 (node v2 v2))))) (node v1 (node v2 (node v2 (node v3 (node v2 v2)))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := (e1.2).symm
  subst e3
  have e4 := Tr.node.inj eb
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  exact absurd (congrArg sz e6.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref200 (v0 v1 v2 v3 : Tr) : ¬ c1 (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node (node v3 v0) (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v0 (node v1 (node v1 (node v2 (node v1 v1))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.2
  exact absurd (congrArg sz e5.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref201 (v0 v1 v2 v3 : Tr) : ¬ c2 (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node (node v3 v0) (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v0 (node v1 (node v1 (node v2 (node v1 v1))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.2
  exact absurd (congrArg sz e5.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref202 (v0 v1 v2 v3 : Tr) : ¬ c3 (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node (node v3 v0) (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v0 (node v1 (node v1 (node v2 (node v1 v1))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := (e3.1).symm
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := e5.1
  subst e6
  have e7 := Tr.node.inj e5.2
  have e8 := (e7.1).symm
  subst e8
  exact absurd (congrArg sz e7.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref203 (v0 v1 v2 v3 : Tr) : ¬ c4 (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node (node v3 v0) (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v0 (node v1 (node v1 (node v2 (node v1 v1))))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := (e3.1).symm
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := e5.1
  subst e6
  have e7 := Tr.node.inj e5.2
  have e8 := (e7.1).symm
  subst e8
  exact absurd (congrArg sz e7.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref204 (v0 v1 v2 v3 : Tr) : ¬ c5 (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node (node v3 v0) (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v0 (node v1 (node v1 (node v2 (node v1 v1))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := (e3.1).symm
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := e5.1
  subst e6
  have e7 := Tr.node.inj e5.2
  have e8 := (e7.1).symm
  subst e8
  exact absurd (congrArg sz e7.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref205 (v0 v1 v2 v3 : Tr) : ¬ c1 (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node (node v3 v0) (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v0 (node v1 (node v1 (node v2 (node v1 v1)))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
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
  have e9 := Tr.node.inj e8.2
  have e10 := Tr.node.inj e9.1
  exact absurd (congrArg sz e10.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref206 (v0 v1 v2 v3 : Tr) : ¬ c2 (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node (node v3 v0) (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v0 (node v1 (node v1 (node v2 (node v1 v1)))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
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
  have e9 := Tr.node.inj e8.2
  have e10 := e9.1
  subst e10
  have e11 := Tr.node.inj e9.2
  exact absurd (congrArg sz e11.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref207 (v0 v1 v2 v3 : Tr) : ¬ c3 (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node (node v3 v0) (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v0 (node v1 (node v1 (node v2 (node v1 v1)))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := (e3.1).symm
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := e5.1
  subst e6
  have e7 := Tr.node.inj e5.2
  have e8 := (e7.1).symm
  subst e8
  exact absurd (congrArg sz e7.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref208 (v0 v1 v2 v3 : Tr) : ¬ c4 (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node (node v3 v0) (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v0 (node v1 (node v1 (node v2 (node v1 v1)))))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := (e3.1).symm
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := e5.1
  subst e6
  have e7 := Tr.node.inj e5.2
  have e8 := (e7.1).symm
  subst e8
  exact absurd (congrArg sz e7.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref209 (v0 v1 v2 v3 : Tr) : ¬ c5 (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node (node v3 v0) (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v0 (node v1 (node v1 (node v2 (node v1 v1)))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := (e3.1).symm
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := e5.1
  subst e6
  have e7 := Tr.node.inj e5.2
  have e8 := (e7.1).symm
  subst e8
  exact absurd (congrArg sz e7.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref210 (v0 v1 v2 v3 : Tr) : ¬ c1 v0 (node (node v1 (node v2 (node v2 (node v3 (node v2 v2))))) (node (node v1 (node v2 (node v2 (node v3 (node v2 v2))))) (node (node v0 v1) (node (node v1 (node v2 (node v2 (node v3 (node v2 v2))))) (node v1 (node v2 (node v2 (node v3 (node v2 v2))))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := Tr.node.inj e6.1
  exact absurd (congrArg sz e7.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref211 (v0 v1 v2 v3 : Tr) : ¬ c2 v0 (node (node v1 (node v2 (node v2 (node v3 (node v2 v2))))) (node (node v1 (node v2 (node v2 (node v3 (node v2 v2))))) (node (node v0 v1) (node (node v1 (node v2 (node v2 (node v3 (node v2 v2))))) (node v1 (node v2 (node v2 (node v3 (node v2 v2))))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := Tr.node.inj e6.1
  exact absurd (congrArg sz e7.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref212 (v0 v1 v2 v3 : Tr) : ¬ c3 v0 (node (node v1 (node v2 (node v2 (node v3 (node v2 v2))))) (node (node v1 (node v2 (node v2 (node v3 (node v2 v2))))) (node (node v0 v1) (node (node v1 (node v2 (node v2 (node v3 (node v2 v2))))) (node v1 (node v2 (node v2 (node v3 (node v2 v2))))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  have e7 := Tr.node.inj e5.2
  have e8 := (e7.1).symm
  subst e8
  have e9 := Tr.node.inj e7.2
  have e10 := e9.1
  subst e10
  have e11 := Tr.node.inj e9.2
  have e12 := (e11.1).symm
  subst e12
  exact absurd (congrArg sz e11.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref213 (v0 v1 v2 v3 : Tr) : ¬ c4 v0 (node (node v1 (node v2 (node v2 (node v3 (node v2 v2))))) (node (node v1 (node v2 (node v2 (node v3 (node v2 v2))))) (node (node v0 v1) (node (node v1 (node v2 (node v2 (node v3 (node v2 v2))))) (node v1 (node v2 (node v2 (node v3 (node v2 v2))))))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.2
  have e6 := Tr.node.inj e5.1
  exact absurd (congrArg sz e6.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref214 (v0 v1 v2 v3 : Tr) : ¬ c5 v0 (node (node v1 (node v2 (node v2 (node v3 (node v2 v2))))) (node (node v1 (node v2 (node v2 (node v3 (node v2 v2))))) (node (node v0 v1) (node (node v1 (node v2 (node v2 (node v3 (node v2 v2))))) (node v1 (node v2 (node v2 (node v3 (node v2 v2))))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c5_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := Tr.node.inj e6.1
  exact absurd (congrArg sz e7.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref215 (v0 v1 : Tr) (hv : NF v1) : ¬ c3 v0 v1 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := (eb).symm
  subst e2
  exact nf_c5 (nf_r hv) (c5_intro p1501 p1502 (node p1501 (node p1501 (node p1502 (node p1501 p1501)))))

theorem ref216 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v3 (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1)))))))))) (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v3 (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1)))))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  exact absurd (congrArg sz e5.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref217 (v0 v1 v2 v3 : Tr) : ¬ c2 (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v3 (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1)))))))))) (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v3 (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1)))))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  exact absurd (congrArg sz e5.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref218 (v0 v1 v2 v3 : Tr) : ¬ c3 (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v3 (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1)))))))))) (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v3 (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1)))))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.2
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := (e6.1).symm
  subst e7
  have e8 := Tr.node.inj e6.2
  exact absurd (congrArg sz e8.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref219 (v0 v1 v2 v3 : Tr) : ¬ c4 (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v3 (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1)))))))))) (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v3 (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1)))))))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.2
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := (e6.1).symm
  subst e7
  have e8 := Tr.node.inj e6.2
  exact absurd (congrArg sz e8.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref220 (v0 v1 v2 v3 : Tr) : ¬ c5 (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v3 (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1)))))))))) (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v3 (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1)))))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.2
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := (e6.1).symm
  subst e7
  have e8 := Tr.node.inj e6.2
  exact absurd (congrArg sz e8.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref221 (v0 v1 v2 v3 : Tr) : ¬ c1 v0 (node (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v3 (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1)))))))))) (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v3 (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref222 (v0 v1 v2 v3 : Tr) : ¬ c2 v0 (node (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v3 (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1)))))))))) (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v3 (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref223 (v0 v1 v2 v3 : Tr) : ¬ c3 v0 (node (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v3 (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1)))))))))) (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v3 (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  exact absurd (congrArg sz e5.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref224 (v0 v1 v2 v3 : Tr) : ¬ c4 v0 (node (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v3 (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1)))))))))) (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v3 (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))))))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref225 (v0 v1 v2 v3 : Tr) : ¬ c5 v0 (node (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v3 (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1)))))))))) (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v3 (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c5_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref226 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v3 (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1)))))))))) (node v0 (node (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v3 (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1)))))))))) (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v3 (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1)))))))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.2
  have e6 := Tr.node.inj e5.1
  exact absurd (congrArg sz e6.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref227 (v0 v1 v2 v3 : Tr) : ¬ c2 (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v3 (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1)))))))))) (node v0 (node (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v3 (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1)))))))))) (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v3 (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1)))))))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.2
  have e6 := Tr.node.inj e5.1
  exact absurd (congrArg sz e6.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref228 (v0 v1 v2 v3 : Tr) : ¬ c3 (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v3 (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1)))))))))) (node v0 (node (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v3 (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1)))))))))) (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v3 (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1)))))))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.2
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := (e6.1).symm
  subst e7
  have e8 := Tr.node.inj e6.2
  exact absurd (congrArg sz e8.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref229 (v0 v1 v2 v3 : Tr) : ¬ c4 (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v3 (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1)))))))))) (node v0 (node (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v3 (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1)))))))))) (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v3 (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1)))))))))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.2
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := (e6.1).symm
  subst e7
  have e8 := Tr.node.inj e6.2
  exact absurd (congrArg sz e8.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref230 (v0 v1 v2 v3 : Tr) : ¬ c5 (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v3 (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1)))))))))) (node v0 (node (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v3 (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1)))))))))) (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v3 (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1)))))))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.2
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := (e6.1).symm
  subst e7
  have e8 := Tr.node.inj e6.2
  exact absurd (congrArg sz e8.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref231 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v3 (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1)))))))))) (node (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v3 (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1)))))))))) (node v0 (node (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v3 (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1)))))))))) (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v3 (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))))))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref232 (v0 v1 v2 v3 : Tr) : ¬ c2 (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v3 (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1)))))))))) (node (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v3 (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1)))))))))) (node v0 (node (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v3 (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1)))))))))) (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v3 (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))))))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref233 (v0 v1 v2 v3 : Tr) : ¬ c3 (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v3 (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1)))))))))) (node (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v3 (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1)))))))))) (node v0 (node (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v3 (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1)))))))))) (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v3 (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))))))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.2
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := (e6.1).symm
  subst e7
  have e8 := Tr.node.inj e6.2
  exact absurd (congrArg sz e8.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref234 (v0 v1 v2 v3 : Tr) : ¬ c4 (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v3 (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1)))))))))) (node (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v3 (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1)))))))))) (node v0 (node (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v3 (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1)))))))))) (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v3 (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))))))))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.2
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := (e6.1).symm
  subst e7
  have e8 := Tr.node.inj e6.2
  exact absurd (congrArg sz e8.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref235 (v0 v1 v2 v3 : Tr) : ¬ c5 (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v3 (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1)))))))))) (node (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v3 (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1)))))))))) (node v0 (node (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v3 (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1)))))))))) (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v3 (node (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) (node v0 (node v1 (node v1 (node (node v0 v2) (node v1 v1))))))))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.2
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := (e6.1).symm
  subst e7
  have e8 := Tr.node.inj e6.2
  exact absurd (congrArg sz e8.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref236 (v0 v1 v2 v3 : Tr) : ¬ c1 v0 (node (node (node v1 (node v0 (node v0 (node (node v1 v2) (node v0 v0))))) (node (node v1 (node v0 (node v0 (node (node v1 v2) (node v0 v0))))) (node (node v1 (node v0 (node v0 (node (node v1 v2) (node v0 v0))))) (node v3 (node (node v1 (node v0 (node v0 (node (node v1 v2) (node v0 v0))))) (node v1 (node v0 (node v0 (node (node v1 v2) (node v0 v0)))))))))) (node (node (node v1 (node v0 (node v0 (node (node v1 v2) (node v0 v0))))) (node (node v1 (node v0 (node v0 (node (node v1 v2) (node v0 v0))))) (node (node v1 (node v0 (node v0 (node (node v1 v2) (node v0 v0))))) (node v3 (node (node v1 (node v0 (node v0 (node (node v1 v2) (node v0 v0))))) (node v1 (node v0 (node v0 (node (node v1 v2) (node v0 v0)))))))))) (node v1 (node (node (node v1 (node v0 (node v0 (node (node v1 v2) (node v0 v0))))) (node (node v1 (node v0 (node v0 (node (node v1 v2) (node v0 v0))))) (node (node v1 (node v0 (node v0 (node (node v1 v2) (node v0 v0))))) (node v3 (node (node v1 (node v0 (node v0 (node (node v1 v2) (node v0 v0))))) (node v1 (node v0 (node v0 (node (node v1 v2) (node v0 v0)))))))))) (node (node v1 (node v0 (node v0 (node (node v1 v2) (node v0 v0))))) (node (node v1 (node v0 (node v0 (node (node v1 v2) (node v0 v0))))) (node (node v1 (node v0 (node v0 (node (node v1 v2) (node v0 v0))))) (node v3 (node (node v1 (node v0 (node v0 (node (node v1 v2) (node v0 v0))))) (node v1 (node v0 (node v0 (node (node v1 v2) (node v0 v0)))))))))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.l _ _)))))

theorem ref237 (v0 v1 v2 v3 : Tr) : ¬ c2 v0 (node (node (node v1 (node v0 (node v0 (node (node v1 v2) (node v0 v0))))) (node (node v1 (node v0 (node v0 (node (node v1 v2) (node v0 v0))))) (node (node v1 (node v0 (node v0 (node (node v1 v2) (node v0 v0))))) (node v3 (node (node v1 (node v0 (node v0 (node (node v1 v2) (node v0 v0))))) (node v1 (node v0 (node v0 (node (node v1 v2) (node v0 v0)))))))))) (node (node (node v1 (node v0 (node v0 (node (node v1 v2) (node v0 v0))))) (node (node v1 (node v0 (node v0 (node (node v1 v2) (node v0 v0))))) (node (node v1 (node v0 (node v0 (node (node v1 v2) (node v0 v0))))) (node v3 (node (node v1 (node v0 (node v0 (node (node v1 v2) (node v0 v0))))) (node v1 (node v0 (node v0 (node (node v1 v2) (node v0 v0)))))))))) (node v1 (node (node (node v1 (node v0 (node v0 (node (node v1 v2) (node v0 v0))))) (node (node v1 (node v0 (node v0 (node (node v1 v2) (node v0 v0))))) (node (node v1 (node v0 (node v0 (node (node v1 v2) (node v0 v0))))) (node v3 (node (node v1 (node v0 (node v0 (node (node v1 v2) (node v0 v0))))) (node v1 (node v0 (node v0 (node (node v1 v2) (node v0 v0)))))))))) (node (node v1 (node v0 (node v0 (node (node v1 v2) (node v0 v0))))) (node (node v1 (node v0 (node v0 (node (node v1 v2) (node v0 v0))))) (node (node v1 (node v0 (node v0 (node (node v1 v2) (node v0 v0))))) (node v3 (node (node v1 (node v0 (node v0 (node (node v1 v2) (node v0 v0))))) (node v1 (node v0 (node v0 (node (node v1 v2) (node v0 v0)))))))))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.l _ _)))))

theorem ref238 (v0 v1 v2 v3 : Tr) : ¬ c3 v0 (node (node (node v1 (node v0 (node v0 (node (node v1 v2) (node v0 v0))))) (node (node v1 (node v0 (node v0 (node (node v1 v2) (node v0 v0))))) (node (node v1 (node v0 (node v0 (node (node v1 v2) (node v0 v0))))) (node v3 (node (node v1 (node v0 (node v0 (node (node v1 v2) (node v0 v0))))) (node v1 (node v0 (node v0 (node (node v1 v2) (node v0 v0)))))))))) (node (node (node v1 (node v0 (node v0 (node (node v1 v2) (node v0 v0))))) (node (node v1 (node v0 (node v0 (node (node v1 v2) (node v0 v0))))) (node (node v1 (node v0 (node v0 (node (node v1 v2) (node v0 v0))))) (node v3 (node (node v1 (node v0 (node v0 (node (node v1 v2) (node v0 v0))))) (node v1 (node v0 (node v0 (node (node v1 v2) (node v0 v0)))))))))) (node v1 (node (node (node v1 (node v0 (node v0 (node (node v1 v2) (node v0 v0))))) (node (node v1 (node v0 (node v0 (node (node v1 v2) (node v0 v0))))) (node (node v1 (node v0 (node v0 (node (node v1 v2) (node v0 v0))))) (node v3 (node (node v1 (node v0 (node v0 (node (node v1 v2) (node v0 v0))))) (node v1 (node v0 (node v0 (node (node v1 v2) (node v0 v0)))))))))) (node (node v1 (node v0 (node v0 (node (node v1 v2) (node v0 v0))))) (node (node v1 (node v0 (node v0 (node (node v1 v2) (node v0 v0))))) (node (node v1 (node v0 (node v0 (node (node v1 v2) (node v0 v0))))) (node v3 (node (node v1 (node v0 (node v0 (node (node v1 v2) (node v0 v0))))) (node v1 (node v0 (node v0 (node (node v1 v2) (node v0 v0)))))))))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  exact absurd (congrArg sz e5.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.l _ _)))))

theorem ref239 (v0 v1 v2 v3 : Tr) : ¬ c4 v0 (node (node (node v1 (node v0 (node v0 (node (node v1 v2) (node v0 v0))))) (node (node v1 (node v0 (node v0 (node (node v1 v2) (node v0 v0))))) (node (node v1 (node v0 (node v0 (node (node v1 v2) (node v0 v0))))) (node v3 (node (node v1 (node v0 (node v0 (node (node v1 v2) (node v0 v0))))) (node v1 (node v0 (node v0 (node (node v1 v2) (node v0 v0)))))))))) (node (node (node v1 (node v0 (node v0 (node (node v1 v2) (node v0 v0))))) (node (node v1 (node v0 (node v0 (node (node v1 v2) (node v0 v0))))) (node (node v1 (node v0 (node v0 (node (node v1 v2) (node v0 v0))))) (node v3 (node (node v1 (node v0 (node v0 (node (node v1 v2) (node v0 v0))))) (node v1 (node v0 (node v0 (node (node v1 v2) (node v0 v0)))))))))) (node v1 (node (node (node v1 (node v0 (node v0 (node (node v1 v2) (node v0 v0))))) (node (node v1 (node v0 (node v0 (node (node v1 v2) (node v0 v0))))) (node (node v1 (node v0 (node v0 (node (node v1 v2) (node v0 v0))))) (node v3 (node (node v1 (node v0 (node v0 (node (node v1 v2) (node v0 v0))))) (node v1 (node v0 (node v0 (node (node v1 v2) (node v0 v0)))))))))) (node (node v1 (node v0 (node v0 (node (node v1 v2) (node v0 v0))))) (node (node v1 (node v0 (node v0 (node (node v1 v2) (node v0 v0))))) (node (node v1 (node v0 (node v0 (node (node v1 v2) (node v0 v0))))) (node v3 (node (node v1 (node v0 (node v0 (node (node v1 v2) (node v0 v0))))) (node v1 (node v0 (node v0 (node (node v1 v2) (node v0 v0)))))))))))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref240 (v0 v1 v2 v3 : Tr) : ¬ c5 v0 (node (node (node v1 (node v0 (node v0 (node (node v1 v2) (node v0 v0))))) (node (node v1 (node v0 (node v0 (node (node v1 v2) (node v0 v0))))) (node (node v1 (node v0 (node v0 (node (node v1 v2) (node v0 v0))))) (node v3 (node (node v1 (node v0 (node v0 (node (node v1 v2) (node v0 v0))))) (node v1 (node v0 (node v0 (node (node v1 v2) (node v0 v0)))))))))) (node (node (node v1 (node v0 (node v0 (node (node v1 v2) (node v0 v0))))) (node (node v1 (node v0 (node v0 (node (node v1 v2) (node v0 v0))))) (node (node v1 (node v0 (node v0 (node (node v1 v2) (node v0 v0))))) (node v3 (node (node v1 (node v0 (node v0 (node (node v1 v2) (node v0 v0))))) (node v1 (node v0 (node v0 (node (node v1 v2) (node v0 v0)))))))))) (node v1 (node (node (node v1 (node v0 (node v0 (node (node v1 v2) (node v0 v0))))) (node (node v1 (node v0 (node v0 (node (node v1 v2) (node v0 v0))))) (node (node v1 (node v0 (node v0 (node (node v1 v2) (node v0 v0))))) (node v3 (node (node v1 (node v0 (node v0 (node (node v1 v2) (node v0 v0))))) (node v1 (node v0 (node v0 (node (node v1 v2) (node v0 v0)))))))))) (node (node v1 (node v0 (node v0 (node (node v1 v2) (node v0 v0))))) (node (node v1 (node v0 (node v0 (node (node v1 v2) (node v0 v0))))) (node (node v1 (node v0 (node v0 (node (node v1 v2) (node v0 v0))))) (node v3 (node (node v1 (node v0 (node v0 (node (node v1 v2) (node v0 v0))))) (node v1 (node v0 (node v0 (node (node v1 v2) (node v0 v0)))))))))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c5_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref241 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v3 (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v0 (node v1 (node v1 (node v2 (node v1 v1)))))))))) (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v3 (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v0 (node v1 (node v1 (node v2 (node v1 v1)))))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  exact absurd (congrArg sz e5.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref242 (v0 v1 v2 v3 : Tr) : ¬ c2 (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v3 (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v0 (node v1 (node v1 (node v2 (node v1 v1)))))))))) (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v3 (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v0 (node v1 (node v1 (node v2 (node v1 v1)))))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  exact absurd (congrArg sz e5.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref243 (v0 v1 v2 v3 : Tr) : ¬ c3 (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v3 (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v0 (node v1 (node v1 (node v2 (node v1 v1)))))))))) (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v3 (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v0 (node v1 (node v1 (node v2 (node v1 v1)))))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.2
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := (e6.1).symm
  subst e7
  have e8 := Tr.node.inj e6.2
  exact absurd (congrArg sz e8.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref244 (v0 v1 v2 v3 : Tr) : ¬ c4 (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v3 (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v0 (node v1 (node v1 (node v2 (node v1 v1)))))))))) (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v3 (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v0 (node v1 (node v1 (node v2 (node v1 v1)))))))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.2
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := (e6.1).symm
  subst e7
  have e8 := Tr.node.inj e6.2
  exact absurd (congrArg sz e8.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref245 (v0 v1 v2 v3 : Tr) : ¬ c5 (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v3 (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v0 (node v1 (node v1 (node v2 (node v1 v1)))))))))) (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v3 (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v0 (node v1 (node v1 (node v2 (node v1 v1)))))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.2
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := (e6.1).symm
  subst e7
  have e8 := Tr.node.inj e6.2
  exact absurd (congrArg sz e8.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref246 (v0 v1 v2 v3 : Tr) : ¬ c1 v0 (node (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v3 (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v0 (node v1 (node v1 (node v2 (node v1 v1)))))))))) (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v3 (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v0 (node v1 (node v1 (node v2 (node v1 v1))))))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref247 (v0 v1 v2 v3 : Tr) : ¬ c2 v0 (node (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v3 (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v0 (node v1 (node v1 (node v2 (node v1 v1)))))))))) (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v3 (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v0 (node v1 (node v1 (node v2 (node v1 v1))))))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref248 (v0 v1 v2 v3 : Tr) : ¬ c3 v0 (node (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v3 (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v0 (node v1 (node v1 (node v2 (node v1 v1)))))))))) (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v3 (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v0 (node v1 (node v1 (node v2 (node v1 v1))))))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  exact absurd (congrArg sz e5.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref249 (v0 v1 v2 v3 : Tr) : ¬ c4 v0 (node (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v3 (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v0 (node v1 (node v1 (node v2 (node v1 v1)))))))))) (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v3 (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v0 (node v1 (node v1 (node v2 (node v1 v1))))))))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref250 (v0 v1 v2 v3 : Tr) : ¬ c5 v0 (node (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v3 (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v0 (node v1 (node v1 (node v2 (node v1 v1)))))))))) (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v3 (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v0 (node v1 (node v1 (node v2 (node v1 v1))))))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c5_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref251 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v3 (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v0 (node v1 (node v1 (node v2 (node v1 v1)))))))))) (node v0 (node (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v3 (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v0 (node v1 (node v1 (node v2 (node v1 v1)))))))))) (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v3 (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v0 (node v1 (node v1 (node v2 (node v1 v1)))))))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.2
  have e6 := Tr.node.inj e5.1
  exact absurd (congrArg sz e6.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref252 (v0 v1 v2 v3 : Tr) : ¬ c2 (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v3 (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v0 (node v1 (node v1 (node v2 (node v1 v1)))))))))) (node v0 (node (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v3 (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v0 (node v1 (node v1 (node v2 (node v1 v1)))))))))) (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v3 (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v0 (node v1 (node v1 (node v2 (node v1 v1)))))))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.2
  have e6 := Tr.node.inj e5.1
  exact absurd (congrArg sz e6.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref253 (v0 v1 v2 v3 : Tr) : ¬ c3 (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v3 (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v0 (node v1 (node v1 (node v2 (node v1 v1)))))))))) (node v0 (node (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v3 (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v0 (node v1 (node v1 (node v2 (node v1 v1)))))))))) (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v3 (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v0 (node v1 (node v1 (node v2 (node v1 v1)))))))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.2
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := (e6.1).symm
  subst e7
  have e8 := Tr.node.inj e6.2
  exact absurd (congrArg sz e8.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref254 (v0 v1 v2 v3 : Tr) : ¬ c4 (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v3 (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v0 (node v1 (node v1 (node v2 (node v1 v1)))))))))) (node v0 (node (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v3 (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v0 (node v1 (node v1 (node v2 (node v1 v1)))))))))) (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v3 (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v0 (node v1 (node v1 (node v2 (node v1 v1)))))))))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.2
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := (e6.1).symm
  subst e7
  have e8 := Tr.node.inj e6.2
  exact absurd (congrArg sz e8.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref255 (v0 v1 v2 v3 : Tr) : ¬ c5 (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v3 (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v0 (node v1 (node v1 (node v2 (node v1 v1)))))))))) (node v0 (node (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v3 (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v0 (node v1 (node v1 (node v2 (node v1 v1)))))))))) (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v3 (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v0 (node v1 (node v1 (node v2 (node v1 v1)))))))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.2
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := (e6.1).symm
  subst e7
  have e8 := Tr.node.inj e6.2
  exact absurd (congrArg sz e8.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref256 (v0 v1 v2 v3 : Tr) : ¬ c1 (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v3 (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v0 (node v1 (node v1 (node v2 (node v1 v1)))))))))) (node (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v3 (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v0 (node v1 (node v1 (node v2 (node v1 v1)))))))))) (node v0 (node (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v3 (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v0 (node v1 (node v1 (node v2 (node v1 v1)))))))))) (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v3 (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v0 (node v1 (node v1 (node v2 (node v1 v1))))))))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref257 (v0 v1 v2 v3 : Tr) : ¬ c2 (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v3 (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v0 (node v1 (node v1 (node v2 (node v1 v1)))))))))) (node (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v3 (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v0 (node v1 (node v1 (node v2 (node v1 v1)))))))))) (node v0 (node (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v3 (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v0 (node v1 (node v1 (node v2 (node v1 v1)))))))))) (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v3 (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v0 (node v1 (node v1 (node v2 (node v1 v1))))))))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref258 (v0 v1 v2 v3 : Tr) : ¬ c3 (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v3 (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v0 (node v1 (node v1 (node v2 (node v1 v1)))))))))) (node (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v3 (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v0 (node v1 (node v1 (node v2 (node v1 v1)))))))))) (node v0 (node (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v3 (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v0 (node v1 (node v1 (node v2 (node v1 v1)))))))))) (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v3 (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v0 (node v1 (node v1 (node v2 (node v1 v1))))))))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.2
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := (e6.1).symm
  subst e7
  have e8 := Tr.node.inj e6.2
  exact absurd (congrArg sz e8.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref259 (v0 v1 v2 v3 : Tr) : ¬ c4 (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v3 (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v0 (node v1 (node v1 (node v2 (node v1 v1)))))))))) (node (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v3 (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v0 (node v1 (node v1 (node v2 (node v1 v1)))))))))) (node v0 (node (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v3 (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v0 (node v1 (node v1 (node v2 (node v1 v1)))))))))) (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v3 (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v0 (node v1 (node v1 (node v2 (node v1 v1))))))))))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.2
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := (e6.1).symm
  subst e7
  have e8 := Tr.node.inj e6.2
  exact absurd (congrArg sz e8.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref260 (v0 v1 v2 v3 : Tr) : ¬ c5 (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v3 (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v0 (node v1 (node v1 (node v2 (node v1 v1)))))))))) (node (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v3 (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v0 (node v1 (node v1 (node v2 (node v1 v1)))))))))) (node v0 (node (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v3 (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v0 (node v1 (node v1 (node v2 (node v1 v1)))))))))) (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v3 (node (node v0 (node v1 (node v1 (node v2 (node v1 v1))))) (node v0 (node v1 (node v1 (node v2 (node v1 v1))))))))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.2
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := (e6.1).symm
  subst e7
  have e8 := Tr.node.inj e6.2
  exact absurd (congrArg sz e8.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref261 (v0 v1 v2 v3 : Tr) : ¬ c1 v0 (node (node (node v1 (node v0 (node v0 (node v2 (node v0 v0))))) (node (node v1 (node v0 (node v0 (node v2 (node v0 v0))))) (node (node v1 (node v0 (node v0 (node v2 (node v0 v0))))) (node v3 (node (node v1 (node v0 (node v0 (node v2 (node v0 v0))))) (node v1 (node v0 (node v0 (node v2 (node v0 v0)))))))))) (node (node (node v1 (node v0 (node v0 (node v2 (node v0 v0))))) (node (node v1 (node v0 (node v0 (node v2 (node v0 v0))))) (node (node v1 (node v0 (node v0 (node v2 (node v0 v0))))) (node v3 (node (node v1 (node v0 (node v0 (node v2 (node v0 v0))))) (node v1 (node v0 (node v0 (node v2 (node v0 v0)))))))))) (node v1 (node (node (node v1 (node v0 (node v0 (node v2 (node v0 v0))))) (node (node v1 (node v0 (node v0 (node v2 (node v0 v0))))) (node (node v1 (node v0 (node v0 (node v2 (node v0 v0))))) (node v3 (node (node v1 (node v0 (node v0 (node v2 (node v0 v0))))) (node v1 (node v0 (node v0 (node v2 (node v0 v0)))))))))) (node (node v1 (node v0 (node v0 (node v2 (node v0 v0))))) (node (node v1 (node v0 (node v0 (node v2 (node v0 v0))))) (node (node v1 (node v0 (node v0 (node v2 (node v0 v0))))) (node v3 (node (node v1 (node v0 (node v0 (node v2 (node v0 v0))))) (node v1 (node v0 (node v0 (node v2 (node v0 v0)))))))))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.l _ _)))))

theorem ref262 (v0 v1 v2 v3 : Tr) : ¬ c2 v0 (node (node (node v1 (node v0 (node v0 (node v2 (node v0 v0))))) (node (node v1 (node v0 (node v0 (node v2 (node v0 v0))))) (node (node v1 (node v0 (node v0 (node v2 (node v0 v0))))) (node v3 (node (node v1 (node v0 (node v0 (node v2 (node v0 v0))))) (node v1 (node v0 (node v0 (node v2 (node v0 v0)))))))))) (node (node (node v1 (node v0 (node v0 (node v2 (node v0 v0))))) (node (node v1 (node v0 (node v0 (node v2 (node v0 v0))))) (node (node v1 (node v0 (node v0 (node v2 (node v0 v0))))) (node v3 (node (node v1 (node v0 (node v0 (node v2 (node v0 v0))))) (node v1 (node v0 (node v0 (node v2 (node v0 v0)))))))))) (node v1 (node (node (node v1 (node v0 (node v0 (node v2 (node v0 v0))))) (node (node v1 (node v0 (node v0 (node v2 (node v0 v0))))) (node (node v1 (node v0 (node v0 (node v2 (node v0 v0))))) (node v3 (node (node v1 (node v0 (node v0 (node v2 (node v0 v0))))) (node v1 (node v0 (node v0 (node v2 (node v0 v0)))))))))) (node (node v1 (node v0 (node v0 (node v2 (node v0 v0))))) (node (node v1 (node v0 (node v0 (node v2 (node v0 v0))))) (node (node v1 (node v0 (node v0 (node v2 (node v0 v0))))) (node v3 (node (node v1 (node v0 (node v0 (node v2 (node v0 v0))))) (node v1 (node v0 (node v0 (node v2 (node v0 v0)))))))))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.l _ _)))))

theorem ref263 (v0 v1 v2 v3 : Tr) : ¬ c3 v0 (node (node (node v1 (node v0 (node v0 (node v2 (node v0 v0))))) (node (node v1 (node v0 (node v0 (node v2 (node v0 v0))))) (node (node v1 (node v0 (node v0 (node v2 (node v0 v0))))) (node v3 (node (node v1 (node v0 (node v0 (node v2 (node v0 v0))))) (node v1 (node v0 (node v0 (node v2 (node v0 v0)))))))))) (node (node (node v1 (node v0 (node v0 (node v2 (node v0 v0))))) (node (node v1 (node v0 (node v0 (node v2 (node v0 v0))))) (node (node v1 (node v0 (node v0 (node v2 (node v0 v0))))) (node v3 (node (node v1 (node v0 (node v0 (node v2 (node v0 v0))))) (node v1 (node v0 (node v0 (node v2 (node v0 v0)))))))))) (node v1 (node (node (node v1 (node v0 (node v0 (node v2 (node v0 v0))))) (node (node v1 (node v0 (node v0 (node v2 (node v0 v0))))) (node (node v1 (node v0 (node v0 (node v2 (node v0 v0))))) (node v3 (node (node v1 (node v0 (node v0 (node v2 (node v0 v0))))) (node v1 (node v0 (node v0 (node v2 (node v0 v0)))))))))) (node (node v1 (node v0 (node v0 (node v2 (node v0 v0))))) (node (node v1 (node v0 (node v0 (node v2 (node v0 v0))))) (node (node v1 (node v0 (node v0 (node v2 (node v0 v0))))) (node v3 (node (node v1 (node v0 (node v0 (node v2 (node v0 v0))))) (node v1 (node v0 (node v0 (node v2 (node v0 v0)))))))))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  exact absurd (congrArg sz e5.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.l _ _)))))

theorem ref264 (v0 v1 v2 v3 : Tr) : ¬ c4 v0 (node (node (node v1 (node v0 (node v0 (node v2 (node v0 v0))))) (node (node v1 (node v0 (node v0 (node v2 (node v0 v0))))) (node (node v1 (node v0 (node v0 (node v2 (node v0 v0))))) (node v3 (node (node v1 (node v0 (node v0 (node v2 (node v0 v0))))) (node v1 (node v0 (node v0 (node v2 (node v0 v0)))))))))) (node (node (node v1 (node v0 (node v0 (node v2 (node v0 v0))))) (node (node v1 (node v0 (node v0 (node v2 (node v0 v0))))) (node (node v1 (node v0 (node v0 (node v2 (node v0 v0))))) (node v3 (node (node v1 (node v0 (node v0 (node v2 (node v0 v0))))) (node v1 (node v0 (node v0 (node v2 (node v0 v0)))))))))) (node v1 (node (node (node v1 (node v0 (node v0 (node v2 (node v0 v0))))) (node (node v1 (node v0 (node v0 (node v2 (node v0 v0))))) (node (node v1 (node v0 (node v0 (node v2 (node v0 v0))))) (node v3 (node (node v1 (node v0 (node v0 (node v2 (node v0 v0))))) (node v1 (node v0 (node v0 (node v2 (node v0 v0)))))))))) (node (node v1 (node v0 (node v0 (node v2 (node v0 v0))))) (node (node v1 (node v0 (node v0 (node v2 (node v0 v0))))) (node (node v1 (node v0 (node v0 (node v2 (node v0 v0))))) (node v3 (node (node v1 (node v0 (node v0 (node v2 (node v0 v0))))) (node v1 (node v0 (node v0 (node v2 (node v0 v0)))))))))))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref265 (v0 v1 v2 v3 : Tr) : ¬ c5 v0 (node (node (node v1 (node v0 (node v0 (node v2 (node v0 v0))))) (node (node v1 (node v0 (node v0 (node v2 (node v0 v0))))) (node (node v1 (node v0 (node v0 (node v2 (node v0 v0))))) (node v3 (node (node v1 (node v0 (node v0 (node v2 (node v0 v0))))) (node v1 (node v0 (node v0 (node v2 (node v0 v0)))))))))) (node (node (node v1 (node v0 (node v0 (node v2 (node v0 v0))))) (node (node v1 (node v0 (node v0 (node v2 (node v0 v0))))) (node (node v1 (node v0 (node v0 (node v2 (node v0 v0))))) (node v3 (node (node v1 (node v0 (node v0 (node v2 (node v0 v0))))) (node v1 (node v0 (node v0 (node v2 (node v0 v0)))))))))) (node v1 (node (node (node v1 (node v0 (node v0 (node v2 (node v0 v0))))) (node (node v1 (node v0 (node v0 (node v2 (node v0 v0))))) (node (node v1 (node v0 (node v0 (node v2 (node v0 v0))))) (node v3 (node (node v1 (node v0 (node v0 (node v2 (node v0 v0))))) (node v1 (node v0 (node v0 (node v2 (node v0 v0)))))))))) (node (node v1 (node v0 (node v0 (node v2 (node v0 v0))))) (node (node v1 (node v0 (node v0 (node v2 (node v0 v0))))) (node (node v1 (node v0 (node v0 (node v2 (node v0 v0))))) (node v3 (node (node v1 (node v0 (node v0 (node v2 (node v0 v0))))) (node v1 (node v0 (node v0 (node v2 (node v0 v0)))))))))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c5_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref266 (v0 v1 v2 : Tr) (hv : NF (node v1 (node v1 (node v1 (node v2 (node v1 v1)))))) : ¬ c3 v0 v1 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := (eb).symm
  subst e2
  exact nf_c5 (nf_r (nf_l hv)) (c5_intro p1501 p1502 (node p1501 (node p1501 (node p1502 (node p1501 p1501)))))

theorem ref267 (v0 v1 v2 : Tr) : ¬ c1 (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v0 (node v0 (node v0 (node v1 (node v0 v0)))))))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v0 (node v0 (node v0 (node v1 (node v0 v0)))))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  exact absurd (congrArg sz e5.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref268 (v0 v1 v2 : Tr) : ¬ c2 (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v0 (node v0 (node v0 (node v1 (node v0 v0)))))))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v0 (node v0 (node v0 (node v1 (node v0 v0)))))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  exact absurd (congrArg sz e5.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref269 (v0 v1 v2 : Tr) : ¬ c3 (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v0 (node v0 (node v0 (node v1 (node v0 v0)))))))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v0 (node v0 (node v0 (node v1 (node v0 v0)))))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.2
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := (e6.1).symm
  subst e7
  have e8 := Tr.node.inj e6.2
  exact absurd (congrArg sz e8.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref270 (v0 v1 v2 : Tr) : ¬ c4 (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v0 (node v0 (node v0 (node v1 (node v0 v0)))))))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v0 (node v0 (node v0 (node v1 (node v0 v0)))))))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.2
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := (e6.1).symm
  subst e7
  have e8 := Tr.node.inj e6.2
  exact absurd (congrArg sz e8.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref271 (v0 v1 v2 : Tr) : ¬ c5 (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v0 (node v0 (node v0 (node v1 (node v0 v0)))))))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v0 (node v0 (node v0 (node v1 (node v0 v0)))))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.2
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := (e6.1).symm
  subst e7
  have e8 := Tr.node.inj e6.2
  exact absurd (congrArg sz e8.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref272 (v0 v1 v2 : Tr) : ¬ c1 v0 (node (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v0 (node v0 (node v0 (node v1 (node v0 v0)))))))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v0 (node v0 (node v0 (node v1 (node v0 v0))))))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref273 (v0 v1 v2 : Tr) : ¬ c2 v0 (node (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v0 (node v0 (node v0 (node v1 (node v0 v0)))))))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v0 (node v0 (node v0 (node v1 (node v0 v0))))))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref274 (v0 v1 v2 : Tr) : ¬ c3 v0 (node (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v0 (node v0 (node v0 (node v1 (node v0 v0)))))))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v0 (node v0 (node v0 (node v1 (node v0 v0))))))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  exact absurd (congrArg sz e5.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref275 (v0 v1 v2 : Tr) : ¬ c4 v0 (node (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v0 (node v0 (node v0 (node v1 (node v0 v0)))))))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v0 (node v0 (node v0 (node v1 (node v0 v0))))))))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref276 (v0 v1 v2 : Tr) : ¬ c5 v0 (node (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v0 (node v0 (node v0 (node v1 (node v0 v0)))))))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v0 (node v0 (node v0 (node v1 (node v0 v0))))))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c5_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref277 (v0 v1 v2 : Tr) : ¬ c1 (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v0 (node v0 (node v0 (node v1 (node v0 v0)))))))))) (node v0 (node (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v0 (node v0 (node v0 (node v1 (node v0 v0)))))))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v0 (node v0 (node v0 (node v1 (node v0 v0)))))))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.2
  have e6 := Tr.node.inj e5.1
  exact absurd (congrArg sz e6.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref278 (v0 v1 v2 : Tr) : ¬ c2 (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v0 (node v0 (node v0 (node v1 (node v0 v0)))))))))) (node v0 (node (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v0 (node v0 (node v0 (node v1 (node v0 v0)))))))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v0 (node v0 (node v0 (node v1 (node v0 v0)))))))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.2
  have e6 := Tr.node.inj e5.1
  exact absurd (congrArg sz e6.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref279 (v0 v1 v2 : Tr) : ¬ c3 (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v0 (node v0 (node v0 (node v1 (node v0 v0)))))))))) (node v0 (node (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v0 (node v0 (node v0 (node v1 (node v0 v0)))))))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v0 (node v0 (node v0 (node v1 (node v0 v0)))))))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.2
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := (e6.1).symm
  subst e7
  have e8 := Tr.node.inj e6.2
  exact absurd (congrArg sz e8.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref280 (v0 v1 v2 : Tr) : ¬ c4 (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v0 (node v0 (node v0 (node v1 (node v0 v0)))))))))) (node v0 (node (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v0 (node v0 (node v0 (node v1 (node v0 v0)))))))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v0 (node v0 (node v0 (node v1 (node v0 v0)))))))))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.2
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := (e6.1).symm
  subst e7
  have e8 := Tr.node.inj e6.2
  exact absurd (congrArg sz e8.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref281 (v0 v1 v2 : Tr) : ¬ c5 (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v0 (node v0 (node v0 (node v1 (node v0 v0)))))))))) (node v0 (node (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v0 (node v0 (node v0 (node v1 (node v0 v0)))))))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v0 (node v0 (node v0 (node v1 (node v0 v0)))))))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.2
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := (e6.1).symm
  subst e7
  have e8 := Tr.node.inj e6.2
  exact absurd (congrArg sz e8.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref282 (v0 v1 v2 : Tr) : ¬ c1 (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v0 (node v0 (node v0 (node v1 (node v0 v0)))))))))) (node (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v0 (node v0 (node v0 (node v1 (node v0 v0)))))))))) (node v0 (node (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v0 (node v0 (node v0 (node v1 (node v0 v0)))))))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v0 (node v0 (node v0 (node v1 (node v0 v0))))))))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref283 (v0 v1 v2 : Tr) : ¬ c2 (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v0 (node v0 (node v0 (node v1 (node v0 v0)))))))))) (node (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v0 (node v0 (node v0 (node v1 (node v0 v0)))))))))) (node v0 (node (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v0 (node v0 (node v0 (node v1 (node v0 v0)))))))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v0 (node v0 (node v0 (node v1 (node v0 v0))))))))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref284 (v0 v1 v2 : Tr) : ¬ c3 (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v0 (node v0 (node v0 (node v1 (node v0 v0)))))))))) (node (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v0 (node v0 (node v0 (node v1 (node v0 v0)))))))))) (node v0 (node (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v0 (node v0 (node v0 (node v1 (node v0 v0)))))))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v0 (node v0 (node v0 (node v1 (node v0 v0))))))))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.2
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := (e6.1).symm
  subst e7
  have e8 := Tr.node.inj e6.2
  exact absurd (congrArg sz e8.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref285 (v0 v1 v2 : Tr) : ¬ c4 (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v0 (node v0 (node v0 (node v1 (node v0 v0)))))))))) (node (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v0 (node v0 (node v0 (node v1 (node v0 v0)))))))))) (node v0 (node (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v0 (node v0 (node v0 (node v1 (node v0 v0)))))))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v0 (node v0 (node v0 (node v1 (node v0 v0))))))))))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.2
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := (e6.1).symm
  subst e7
  have e8 := Tr.node.inj e6.2
  exact absurd (congrArg sz e8.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref286 (v0 v1 v2 : Tr) : ¬ c5 (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v0 (node v0 (node v0 (node v1 (node v0 v0)))))))))) (node (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v0 (node v0 (node v0 (node v1 (node v0 v0)))))))))) (node v0 (node (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v0 (node v0 (node v0 (node v1 (node v0 v0)))))))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v0 (node v0 (node v0 (node v1 (node v0 v0))))))))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.2
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := (e6.1).symm
  subst e7
  have e8 := Tr.node.inj e6.2
  exact absurd (congrArg sz e8.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref287 (v0 v1 v2 : Tr) : ¬ c1 (node v0 (node v0 (node v1 (node v0 v0)))) (node (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v0 (node v0 (node v0 (node v1 (node v0 v0)))))))))) (node (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v0 (node v0 (node v0 (node v1 (node v0 v0)))))))))) (node v0 (node (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v0 (node v0 (node v0 (node v1 (node v0 v0)))))))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v0 (node v0 (node v0 (node v1 (node v0 v0)))))))))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  exact absurd (congrArg sz e5.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref288 (v0 v1 v2 : Tr) : ¬ c2 (node v0 (node v0 (node v1 (node v0 v0)))) (node (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v0 (node v0 (node v0 (node v1 (node v0 v0)))))))))) (node (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v0 (node v0 (node v0 (node v1 (node v0 v0)))))))))) (node v0 (node (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v0 (node v0 (node v0 (node v1 (node v0 v0)))))))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v0 (node v0 (node v0 (node v1 (node v0 v0)))))))))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  exact absurd (congrArg sz e5.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref289 (v0 v1 v2 : Tr) : ¬ c3 (node v0 (node v0 (node v1 (node v0 v0)))) (node (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v0 (node v0 (node v0 (node v1 (node v0 v0)))))))))) (node (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v0 (node v0 (node v0 (node v1 (node v0 v0)))))))))) (node v0 (node (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v0 (node v0 (node v0 (node v1 (node v0 v0)))))))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v0 (node v0 (node v0 (node v1 (node v0 v0)))))))))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.2
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj eb
  have e7 := e6.1
  subst e7
  have e8 := Tr.node.inj e6.2
  have e9 := Tr.node.inj e8.1
  exact absurd (congrArg sz e9.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref290 (v0 v1 v2 : Tr) : ¬ c4 (node v0 (node v0 (node v1 (node v0 v0)))) (node (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v0 (node v0 (node v0 (node v1 (node v0 v0)))))))))) (node (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v0 (node v0 (node v0 (node v1 (node v0 v0)))))))))) (node v0 (node (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v0 (node v0 (node v0 (node v1 (node v0 v0)))))))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v0 (node v0 (node v0 (node v1 (node v0 v0)))))))))))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.2
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj eb
  exact absurd (congrArg sz e6.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref291 (v0 v1 v2 : Tr) : ¬ c5 (node v0 (node v0 (node v1 (node v0 v0)))) (node (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v0 (node v0 (node v0 (node v1 (node v0 v0)))))))))) (node (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v0 (node v0 (node v0 (node v1 (node v0 v0)))))))))) (node v0 (node (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v0 (node v0 (node v0 (node v1 (node v0 v0)))))))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v0 (node v0 (node v0 (node v1 (node v0 v0)))))))))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.2
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj eb
  have e7 := e6.1
  subst e7
  have e8 := Tr.node.inj e6.2
  exact absurd (congrArg sz e8.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref292 (v0 v1 v2 : Tr) : ¬ c1 (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v0 (node v0 (node v0 (node v1 (node v0 v0)))))))))) (node (node v0 (node v0 (node v1 (node v0 v0)))) (node (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v0 (node v0 (node v0 (node v1 (node v0 v0)))))))))) (node (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v0 (node v0 (node v0 (node v1 (node v0 v0)))))))))) (node v0 (node (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v0 (node v0 (node v0 (node v1 (node v0 v0)))))))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v0 (node v0 (node v0 (node v1 (node v0 v0))))))))))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.2
  have e6 := Tr.node.inj e5.2
  exact absurd (congrArg sz e6.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref293 (v0 v1 v2 v3 : Tr) : ¬ c1 (node v0 (node v0 (node v1 (node v0 v0)))) (node (node (node v2 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v2 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v2 (node v0 (node v0 (node v1 (node v0 v0))))) (node v3 (node (node v2 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node v0 (node v0 (node v1 (node v0 v0)))))))))) (node (node (node v2 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v2 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v2 (node v0 (node v0 (node v1 (node v0 v0))))) (node v3 (node (node v2 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node v0 (node v0 (node v1 (node v0 v0)))))))))) (node v2 (node (node (node v2 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v2 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v2 (node v0 (node v0 (node v1 (node v0 v0))))) (node v3 (node (node v2 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node v0 (node v0 (node v1 (node v0 v0)))))))))) (node (node v2 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v2 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v2 (node v0 (node v0 (node v1 (node v0 v0))))) (node v3 (node (node v2 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node v0 (node v0 (node v1 (node v0 v0)))))))))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  exact absurd (congrArg sz e5.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref294 (v0 v1 v2 v3 : Tr) : ¬ c2 (node v0 (node v0 (node v1 (node v0 v0)))) (node (node (node v2 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v2 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v2 (node v0 (node v0 (node v1 (node v0 v0))))) (node v3 (node (node v2 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node v0 (node v0 (node v1 (node v0 v0)))))))))) (node (node (node v2 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v2 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v2 (node v0 (node v0 (node v1 (node v0 v0))))) (node v3 (node (node v2 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node v0 (node v0 (node v1 (node v0 v0)))))))))) (node v2 (node (node (node v2 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v2 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v2 (node v0 (node v0 (node v1 (node v0 v0))))) (node v3 (node (node v2 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node v0 (node v0 (node v1 (node v0 v0)))))))))) (node (node v2 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v2 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v2 (node v0 (node v0 (node v1 (node v0 v0))))) (node v3 (node (node v2 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node v0 (node v0 (node v1 (node v0 v0)))))))))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  exact absurd (congrArg sz e5.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref295 (v0 v1 v2 v3 : Tr) : ¬ c3 (node v0 (node v0 (node v1 (node v0 v0)))) (node (node (node v2 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v2 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v2 (node v0 (node v0 (node v1 (node v0 v0))))) (node v3 (node (node v2 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node v0 (node v0 (node v1 (node v0 v0)))))))))) (node (node (node v2 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v2 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v2 (node v0 (node v0 (node v1 (node v0 v0))))) (node v3 (node (node v2 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node v0 (node v0 (node v1 (node v0 v0)))))))))) (node v2 (node (node (node v2 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v2 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v2 (node v0 (node v0 (node v1 (node v0 v0))))) (node v3 (node (node v2 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node v0 (node v0 (node v1 (node v0 v0)))))))))) (node (node v2 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v2 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v2 (node v0 (node v0 (node v1 (node v0 v0))))) (node v3 (node (node v2 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node v0 (node v0 (node v1 (node v0 v0)))))))))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.2
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj eb
  have e7 := e6.1
  subst e7
  have e8 := Tr.node.inj e6.2
  have e9 := Tr.node.inj e8.1
  exact absurd (congrArg sz e9.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref296 (v0 v1 v2 v3 : Tr) : ¬ c4 (node v0 (node v0 (node v1 (node v0 v0)))) (node (node (node v2 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v2 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v2 (node v0 (node v0 (node v1 (node v0 v0))))) (node v3 (node (node v2 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node v0 (node v0 (node v1 (node v0 v0)))))))))) (node (node (node v2 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v2 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v2 (node v0 (node v0 (node v1 (node v0 v0))))) (node v3 (node (node v2 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node v0 (node v0 (node v1 (node v0 v0)))))))))) (node v2 (node (node (node v2 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v2 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v2 (node v0 (node v0 (node v1 (node v0 v0))))) (node v3 (node (node v2 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node v0 (node v0 (node v1 (node v0 v0)))))))))) (node (node v2 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v2 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v2 (node v0 (node v0 (node v1 (node v0 v0))))) (node v3 (node (node v2 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node v0 (node v0 (node v1 (node v0 v0)))))))))))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.2
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj eb
  exact absurd (congrArg sz e6.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.l _ _)))))

theorem ref297 (v0 v1 v2 v3 : Tr) : ¬ c5 (node v0 (node v0 (node v1 (node v0 v0)))) (node (node (node v2 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v2 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v2 (node v0 (node v0 (node v1 (node v0 v0))))) (node v3 (node (node v2 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node v0 (node v0 (node v1 (node v0 v0)))))))))) (node (node (node v2 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v2 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v2 (node v0 (node v0 (node v1 (node v0 v0))))) (node v3 (node (node v2 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node v0 (node v0 (node v1 (node v0 v0)))))))))) (node v2 (node (node (node v2 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v2 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v2 (node v0 (node v0 (node v1 (node v0 v0))))) (node v3 (node (node v2 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node v0 (node v0 (node v1 (node v0 v0)))))))))) (node (node v2 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v2 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v2 (node v0 (node v0 (node v1 (node v0 v0))))) (node v3 (node (node v2 (node v0 (node v0 (node v1 (node v0 v0))))) (node v2 (node v0 (node v0 (node v1 (node v0 v0)))))))))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.2
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj eb
  have e7 := e6.1
  subst e7
  have e8 := Tr.node.inj e6.2
  exact absurd (congrArg sz e8.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.l _ _)))))

theorem ref298 (v0 v1 : Tr) : ¬ c1 (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref299 (v0 v1 : Tr) : ¬ c2 (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref300 (v0 v1 : Tr) : ¬ c3 (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.2
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := (e6.1).symm
  subst e7
  exact absurd (congrArg sz e6.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref301 (v0 v1 : Tr) : ¬ c4 (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.2
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := (e6.1).symm
  subst e7
  exact absurd (congrArg sz e6.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref302 (v0 v1 : Tr) : ¬ c5 (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.2
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := (e6.1).symm
  subst e7
  exact absurd (congrArg sz e6.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref303 (v0 v1 v2 : Tr) : ¬ c1 (node v0 v1) (node (node v1 (node v1 (node v1 (node v2 (node v1 v1))))) (node v1 (node v1 (node v1 (node v2 (node v1 v1)))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.r _ _)))

theorem ref304 (v0 v1 v2 : Tr) : ¬ c2 (node v0 v1) (node (node v1 (node v1 (node v1 (node v2 (node v1 v1))))) (node v1 (node v1 (node v1 (node v2 (node v1 v1)))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.r _ _)))

theorem ref305 (v0 v1 v2 : Tr) : ¬ c3 (node v0 v1) (node (node v1 (node v1 (node v1 (node v2 (node v1 v1))))) (node v1 (node v1 (node v1 (node v2 (node v1 v1)))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := (e1.2).symm
  subst e3
  have e4 := Tr.node.inj eb
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := Tr.node.inj e6.1
  have e8 := Tr.node.inj e7.2
  have e9 := (e8.1).symm
  subst e9
  have e10 := Tr.node.inj e8.2
  exact absurd (congrArg sz e10.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref306 (v0 v1 v2 : Tr) : ¬ c4 (node v0 v1) (node (node v1 (node v1 (node v1 (node v2 (node v1 v1))))) (node v1 (node v1 (node v1 (node v2 (node v1 v1)))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := (e1.2).symm
  subst e3
  have e4 := Tr.node.inj eb
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref307 (v0 v1 v2 : Tr) : ¬ c5 (node v0 v1) (node (node v1 (node v1 (node v1 (node v2 (node v1 v1))))) (node v1 (node v1 (node v1 (node v2 (node v1 v1)))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := (e1.2).symm
  subst e3
  have e4 := Tr.node.inj eb
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  exact absurd (congrArg sz e6.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref308 (v0 v1 v2 : Tr) : ¬ c1 (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v2 v0) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v0 (node v0 (node v0 (node v1 (node v0 v0))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.2
  exact absurd (congrArg sz e5.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref309 (v0 v1 v2 : Tr) : ¬ c2 (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v2 v0) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v0 (node v0 (node v0 (node v1 (node v0 v0))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.2
  exact absurd (congrArg sz e5.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref310 (v0 v1 v2 : Tr) : ¬ c3 (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v2 v0) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v0 (node v0 (node v0 (node v1 (node v0 v0))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.2
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := (e6.1).symm
  subst e7
  exact absurd (congrArg sz e6.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref311 (v0 v1 v2 : Tr) : ¬ c4 (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v2 v0) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v0 (node v0 (node v0 (node v1 (node v0 v0))))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.2
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := (e6.1).symm
  subst e7
  exact absurd (congrArg sz e6.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref312 (v0 v1 v2 : Tr) : ¬ c5 (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v2 v0) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v0 (node v0 (node v0 (node v1 (node v0 v0))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.2
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := (e6.1).symm
  subst e7
  exact absurd (congrArg sz e6.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref313 (v0 v1 v2 : Tr) : ¬ c1 (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v2 v0) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v0 (node v0 (node v0 (node v1 (node v0 v0)))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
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

theorem ref314 (v0 v1 v2 : Tr) : ¬ c2 (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v2 v0) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v0 (node v0 (node v0 (node v1 (node v0 v0)))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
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

theorem ref315 (v0 v1 v2 : Tr) : ¬ c3 (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v2 v0) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v0 (node v0 (node v0 (node v1 (node v0 v0)))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.2
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := (e6.1).symm
  subst e7
  exact absurd (congrArg sz e6.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref316 (v0 v1 v2 : Tr) : ¬ c4 (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v2 v0) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v0 (node v0 (node v0 (node v1 (node v0 v0)))))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.2
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := (e6.1).symm
  subst e7
  exact absurd (congrArg sz e6.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref317 (v0 v1 v2 : Tr) : ¬ c5 (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node (node v2 v0) (node (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) (node v0 (node v0 (node v0 (node v1 (node v0 v0)))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.2
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := (e6.1).symm
  subst e7
  exact absurd (congrArg sz e6.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref318 (v0 v1 v2 : Tr) : ¬ c1 v0 (node (node v1 (node v1 (node v1 (node v2 (node v1 v1))))) (node (node v1 (node v1 (node v1 (node v2 (node v1 v1))))) (node (node v0 v1) (node (node v1 (node v1 (node v1 (node v2 (node v1 v1))))) (node v1 (node v1 (node v1 (node v2 (node v1 v1))))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := Tr.node.inj e6.1
  exact absurd (congrArg sz e7.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref319 (v0 v1 v2 : Tr) : ¬ c2 v0 (node (node v1 (node v1 (node v1 (node v2 (node v1 v1))))) (node (node v1 (node v1 (node v1 (node v2 (node v1 v1))))) (node (node v0 v1) (node (node v1 (node v1 (node v1 (node v2 (node v1 v1))))) (node v1 (node v1 (node v1 (node v2 (node v1 v1))))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := Tr.node.inj e6.1
  exact absurd (congrArg sz e7.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref320 (v0 v1 v2 : Tr) : ¬ c3 v0 (node (node v1 (node v1 (node v1 (node v2 (node v1 v1))))) (node (node v1 (node v1 (node v1 (node v2 (node v1 v1))))) (node (node v0 v1) (node (node v1 (node v1 (node v1 (node v2 (node v1 v1))))) (node v1 (node v1 (node v1 (node v2 (node v1 v1))))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  have e7 := Tr.node.inj e5.2
  have e8 := Tr.node.inj e7.2
  have e9 := e8.1
  subst e9
  have e10 := Tr.node.inj e8.2
  have e11 := (e10.1).symm
  subst e11
  exact absurd (congrArg sz e10.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref321 (v0 v1 v2 : Tr) : ¬ c4 v0 (node (node v1 (node v1 (node v1 (node v2 (node v1 v1))))) (node (node v1 (node v1 (node v1 (node v2 (node v1 v1))))) (node (node v0 v1) (node (node v1 (node v1 (node v1 (node v2 (node v1 v1))))) (node v1 (node v1 (node v1 (node v2 (node v1 v1))))))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.2
  have e6 := Tr.node.inj e5.1
  exact absurd (congrArg sz e6.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref322 (v0 v1 v2 : Tr) : ¬ c5 v0 (node (node v1 (node v1 (node v1 (node v2 (node v1 v1))))) (node (node v1 (node v1 (node v1 (node v2 (node v1 v1))))) (node (node v0 v1) (node (node v1 (node v1 (node v1 (node v2 (node v1 v1))))) (node v1 (node v1 (node v1 (node v2 (node v1 v1))))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c5_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := Tr.node.inj e6.1
  exact absurd (congrArg sz e7.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref323 (v0 v1 v2 : Tr) : ¬ c1 (node v0 (node v0 (node (node v1 v2) (node v0 v0)))) (node v0 (node v0 (node (node v1 v2) (node v0 v0)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref324 (v0 v1 v2 : Tr) : ¬ c2 (node v0 (node v0 (node (node v1 v2) (node v0 v0)))) (node v0 (node v0 (node (node v1 v2) (node v0 v0)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref325 (v0 v1 v2 : Tr) : ¬ c3 (node v0 (node v0 (node (node v1 v2) (node v0 v0)))) (node v0 (node v0 (node (node v1 v2) (node v0 v0)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.2
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj eb
  have e7 := e6.1
  subst e7
  have e8 := Tr.node.inj e6.2
  exact absurd (congrArg sz e8.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref326 (v0 v1 v2 : Tr) : ¬ c4 (node v0 (node v0 (node (node v1 v2) (node v0 v0)))) (node v0 (node v0 (node (node v1 v2) (node v0 v0)))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.2
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj eb
  have e7 := Tr.node.inj e6.2
  have e8 := Tr.node.inj e7.2
  have e9 := e8.1
  subst e9
  have e10 := Tr.node.inj e8.2
  have e11 := Tr.node.inj e10.2
  exact absurd (congrArg sz e11.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref327 (v0 v1 v2 : Tr) : ¬ c5 (node v0 (node v0 (node (node v1 v2) (node v0 v0)))) (node v0 (node v0 (node (node v1 v2) (node v0 v0)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.2
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj eb
  have e7 := e6.1
  subst e7
  have e8 := Tr.node.inj e6.2
  have e9 := Tr.node.inj e8.2
  have e10 := e9.1
  subst e10
  have e11 := Tr.node.inj e9.2
  have e12 := Tr.node.inj e11.2
  exact absurd (congrArg sz e12.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref328 (v0 v1 v2 : Tr) : ¬ c1 v0 (node (node v1 (node v1 (node (node v0 v2) (node v1 v1)))) (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := (e4.1).symm
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := Tr.node.inj e6.2
  have e8 := Tr.node.inj e7.1
  exact absurd (congrArg sz e8.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref329 (v0 v1 : Tr) : ¬ c1 (node v0 (node v0 (node (node v0 v1) (node v0 v0)))) (node (node v0 (node v0 (node (node v0 v1) (node v0 v0)))) (node v0 (node v0 (node (node v0 v1) (node v0 v0))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref330 (v0 v1 : Tr) : ¬ c2 (node v0 (node v0 (node (node v0 v1) (node v0 v0)))) (node (node v0 (node v0 (node (node v0 v1) (node v0 v0)))) (node v0 (node v0 (node (node v0 v1) (node v0 v0))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref331 (v0 v1 : Tr) : ¬ c3 (node v0 (node v0 (node (node v0 v1) (node v0 v0)))) (node (node v0 (node v0 (node (node v0 v1) (node v0 v0)))) (node v0 (node v0 (node (node v0 v1) (node v0 v0))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.2
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj eb
  have e7 := e6.1
  subst e7
  have e8 := Tr.node.inj e6.2
  exact absurd (congrArg sz e8.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref332 (v0 v1 : Tr) : ¬ c4 (node v0 (node v0 (node (node v0 v1) (node v0 v0)))) (node (node v0 (node v0 (node (node v0 v1) (node v0 v0)))) (node v0 (node v0 (node (node v0 v1) (node v0 v0))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.2
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj eb
  exact absurd (congrArg sz e6.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref333 (v0 v1 : Tr) : ¬ c1 (node v0 (node v0 (node (node v0 v1) (node v0 v0)))) (node v0 (node v0 (node v0 (node (node v0 v1) (node v0 v0))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref334 (v0 v1 : Tr) : ¬ c2 (node v0 (node v0 (node (node v0 v1) (node v0 v0)))) (node v0 (node v0 (node v0 (node (node v0 v1) (node v0 v0))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref335 (v0 v1 : Tr) : ¬ c3 (node v0 (node v0 (node (node v0 v1) (node v0 v0)))) (node v0 (node v0 (node v0 (node (node v0 v1) (node v0 v0))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.2
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj eb
  have e7 := e6.1
  subst e7
  have e8 := Tr.node.inj e6.2
  exact absurd (congrArg sz e8.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref336 (v0 v1 v2 : Tr) : ¬ c3 v0 (node (node v1 (node v1 (node (node v0 v2) (node v1 v1)))) (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := (e4.1).symm
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := Tr.node.inj e6.2
  exact absurd (congrArg sz e7.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref337 (v0 v1 v2 : Tr) : ¬ c4 v0 (node (node v1 (node v1 (node (node v0 v2) (node v1 v1)))) (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref338 (v0 v1 v2 : Tr) : ¬ c5 v0 (node (node v1 (node v1 (node (node v0 v2) (node v1 v1)))) (node v1 (node v1 (node (node v0 v2) (node v1 v1))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c5_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := Tr.node.inj e6.2
  exact absurd (congrArg sz e7.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tr (Psub.l _ _))))))

theorem ref339 (v0 v1 v2 : Tr) : ¬ c1 (node v0 (node v0 (node (node v1 v2) (node v0 v0)))) (node v1 (node (node v0 (node v0 (node (node v1 v2) (node v0 v0)))) (node v0 (node v0 (node (node v1 v2) (node v0 v0)))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.2
  exact absurd (congrArg sz e5.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref340 (v0 v1 v2 : Tr) : ¬ c2 (node v0 (node v0 (node (node v1 v2) (node v0 v0)))) (node v1 (node (node v0 (node v0 (node (node v1 v2) (node v0 v0)))) (node v0 (node v0 (node (node v1 v2) (node v0 v0)))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.2
  exact absurd (congrArg sz e5.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref341 (v0 v1 v2 : Tr) : ¬ c3 (node v0 (node v0 (node (node v1 v2) (node v0 v0)))) (node v1 (node (node v0 (node v0 (node (node v1 v2) (node v0 v0)))) (node v0 (node v0 (node (node v1 v2) (node v0 v0)))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.2
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj eb
  have e7 := e6.1
  subst e7
  have e8 := Tr.node.inj e6.2
  have e9 := Tr.node.inj e8.2
  exact absurd (congrArg sz e9.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref342 (v0 v1 v2 : Tr) : ¬ c4 (node v0 (node v0 (node (node v1 v2) (node v0 v0)))) (node v1 (node (node v0 (node v0 (node (node v1 v2) (node v0 v0)))) (node v0 (node v0 (node (node v1 v2) (node v0 v0)))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.2
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj eb
  have e7 := (e6.1).symm
  subst e7
  have e8 := Tr.node.inj e6.2
  exact absurd (congrArg sz e8.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref343 (v0 v1 v2 : Tr) : ¬ c5 (node v0 (node v0 (node (node v1 v2) (node v0 v0)))) (node v1 (node (node v0 (node v0 (node (node v1 v2) (node v0 v0)))) (node v0 (node v0 (node (node v1 v2) (node v0 v0)))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.2
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj eb
  have e7 := e6.1
  subst e7
  have e8 := Tr.node.inj e6.2
  exact absurd (congrArg sz e8.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref344 (v0 v1 v2 : Tr) : ¬ c1 (node v0 (node v0 (node (node v1 v2) (node v0 v0)))) (node (node v0 (node v0 (node (node v1 v2) (node v0 v0)))) (node v1 (node (node v0 (node v0 (node (node v1 v2) (node v0 v0)))) (node v0 (node v0 (node (node v1 v2) (node v0 v0))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref345 (v0 v1 v2 : Tr) : ¬ c2 (node v0 (node v0 (node (node v1 v2) (node v0 v0)))) (node (node v0 (node v0 (node (node v1 v2) (node v0 v0)))) (node v1 (node (node v0 (node v0 (node (node v1 v2) (node v0 v0)))) (node v0 (node v0 (node (node v1 v2) (node v0 v0))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref346 (v0 v1 v2 : Tr) : ¬ c3 (node v0 (node v0 (node (node v1 v2) (node v0 v0)))) (node (node v0 (node v0 (node (node v1 v2) (node v0 v0)))) (node v1 (node (node v0 (node v0 (node (node v1 v2) (node v0 v0)))) (node v0 (node v0 (node (node v1 v2) (node v0 v0))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.2
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj eb
  have e7 := e6.1
  subst e7
  have e8 := Tr.node.inj e6.2
  exact absurd (congrArg sz e8.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref347 (v0 v1 v2 : Tr) : ¬ c4 (node v0 (node v0 (node (node v1 v2) (node v0 v0)))) (node (node v0 (node v0 (node (node v1 v2) (node v0 v0)))) (node v1 (node (node v0 (node v0 (node (node v1 v2) (node v0 v0)))) (node v0 (node v0 (node (node v1 v2) (node v0 v0))))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.2
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj eb
  exact absurd (congrArg sz e6.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref348 (v0 v1 v2 : Tr) : ¬ c5 (node v0 (node v0 (node (node v1 v2) (node v0 v0)))) (node (node v0 (node v0 (node (node v1 v2) (node v0 v0)))) (node v1 (node (node v0 (node v0 (node (node v1 v2) (node v0 v0)))) (node v0 (node v0 (node (node v1 v2) (node v0 v0))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.2
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj eb
  have e7 := e6.1
  subst e7
  have e8 := Tr.node.inj e6.2
  have e9 := (e8.1).symm
  subst e9
  have e10 := Tr.node.inj e8.2
  exact absurd (congrArg sz e10.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref349 (v0 v1 v2 : Tr) : ¬ c1 v0 (node (node v0 (node v0 (node (node v1 v2) (node v0 v0)))) (node (node v0 (node v0 (node (node v1 v2) (node v0 v0)))) (node v1 (node (node v0 (node v0 (node (node v1 v2) (node v0 v0)))) (node v0 (node v0 (node (node v1 v2) (node v0 v0)))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref350 (v0 v1 v2 : Tr) : ¬ c2 v0 (node (node v0 (node v0 (node (node v1 v2) (node v0 v0)))) (node (node v0 (node v0 (node (node v1 v2) (node v0 v0)))) (node v1 (node (node v0 (node v0 (node (node v1 v2) (node v0 v0)))) (node v0 (node v0 (node (node v1 v2) (node v0 v0)))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref351 (v0 v1 v2 : Tr) : ¬ c3 v0 (node (node v0 (node v0 (node (node v1 v2) (node v0 v0)))) (node (node v0 (node v0 (node (node v1 v2) (node v0 v0)))) (node v1 (node (node v0 (node v0 (node (node v1 v2) (node v0 v0)))) (node v0 (node v0 (node (node v1 v2) (node v0 v0)))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  exact absurd (congrArg sz e5.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref352 (v0 v1 v2 : Tr) : ¬ c4 v0 (node (node v0 (node v0 (node (node v1 v2) (node v0 v0)))) (node (node v0 (node v0 (node (node v1 v2) (node v0 v0)))) (node v1 (node (node v0 (node v0 (node (node v1 v2) (node v0 v0)))) (node v0 (node v0 (node (node v1 v2) (node v0 v0)))))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref353 (v0 v1 v2 : Tr) : ¬ c5 v0 (node (node v0 (node v0 (node (node v1 v2) (node v0 v0)))) (node (node v0 (node v0 (node (node v1 v2) (node v0 v0)))) (node v1 (node (node v0 (node v0 (node (node v1 v2) (node v0 v0)))) (node v0 (node v0 (node (node v1 v2) (node v0 v0)))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c5_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref354 (v0 v1 : Tr) : ¬ c1 (node v0 (node v0 (node v1 (node v0 v0)))) (node v0 (node v0 (node v1 (node v0 v0)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref355 (v0 v1 : Tr) : ¬ c2 (node v0 (node v0 (node v1 (node v0 v0)))) (node v0 (node v0 (node v1 (node v0 v0)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref356 (v0 v1 : Tr) : ¬ c3 (node v0 (node v0 (node v1 (node v0 v0)))) (node v0 (node v0 (node v1 (node v0 v0)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.2
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj eb
  have e7 := e6.1
  subst e7
  have e8 := Tr.node.inj e6.2
  exact absurd (congrArg sz e8.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref357 (v0 v1 : Tr) : ¬ c4 (node v0 (node v0 (node v1 (node v0 v0)))) (node v0 (node v0 (node v1 (node v0 v0)))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.2
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj eb
  have e7 := Tr.node.inj e6.2
  have e8 := Tr.node.inj e7.2
  have e9 := (e8.1).symm
  subst e9
  have e10 := Tr.node.inj e8.2
  exact absurd (congrArg sz e10.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref358 (v0 v1 : Tr) : ¬ c5 (node v0 (node v0 (node v1 (node v0 v0)))) (node v0 (node v0 (node v1 (node v0 v0)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.2
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj eb
  have e7 := e6.1
  subst e7
  have e8 := Tr.node.inj e6.2
  have e9 := Tr.node.inj e8.2
  have e10 := (e9.1).symm
  subst e10
  have e11 := Tr.node.inj e9.2
  exact absurd (congrArg sz e11.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref359 (v0 v1 v2 : Tr) : ¬ c1 v0 (node (node v1 (node v1 (node v2 (node v1 v1)))) (node v1 (node v1 (node v2 (node v1 v1))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := (e4.1).symm
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := Tr.node.inj e6.2
  exact absurd (congrArg sz e7.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tr (Psub.l _ _))))))

theorem ref360 (v0 v1 : Tr) : ¬ c1 (node v0 (node v0 (node v1 (node v0 v0)))) (node (node v0 (node v0 (node v1 (node v0 v0)))) (node v0 (node v0 (node v1 (node v0 v0))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref361 (v0 v1 : Tr) : ¬ c2 (node v0 (node v0 (node v1 (node v0 v0)))) (node (node v0 (node v0 (node v1 (node v0 v0)))) (node v0 (node v0 (node v1 (node v0 v0))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref362 (v0 v1 : Tr) : ¬ c3 (node v0 (node v0 (node v1 (node v0 v0)))) (node (node v0 (node v0 (node v1 (node v0 v0)))) (node v0 (node v0 (node v1 (node v0 v0))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.2
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj eb
  have e7 := e6.1
  subst e7
  have e8 := Tr.node.inj e6.2
  exact absurd (congrArg sz e8.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref363 (v0 v1 : Tr) : ¬ c4 (node v0 (node v0 (node v1 (node v0 v0)))) (node (node v0 (node v0 (node v1 (node v0 v0)))) (node v0 (node v0 (node v1 (node v0 v0))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.2
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj eb
  exact absurd (congrArg sz e6.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref364 (v0 v1 : Tr) : ¬ c1 (node v0 (node v0 (node v1 (node v0 v0)))) (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref365 (v0 v1 : Tr) : ¬ c2 (node v0 (node v0 (node v1 (node v0 v0)))) (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref366 (v0 v1 : Tr) : ¬ c3 (node v0 (node v0 (node v1 (node v0 v0)))) (node v0 (node v0 (node v0 (node v1 (node v0 v0))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.2
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj eb
  have e7 := e6.1
  subst e7
  have e8 := Tr.node.inj e6.2
  exact absurd (congrArg sz e8.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref367 (v0 v1 v2 : Tr) : ¬ c3 v0 (node (node v1 (node v1 (node v2 (node v1 v1)))) (node v1 (node v1 (node v2 (node v1 v1))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := (e4.1).symm
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := Tr.node.inj e6.2
  have e8 := e7.1
  subst e8
  have e9 := Tr.node.inj e7.2
  exact absurd (congrArg sz e9.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref368 (v0 v1 v2 : Tr) : ¬ c4 v0 (node (node v1 (node v1 (node v2 (node v1 v1)))) (node v1 (node v1 (node v2 (node v1 v1))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref369 (v0 v1 : Tr) : ¬ c1 v0 (node v0 (node v0 (node v1 (node v0 v0)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.2
  have e6 := (e5.1).symm
  subst e6
  have e7 := Tr.node.inj e5.2
  exact absurd (congrArg sz e7.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref370 (v0 v1 : Tr) : ¬ c2 v0 (node v0 (node v0 (node v1 (node v0 v0)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.2
  have e6 := (e5.1).symm
  subst e6
  have e7 := Tr.node.inj e5.2
  have e8 := e7.1
  subst e8
  exact absurd (congrArg sz e7.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref371 (v0 v1 : Tr) : ¬ c3 v0 (node v0 (node v0 (node v1 (node v0 v0)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.2
  have e6 := (e5.1).symm
  subst e6
  have e7 := Tr.node.inj e5.2
  exact absurd (congrArg sz e7.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref372 (v0 v1 : Tr) : ¬ c4 v0 (node v0 (node v0 (node v1 (node v0 v0)))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref373 (v0 v1 : Tr) : ¬ c5 v0 (node v0 (node v0 (node v1 (node v0 v0)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c5_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref374 (v0 v1 v2 : Tr) : ¬ c1 (node v0 (node v0 (node v1 (node v0 v0)))) (node v2 (node (node v0 (node v0 (node v1 (node v0 v0)))) (node v0 (node v0 (node v1 (node v0 v0)))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.2
  exact absurd (congrArg sz e5.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref375 (v0 v1 v2 : Tr) : ¬ c2 (node v0 (node v0 (node v1 (node v0 v0)))) (node v2 (node (node v0 (node v0 (node v1 (node v0 v0)))) (node v0 (node v0 (node v1 (node v0 v0)))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.2
  exact absurd (congrArg sz e5.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref376 (v0 v1 v2 : Tr) : ¬ c3 (node v0 (node v0 (node v1 (node v0 v0)))) (node v2 (node (node v0 (node v0 (node v1 (node v0 v0)))) (node v0 (node v0 (node v1 (node v0 v0)))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.2
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj eb
  have e7 := e6.1
  subst e7
  have e8 := Tr.node.inj e6.2
  have e9 := Tr.node.inj e8.2
  exact absurd (congrArg sz e9.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref377 (v0 v1 v2 : Tr) : ¬ c4 (node v0 (node v0 (node v1 (node v0 v0)))) (node v2 (node (node v0 (node v0 (node v1 (node v0 v0)))) (node v0 (node v0 (node v1 (node v0 v0)))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.2
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj eb
  have e7 := (e6.1).symm
  subst e7
  have e8 := Tr.node.inj e6.2
  exact absurd (congrArg sz e8.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref378 (v0 v1 v2 : Tr) : ¬ c5 (node v0 (node v0 (node v1 (node v0 v0)))) (node v2 (node (node v0 (node v0 (node v1 (node v0 v0)))) (node v0 (node v0 (node v1 (node v0 v0)))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.2
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj eb
  have e7 := e6.1
  subst e7
  have e8 := Tr.node.inj e6.2
  exact absurd (congrArg sz e8.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref379 (v0 v1 v2 : Tr) : ¬ c1 (node v0 (node v0 (node v1 (node v0 v0)))) (node (node v0 (node v0 (node v1 (node v0 v0)))) (node v2 (node (node v0 (node v0 (node v1 (node v0 v0)))) (node v0 (node v0 (node v1 (node v0 v0))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := (e4.1).symm
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := Tr.node.inj e6.2
  exact absurd (congrArg sz e7.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref380 (v0 v1 v2 : Tr) : ¬ c2 (node v0 (node v0 (node v1 (node v0 v0)))) (node (node v0 (node v0 (node v1 (node v0 v0)))) (node v2 (node (node v0 (node v0 (node v1 (node v0 v0)))) (node v0 (node v0 (node v1 (node v0 v0))))))) := by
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
  have e7 := Tr.node.inj e6.2
  have e8 := e7.1
  subst e8
  have e9 := Tr.node.inj e7.2
  exact absurd (congrArg sz e9.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref381 (v0 v1 v2 : Tr) (hn : ¬ c5 v2 (node (node v0 (node v0 (node v1 (node v0 v0)))) (node v0 (node v0 (node v1 (node v0 v0)))))) : ¬ c3 (node v0 (node v0 (node v1 (node v0 v0)))) (node (node v0 (node v0 (node v1 (node v0 v0)))) (node v2 (node (node v0 (node v0 (node v1 (node v0 v0)))) (node v0 (node v0 (node v1 (node v0 v0))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.2
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj eb
  have e7 := e6.1
  subst e7
  have e8 := Tr.node.inj e6.2
  have e9 := (e8.1).symm
  subst e9
  exact hn (c5_intro v0 v1 (node v0 (node v0 (node v1 (node v0 v0)))))

theorem ref382 (v0 v1 v2 : Tr) : ¬ c4 (node v0 (node v0 (node v1 (node v0 v0)))) (node (node v0 (node v0 (node v1 (node v0 v0)))) (node v2 (node (node v0 (node v0 (node v1 (node v0 v0)))) (node v0 (node v0 (node v1 (node v0 v0))))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.2
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj eb
  exact absurd (congrArg sz e6.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref383 (v0 v1 v2 : Tr) : ¬ c5 (node v0 (node v0 (node v1 (node v0 v0)))) (node (node v0 (node v0 (node v1 (node v0 v0)))) (node v2 (node (node v0 (node v0 (node v1 (node v0 v0)))) (node v0 (node v0 (node v1 (node v0 v0))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.2
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj eb
  have e7 := e6.1
  subst e7
  have e8 := Tr.node.inj e6.2
  have e9 := (e8.1).symm
  subst e9
  have e10 := Tr.node.inj e8.2
  exact absurd (congrArg sz e10.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref384 (v0 v1 v2 : Tr) : ¬ c1 v0 (node (node v0 (node v0 (node v1 (node v0 v0)))) (node (node v0 (node v0 (node v1 (node v0 v0)))) (node v2 (node (node v0 (node v0 (node v1 (node v0 v0)))) (node v0 (node v0 (node v1 (node v0 v0)))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref385 (v0 v1 v2 : Tr) : ¬ c2 v0 (node (node v0 (node v0 (node v1 (node v0 v0)))) (node (node v0 (node v0 (node v1 (node v0 v0)))) (node v2 (node (node v0 (node v0 (node v1 (node v0 v0)))) (node v0 (node v0 (node v1 (node v0 v0)))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref386 (v0 v1 v2 : Tr) : ¬ c3 v0 (node (node v0 (node v0 (node v1 (node v0 v0)))) (node (node v0 (node v0 (node v1 (node v0 v0)))) (node v2 (node (node v0 (node v0 (node v1 (node v0 v0)))) (node v0 (node v0 (node v1 (node v0 v0)))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  exact absurd (congrArg sz e5.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref387 (v0 v1 v2 : Tr) : ¬ c4 v0 (node (node v0 (node v0 (node v1 (node v0 v0)))) (node (node v0 (node v0 (node v1 (node v0 v0)))) (node v2 (node (node v0 (node v0 (node v1 (node v0 v0)))) (node v0 (node v0 (node v1 (node v0 v0)))))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref388 (v0 v1 v2 : Tr) : ¬ c5 v0 (node (node v0 (node v0 (node v1 (node v0 v0)))) (node (node v0 (node v0 (node v1 (node v0 v0)))) (node v2 (node (node v0 (node v0 (node v1 (node v0 v0)))) (node v0 (node v0 (node v1 (node v0 v0)))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c5_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref389 (v0 v1 v2 : Tr) (hv : NF v2) : ¬ c3 v0 (node v1 v2) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := (e2.2).symm
  subst e4
  exact nf_c5 hv (c5_intro p1501 p1502 (node p1501 (node p1501 (node p1502 (node p1501 p1501)))))

theorem ref390 (v0 v1 : Tr) : ¬ c1 v0 (node (node v0 (node v0 (node v1 (node v0 v0)))) (node v0 (node v0 (node v1 (node v0 v0))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.2
  have e6 := Tr.node.inj e5.2
  exact absurd (congrArg sz e6.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tr (Psub.l _ _))))))

theorem ref391 (v0 v1 v2 : Tr) (hn : ¬ c4 (node v1 (node v1 (node v2 (node v1 v1)))) (node v0 (node v1 (node v1 (node v2 (node v1 v1)))))) : ¬ c2 v0 (node (node v1 (node v1 (node v2 (node v1 v1)))) (node v1 (node v1 (node v2 (node v1 v1))))) := by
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
  have e7 := Tr.node.inj e6.2
  have e8 := e7.1
  subst e8
  exact hn (c4_intro v0 v2)

theorem ref392 (v0 v1 v2 : Tr) : ¬ c1 (node v0 (node v0 (node v1 (node v0 v0)))) (node (node v0 (node v0 (node v1 (node v0 v0)))) (node (node v0 (node v0 (node v1 (node v0 v0)))) (node v2 (node (node v0 (node v0 (node v1 (node v0 v0)))) (node v0 (node v0 (node v1 (node v0 v0)))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.2
  have e6 := (e5.1).symm
  subst e6
  have e7 := Tr.node.inj e5.2
  have e8 := Tr.node.inj e7.1
  exact absurd (congrArg sz e8.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref393 (v0 v1 v2 : Tr) : ¬ c2 (node v0 (node v0 (node v1 (node v0 v0)))) (node (node v0 (node v0 (node v1 (node v0 v0)))) (node (node v0 (node v0 (node v1 (node v0 v0)))) (node v2 (node (node v0 (node v0 (node v1 (node v0 v0)))) (node v0 (node v0 (node v1 (node v0 v0)))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.2
  have e6 := (e5.1).symm
  subst e6
  have e7 := Tr.node.inj e5.2
  have e8 := e7.1
  subst e8
  have e9 := Tr.node.inj e7.2
  exact absurd (congrArg sz e9.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref394 (v0 v1 v2 : Tr) : ¬ c3 (node v0 (node v0 (node v1 (node v0 v0)))) (node (node v0 (node v0 (node v1 (node v0 v0)))) (node (node v0 (node v0 (node v1 (node v0 v0)))) (node v2 (node (node v0 (node v0 (node v1 (node v0 v0)))) (node v0 (node v0 (node v1 (node v0 v0)))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.2
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj eb
  have e7 := e6.1
  subst e7
  have e8 := Tr.node.inj e6.2
  have e9 := Tr.node.inj e8.2
  have e10 := (e9.1).symm
  subst e10
  have e11 := Tr.node.inj e9.2
  exact absurd (congrArg sz e11.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref395 (v0 v1 v2 : Tr) : ¬ c4 (node v0 (node v0 (node v1 (node v0 v0)))) (node (node v0 (node v0 (node v1 (node v0 v0)))) (node (node v0 (node v0 (node v1 (node v0 v0)))) (node v2 (node (node v0 (node v0 (node v1 (node v0 v0)))) (node v0 (node v0 (node v1 (node v0 v0)))))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.2
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj eb
  exact absurd (congrArg sz e6.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref396 (v0 v1 v2 : Tr) : ¬ c5 (node v0 (node v0 (node v1 (node v0 v0)))) (node (node v0 (node v0 (node v1 (node v0 v0)))) (node (node v0 (node v0 (node v1 (node v0 v0)))) (node v2 (node (node v0 (node v0 (node v1 (node v0 v0)))) (node v0 (node v0 (node v1 (node v0 v0)))))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.2
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj eb
  have e7 := e6.1
  subst e7
  have e8 := Tr.node.inj e6.2
  exact absurd (congrArg sz e8.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref397 (v0 : Tr) : ¬ c1 v0 v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  exact absurd (congrArg sz eb) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref398 (v0 : Tr) : ¬ c2 v0 v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  exact absurd (congrArg sz eb) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref399 (v0 : Tr) : ¬ c3 v0 v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref400 (v0 : Tr) : ¬ c4 v0 v0 := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.2
  have e4 := Tr.node.inj e3.2
  have e5 := (e4.1).symm
  subst e5
  have e6 := Tr.node.inj e4.2
  exact absurd (congrArg sz e6.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref401 (v0 : Tr) : ¬ c5 v0 v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c5_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.2
  have e6 := (e5.1).symm
  subst e6
  have e7 := Tr.node.inj e5.2
  exact absurd (congrArg sz e7.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref402 (v0 v1 v2 : Tr) : ¬ c1 (node v0 (node v1 v2)) (node v2 v2) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  exact absurd (congrArg sz e2.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.r _ _)))))

theorem ref403 (v0 v1 v2 : Tr) : ¬ c2 (node v0 (node v1 v2)) (node v2 v2) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  exact absurd (congrArg sz e2.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.r _ _)))))

theorem ref404 (v0 v1 v2 : Tr) : ¬ c3 (node v0 (node v1 v2)) (node v2 v2) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := (e3.1).symm
  subst e4
  have e5 := (e3.2).symm
  subst e5
  have e6 := Tr.node.inj eb
  have e7 := e6.1
  subst e7
  have e8 := Tr.node.inj e6.2
  exact absurd (congrArg sz e8.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.l _ _)))))

theorem ref405 (v0 v1 v2 : Tr) : ¬ c4 (node v0 (node v1 v2)) (node v2 v2) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := (e3.1).symm
  subst e4
  have e5 := (e3.2).symm
  subst e5
  have e6 := Tr.node.inj eb
  exact absurd (congrArg sz e6.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref406 (v0 v1 v2 : Tr) : ¬ c5 (node v0 (node v1 v2)) (node v2 v2) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := (e3.1).symm
  subst e4
  have e5 := (e3.2).symm
  subst e5
  have e6 := Tr.node.inj eb
  have e7 := e6.1
  subst e7
  have e8 := Tr.node.inj e6.2
  have e9 := (e8.1).symm
  subst e9
  have e10 := Tr.node.inj e8.2
  exact absurd (congrArg sz e10.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref407 (v0 v1 v2 : Tr) : ¬ c1 v0 (node (node v1 (node v2 v0)) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref408 (v0 v1 v2 : Tr) : ¬ c2 v0 (node (node v1 (node v2 v0)) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref409 (v0 v1 v2 : Tr) : ¬ c3 v0 (node (node v1 (node v2 v0)) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.2
  exact absurd (congrArg sz e5.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref410 (v0 v1 v2 : Tr) : ¬ c4 v0 (node (node v1 (node v2 v0)) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.l _ _)))))

theorem ref411 (v0 v1 v2 : Tr) : ¬ c5 v0 (node (node v1 (node v2 v0)) (node v0 v0)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c5_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref412 (v0 v1 v2 : Tr) : ¬ c1 v0 (node v0 (node (node v1 (node v2 v0)) (node v0 v0))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.r _ _))))

theorem ref413 (v0 v1 v2 : Tr) : ¬ c2 v0 (node v0 (node (node v1 (node v2 v0)) (node v0 v0))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.r _ _))))

theorem ref414 (v0 v1 v2 : Tr) : ¬ c3 v0 (node v0 (node (node v1 (node v2 v0)) (node v0 v0))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  have e7 := Tr.node.inj e5.2
  have e8 := (e7.1).symm
  subst e8
  have e9 := Tr.node.inj e7.2
  have e10 := e9.1
  subst e10
  have e11 := Tr.node.inj e9.2
  exact absurd (congrArg sz e11.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref415 (v0 v1 v2 : Tr) : ¬ c4 v0 (node v0 (node (node v1 (node v2 v0)) (node v0 v0))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref416 (v0 v1 v2 : Tr) : ¬ c5 v0 (node v0 (node (node v1 (node v2 v0)) (node v0 v0))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c5_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  exact absurd (congrArg sz e4.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.l _ _)))))

theorem ref417 (v0 v1 v2 : Tr) : ¬ c1 v0 (node v1 (node v1 (node (node v0 (node v2 v1)) (node v1 v1)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c1_elim h
  have e1 := ea
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := (e4.1).symm
  subst e5
  have e6 := Tr.node.inj e4.2
  exact absurd (congrArg sz e6.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref418 (v0 v1 v2 : Tr) : ¬ c2 v0 (node v1 (node v1 (node (node v0 (node v2 v1)) (node v1 v1)))) := by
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
  exact absurd (congrArg sz e6.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref419 (v0 v1 v2 : Tr) : ¬ c3 v0 (node v1 (node v1 (node (node v0 (node v2 v1)) (node v1 v1)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c3_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := (e4.1).symm
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := Tr.node.inj e6.1
  exact absurd (congrArg sz e7.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref420 (v0 v1 v2 : Tr) : ¬ c4 v0 (node v1 (node v1 (node (node v0 (node v2 v1)) (node v1 v1)))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c4_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.2
  exact absurd (congrArg sz e5.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref421 (v0 v1 v2 : Tr) : ¬ c5 v0 (node v1 (node v1 (node (node v0 (node v2 v1)) (node v1 v1)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c5_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := e4.1
  subst e5
  have e6 := Tr.node.inj e4.2
  exact absurd (congrArg sz e6.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem op_nf {v0 v1 : Tr} (hv0 : NF v0) (hv1 : NF v1) : NF (op v0 v1) := by
  by_cases hc1 : c1 v0 v1
  · obtain ⟨p1001, p1002, p1003, ea, eb⟩ := c1_elim hc1
    have e1 := ea
    subst e1
    have e2 := (eb).symm
    subst e2
    rw [op_c1 v0 p1002 p1003]
    exact (nf_l hv1)
  by_cases hc2 : c2 v0 v1
  · obtain ⟨p1004, p1005, p1006, ea, eb⟩ := c2_elim hc2
    have e3 := ea
    subst e3
    have e4 := (eb).symm
    subst e4
    rw [op_c2 v0 p1005 p1006 hc1]
    exact (nf_l hv1)
  by_cases hc3 : c3 v0 v1
  · obtain ⟨p1007, p1008, p1009, ea, eb⟩ := c3_elim hc3
    have e5 := (ea).symm
    subst e5
    have e6 := (eb).symm
    subst e6
    exact (nf_c5 (nf_r hv1) (c5_intro p1007 p1008 (node p1007 (node p1007 (node p1008 (node p1007 p1007)))))).elim
  by_cases hc4 : c4 v0 v1
  · obtain ⟨p1010, p1011, ea, eb⟩ := c4_elim hc4
    have e7 := (ea).symm
    subst e7
    have e8 := (eb).symm
    subst e8
    rw [op_c4 p1010 p1011 hc1 hc2 hc3]
    exact (nf_l hv0)
  by_cases hc5 : c5 v0 v1
  · obtain ⟨p1012, p1013, p1014, ea, eb⟩ := c5_elim hc5
    have e9 := (ea).symm
    subst e9
    have e10 := (eb).symm
    subst e10
    rw [op_c5 p1012 p1013 p1014 hc1 hc2 hc3 hc4]
    exact (nf_l hv1)
  rw [op_free hc1 hc2 hc3 hc4 hc5]
  exact nf_mk hv0 hv1 hc1 hc2 hc3 hc4 hc5

theorem law (v0 v1 v2 : Tr) (hv0 : NF v0) (hv1 : NF v1) (hv2 : NF v2) : v0 = (op v1 (op v0 (op v1 (op v1 (op (op v0 (op v2 v1)) (op v1 v1)))))) := by
  by_cases hm11 : c1 v2 v1
  · obtain ⟨p1015, p1016, p1017, ea12, eb13⟩ := c1_elim hm11
    have e14 := ea12
    subst e14
    have e15 := (eb13).symm
    subst e15
    rw [op_c1 v2 p1016 p1017]
    by_cases hm16 : c1 v0 p1016
    · obtain ⟨p1018, p1019, p1020, ea17, eb18⟩ := c1_elim hm16
      have e19 := ea17
      subst e19
      have e20 := (eb18).symm
      subst e20
      rw [op_c1 v0 p1019 p1020]
      have hn21 := ref1 p1019 v0 p1020 v2 p1017
      have hn22 := ref2 p1019 v0 p1020 v2 p1017
      have hn23 := ref3 p1019 v0 p1020 v2 p1017
      have hn24 := ref4 p1019 v0 p1020 v2 p1017
      have hn25 := ref5 p1019 v0 p1020 v2 p1017
      rw [op_free hn21 hn22 hn23 hn24 hn25]
      have hn26 := ref6 p1019 v0 p1020 v2 p1017
      have hn27 := ref7 p1019 v0 p1020 v2 p1017
      have hn28 := ref8 p1019 v0 p1020 v2 p1017
      have hn29 := ref9 p1019 v0 p1020 v2 p1017
      have hn30 := ref10 p1019 v0 p1020 v2 p1017
      rw [op_free hn26 hn27 hn28 hn29 hn30]
      have hn31 := ref11 p1019 v0 p1020 v2 p1017
      have hn32 := ref12 p1019 v0 p1020 v2 p1017
      have hn33 := ref13 p1019 v0 p1020 v2 p1017
      have hn34 := ref14 p1019 v0 p1020 v2 p1017
      have hn35 := ref15 p1019 v0 p1020 v2 p1017
      rw [op_free hn31 hn32 hn33 hn34 hn35]
      have hn36 := ref16 p1019 v0 p1020 v2 p1017
      have hn37 := ref17 p1019 v0 p1020 v2 p1017
      have hn38 := ref18 p1019 v0 p1020 v2 p1017
      have hn39 := ref19 p1019 v0 p1020 v2 p1017
      have hn40 := ref20 p1019 v0 p1020 v2 p1017
      rw [op_free hn36 hn37 hn38 hn39 hn40]
      have hn41 := ref21 v0 p1019 p1020 v2 p1017
      have hn42 := ref22 v0 p1019 p1020 v2 p1017
      have hn43 := ref23 v0 p1019 p1020 v2 p1017
      have hn44 := ref24 v0 p1019 p1020 v2 p1017
      have hn45 := ref25 v0 p1019 p1020 v2 p1017
      rw [op_free hn41 hn42 hn43 hn44 hn45]
      by_cases hm46 : c1 (node (node p1019 (node v0 (node v0 (node (node p1019 p1020) (node v0 v0))))) (node v2 (node v2 (node (node (node p1019 (node v0 (node v0 (node (node p1019 p1020) (node v0 v0))))) p1017) (node v2 v2))))) (node v0 (node (node (node p1019 (node v0 (node v0 (node (node p1019 p1020) (node v0 v0))))) (node v2 (node v2 (node (node (node p1019 (node v0 (node v0 (node (node p1019 p1020) (node v0 v0))))) p1017) (node v2 v2))))) (node (node (node p1019 (node v0 (node v0 (node (node p1019 p1020) (node v0 v0))))) (node v2 (node v2 (node (node (node p1019 (node v0 (node v0 (node (node p1019 p1020) (node v0 v0))))) p1017) (node v2 v2))))) (node p1019 (node (node (node p1019 (node v0 (node v0 (node (node p1019 p1020) (node v0 v0))))) (node v2 (node v2 (node (node (node p1019 (node v0 (node v0 (node (node p1019 p1020) (node v0 v0))))) p1017) (node v2 v2))))) (node (node p1019 (node v0 (node v0 (node (node p1019 p1020) (node v0 v0))))) (node v2 (node v2 (node (node (node p1019 (node v0 (node v0 (node (node p1019 p1020) (node v0 v0))))) p1017) (node v2 v2))))))))))
      · obtain ⟨p1021, p1022, p1023, ea47, eb48⟩ := c1_elim hm46
        have e49 := ea47
        subst e49
        have e50 := Tr.node.inj eb48
        have e51 := e50.1
        subst e51
        have e52 := Tr.node.inj e50.2
        have e53 := Tr.node.inj e52.2
        have e54 := Tr.node.inj e53.2
        have e55 := (e54.1).symm
        subst e55
        rw [op_c1 (node (node (node v0 p1023) (node v0 (node v0 (node (node (node v0 p1023) p1020) (node v0 v0))))) (node v2 (node v2 (node (node (node (node v0 p1023) (node v0 (node v0 (node (node (node v0 p1023) p1020) (node v0 v0))))) p1017) (node v2 v2))))) v0 p1023]
      rw [op_c2 (node (node p1019 (node v0 (node v0 (node (node p1019 p1020) (node v0 v0))))) (node v2 (node v2 (node (node (node p1019 (node v0 (node v0 (node (node p1019 p1020) (node v0 v0))))) p1017) (node v2 v2))))) v0 p1019 hm46]
    by_cases hm56 : c2 v0 p1016
    · obtain ⟨p1024, p1025, p1026, ea57, eb58⟩ := c2_elim hm56
      have e59 := ea57
      subst e59
      have e60 := (eb58).symm
      subst e60
      rw [op_c2 v0 p1025 p1026 hm16]
      have hn61 := ref26 p1025 v0 p1026 v2 p1017
      have hn62 := ref27 p1025 v0 p1026 v2 p1017
      have hn63 := ref28 p1025 v0 p1026 v2 p1017
      have hn64 := ref29 p1025 v0 p1026 v2 p1017
      have hn65 := ref30 p1025 v0 p1026 v2 p1017
      rw [op_free hn61 hn62 hn63 hn64 hn65]
      have hn66 := ref31 p1025 v0 p1026 v2 p1017
      have hn67 := ref32 p1025 v0 p1026 v2 p1017
      have hn68 := ref33 p1025 v0 p1026 v2 p1017
      have hn69 := ref34 p1025 v0 p1026 v2 p1017
      have hn70 := ref35 p1025 v0 p1026 v2 p1017
      rw [op_free hn66 hn67 hn68 hn69 hn70]
      have hn71 := ref36 p1025 v0 p1026 v2 p1017
      have hn72 := ref37 p1025 v0 p1026 v2 p1017
      have hn73 := ref38 p1025 v0 p1026 v2 p1017
      have hn74 := ref39 p1025 v0 p1026 v2 p1017
      have hn75 := ref40 p1025 v0 p1026 v2 p1017
      rw [op_free hn71 hn72 hn73 hn74 hn75]
      have hn76 := ref41 p1025 v0 p1026 v2 p1017
      have hn77 := ref42 p1025 v0 p1026 v2 p1017
      have hn78 := ref43 p1025 v0 p1026 v2 p1017
      have hn79 := ref44 p1025 v0 p1026 v2 p1017
      have hn80 := ref45 p1025 v0 p1026 v2 p1017
      rw [op_free hn76 hn77 hn78 hn79 hn80]
      have hn81 := ref46 v0 p1025 p1026 v2 p1017
      have hn82 := ref47 v0 p1025 p1026 v2 p1017
      have hn83 := ref48 v0 p1025 p1026 v2 p1017
      have hn84 := ref49 v0 p1025 p1026 v2 p1017
      have hn85 := ref50 v0 p1025 p1026 v2 p1017
      rw [op_free hn81 hn82 hn83 hn84 hn85]
      by_cases hm86 : c1 (node (node p1025 (node v0 (node v0 (node p1026 (node v0 v0))))) (node v2 (node v2 (node (node (node p1025 (node v0 (node v0 (node p1026 (node v0 v0))))) p1017) (node v2 v2))))) (node v0 (node (node (node p1025 (node v0 (node v0 (node p1026 (node v0 v0))))) (node v2 (node v2 (node (node (node p1025 (node v0 (node v0 (node p1026 (node v0 v0))))) p1017) (node v2 v2))))) (node (node (node p1025 (node v0 (node v0 (node p1026 (node v0 v0))))) (node v2 (node v2 (node (node (node p1025 (node v0 (node v0 (node p1026 (node v0 v0))))) p1017) (node v2 v2))))) (node p1025 (node (node (node p1025 (node v0 (node v0 (node p1026 (node v0 v0))))) (node v2 (node v2 (node (node (node p1025 (node v0 (node v0 (node p1026 (node v0 v0))))) p1017) (node v2 v2))))) (node (node p1025 (node v0 (node v0 (node p1026 (node v0 v0))))) (node v2 (node v2 (node (node (node p1025 (node v0 (node v0 (node p1026 (node v0 v0))))) p1017) (node v2 v2))))))))))
      · obtain ⟨p1027, p1028, p1029, ea87, eb88⟩ := c1_elim hm86
        have e89 := ea87
        subst e89
        have e90 := Tr.node.inj eb88
        have e91 := e90.1
        subst e91
        have e92 := Tr.node.inj e90.2
        have e93 := Tr.node.inj e92.2
        have e94 := Tr.node.inj e93.2
        have e95 := (e94.1).symm
        subst e95
        rw [op_c1 (node (node (node v0 p1029) (node v0 (node v0 (node p1026 (node v0 v0))))) (node v2 (node v2 (node (node (node (node v0 p1029) (node v0 (node v0 (node p1026 (node v0 v0))))) p1017) (node v2 v2))))) v0 p1029]
      rw [op_c2 (node (node p1025 (node v0 (node v0 (node p1026 (node v0 v0))))) (node v2 (node v2 (node (node (node p1025 (node v0 (node v0 (node p1026 (node v0 v0))))) p1017) (node v2 v2))))) v0 p1025 hm86]
    have hn96 := ref51 v0 p1016 v2 p1017 hv1
    by_cases hm97 : c4 v0 p1016
    · obtain ⟨p1030, p1031, ea98, eb99⟩ := c4_elim hm97
      have e100 := (ea98).symm
      subst e100
      have e101 := (eb99).symm
      subst e101
      rw [op_c4 p1030 p1031 hm16 hm56 hn96]
      have hn102 := ref52 p1030 p1031 v2 p1017
      have hn103 := ref53 p1030 p1031 v2 p1017
      have hn104 := ref54 p1030 p1031 v2 p1017
      have hn105 := ref55 p1030 p1031 v2 p1017
      have hn106 := ref56 p1030 p1031 v2 p1017
      rw [op_free hn102 hn103 hn104 hn105 hn106]
      have hn107 := ref57 p1030 p1031 v2 p1017
      have hn108 := ref58 p1030 p1031 v2 p1017
      have hn109 := ref59 p1030 p1031 v2 p1017
      have hn110 := ref60 p1030 p1031 v2 p1017
      have hn111 := ref61 p1030 p1031 v2 p1017
      rw [op_free hn107 hn108 hn109 hn110 hn111]
      have hn112 := ref62 p1030 p1031 v2 p1017
      have hn113 := ref63 p1030 p1031 v2 p1017
      have hn114 := ref64 p1030 p1031 v2 p1017
      have hn115 := ref65 p1030 p1031 v2 p1017
      have hn116 := ref66 p1030 p1031 v2 p1017
      rw [op_free hn112 hn113 hn114 hn115 hn116]
      have hn117 := ref67 p1030 p1031 v2 p1017
      have hn118 := ref68 p1030 p1031 v2 p1017
      have hn119 := ref69 p1030 p1031 v2 p1017
      have hn120 := ref70 p1030 p1031 v2 p1017
      have hn121 := ref71 p1030 p1031 v2 p1017
      rw [op_free hn117 hn118 hn119 hn120 hn121]
      have hn122 := ref72 p1030 p1031 v2 p1017
      have hn123 := ref73 p1030 p1031 v2 p1017
      have hn124 := ref74 p1030 p1031 v2 p1017
      have hn125 := ref75 p1030 p1031 v2 p1017
      have hn126 := ref76 p1030 p1031 v2 p1017
      rw [op_free hn122 hn123 hn124 hn125 hn126]
      have hn127 := ref77 p1030 p1031 v2 p1017
      rw [op_c2 (node (node p1030 (node p1030 (node p1030 (node p1031 (node p1030 p1030))))) (node v2 (node v2 (node (node (node p1030 (node p1030 (node p1030 (node p1031 (node p1030 p1030))))) p1017) (node v2 v2))))) (node p1030 (node p1030 (node p1031 (node p1030 p1030)))) p1030 hn127]
    by_cases hm128 : c5 v0 p1016
    · obtain ⟨p1032, p1033, p1034, ea129, eb130⟩ := c5_elim hm128
      have e131 := (ea129).symm
      subst e131
      have e132 := (eb130).symm
      subst e132
      rw [op_c5 p1032 p1033 p1034 hm16 hm56 hn96 hm97]
      have hn133 := ref26 p1034 p1032 p1033 v2 p1017
      have hn134 := ref27 p1034 p1032 p1033 v2 p1017
      have hn135 := ref28 p1034 p1032 p1033 v2 p1017
      have hn136 := ref29 p1034 p1032 p1033 v2 p1017
      have hn137 := ref30 p1034 p1032 p1033 v2 p1017
      rw [op_free hn133 hn134 hn135 hn136 hn137]
      have hn138 := ref31 p1034 p1032 p1033 v2 p1017
      have hn139 := ref32 p1034 p1032 p1033 v2 p1017
      have hn140 := ref33 p1034 p1032 p1033 v2 p1017
      have hn141 := ref34 p1034 p1032 p1033 v2 p1017
      have hn142 := ref35 p1034 p1032 p1033 v2 p1017
      rw [op_free hn138 hn139 hn140 hn141 hn142]
      have hn143 := ref36 p1034 p1032 p1033 v2 p1017
      have hn144 := ref37 p1034 p1032 p1033 v2 p1017
      have hn145 := ref38 p1034 p1032 p1033 v2 p1017
      have hn146 := ref39 p1034 p1032 p1033 v2 p1017
      have hn147 := ref40 p1034 p1032 p1033 v2 p1017
      rw [op_free hn143 hn144 hn145 hn146 hn147]
      have hn148 := ref41 p1034 p1032 p1033 v2 p1017
      have hn149 := ref42 p1034 p1032 p1033 v2 p1017
      have hn150 := ref43 p1034 p1032 p1033 v2 p1017
      have hn151 := ref44 p1034 p1032 p1033 v2 p1017
      have hn152 := ref45 p1034 p1032 p1033 v2 p1017
      rw [op_free hn148 hn149 hn150 hn151 hn152]
      have hn153 := ref78 p1032 p1033 p1034 v2 p1017
      have hn154 := ref79 p1032 p1033 p1034 v2 p1017
      have hn155 := ref80 p1032 p1033 p1034 v2 p1017
      have hn156 := ref81 p1032 p1033 p1034 v2 p1017
      have hn157 := ref82 p1032 p1033 p1034 v2 p1017
      rw [op_free hn153 hn154 hn155 hn156 hn157]
      by_cases hm158 : c1 (node (node p1034 (node p1032 (node p1032 (node p1033 (node p1032 p1032))))) (node v2 (node v2 (node (node (node p1034 (node p1032 (node p1032 (node p1033 (node p1032 p1032))))) p1017) (node v2 v2))))) (node (node p1032 (node p1032 (node p1033 (node p1032 p1032)))) (node (node (node p1034 (node p1032 (node p1032 (node p1033 (node p1032 p1032))))) (node v2 (node v2 (node (node (node p1034 (node p1032 (node p1032 (node p1033 (node p1032 p1032))))) p1017) (node v2 v2))))) (node (node (node p1034 (node p1032 (node p1032 (node p1033 (node p1032 p1032))))) (node v2 (node v2 (node (node (node p1034 (node p1032 (node p1032 (node p1033 (node p1032 p1032))))) p1017) (node v2 v2))))) (node p1034 (node (node (node p1034 (node p1032 (node p1032 (node p1033 (node p1032 p1032))))) (node v2 (node v2 (node (node (node p1034 (node p1032 (node p1032 (node p1033 (node p1032 p1032))))) p1017) (node v2 v2))))) (node (node p1034 (node p1032 (node p1032 (node p1033 (node p1032 p1032))))) (node v2 (node v2 (node (node (node p1034 (node p1032 (node p1032 (node p1033 (node p1032 p1032))))) p1017) (node v2 v2))))))))))
      · obtain ⟨p1035, p1036, p1037, ea159, eb160⟩ := c1_elim hm158
        have e161 := ea159
        subst e161
        have e162 := Tr.node.inj eb160
        have e163 := e162.1
        subst e163
        have e164 := Tr.node.inj e162.2
        have e165 := Tr.node.inj e164.2
        have e166 := Tr.node.inj e165.2
        have e167 := (e166.1).symm
        subst e167
        rw [op_c1 (node (node (node (node p1032 (node p1032 (node p1033 (node p1032 p1032)))) p1037) (node p1032 (node p1032 (node p1033 (node p1032 p1032))))) (node v2 (node v2 (node (node (node (node (node p1032 (node p1032 (node p1033 (node p1032 p1032)))) p1037) (node p1032 (node p1032 (node p1033 (node p1032 p1032))))) p1017) (node v2 v2))))) (node p1032 (node p1032 (node p1033 (node p1032 p1032)))) p1037]
      rw [op_c2 (node (node p1034 (node p1032 (node p1032 (node p1033 (node p1032 p1032))))) (node v2 (node v2 (node (node (node p1034 (node p1032 (node p1032 (node p1033 (node p1032 p1032))))) p1017) (node v2 v2))))) (node p1032 (node p1032 (node p1033 (node p1032 p1032)))) p1034 hm158]
    rw [op_free hm16 hm56 hn96 hm97 hm128]
    have hn168 := ref83 p1016 v2 p1017
    have hn169 := ref84 p1016 v2 p1017
    have hn170 := ref85 p1016 v2 p1017
    have hn171 := ref86 p1016 v2 p1017
    have hn172 := ref87 p1016 v2 p1017
    rw [op_free hn168 hn169 hn170 hn171 hn172]
    have hn173 := ref88 v0 p1016 v2 p1017
    have hn174 := ref89 v0 p1016 v2 p1017
    have hn175 := ref90 v0 p1016 v2 p1017
    have hn176 := ref91 v0 p1016 v2 p1017
    have hn177 := ref92 v0 p1016 v2 p1017
    rw [op_free hn173 hn174 hn175 hn176 hn177]
    have hn178 := ref93 p1016 v2 p1017 v0
    have hn179 := ref94 p1016 v2 p1017 v0
    have hn180 := ref95 p1016 v2 p1017 v0
    have hn181 := ref96 p1016 v2 p1017 v0
    have hn182 := ref97 p1016 v2 p1017 v0
    rw [op_free hn178 hn179 hn180 hn181 hn182]
    have hn183 := ref98 p1016 v2 p1017 v0
    have hn184 := ref99 p1016 v2 p1017 v0
    have hn185 := ref100 p1016 v2 p1017 v0
    have hn186 := ref101 p1016 v2 p1017 v0
    have hn187 := ref102 p1016 v2 p1017 v0
    rw [op_free hn183 hn184 hn185 hn186 hn187]
    have hn188 := ref103 v0 p1016 v2 p1017
    have hn189 := ref104 v0 p1016 v2 p1017
    have hn190 := ref105 v0 p1016 v2 p1017
    have hn191 := ref106 v0 p1016 v2 p1017
    have hn192 := ref107 v0 p1016 v2 p1017
    rw [op_free hn188 hn189 hn190 hn191 hn192]
    rw [op_c1 (node p1016 (node v2 (node v2 (node (node p1016 p1017) (node v2 v2))))) v0 p1016]
  by_cases hm193 : c2 v2 v1
  · obtain ⟨p1038, p1039, p1040, ea194, eb195⟩ := c2_elim hm193
    have e196 := ea194
    subst e196
    have e197 := (eb195).symm
    subst e197
    rw [op_c2 v2 p1039 p1040 hm11]
    by_cases hm198 : c1 v0 p1039
    · obtain ⟨p1041, p1042, p1043, ea199, eb200⟩ := c1_elim hm198
      have e201 := ea199
      subst e201
      have e202 := (eb200).symm
      subst e202
      rw [op_c1 v0 p1042 p1043]
      have hn203 := ref108 p1042 v0 p1043 v2 p1040
      have hn204 := ref109 p1042 v0 p1043 v2 p1040
      have hn205 := ref110 p1042 v0 p1043 v2 p1040
      have hn206 := ref111 p1042 v0 p1043 v2 p1040
      have hn207 := ref112 p1042 v0 p1043 v2 p1040
      rw [op_free hn203 hn204 hn205 hn206 hn207]
      have hn208 := ref113 p1042 v0 p1043 v2 p1040
      have hn209 := ref114 p1042 v0 p1043 v2 p1040
      have hn210 := ref115 p1042 v0 p1043 v2 p1040
      have hn211 := ref116 p1042 v0 p1043 v2 p1040
      have hn212 := ref117 p1042 v0 p1043 v2 p1040
      rw [op_free hn208 hn209 hn210 hn211 hn212]
      have hn213 := ref118 p1042 v0 p1043 v2 p1040
      have hn214 := ref119 p1042 v0 p1043 v2 p1040
      have hn215 := ref120 p1042 v0 p1043 v2 p1040
      have hn216 := ref121 p1042 v0 p1043 v2 p1040
      have hn217 := ref122 p1042 v0 p1043 v2 p1040
      rw [op_free hn213 hn214 hn215 hn216 hn217]
      have hn218 := ref123 p1042 v0 p1043 v2 p1040
      have hn219 := ref124 p1042 v0 p1043 v2 p1040
      have hn220 := ref125 p1042 v0 p1043 v2 p1040
      have hn221 := ref126 p1042 v0 p1043 v2 p1040
      have hn222 := ref127 p1042 v0 p1043 v2 p1040
      rw [op_free hn218 hn219 hn220 hn221 hn222]
      have hn223 := ref128 v0 p1042 p1043 v2 p1040
      have hn224 := ref129 v0 p1042 p1043 v2 p1040
      have hn225 := ref130 v0 p1042 p1043 v2 p1040
      have hn226 := ref131 v0 p1042 p1043 v2 p1040
      have hn227 := ref132 v0 p1042 p1043 v2 p1040
      rw [op_free hn223 hn224 hn225 hn226 hn227]
      by_cases hm228 : c1 (node (node p1042 (node v0 (node v0 (node (node p1042 p1043) (node v0 v0))))) (node v2 (node v2 (node p1040 (node v2 v2))))) (node v0 (node (node (node p1042 (node v0 (node v0 (node (node p1042 p1043) (node v0 v0))))) (node v2 (node v2 (node p1040 (node v2 v2))))) (node (node (node p1042 (node v0 (node v0 (node (node p1042 p1043) (node v0 v0))))) (node v2 (node v2 (node p1040 (node v2 v2))))) (node p1042 (node (node (node p1042 (node v0 (node v0 (node (node p1042 p1043) (node v0 v0))))) (node v2 (node v2 (node p1040 (node v2 v2))))) (node (node p1042 (node v0 (node v0 (node (node p1042 p1043) (node v0 v0))))) (node v2 (node v2 (node p1040 (node v2 v2))))))))))
      · obtain ⟨p1044, p1045, p1046, ea229, eb230⟩ := c1_elim hm228
        have e231 := ea229
        subst e231
        have e232 := Tr.node.inj eb230
        have e233 := e232.1
        subst e233
        have e234 := Tr.node.inj e232.2
        have e235 := Tr.node.inj e234.2
        have e236 := Tr.node.inj e235.2
        have e237 := (e236.1).symm
        subst e237
        rw [op_c1 (node (node (node v0 p1046) (node v0 (node v0 (node (node (node v0 p1046) p1043) (node v0 v0))))) (node v2 (node v2 (node p1040 (node v2 v2))))) v0 p1046]
      rw [op_c2 (node (node p1042 (node v0 (node v0 (node (node p1042 p1043) (node v0 v0))))) (node v2 (node v2 (node p1040 (node v2 v2))))) v0 p1042 hm228]
    by_cases hm238 : c2 v0 p1039
    · obtain ⟨p1047, p1048, p1049, ea239, eb240⟩ := c2_elim hm238
      have e241 := ea239
      subst e241
      have e242 := (eb240).symm
      subst e242
      rw [op_c2 v0 p1048 p1049 hm198]
      have hn243 := ref133 p1048 v0 p1049 v2 p1040
      have hn244 := ref134 p1048 v0 p1049 v2 p1040
      have hn245 := ref135 p1048 v0 p1049 v2 p1040
      have hn246 := ref136 p1048 v0 p1049 v2 p1040
      have hn247 := ref137 p1048 v0 p1049 v2 p1040
      rw [op_free hn243 hn244 hn245 hn246 hn247]
      have hn248 := ref138 p1048 v0 p1049 v2 p1040
      have hn249 := ref139 p1048 v0 p1049 v2 p1040
      have hn250 := ref140 p1048 v0 p1049 v2 p1040
      have hn251 := ref141 p1048 v0 p1049 v2 p1040
      have hn252 := ref142 p1048 v0 p1049 v2 p1040
      rw [op_free hn248 hn249 hn250 hn251 hn252]
      have hn253 := ref143 p1048 v0 p1049 v2 p1040
      have hn254 := ref144 p1048 v0 p1049 v2 p1040
      have hn255 := ref145 p1048 v0 p1049 v2 p1040
      have hn256 := ref146 p1048 v0 p1049 v2 p1040
      have hn257 := ref147 p1048 v0 p1049 v2 p1040
      rw [op_free hn253 hn254 hn255 hn256 hn257]
      have hn258 := ref148 p1048 v0 p1049 v2 p1040
      have hn259 := ref149 p1048 v0 p1049 v2 p1040
      have hn260 := ref150 p1048 v0 p1049 v2 p1040
      have hn261 := ref151 p1048 v0 p1049 v2 p1040
      have hn262 := ref152 p1048 v0 p1049 v2 p1040
      rw [op_free hn258 hn259 hn260 hn261 hn262]
      have hn263 := ref153 v0 p1048 p1049 v2 p1040
      have hn264 := ref154 v0 p1048 p1049 v2 p1040
      have hn265 := ref155 v0 p1048 p1049 v2 p1040
      have hn266 := ref156 v0 p1048 p1049 v2 p1040
      have hn267 := ref157 v0 p1048 p1049 v2 p1040
      rw [op_free hn263 hn264 hn265 hn266 hn267]
      by_cases hm268 : c1 (node (node p1048 (node v0 (node v0 (node p1049 (node v0 v0))))) (node v2 (node v2 (node p1040 (node v2 v2))))) (node v0 (node (node (node p1048 (node v0 (node v0 (node p1049 (node v0 v0))))) (node v2 (node v2 (node p1040 (node v2 v2))))) (node (node (node p1048 (node v0 (node v0 (node p1049 (node v0 v0))))) (node v2 (node v2 (node p1040 (node v2 v2))))) (node p1048 (node (node (node p1048 (node v0 (node v0 (node p1049 (node v0 v0))))) (node v2 (node v2 (node p1040 (node v2 v2))))) (node (node p1048 (node v0 (node v0 (node p1049 (node v0 v0))))) (node v2 (node v2 (node p1040 (node v2 v2))))))))))
      · obtain ⟨p1050, p1051, p1052, ea269, eb270⟩ := c1_elim hm268
        have e271 := ea269
        subst e271
        have e272 := Tr.node.inj eb270
        have e273 := e272.1
        subst e273
        have e274 := Tr.node.inj e272.2
        have e275 := Tr.node.inj e274.2
        have e276 := Tr.node.inj e275.2
        have e277 := (e276.1).symm
        subst e277
        rw [op_c1 (node (node (node v0 p1052) (node v0 (node v0 (node p1049 (node v0 v0))))) (node v2 (node v2 (node p1040 (node v2 v2))))) v0 p1052]
      rw [op_c2 (node (node p1048 (node v0 (node v0 (node p1049 (node v0 v0))))) (node v2 (node v2 (node p1040 (node v2 v2))))) v0 p1048 hm268]
    have hn278 := ref158 v0 p1039 v2 p1040 hv1
    by_cases hm279 : c4 v0 p1039
    · obtain ⟨p1053, p1054, ea280, eb281⟩ := c4_elim hm279
      have e282 := (ea280).symm
      subst e282
      have e283 := (eb281).symm
      subst e283
      rw [op_c4 p1053 p1054 hm198 hm238 hn278]
      have hn284 := ref159 p1053 p1054 v2 p1040
      have hn285 := ref160 p1053 p1054 v2 p1040
      have hn286 := ref161 p1053 p1054 v2 p1040
      have hn287 := ref162 p1053 p1054 v2 p1040
      have hn288 := ref163 p1053 p1054 v2 p1040
      rw [op_free hn284 hn285 hn286 hn287 hn288]
      have hn289 := ref164 p1053 p1054 v2 p1040
      have hn290 := ref165 p1053 p1054 v2 p1040
      have hn291 := ref166 p1053 p1054 v2 p1040
      have hn292 := ref167 p1053 p1054 v2 p1040
      have hn293 := ref168 p1053 p1054 v2 p1040
      rw [op_free hn289 hn290 hn291 hn292 hn293]
      have hn294 := ref169 p1053 p1054 v2 p1040
      have hn295 := ref170 p1053 p1054 v2 p1040
      have hn296 := ref171 p1053 p1054 v2 p1040
      have hn297 := ref172 p1053 p1054 v2 p1040
      have hn298 := ref173 p1053 p1054 v2 p1040
      rw [op_free hn294 hn295 hn296 hn297 hn298]
      have hn299 := ref174 p1053 p1054 v2 p1040
      have hn300 := ref175 p1053 p1054 v2 p1040
      have hn301 := ref176 p1053 p1054 v2 p1040
      have hn302 := ref177 p1053 p1054 v2 p1040
      have hn303 := ref178 p1053 p1054 v2 p1040
      rw [op_free hn299 hn300 hn301 hn302 hn303]
      have hn304 := ref179 p1053 p1054 v2 p1040
      have hn305 := ref180 p1053 p1054 v2 p1040
      have hn306 := ref181 p1053 p1054 v2 p1040
      have hn307 := ref182 p1053 p1054 v2 p1040
      have hn308 := ref183 p1053 p1054 v2 p1040
      rw [op_free hn304 hn305 hn306 hn307 hn308]
      have hn309 := ref184 p1053 p1054 v2 p1040
      rw [op_c2 (node (node p1053 (node p1053 (node p1053 (node p1054 (node p1053 p1053))))) (node v2 (node v2 (node p1040 (node v2 v2))))) (node p1053 (node p1053 (node p1054 (node p1053 p1053)))) p1053 hn309]
    by_cases hm310 : c5 v0 p1039
    · obtain ⟨p1055, p1056, p1057, ea311, eb312⟩ := c5_elim hm310
      have e313 := (ea311).symm
      subst e313
      have e314 := (eb312).symm
      subst e314
      rw [op_c5 p1055 p1056 p1057 hm198 hm238 hn278 hm279]
      have hn315 := ref133 p1057 p1055 p1056 v2 p1040
      have hn316 := ref134 p1057 p1055 p1056 v2 p1040
      have hn317 := ref135 p1057 p1055 p1056 v2 p1040
      have hn318 := ref136 p1057 p1055 p1056 v2 p1040
      have hn319 := ref137 p1057 p1055 p1056 v2 p1040
      rw [op_free hn315 hn316 hn317 hn318 hn319]
      have hn320 := ref138 p1057 p1055 p1056 v2 p1040
      have hn321 := ref139 p1057 p1055 p1056 v2 p1040
      have hn322 := ref140 p1057 p1055 p1056 v2 p1040
      have hn323 := ref141 p1057 p1055 p1056 v2 p1040
      have hn324 := ref142 p1057 p1055 p1056 v2 p1040
      rw [op_free hn320 hn321 hn322 hn323 hn324]
      have hn325 := ref143 p1057 p1055 p1056 v2 p1040
      have hn326 := ref144 p1057 p1055 p1056 v2 p1040
      have hn327 := ref145 p1057 p1055 p1056 v2 p1040
      have hn328 := ref146 p1057 p1055 p1056 v2 p1040
      have hn329 := ref147 p1057 p1055 p1056 v2 p1040
      rw [op_free hn325 hn326 hn327 hn328 hn329]
      have hn330 := ref148 p1057 p1055 p1056 v2 p1040
      have hn331 := ref149 p1057 p1055 p1056 v2 p1040
      have hn332 := ref150 p1057 p1055 p1056 v2 p1040
      have hn333 := ref151 p1057 p1055 p1056 v2 p1040
      have hn334 := ref152 p1057 p1055 p1056 v2 p1040
      rw [op_free hn330 hn331 hn332 hn333 hn334]
      have hn335 := ref185 p1055 p1056 p1057 v2 p1040
      have hn336 := ref186 p1055 p1056 p1057 v2 p1040
      have hn337 := ref187 p1055 p1056 p1057 v2 p1040
      have hn338 := ref188 p1055 p1056 p1057 v2 p1040
      have hn339 := ref189 p1055 p1056 p1057 v2 p1040
      rw [op_free hn335 hn336 hn337 hn338 hn339]
      by_cases hm340 : c1 (node (node p1057 (node p1055 (node p1055 (node p1056 (node p1055 p1055))))) (node v2 (node v2 (node p1040 (node v2 v2))))) (node (node p1055 (node p1055 (node p1056 (node p1055 p1055)))) (node (node (node p1057 (node p1055 (node p1055 (node p1056 (node p1055 p1055))))) (node v2 (node v2 (node p1040 (node v2 v2))))) (node (node (node p1057 (node p1055 (node p1055 (node p1056 (node p1055 p1055))))) (node v2 (node v2 (node p1040 (node v2 v2))))) (node p1057 (node (node (node p1057 (node p1055 (node p1055 (node p1056 (node p1055 p1055))))) (node v2 (node v2 (node p1040 (node v2 v2))))) (node (node p1057 (node p1055 (node p1055 (node p1056 (node p1055 p1055))))) (node v2 (node v2 (node p1040 (node v2 v2))))))))))
      · obtain ⟨p1058, p1059, p1060, ea341, eb342⟩ := c1_elim hm340
        have e343 := ea341
        subst e343
        have e344 := Tr.node.inj eb342
        have e345 := e344.1
        subst e345
        have e346 := Tr.node.inj e344.2
        have e347 := Tr.node.inj e346.2
        have e348 := Tr.node.inj e347.2
        have e349 := (e348.1).symm
        subst e349
        rw [op_c1 (node (node (node (node p1055 (node p1055 (node p1056 (node p1055 p1055)))) p1060) (node p1055 (node p1055 (node p1056 (node p1055 p1055))))) (node v2 (node v2 (node p1040 (node v2 v2))))) (node p1055 (node p1055 (node p1056 (node p1055 p1055)))) p1060]
      rw [op_c2 (node (node p1057 (node p1055 (node p1055 (node p1056 (node p1055 p1055))))) (node v2 (node v2 (node p1040 (node v2 v2))))) (node p1055 (node p1055 (node p1056 (node p1055 p1055)))) p1057 hm340]
    rw [op_free hm198 hm238 hn278 hm279 hm310]
    have hn350 := ref190 p1039 v2 p1040
    have hn351 := ref191 p1039 v2 p1040
    have hn352 := ref192 p1039 v2 p1040
    have hn353 := ref193 p1039 v2 p1040
    have hn354 := ref194 p1039 v2 p1040
    rw [op_free hn350 hn351 hn352 hn353 hn354]
    have hn355 := ref195 v0 p1039 v2 p1040
    have hn356 := ref196 v0 p1039 v2 p1040
    have hn357 := ref197 v0 p1039 v2 p1040
    have hn358 := ref198 v0 p1039 v2 p1040
    have hn359 := ref199 v0 p1039 v2 p1040
    rw [op_free hn355 hn356 hn357 hn358 hn359]
    have hn360 := ref200 p1039 v2 p1040 v0
    have hn361 := ref201 p1039 v2 p1040 v0
    have hn362 := ref202 p1039 v2 p1040 v0
    have hn363 := ref203 p1039 v2 p1040 v0
    have hn364 := ref204 p1039 v2 p1040 v0
    rw [op_free hn360 hn361 hn362 hn363 hn364]
    have hn365 := ref205 p1039 v2 p1040 v0
    have hn366 := ref206 p1039 v2 p1040 v0
    have hn367 := ref207 p1039 v2 p1040 v0
    have hn368 := ref208 p1039 v2 p1040 v0
    have hn369 := ref209 p1039 v2 p1040 v0
    rw [op_free hn365 hn366 hn367 hn368 hn369]
    have hn370 := ref210 v0 p1039 v2 p1040
    have hn371 := ref211 v0 p1039 v2 p1040
    have hn372 := ref212 v0 p1039 v2 p1040
    have hn373 := ref213 v0 p1039 v2 p1040
    have hn374 := ref214 v0 p1039 v2 p1040
    rw [op_free hn370 hn371 hn372 hn373 hn374]
    rw [op_c1 (node p1039 (node v2 (node v2 (node p1040 (node v2 v2))))) v0 p1039]
  have hn375 := ref215 v2 v1 hv1
  by_cases hm376 : c4 v2 v1
  · obtain ⟨p1061, p1062, ea377, eb378⟩ := c4_elim hm376
    have e379 := (ea377).symm
    subst e379
    have e380 := (eb378).symm
    subst e380
    rw [op_c4 p1061 p1062 hm11 hm193 hn375]
    by_cases hm381 : c1 v0 p1061
    · obtain ⟨p1063, p1064, p1065, ea382, eb383⟩ := c1_elim hm381
      have e384 := ea382
      subst e384
      have e385 := (eb383).symm
      subst e385
      rw [op_c1 v0 p1064 p1065]
      have hn386 := ref216 p1064 v0 p1065 p1062
      have hn387 := ref217 p1064 v0 p1065 p1062
      have hn388 := ref218 p1064 v0 p1065 p1062
      have hn389 := ref219 p1064 v0 p1065 p1062
      have hn390 := ref220 p1064 v0 p1065 p1062
      rw [op_free hn386 hn387 hn388 hn389 hn390]
      have hn391 := ref221 p1064 v0 p1065 p1062
      have hn392 := ref222 p1064 v0 p1065 p1062
      have hn393 := ref223 p1064 v0 p1065 p1062
      have hn394 := ref224 p1064 v0 p1065 p1062
      have hn395 := ref225 p1064 v0 p1065 p1062
      rw [op_free hn391 hn392 hn393 hn394 hn395]
      have hn396 := ref226 p1064 v0 p1065 p1062
      have hn397 := ref227 p1064 v0 p1065 p1062
      have hn398 := ref228 p1064 v0 p1065 p1062
      have hn399 := ref229 p1064 v0 p1065 p1062
      have hn400 := ref230 p1064 v0 p1065 p1062
      rw [op_free hn396 hn397 hn398 hn399 hn400]
      have hn401 := ref231 p1064 v0 p1065 p1062
      have hn402 := ref232 p1064 v0 p1065 p1062
      have hn403 := ref233 p1064 v0 p1065 p1062
      have hn404 := ref234 p1064 v0 p1065 p1062
      have hn405 := ref235 p1064 v0 p1065 p1062
      rw [op_free hn401 hn402 hn403 hn404 hn405]
      have hn406 := ref236 v0 p1064 p1065 p1062
      have hn407 := ref237 v0 p1064 p1065 p1062
      have hn408 := ref238 v0 p1064 p1065 p1062
      have hn409 := ref239 v0 p1064 p1065 p1062
      have hn410 := ref240 v0 p1064 p1065 p1062
      rw [op_free hn406 hn407 hn408 hn409 hn410]
      by_cases hm411 : c1 (node (node p1064 (node v0 (node v0 (node (node p1064 p1065) (node v0 v0))))) (node (node p1064 (node v0 (node v0 (node (node p1064 p1065) (node v0 v0))))) (node (node p1064 (node v0 (node v0 (node (node p1064 p1065) (node v0 v0))))) (node p1062 (node (node p1064 (node v0 (node v0 (node (node p1064 p1065) (node v0 v0))))) (node p1064 (node v0 (node v0 (node (node p1064 p1065) (node v0 v0)))))))))) (node v0 (node (node (node p1064 (node v0 (node v0 (node (node p1064 p1065) (node v0 v0))))) (node (node p1064 (node v0 (node v0 (node (node p1064 p1065) (node v0 v0))))) (node (node p1064 (node v0 (node v0 (node (node p1064 p1065) (node v0 v0))))) (node p1062 (node (node p1064 (node v0 (node v0 (node (node p1064 p1065) (node v0 v0))))) (node p1064 (node v0 (node v0 (node (node p1064 p1065) (node v0 v0)))))))))) (node (node (node p1064 (node v0 (node v0 (node (node p1064 p1065) (node v0 v0))))) (node (node p1064 (node v0 (node v0 (node (node p1064 p1065) (node v0 v0))))) (node (node p1064 (node v0 (node v0 (node (node p1064 p1065) (node v0 v0))))) (node p1062 (node (node p1064 (node v0 (node v0 (node (node p1064 p1065) (node v0 v0))))) (node p1064 (node v0 (node v0 (node (node p1064 p1065) (node v0 v0)))))))))) (node p1064 (node (node (node p1064 (node v0 (node v0 (node (node p1064 p1065) (node v0 v0))))) (node (node p1064 (node v0 (node v0 (node (node p1064 p1065) (node v0 v0))))) (node (node p1064 (node v0 (node v0 (node (node p1064 p1065) (node v0 v0))))) (node p1062 (node (node p1064 (node v0 (node v0 (node (node p1064 p1065) (node v0 v0))))) (node p1064 (node v0 (node v0 (node (node p1064 p1065) (node v0 v0)))))))))) (node (node p1064 (node v0 (node v0 (node (node p1064 p1065) (node v0 v0))))) (node (node p1064 (node v0 (node v0 (node (node p1064 p1065) (node v0 v0))))) (node (node p1064 (node v0 (node v0 (node (node p1064 p1065) (node v0 v0))))) (node p1062 (node (node p1064 (node v0 (node v0 (node (node p1064 p1065) (node v0 v0))))) (node p1064 (node v0 (node v0 (node (node p1064 p1065) (node v0 v0)))))))))))))))
      · obtain ⟨p1066, p1067, p1068, ea412, eb413⟩ := c1_elim hm411
        have e414 := ea412
        subst e414
        have e415 := Tr.node.inj eb413
        have e416 := e415.1
        subst e416
        have e417 := Tr.node.inj e415.2
        have e418 := Tr.node.inj e417.2
        have e419 := Tr.node.inj e418.2
        have e420 := (e419.1).symm
        subst e420
        rw [op_c1 (node (node (node v0 p1068) (node v0 (node v0 (node (node (node v0 p1068) p1065) (node v0 v0))))) (node (node (node v0 p1068) (node v0 (node v0 (node (node (node v0 p1068) p1065) (node v0 v0))))) (node (node (node v0 p1068) (node v0 (node v0 (node (node (node v0 p1068) p1065) (node v0 v0))))) (node p1062 (node (node (node v0 p1068) (node v0 (node v0 (node (node (node v0 p1068) p1065) (node v0 v0))))) (node (node v0 p1068) (node v0 (node v0 (node (node (node v0 p1068) p1065) (node v0 v0)))))))))) v0 p1068]
      rw [op_c2 (node (node p1064 (node v0 (node v0 (node (node p1064 p1065) (node v0 v0))))) (node (node p1064 (node v0 (node v0 (node (node p1064 p1065) (node v0 v0))))) (node (node p1064 (node v0 (node v0 (node (node p1064 p1065) (node v0 v0))))) (node p1062 (node (node p1064 (node v0 (node v0 (node (node p1064 p1065) (node v0 v0))))) (node p1064 (node v0 (node v0 (node (node p1064 p1065) (node v0 v0)))))))))) v0 p1064 hm411]
    by_cases hm421 : c2 v0 p1061
    · obtain ⟨p1069, p1070, p1071, ea422, eb423⟩ := c2_elim hm421
      have e424 := ea422
      subst e424
      have e425 := (eb423).symm
      subst e425
      rw [op_c2 v0 p1070 p1071 hm381]
      have hn426 := ref241 p1070 v0 p1071 p1062
      have hn427 := ref242 p1070 v0 p1071 p1062
      have hn428 := ref243 p1070 v0 p1071 p1062
      have hn429 := ref244 p1070 v0 p1071 p1062
      have hn430 := ref245 p1070 v0 p1071 p1062
      rw [op_free hn426 hn427 hn428 hn429 hn430]
      have hn431 := ref246 p1070 v0 p1071 p1062
      have hn432 := ref247 p1070 v0 p1071 p1062
      have hn433 := ref248 p1070 v0 p1071 p1062
      have hn434 := ref249 p1070 v0 p1071 p1062
      have hn435 := ref250 p1070 v0 p1071 p1062
      rw [op_free hn431 hn432 hn433 hn434 hn435]
      have hn436 := ref251 p1070 v0 p1071 p1062
      have hn437 := ref252 p1070 v0 p1071 p1062
      have hn438 := ref253 p1070 v0 p1071 p1062
      have hn439 := ref254 p1070 v0 p1071 p1062
      have hn440 := ref255 p1070 v0 p1071 p1062
      rw [op_free hn436 hn437 hn438 hn439 hn440]
      have hn441 := ref256 p1070 v0 p1071 p1062
      have hn442 := ref257 p1070 v0 p1071 p1062
      have hn443 := ref258 p1070 v0 p1071 p1062
      have hn444 := ref259 p1070 v0 p1071 p1062
      have hn445 := ref260 p1070 v0 p1071 p1062
      rw [op_free hn441 hn442 hn443 hn444 hn445]
      have hn446 := ref261 v0 p1070 p1071 p1062
      have hn447 := ref262 v0 p1070 p1071 p1062
      have hn448 := ref263 v0 p1070 p1071 p1062
      have hn449 := ref264 v0 p1070 p1071 p1062
      have hn450 := ref265 v0 p1070 p1071 p1062
      rw [op_free hn446 hn447 hn448 hn449 hn450]
      by_cases hm451 : c1 (node (node p1070 (node v0 (node v0 (node p1071 (node v0 v0))))) (node (node p1070 (node v0 (node v0 (node p1071 (node v0 v0))))) (node (node p1070 (node v0 (node v0 (node p1071 (node v0 v0))))) (node p1062 (node (node p1070 (node v0 (node v0 (node p1071 (node v0 v0))))) (node p1070 (node v0 (node v0 (node p1071 (node v0 v0)))))))))) (node v0 (node (node (node p1070 (node v0 (node v0 (node p1071 (node v0 v0))))) (node (node p1070 (node v0 (node v0 (node p1071 (node v0 v0))))) (node (node p1070 (node v0 (node v0 (node p1071 (node v0 v0))))) (node p1062 (node (node p1070 (node v0 (node v0 (node p1071 (node v0 v0))))) (node p1070 (node v0 (node v0 (node p1071 (node v0 v0)))))))))) (node (node (node p1070 (node v0 (node v0 (node p1071 (node v0 v0))))) (node (node p1070 (node v0 (node v0 (node p1071 (node v0 v0))))) (node (node p1070 (node v0 (node v0 (node p1071 (node v0 v0))))) (node p1062 (node (node p1070 (node v0 (node v0 (node p1071 (node v0 v0))))) (node p1070 (node v0 (node v0 (node p1071 (node v0 v0)))))))))) (node p1070 (node (node (node p1070 (node v0 (node v0 (node p1071 (node v0 v0))))) (node (node p1070 (node v0 (node v0 (node p1071 (node v0 v0))))) (node (node p1070 (node v0 (node v0 (node p1071 (node v0 v0))))) (node p1062 (node (node p1070 (node v0 (node v0 (node p1071 (node v0 v0))))) (node p1070 (node v0 (node v0 (node p1071 (node v0 v0)))))))))) (node (node p1070 (node v0 (node v0 (node p1071 (node v0 v0))))) (node (node p1070 (node v0 (node v0 (node p1071 (node v0 v0))))) (node (node p1070 (node v0 (node v0 (node p1071 (node v0 v0))))) (node p1062 (node (node p1070 (node v0 (node v0 (node p1071 (node v0 v0))))) (node p1070 (node v0 (node v0 (node p1071 (node v0 v0)))))))))))))))
      · obtain ⟨p1072, p1073, p1074, ea452, eb453⟩ := c1_elim hm451
        have e454 := ea452
        subst e454
        have e455 := Tr.node.inj eb453
        have e456 := e455.1
        subst e456
        have e457 := Tr.node.inj e455.2
        have e458 := Tr.node.inj e457.2
        have e459 := Tr.node.inj e458.2
        have e460 := (e459.1).symm
        subst e460
        rw [op_c1 (node (node (node v0 p1074) (node v0 (node v0 (node p1071 (node v0 v0))))) (node (node (node v0 p1074) (node v0 (node v0 (node p1071 (node v0 v0))))) (node (node (node v0 p1074) (node v0 (node v0 (node p1071 (node v0 v0))))) (node p1062 (node (node (node v0 p1074) (node v0 (node v0 (node p1071 (node v0 v0))))) (node (node v0 p1074) (node v0 (node v0 (node p1071 (node v0 v0)))))))))) v0 p1074]
      rw [op_c2 (node (node p1070 (node v0 (node v0 (node p1071 (node v0 v0))))) (node (node p1070 (node v0 (node v0 (node p1071 (node v0 v0))))) (node (node p1070 (node v0 (node v0 (node p1071 (node v0 v0))))) (node p1062 (node (node p1070 (node v0 (node v0 (node p1071 (node v0 v0))))) (node p1070 (node v0 (node v0 (node p1071 (node v0 v0)))))))))) v0 p1070 hm451]
    have hn461 := ref266 v0 p1061 p1062 hv1
    by_cases hm462 : c4 v0 p1061
    · obtain ⟨p1075, p1076, ea463, eb464⟩ := c4_elim hm462
      have e465 := (ea463).symm
      subst e465
      have e466 := (eb464).symm
      subst e466
      rw [op_c4 p1075 p1076 hm381 hm421 hn461]
      have hn467 := ref267 p1075 p1076 p1062
      have hn468 := ref268 p1075 p1076 p1062
      have hn469 := ref269 p1075 p1076 p1062
      have hn470 := ref270 p1075 p1076 p1062
      have hn471 := ref271 p1075 p1076 p1062
      rw [op_free hn467 hn468 hn469 hn470 hn471]
      have hn472 := ref272 p1075 p1076 p1062
      have hn473 := ref273 p1075 p1076 p1062
      have hn474 := ref274 p1075 p1076 p1062
      have hn475 := ref275 p1075 p1076 p1062
      have hn476 := ref276 p1075 p1076 p1062
      rw [op_free hn472 hn473 hn474 hn475 hn476]
      have hn477 := ref277 p1075 p1076 p1062
      have hn478 := ref278 p1075 p1076 p1062
      have hn479 := ref279 p1075 p1076 p1062
      have hn480 := ref280 p1075 p1076 p1062
      have hn481 := ref281 p1075 p1076 p1062
      rw [op_free hn477 hn478 hn479 hn480 hn481]
      have hn482 := ref282 p1075 p1076 p1062
      have hn483 := ref283 p1075 p1076 p1062
      have hn484 := ref284 p1075 p1076 p1062
      have hn485 := ref285 p1075 p1076 p1062
      have hn486 := ref286 p1075 p1076 p1062
      rw [op_free hn482 hn483 hn484 hn485 hn486]
      have hn487 := ref287 p1075 p1076 p1062
      have hn488 := ref288 p1075 p1076 p1062
      have hn489 := ref289 p1075 p1076 p1062
      have hn490 := ref290 p1075 p1076 p1062
      have hn491 := ref291 p1075 p1076 p1062
      rw [op_free hn487 hn488 hn489 hn490 hn491]
      have hn492 := ref292 p1075 p1076 p1062
      rw [op_c2 (node (node p1075 (node p1075 (node p1075 (node p1076 (node p1075 p1075))))) (node (node p1075 (node p1075 (node p1075 (node p1076 (node p1075 p1075))))) (node (node p1075 (node p1075 (node p1075 (node p1076 (node p1075 p1075))))) (node p1062 (node (node p1075 (node p1075 (node p1075 (node p1076 (node p1075 p1075))))) (node p1075 (node p1075 (node p1075 (node p1076 (node p1075 p1075)))))))))) (node p1075 (node p1075 (node p1076 (node p1075 p1075)))) p1075 hn492]
    by_cases hm493 : c5 v0 p1061
    · obtain ⟨p1077, p1078, p1079, ea494, eb495⟩ := c5_elim hm493
      have e496 := (ea494).symm
      subst e496
      have e497 := (eb495).symm
      subst e497
      rw [op_c5 p1077 p1078 p1079 hm381 hm421 hn461 hm462]
      have hn498 := ref241 p1079 p1077 p1078 p1062
      have hn499 := ref242 p1079 p1077 p1078 p1062
      have hn500 := ref243 p1079 p1077 p1078 p1062
      have hn501 := ref244 p1079 p1077 p1078 p1062
      have hn502 := ref245 p1079 p1077 p1078 p1062
      rw [op_free hn498 hn499 hn500 hn501 hn502]
      have hn503 := ref246 p1079 p1077 p1078 p1062
      have hn504 := ref247 p1079 p1077 p1078 p1062
      have hn505 := ref248 p1079 p1077 p1078 p1062
      have hn506 := ref249 p1079 p1077 p1078 p1062
      have hn507 := ref250 p1079 p1077 p1078 p1062
      rw [op_free hn503 hn504 hn505 hn506 hn507]
      have hn508 := ref251 p1079 p1077 p1078 p1062
      have hn509 := ref252 p1079 p1077 p1078 p1062
      have hn510 := ref253 p1079 p1077 p1078 p1062
      have hn511 := ref254 p1079 p1077 p1078 p1062
      have hn512 := ref255 p1079 p1077 p1078 p1062
      rw [op_free hn508 hn509 hn510 hn511 hn512]
      have hn513 := ref256 p1079 p1077 p1078 p1062
      have hn514 := ref257 p1079 p1077 p1078 p1062
      have hn515 := ref258 p1079 p1077 p1078 p1062
      have hn516 := ref259 p1079 p1077 p1078 p1062
      have hn517 := ref260 p1079 p1077 p1078 p1062
      rw [op_free hn513 hn514 hn515 hn516 hn517]
      have hn518 := ref293 p1077 p1078 p1079 p1062
      have hn519 := ref294 p1077 p1078 p1079 p1062
      have hn520 := ref295 p1077 p1078 p1079 p1062
      have hn521 := ref296 p1077 p1078 p1079 p1062
      have hn522 := ref297 p1077 p1078 p1079 p1062
      rw [op_free hn518 hn519 hn520 hn521 hn522]
      by_cases hm523 : c1 (node (node p1079 (node p1077 (node p1077 (node p1078 (node p1077 p1077))))) (node (node p1079 (node p1077 (node p1077 (node p1078 (node p1077 p1077))))) (node (node p1079 (node p1077 (node p1077 (node p1078 (node p1077 p1077))))) (node p1062 (node (node p1079 (node p1077 (node p1077 (node p1078 (node p1077 p1077))))) (node p1079 (node p1077 (node p1077 (node p1078 (node p1077 p1077)))))))))) (node (node p1077 (node p1077 (node p1078 (node p1077 p1077)))) (node (node (node p1079 (node p1077 (node p1077 (node p1078 (node p1077 p1077))))) (node (node p1079 (node p1077 (node p1077 (node p1078 (node p1077 p1077))))) (node (node p1079 (node p1077 (node p1077 (node p1078 (node p1077 p1077))))) (node p1062 (node (node p1079 (node p1077 (node p1077 (node p1078 (node p1077 p1077))))) (node p1079 (node p1077 (node p1077 (node p1078 (node p1077 p1077)))))))))) (node (node (node p1079 (node p1077 (node p1077 (node p1078 (node p1077 p1077))))) (node (node p1079 (node p1077 (node p1077 (node p1078 (node p1077 p1077))))) (node (node p1079 (node p1077 (node p1077 (node p1078 (node p1077 p1077))))) (node p1062 (node (node p1079 (node p1077 (node p1077 (node p1078 (node p1077 p1077))))) (node p1079 (node p1077 (node p1077 (node p1078 (node p1077 p1077)))))))))) (node p1079 (node (node (node p1079 (node p1077 (node p1077 (node p1078 (node p1077 p1077))))) (node (node p1079 (node p1077 (node p1077 (node p1078 (node p1077 p1077))))) (node (node p1079 (node p1077 (node p1077 (node p1078 (node p1077 p1077))))) (node p1062 (node (node p1079 (node p1077 (node p1077 (node p1078 (node p1077 p1077))))) (node p1079 (node p1077 (node p1077 (node p1078 (node p1077 p1077)))))))))) (node (node p1079 (node p1077 (node p1077 (node p1078 (node p1077 p1077))))) (node (node p1079 (node p1077 (node p1077 (node p1078 (node p1077 p1077))))) (node (node p1079 (node p1077 (node p1077 (node p1078 (node p1077 p1077))))) (node p1062 (node (node p1079 (node p1077 (node p1077 (node p1078 (node p1077 p1077))))) (node p1079 (node p1077 (node p1077 (node p1078 (node p1077 p1077)))))))))))))))
      · obtain ⟨p1080, p1081, p1082, ea524, eb525⟩ := c1_elim hm523
        have e526 := ea524
        subst e526
        have e527 := Tr.node.inj eb525
        have e528 := e527.1
        subst e528
        have e529 := Tr.node.inj e527.2
        have e530 := Tr.node.inj e529.2
        have e531 := Tr.node.inj e530.2
        have e532 := (e531.1).symm
        subst e532
        rw [op_c1 (node (node (node (node p1077 (node p1077 (node p1078 (node p1077 p1077)))) p1082) (node p1077 (node p1077 (node p1078 (node p1077 p1077))))) (node (node (node (node p1077 (node p1077 (node p1078 (node p1077 p1077)))) p1082) (node p1077 (node p1077 (node p1078 (node p1077 p1077))))) (node (node (node (node p1077 (node p1077 (node p1078 (node p1077 p1077)))) p1082) (node p1077 (node p1077 (node p1078 (node p1077 p1077))))) (node p1062 (node (node (node (node p1077 (node p1077 (node p1078 (node p1077 p1077)))) p1082) (node p1077 (node p1077 (node p1078 (node p1077 p1077))))) (node (node (node p1077 (node p1077 (node p1078 (node p1077 p1077)))) p1082) (node p1077 (node p1077 (node p1078 (node p1077 p1077)))))))))) (node p1077 (node p1077 (node p1078 (node p1077 p1077)))) p1082]
      rw [op_c2 (node (node p1079 (node p1077 (node p1077 (node p1078 (node p1077 p1077))))) (node (node p1079 (node p1077 (node p1077 (node p1078 (node p1077 p1077))))) (node (node p1079 (node p1077 (node p1077 (node p1078 (node p1077 p1077))))) (node p1062 (node (node p1079 (node p1077 (node p1077 (node p1078 (node p1077 p1077))))) (node p1079 (node p1077 (node p1077 (node p1078 (node p1077 p1077)))))))))) (node p1077 (node p1077 (node p1078 (node p1077 p1077)))) p1079 hm523]
    rw [op_free hm381 hm421 hn461 hm462 hm493]
    have hn533 := ref298 p1061 p1062
    have hn534 := ref299 p1061 p1062
    have hn535 := ref300 p1061 p1062
    have hn536 := ref301 p1061 p1062
    have hn537 := ref302 p1061 p1062
    rw [op_free hn533 hn534 hn535 hn536 hn537]
    have hn538 := ref303 v0 p1061 p1062
    have hn539 := ref304 v0 p1061 p1062
    have hn540 := ref305 v0 p1061 p1062
    have hn541 := ref306 v0 p1061 p1062
    have hn542 := ref307 v0 p1061 p1062
    rw [op_free hn538 hn539 hn540 hn541 hn542]
    have hn543 := ref308 p1061 p1062 v0
    have hn544 := ref309 p1061 p1062 v0
    have hn545 := ref310 p1061 p1062 v0
    have hn546 := ref311 p1061 p1062 v0
    have hn547 := ref312 p1061 p1062 v0
    rw [op_free hn543 hn544 hn545 hn546 hn547]
    have hn548 := ref313 p1061 p1062 v0
    have hn549 := ref314 p1061 p1062 v0
    have hn550 := ref315 p1061 p1062 v0
    have hn551 := ref316 p1061 p1062 v0
    have hn552 := ref317 p1061 p1062 v0
    rw [op_free hn548 hn549 hn550 hn551 hn552]
    have hn553 := ref318 v0 p1061 p1062
    have hn554 := ref319 v0 p1061 p1062
    have hn555 := ref320 v0 p1061 p1062
    have hn556 := ref321 v0 p1061 p1062
    have hn557 := ref322 v0 p1061 p1062
    rw [op_free hn553 hn554 hn555 hn556 hn557]
    rw [op_c1 (node p1061 (node p1061 (node p1061 (node p1062 (node p1061 p1061))))) v0 p1061]
  by_cases hm558 : c5 v2 v1
  · obtain ⟨p1083, p1084, p1085, ea559, eb560⟩ := c5_elim hm558
    have e561 := (ea559).symm
    subst e561
    have e562 := (eb560).symm
    subst e562
    rw [op_c5 p1083 p1084 p1085 hm11 hm193 hn375 hm376]
    by_cases hm563 : c1 v0 p1085
    · obtain ⟨p1086, p1087, p1088, ea564, eb565⟩ := c1_elim hm563
      have e566 := ea564
      subst e566
      have e567 := (eb565).symm
      subst e567
      rw [op_c1 v0 p1087 p1088]
      have hn568 := ref108 p1087 v0 p1088 p1083 p1084
      have hn569 := ref109 p1087 v0 p1088 p1083 p1084
      have hn570 := ref110 p1087 v0 p1088 p1083 p1084
      have hn571 := ref111 p1087 v0 p1088 p1083 p1084
      have hn572 := ref112 p1087 v0 p1088 p1083 p1084
      rw [op_free hn568 hn569 hn570 hn571 hn572]
      have hn573 := ref113 p1087 v0 p1088 p1083 p1084
      have hn574 := ref114 p1087 v0 p1088 p1083 p1084
      have hn575 := ref115 p1087 v0 p1088 p1083 p1084
      have hn576 := ref116 p1087 v0 p1088 p1083 p1084
      have hn577 := ref117 p1087 v0 p1088 p1083 p1084
      rw [op_free hn573 hn574 hn575 hn576 hn577]
      have hn578 := ref118 p1087 v0 p1088 p1083 p1084
      have hn579 := ref119 p1087 v0 p1088 p1083 p1084
      have hn580 := ref120 p1087 v0 p1088 p1083 p1084
      have hn581 := ref121 p1087 v0 p1088 p1083 p1084
      have hn582 := ref122 p1087 v0 p1088 p1083 p1084
      rw [op_free hn578 hn579 hn580 hn581 hn582]
      have hn583 := ref123 p1087 v0 p1088 p1083 p1084
      have hn584 := ref124 p1087 v0 p1088 p1083 p1084
      have hn585 := ref125 p1087 v0 p1088 p1083 p1084
      have hn586 := ref126 p1087 v0 p1088 p1083 p1084
      have hn587 := ref127 p1087 v0 p1088 p1083 p1084
      rw [op_free hn583 hn584 hn585 hn586 hn587]
      have hn588 := ref128 v0 p1087 p1088 p1083 p1084
      have hn589 := ref129 v0 p1087 p1088 p1083 p1084
      have hn590 := ref130 v0 p1087 p1088 p1083 p1084
      have hn591 := ref131 v0 p1087 p1088 p1083 p1084
      have hn592 := ref132 v0 p1087 p1088 p1083 p1084
      rw [op_free hn588 hn589 hn590 hn591 hn592]
      by_cases hm593 : c1 (node (node p1087 (node v0 (node v0 (node (node p1087 p1088) (node v0 v0))))) (node p1083 (node p1083 (node p1084 (node p1083 p1083))))) (node v0 (node (node (node p1087 (node v0 (node v0 (node (node p1087 p1088) (node v0 v0))))) (node p1083 (node p1083 (node p1084 (node p1083 p1083))))) (node (node (node p1087 (node v0 (node v0 (node (node p1087 p1088) (node v0 v0))))) (node p1083 (node p1083 (node p1084 (node p1083 p1083))))) (node p1087 (node (node (node p1087 (node v0 (node v0 (node (node p1087 p1088) (node v0 v0))))) (node p1083 (node p1083 (node p1084 (node p1083 p1083))))) (node (node p1087 (node v0 (node v0 (node (node p1087 p1088) (node v0 v0))))) (node p1083 (node p1083 (node p1084 (node p1083 p1083))))))))))
      · obtain ⟨p1089, p1090, p1091, ea594, eb595⟩ := c1_elim hm593
        have e596 := ea594
        subst e596
        have e597 := Tr.node.inj eb595
        have e598 := e597.1
        subst e598
        have e599 := Tr.node.inj e597.2
        have e600 := Tr.node.inj e599.2
        have e601 := Tr.node.inj e600.2
        have e602 := (e601.1).symm
        subst e602
        rw [op_c1 (node (node (node v0 p1091) (node v0 (node v0 (node (node (node v0 p1091) p1088) (node v0 v0))))) (node p1083 (node p1083 (node p1084 (node p1083 p1083))))) v0 p1091]
      rw [op_c2 (node (node p1087 (node v0 (node v0 (node (node p1087 p1088) (node v0 v0))))) (node p1083 (node p1083 (node p1084 (node p1083 p1083))))) v0 p1087 hm593]
    by_cases hm603 : c2 v0 p1085
    · obtain ⟨p1092, p1093, p1094, ea604, eb605⟩ := c2_elim hm603
      have e606 := ea604
      subst e606
      have e607 := (eb605).symm
      subst e607
      rw [op_c2 v0 p1093 p1094 hm563]
      have hn608 := ref133 p1093 v0 p1094 p1083 p1084
      have hn609 := ref134 p1093 v0 p1094 p1083 p1084
      have hn610 := ref135 p1093 v0 p1094 p1083 p1084
      have hn611 := ref136 p1093 v0 p1094 p1083 p1084
      have hn612 := ref137 p1093 v0 p1094 p1083 p1084
      rw [op_free hn608 hn609 hn610 hn611 hn612]
      have hn613 := ref138 p1093 v0 p1094 p1083 p1084
      have hn614 := ref139 p1093 v0 p1094 p1083 p1084
      have hn615 := ref140 p1093 v0 p1094 p1083 p1084
      have hn616 := ref141 p1093 v0 p1094 p1083 p1084
      have hn617 := ref142 p1093 v0 p1094 p1083 p1084
      rw [op_free hn613 hn614 hn615 hn616 hn617]
      have hn618 := ref143 p1093 v0 p1094 p1083 p1084
      have hn619 := ref144 p1093 v0 p1094 p1083 p1084
      have hn620 := ref145 p1093 v0 p1094 p1083 p1084
      have hn621 := ref146 p1093 v0 p1094 p1083 p1084
      have hn622 := ref147 p1093 v0 p1094 p1083 p1084
      rw [op_free hn618 hn619 hn620 hn621 hn622]
      have hn623 := ref148 p1093 v0 p1094 p1083 p1084
      have hn624 := ref149 p1093 v0 p1094 p1083 p1084
      have hn625 := ref150 p1093 v0 p1094 p1083 p1084
      have hn626 := ref151 p1093 v0 p1094 p1083 p1084
      have hn627 := ref152 p1093 v0 p1094 p1083 p1084
      rw [op_free hn623 hn624 hn625 hn626 hn627]
      have hn628 := ref153 v0 p1093 p1094 p1083 p1084
      have hn629 := ref154 v0 p1093 p1094 p1083 p1084
      have hn630 := ref155 v0 p1093 p1094 p1083 p1084
      have hn631 := ref156 v0 p1093 p1094 p1083 p1084
      have hn632 := ref157 v0 p1093 p1094 p1083 p1084
      rw [op_free hn628 hn629 hn630 hn631 hn632]
      by_cases hm633 : c1 (node (node p1093 (node v0 (node v0 (node p1094 (node v0 v0))))) (node p1083 (node p1083 (node p1084 (node p1083 p1083))))) (node v0 (node (node (node p1093 (node v0 (node v0 (node p1094 (node v0 v0))))) (node p1083 (node p1083 (node p1084 (node p1083 p1083))))) (node (node (node p1093 (node v0 (node v0 (node p1094 (node v0 v0))))) (node p1083 (node p1083 (node p1084 (node p1083 p1083))))) (node p1093 (node (node (node p1093 (node v0 (node v0 (node p1094 (node v0 v0))))) (node p1083 (node p1083 (node p1084 (node p1083 p1083))))) (node (node p1093 (node v0 (node v0 (node p1094 (node v0 v0))))) (node p1083 (node p1083 (node p1084 (node p1083 p1083))))))))))
      · obtain ⟨p1095, p1096, p1097, ea634, eb635⟩ := c1_elim hm633
        have e636 := ea634
        subst e636
        have e637 := Tr.node.inj eb635
        have e638 := e637.1
        subst e638
        have e639 := Tr.node.inj e637.2
        have e640 := Tr.node.inj e639.2
        have e641 := Tr.node.inj e640.2
        have e642 := (e641.1).symm
        subst e642
        rw [op_c1 (node (node (node v0 p1097) (node v0 (node v0 (node p1094 (node v0 v0))))) (node p1083 (node p1083 (node p1084 (node p1083 p1083))))) v0 p1097]
      rw [op_c2 (node (node p1093 (node v0 (node v0 (node p1094 (node v0 v0))))) (node p1083 (node p1083 (node p1084 (node p1083 p1083))))) v0 p1093 hm633]
    have hn643 := ref158 v0 p1085 p1083 p1084 hv1
    by_cases hm644 : c4 v0 p1085
    · obtain ⟨p1098, p1099, ea645, eb646⟩ := c4_elim hm644
      have e647 := (ea645).symm
      subst e647
      have e648 := (eb646).symm
      subst e648
      rw [op_c4 p1098 p1099 hm563 hm603 hn643]
      have hn649 := ref159 p1098 p1099 p1083 p1084
      have hn650 := ref160 p1098 p1099 p1083 p1084
      have hn651 := ref161 p1098 p1099 p1083 p1084
      have hn652 := ref162 p1098 p1099 p1083 p1084
      have hn653 := ref163 p1098 p1099 p1083 p1084
      rw [op_free hn649 hn650 hn651 hn652 hn653]
      have hn654 := ref164 p1098 p1099 p1083 p1084
      have hn655 := ref165 p1098 p1099 p1083 p1084
      have hn656 := ref166 p1098 p1099 p1083 p1084
      have hn657 := ref167 p1098 p1099 p1083 p1084
      have hn658 := ref168 p1098 p1099 p1083 p1084
      rw [op_free hn654 hn655 hn656 hn657 hn658]
      have hn659 := ref169 p1098 p1099 p1083 p1084
      have hn660 := ref170 p1098 p1099 p1083 p1084
      have hn661 := ref171 p1098 p1099 p1083 p1084
      have hn662 := ref172 p1098 p1099 p1083 p1084
      have hn663 := ref173 p1098 p1099 p1083 p1084
      rw [op_free hn659 hn660 hn661 hn662 hn663]
      have hn664 := ref174 p1098 p1099 p1083 p1084
      have hn665 := ref175 p1098 p1099 p1083 p1084
      have hn666 := ref176 p1098 p1099 p1083 p1084
      have hn667 := ref177 p1098 p1099 p1083 p1084
      have hn668 := ref178 p1098 p1099 p1083 p1084
      rw [op_free hn664 hn665 hn666 hn667 hn668]
      have hn669 := ref179 p1098 p1099 p1083 p1084
      have hn670 := ref180 p1098 p1099 p1083 p1084
      have hn671 := ref181 p1098 p1099 p1083 p1084
      have hn672 := ref182 p1098 p1099 p1083 p1084
      have hn673 := ref183 p1098 p1099 p1083 p1084
      rw [op_free hn669 hn670 hn671 hn672 hn673]
      have hn674 := ref184 p1098 p1099 p1083 p1084
      rw [op_c2 (node (node p1098 (node p1098 (node p1098 (node p1099 (node p1098 p1098))))) (node p1083 (node p1083 (node p1084 (node p1083 p1083))))) (node p1098 (node p1098 (node p1099 (node p1098 p1098)))) p1098 hn674]
    by_cases hm675 : c5 v0 p1085
    · obtain ⟨p1100, p1101, p1102, ea676, eb677⟩ := c5_elim hm675
      have e678 := (ea676).symm
      subst e678
      have e679 := (eb677).symm
      subst e679
      rw [op_c5 p1100 p1101 p1102 hm563 hm603 hn643 hm644]
      have hn680 := ref133 p1102 p1100 p1101 p1083 p1084
      have hn681 := ref134 p1102 p1100 p1101 p1083 p1084
      have hn682 := ref135 p1102 p1100 p1101 p1083 p1084
      have hn683 := ref136 p1102 p1100 p1101 p1083 p1084
      have hn684 := ref137 p1102 p1100 p1101 p1083 p1084
      rw [op_free hn680 hn681 hn682 hn683 hn684]
      have hn685 := ref138 p1102 p1100 p1101 p1083 p1084
      have hn686 := ref139 p1102 p1100 p1101 p1083 p1084
      have hn687 := ref140 p1102 p1100 p1101 p1083 p1084
      have hn688 := ref141 p1102 p1100 p1101 p1083 p1084
      have hn689 := ref142 p1102 p1100 p1101 p1083 p1084
      rw [op_free hn685 hn686 hn687 hn688 hn689]
      have hn690 := ref143 p1102 p1100 p1101 p1083 p1084
      have hn691 := ref144 p1102 p1100 p1101 p1083 p1084
      have hn692 := ref145 p1102 p1100 p1101 p1083 p1084
      have hn693 := ref146 p1102 p1100 p1101 p1083 p1084
      have hn694 := ref147 p1102 p1100 p1101 p1083 p1084
      rw [op_free hn690 hn691 hn692 hn693 hn694]
      have hn695 := ref148 p1102 p1100 p1101 p1083 p1084
      have hn696 := ref149 p1102 p1100 p1101 p1083 p1084
      have hn697 := ref150 p1102 p1100 p1101 p1083 p1084
      have hn698 := ref151 p1102 p1100 p1101 p1083 p1084
      have hn699 := ref152 p1102 p1100 p1101 p1083 p1084
      rw [op_free hn695 hn696 hn697 hn698 hn699]
      have hn700 := ref185 p1100 p1101 p1102 p1083 p1084
      have hn701 := ref186 p1100 p1101 p1102 p1083 p1084
      have hn702 := ref187 p1100 p1101 p1102 p1083 p1084
      have hn703 := ref188 p1100 p1101 p1102 p1083 p1084
      have hn704 := ref189 p1100 p1101 p1102 p1083 p1084
      rw [op_free hn700 hn701 hn702 hn703 hn704]
      by_cases hm705 : c1 (node (node p1102 (node p1100 (node p1100 (node p1101 (node p1100 p1100))))) (node p1083 (node p1083 (node p1084 (node p1083 p1083))))) (node (node p1100 (node p1100 (node p1101 (node p1100 p1100)))) (node (node (node p1102 (node p1100 (node p1100 (node p1101 (node p1100 p1100))))) (node p1083 (node p1083 (node p1084 (node p1083 p1083))))) (node (node (node p1102 (node p1100 (node p1100 (node p1101 (node p1100 p1100))))) (node p1083 (node p1083 (node p1084 (node p1083 p1083))))) (node p1102 (node (node (node p1102 (node p1100 (node p1100 (node p1101 (node p1100 p1100))))) (node p1083 (node p1083 (node p1084 (node p1083 p1083))))) (node (node p1102 (node p1100 (node p1100 (node p1101 (node p1100 p1100))))) (node p1083 (node p1083 (node p1084 (node p1083 p1083))))))))))
      · obtain ⟨p1103, p1104, p1105, ea706, eb707⟩ := c1_elim hm705
        have e708 := ea706
        subst e708
        have e709 := Tr.node.inj eb707
        have e710 := e709.1
        subst e710
        have e711 := Tr.node.inj e709.2
        have e712 := Tr.node.inj e711.2
        have e713 := Tr.node.inj e712.2
        have e714 := (e713.1).symm
        subst e714
        rw [op_c1 (node (node (node (node p1100 (node p1100 (node p1101 (node p1100 p1100)))) p1105) (node p1100 (node p1100 (node p1101 (node p1100 p1100))))) (node p1083 (node p1083 (node p1084 (node p1083 p1083))))) (node p1100 (node p1100 (node p1101 (node p1100 p1100)))) p1105]
      rw [op_c2 (node (node p1102 (node p1100 (node p1100 (node p1101 (node p1100 p1100))))) (node p1083 (node p1083 (node p1084 (node p1083 p1083))))) (node p1100 (node p1100 (node p1101 (node p1100 p1100)))) p1102 hm705]
    rw [op_free hm563 hm603 hn643 hm644 hm675]
    have hn715 := ref190 p1085 p1083 p1084
    have hn716 := ref191 p1085 p1083 p1084
    have hn717 := ref192 p1085 p1083 p1084
    have hn718 := ref193 p1085 p1083 p1084
    have hn719 := ref194 p1085 p1083 p1084
    rw [op_free hn715 hn716 hn717 hn718 hn719]
    have hn720 := ref195 v0 p1085 p1083 p1084
    have hn721 := ref196 v0 p1085 p1083 p1084
    have hn722 := ref197 v0 p1085 p1083 p1084
    have hn723 := ref198 v0 p1085 p1083 p1084
    have hn724 := ref199 v0 p1085 p1083 p1084
    rw [op_free hn720 hn721 hn722 hn723 hn724]
    have hn725 := ref200 p1085 p1083 p1084 v0
    have hn726 := ref201 p1085 p1083 p1084 v0
    have hn727 := ref202 p1085 p1083 p1084 v0
    have hn728 := ref203 p1085 p1083 p1084 v0
    have hn729 := ref204 p1085 p1083 p1084 v0
    rw [op_free hn725 hn726 hn727 hn728 hn729]
    have hn730 := ref205 p1085 p1083 p1084 v0
    have hn731 := ref206 p1085 p1083 p1084 v0
    have hn732 := ref207 p1085 p1083 p1084 v0
    have hn733 := ref208 p1085 p1083 p1084 v0
    have hn734 := ref209 p1085 p1083 p1084 v0
    rw [op_free hn730 hn731 hn732 hn733 hn734]
    have hn735 := ref210 v0 p1085 p1083 p1084
    have hn736 := ref211 v0 p1085 p1083 p1084
    have hn737 := ref212 v0 p1085 p1083 p1084
    have hn738 := ref213 v0 p1085 p1083 p1084
    have hn739 := ref214 v0 p1085 p1083 p1084
    rw [op_free hn735 hn736 hn737 hn738 hn739]
    rw [op_c1 (node p1085 (node p1083 (node p1083 (node p1084 (node p1083 p1083))))) v0 p1085]
  rw [op_free hm11 hm193 hn375 hm376 hm558]
  by_cases hm740 : c1 v0 (node v2 v1)
  · obtain ⟨p1106, p1107, p1108, ea741, eb742⟩ := c1_elim hm740
    have e743 := ea741
    subst e743
    have e744 := Tr.node.inj eb742
    have e745 := e744.1
    subst e745
    have e746 := (e744.2).symm
    subst e746
    rw [op_c1 v0 v2 p1108]
    have hn747 := ref323 v0 v2 p1108
    have hn748 := ref324 v0 v2 p1108
    have hn749 := ref325 v0 v2 p1108
    have hn750 := ref326 v0 v2 p1108
    have hn751 := ref327 v0 v2 p1108
    rw [op_free hn747 hn748 hn749 hn750 hn751]
    have hn752 := ref328 v2 v0 p1108
    by_cases hm753 : c2 v2 (node (node v0 (node v0 (node (node v2 p1108) (node v0 v0)))) (node v0 (node v0 (node (node v2 p1108) (node v0 v0)))))
    · obtain ⟨p1109, p1110, p1111, ea754, eb755⟩ := c2_elim hm753
      have e756 := ea754
      subst e756
      have e757 := Tr.node.inj eb755
      have e758 := e757.1
      subst e758
      have e759 := Tr.node.inj e757.2
      have e760 := e759.1
      subst e760
      have e761 := Tr.node.inj e759.2
      have e762 := Tr.node.inj e761.2
      have e763 := e762.1
      subst e763
      rw [op_c2 v0 (node v0 (node v0 (node (node v0 p1108) (node v0 v0)))) (node v0 p1108) hn752]
      rw [op_free hn747 hn748 hn749 hn750 hn751]
      have hn764 := ref329 v0 p1108
      have hn765 := ref330 v0 p1108
      have hn766 := ref331 v0 p1108
      have hn767 := ref332 v0 p1108
      rw [op_c5 v0 (node v0 p1108) (node v0 (node v0 (node (node v0 p1108) (node v0 v0)))) hn764 hn765 hn766 hn767]
      rw [op_free hm11 hm193 hn375 hm376 hm558]
      have hn768 := ref333 v0 p1108
      have hn769 := ref334 v0 p1108
      have hn770 := ref335 v0 p1108
      rw [op_c4 v0 (node v0 p1108) hn768 hn769 hn770]
    have hn771 := ref336 v2 v0 p1108
    have hn772 := ref337 v2 v0 p1108
    have hn773 := ref338 v2 v0 p1108
    rw [op_free hn752 hm753 hn771 hn772 hn773]
    have hn774 := ref339 v0 v2 p1108
    have hn775 := ref340 v0 v2 p1108
    have hn776 := ref341 v0 v2 p1108
    have hn777 := ref342 v0 v2 p1108
    have hn778 := ref343 v0 v2 p1108
    rw [op_free hn774 hn775 hn776 hn777 hn778]
    have hn779 := ref344 v0 v2 p1108
    have hn780 := ref345 v0 v2 p1108
    have hn781 := ref346 v0 v2 p1108
    have hn782 := ref347 v0 v2 p1108
    have hn783 := ref348 v0 v2 p1108
    rw [op_free hn779 hn780 hn781 hn782 hn783]
    have hn784 := ref349 v0 v2 p1108
    have hn785 := ref350 v0 v2 p1108
    have hn786 := ref351 v0 v2 p1108
    have hn787 := ref352 v0 v2 p1108
    have hn788 := ref353 v0 v2 p1108
    rw [op_free hn784 hn785 hn786 hn787 hn788]
    by_cases hm789 : c1 (node v0 (node v0 (node (node v2 p1108) (node v0 v0)))) (node v0 (node (node v0 (node v0 (node (node v2 p1108) (node v0 v0)))) (node (node v0 (node v0 (node (node v2 p1108) (node v0 v0)))) (node v2 (node (node v0 (node v0 (node (node v2 p1108) (node v0 v0)))) (node v0 (node v0 (node (node v2 p1108) (node v0 v0)))))))))
    · obtain ⟨p1112, p1113, p1114, ea790, eb791⟩ := c1_elim hm789
      have e792 := ea790
      subst e792
      have e793 := Tr.node.inj eb791
      have e794 := e793.1
      subst e794
      have e795 := Tr.node.inj e793.2
      have e796 := Tr.node.inj e795.2
      have e797 := Tr.node.inj e796.2
      have e798 := (e797.1).symm
      subst e798
      rw [op_c1 (node v0 (node v0 (node (node (node v0 p1114) p1108) (node v0 v0)))) v0 p1114]
    rw [op_c2 (node v0 (node v0 (node (node v2 p1108) (node v0 v0)))) v0 v2 hm789]
  by_cases hm799 : c2 v0 (node v2 v1)
  · obtain ⟨p1115, p1116, p1117, ea800, eb801⟩ := c2_elim hm799
    have e802 := ea800
    subst e802
    have e803 := Tr.node.inj eb801
    have e804 := e803.1
    subst e804
    have e805 := (e803.2).symm
    subst e805
    rw [op_c2 v0 v2 p1117 hm740]
    have hn806 := ref354 v0 p1117
    have hn807 := ref355 v0 p1117
    have hn808 := ref356 v0 p1117
    have hn809 := ref357 v0 p1117
    have hn810 := ref358 v0 p1117
    rw [op_free hn806 hn807 hn808 hn809 hn810]
    have hn811 := ref359 v2 v0 p1117
    by_cases hm812 : c2 v2 (node (node v0 (node v0 (node p1117 (node v0 v0)))) (node v0 (node v0 (node p1117 (node v0 v0)))))
    · obtain ⟨p1118, p1119, p1120, ea813, eb814⟩ := c2_elim hm812
      have e815 := ea813
      subst e815
      have e816 := Tr.node.inj eb814
      have e817 := e816.1
      subst e817
      have e818 := Tr.node.inj e816.2
      have e819 := e818.1
      subst e819
      have e820 := Tr.node.inj e818.2
      have e821 := Tr.node.inj e820.2
      have e822 := e821.1
      subst e822
      rw [op_c2 v0 (node v0 (node v0 (node p1117 (node v0 v0)))) p1117 hn811]
      rw [op_free hn806 hn807 hn808 hn809 hn810]
      have hn823 := ref360 v0 p1117
      have hn824 := ref361 v0 p1117
      have hn825 := ref362 v0 p1117
      have hn826 := ref363 v0 p1117
      rw [op_c5 v0 p1117 (node v0 (node v0 (node p1117 (node v0 v0)))) hn823 hn824 hn825 hn826]
      rw [op_free hm11 hm193 hn375 hm376 hm558]
      have hn827 := ref364 v0 p1117
      have hn828 := ref365 v0 p1117
      have hn829 := ref366 v0 p1117
      rw [op_c4 v0 p1117 hn827 hn828 hn829]
    have hn830 := ref367 v2 v0 p1117
    have hn831 := ref368 v2 v0 p1117
    by_cases hm832 : c5 v2 (node (node v0 (node v0 (node p1117 (node v0 v0)))) (node v0 (node v0 (node p1117 (node v0 v0)))))
    · obtain ⟨p1121, p1122, p1123, ea833, eb834⟩ := c5_elim hm832
      have e835 := (ea833).symm
      subst e835
      have e836 := Tr.node.inj eb834
      have e837 := e836.1
      subst e837
      have e838 := Tr.node.inj e836.2
      have e839 := e838.1
      subst e839
      have e840 := Tr.node.inj e838.2
      have e841 := Tr.node.inj e840.2
      have e842 := e841.1
      subst e842
      rw [op_c5 v0 p1117 (node v0 (node v0 (node p1117 (node v0 v0)))) hn811 hm812 hn830 hn831]
      rw [op_free hm11 hm193 hn375 hm376 hm558]
      rw [op_c5 v0 p1117 (node v0 (node v0 (node p1117 (node v0 v0)))) hn811 hm812 hn830 hn831]
      have hn843 := ref369 v0 p1117
      have hn844 := ref370 v0 p1117
      have hn845 := ref371 v0 p1117
      have hn846 := ref372 v0 p1117
      have hn847 := ref373 v0 p1117
      rw [op_free hn843 hn844 hn845 hn846 hn847]
      have hn848 := ref364 v0 p1117
      have hn849 := ref365 v0 p1117
      have hn850 := ref366 v0 p1117
      rw [op_c4 v0 p1117 hn848 hn849 hn850]
    rw [op_free hn811 hm812 hn830 hn831 hm832]
    have hn851 := ref374 v0 p1117 v2
    have hn852 := ref375 v0 p1117 v2
    have hn853 := ref376 v0 p1117 v2
    have hn854 := ref377 v0 p1117 v2
    have hn855 := ref378 v0 p1117 v2
    rw [op_free hn851 hn852 hn853 hn854 hn855]
    have hn856 := ref379 v0 p1117 v2
    have hn857 := ref380 v0 p1117 v2
    have hn858 := ref381 v0 p1117 v2 hm832
    have hn859 := ref382 v0 p1117 v2
    have hn860 := ref383 v0 p1117 v2
    rw [op_free hn856 hn857 hn858 hn859 hn860]
    have hn861 := ref384 v0 p1117 v2
    have hn862 := ref385 v0 p1117 v2
    have hn863 := ref386 v0 p1117 v2
    have hn864 := ref387 v0 p1117 v2
    have hn865 := ref388 v0 p1117 v2
    rw [op_free hn861 hn862 hn863 hn864 hn865]
    by_cases hm866 : c1 (node v0 (node v0 (node p1117 (node v0 v0)))) (node v0 (node (node v0 (node v0 (node p1117 (node v0 v0)))) (node (node v0 (node v0 (node p1117 (node v0 v0)))) (node v2 (node (node v0 (node v0 (node p1117 (node v0 v0)))) (node v0 (node v0 (node p1117 (node v0 v0)))))))))
    · obtain ⟨p1124, p1125, p1126, ea867, eb868⟩ := c1_elim hm866
      have e869 := ea867
      subst e869
      have e870 := Tr.node.inj eb868
      have e871 := e870.1
      subst e871
      have e872 := Tr.node.inj e870.2
      have e873 := Tr.node.inj e872.2
      have e874 := Tr.node.inj e873.2
      have e875 := (e874.1).symm
      subst e875
      rw [op_c1 (node v0 (node v0 (node p1117 (node v0 v0)))) v0 p1126]
    rw [op_c2 (node v0 (node v0 (node p1117 (node v0 v0)))) v0 v2 hm866]
  have hn876 := ref389 v0 v2 v1 hv1
  by_cases hm877 : c4 v0 (node v2 v1)
  · obtain ⟨p1127, p1128, ea878, eb879⟩ := c4_elim hm877
    have e880 := (ea878).symm
    subst e880
    have e881 := Tr.node.inj eb879
    have e882 := e881.1
    subst e882
    have e883 := (e881.2).symm
    subst e883
    rw [op_c4 v2 p1128 hm740 hm799 hn876]
    have hn884 := ref354 v2 p1128
    have hn885 := ref355 v2 p1128
    have hn886 := ref356 v2 p1128
    have hn887 := ref357 v2 p1128
    have hn888 := ref358 v2 p1128
    rw [op_free hn884 hn885 hn886 hn887 hn888]
    have hn889 := ref390 v2 p1128
    rw [op_c2 v2 (node v2 (node v2 (node p1128 (node v2 v2)))) p1128 hn889]
    rw [op_free hn884 hn885 hn886 hn887 hn888]
    have hn890 := ref360 v2 p1128
    have hn891 := ref361 v2 p1128
    have hn892 := ref362 v2 p1128
    have hn893 := ref363 v2 p1128
    rw [op_c5 v2 p1128 (node v2 (node v2 (node p1128 (node v2 v2)))) hn890 hn891 hn892 hn893]
    rw [op_free hn884 hn885 hn886 hn887 hn888]
    rw [op_c5 v2 p1128 (node v2 (node v2 (node p1128 (node v2 v2)))) hn890 hn891 hn892 hn893]
  by_cases hm894 : c5 v0 (node v2 v1)
  · obtain ⟨p1129, p1130, p1131, ea895, eb896⟩ := c5_elim hm894
    have e897 := (ea895).symm
    subst e897
    have e898 := Tr.node.inj eb896
    have e899 := e898.1
    subst e899
    have e900 := (e898.2).symm
    subst e900
    rw [op_c5 p1129 p1130 v2 hm740 hm799 hn876 hm877]
    have hn901 := ref354 p1129 p1130
    have hn902 := ref355 p1129 p1130
    have hn903 := ref356 p1129 p1130
    have hn904 := ref357 p1129 p1130
    have hn905 := ref358 p1129 p1130
    rw [op_free hn901 hn902 hn903 hn904 hn905]
    have hn906 := ref359 v2 p1129 p1130
    have hn907 := ref391 v2 p1129 p1130 hm877
    have hn908 := ref367 v2 p1129 p1130
    have hn909 := ref368 v2 p1129 p1130
    by_cases hm910 : c5 v2 (node (node p1129 (node p1129 (node p1130 (node p1129 p1129)))) (node p1129 (node p1129 (node p1130 (node p1129 p1129)))))
    · obtain ⟨p1132, p1133, p1134, ea911, eb912⟩ := c5_elim hm910
      have e913 := (ea911).symm
      subst e913
      have e914 := Tr.node.inj eb912
      have e915 := e914.1
      subst e915
      have e916 := Tr.node.inj e914.2
      have e917 := e916.1
      subst e917
      have e918 := Tr.node.inj e916.2
      have e919 := Tr.node.inj e918.2
      have e920 := e919.1
      subst e920
      rw [op_c5 p1129 p1130 (node p1129 (node p1129 (node p1130 (node p1129 p1129)))) hn906 hn907 hn908 hn909]
      rw [op_free hm11 hm193 hn375 hm376 hm558]
      rw [op_c5 p1129 p1130 (node p1129 (node p1129 (node p1130 (node p1129 p1129)))) hm740 hm799 hn876 hm877]
      rw [op_free hm11 hm193 hn375 hm376 hm558]
      rw [op_c5 p1129 p1130 (node p1129 (node p1129 (node p1130 (node p1129 p1129)))) hm740 hm799 hn876 hm877]
    rw [op_free hn906 hn907 hn908 hn909 hm910]
    have hn921 := ref374 p1129 p1130 v2
    have hn922 := ref375 p1129 p1130 v2
    have hn923 := ref376 p1129 p1130 v2
    have hn924 := ref377 p1129 p1130 v2
    have hn925 := ref378 p1129 p1130 v2
    rw [op_free hn921 hn922 hn923 hn924 hn925]
    have hn926 := ref379 p1129 p1130 v2
    have hn927 := ref380 p1129 p1130 v2
    have hn928 := ref381 p1129 p1130 v2 hm910
    have hn929 := ref382 p1129 p1130 v2
    have hn930 := ref383 p1129 p1130 v2
    rw [op_free hn926 hn927 hn928 hn929 hn930]
    have hn931 := ref392 p1129 p1130 v2
    have hn932 := ref393 p1129 p1130 v2
    have hn933 := ref394 p1129 p1130 v2
    have hn934 := ref395 p1129 p1130 v2
    have hn935 := ref396 p1129 p1130 v2
    rw [op_free hn931 hn932 hn933 hn934 hn935]
    by_cases hm936 : c1 (node p1129 (node p1129 (node p1130 (node p1129 p1129)))) (node (node p1129 (node p1129 (node p1130 (node p1129 p1129)))) (node (node p1129 (node p1129 (node p1130 (node p1129 p1129)))) (node (node p1129 (node p1129 (node p1130 (node p1129 p1129)))) (node v2 (node (node p1129 (node p1129 (node p1130 (node p1129 p1129)))) (node p1129 (node p1129 (node p1130 (node p1129 p1129)))))))))
    · obtain ⟨p1135, p1136, p1137, ea937, eb938⟩ := c1_elim hm936
      have e939 := ea937
      subst e939
      have e940 := Tr.node.inj eb938
      have e941 := e940.1
      subst e941
      have e942 := Tr.node.inj e940.2
      have e943 := Tr.node.inj e942.2
      have e944 := Tr.node.inj e943.2
      have e945 := (e944.1).symm
      subst e945
      rw [op_c1 (node p1129 (node p1129 (node p1130 (node p1129 p1129)))) (node p1129 (node p1129 (node p1130 (node p1129 p1129)))) p1137]
    rw [op_c2 (node p1129 (node p1129 (node p1130 (node p1129 p1129)))) (node p1129 (node p1129 (node p1130 (node p1129 p1129)))) v2 hm936]
  rw [op_free hm740 hm799 hn876 hm877 hm894]
  have hn946 := ref397 v1
  have hn947 := ref398 v1
  have hn948 := ref399 v1
  have hn949 := ref400 v1
  have hn950 := ref401 v1
  rw [op_free hn946 hn947 hn948 hn949 hn950]
  have hn951 := ref402 v0 v2 v1
  have hn952 := ref403 v0 v2 v1
  have hn953 := ref404 v0 v2 v1
  have hn954 := ref405 v0 v2 v1
  have hn955 := ref406 v0 v2 v1
  rw [op_free hn951 hn952 hn953 hn954 hn955]
  have hn956 := ref407 v1 v0 v2
  have hn957 := ref408 v1 v0 v2
  have hn958 := ref409 v1 v0 v2
  have hn959 := ref410 v1 v0 v2
  have hn960 := ref411 v1 v0 v2
  rw [op_free hn956 hn957 hn958 hn959 hn960]
  have hn961 := ref412 v1 v0 v2
  have hn962 := ref413 v1 v0 v2
  have hn963 := ref414 v1 v0 v2
  have hn964 := ref415 v1 v0 v2
  have hn965 := ref416 v1 v0 v2
  rw [op_free hn961 hn962 hn963 hn964 hn965]
  have hn966 := ref417 v0 v1 v2
  have hn967 := ref418 v0 v1 v2
  have hn968 := ref419 v0 v1 v2
  have hn969 := ref420 v0 v1 v2
  have hn970 := ref421 v0 v1 v2
  rw [op_free hn966 hn967 hn968 hn969 hn970]
  rw [op_c1 v1 v0 (node v2 v1)]

abbrev M : Type := {t : Tr // NF t}
def mop (a b : M) : M := ⟨op a.1 b.1, op_nf a.2 b.2⟩
theorem law_M (v0 v1 v2 : M) : v0 = (mop v1 (mop v0 (mop v1 (mop v1 (mop (mop v0 (mop v2 v1)) (mop v1 v1)))))) :=
  Subtype.ext (law v0.1 v1.1 v2.1 v0.2 v1.2 v2.2)

/-- the model: an infinite magma (a copy of Nat inside) in which  x = y*(x*(y*(y*((x*(z*y))*(y*y)))))  holds -/
theorem model : ∃ (M : Type) (f : M → M → M) (e : Nat → M), (∀ i j : Nat, e i = e j → i = j) ∧
    ∀ (v0 v1 v2 : M), v0 = (f v1 (f v0 (f v1 (f v1 (f (f v0 (f v2 v1)) (f v1 v1)))))) :=
  ⟨M, mop, fun i => ⟨leaf i, trivial⟩, fun i j h => Tr.leaf.inj (congrArg Subtype.val h), law_M⟩

end MDLab.TM10.Ab79340a621

#print axioms MDLab.TM10.Ab79340a621.model
