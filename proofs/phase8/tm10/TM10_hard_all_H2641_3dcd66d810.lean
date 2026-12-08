/-!
# A term model for  x = ((y*((x*x)*(z*w)))*y)*y  (5 rules; mode nf; the law itself)

Written by p8/leanmodel10.py from an exact completion (p8/kb9.py).  Carrier: the binary trees in normal form (no subterm is an instance of a left side);
product: the first rule whose left side the pair matches, else the node.  Core Lean 4, no imports.
-/

set_option linter.unusedVariables false

namespace MDLab.TM10.A3dcd66d810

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

/-- rule 1:  (node (node X0 (node (node X1 X1) (node X2 X3))) X0) * X0  ->  X1 -/
def c1 (a b : Tr) : Prop := a = (node (node (l (l a)) (node (node (l (l (r (l a)))) (l (l (r (l a))))) (node (l (r (r (l a)))) (r (r (r (l a))))))) (l (l a))) ∧ b = (l (l a))

instance (a b : Tr) : Decidable (c1 a b) := by unfold c1; exact inferInstance

theorem c1_elim {a b : Tr} (h : c1 a b) : ∃ X0 X1 X2 X3, a = (node (node X0 (node (node X1 X1) (node X2 X3))) X0) ∧ b = X0 :=
  ⟨(l (l a)), (l (l (r (l a)))), (l (r (r (l a)))), (r (r (r (l a)))), h.1, h.2⟩

theorem c1_intro (X0 X1 X2 X3 : Tr) : c1 (node (node X0 (node (node X1 X1) (node X2 X3))) X0) X0 := by
  simp [c1, l, r]

/-- rule 2:  (node (node X0 (node (node X1 X1) X2)) X0) * X0  ->  X1 -/
def c2 (a b : Tr) : Prop := a = (node (node (l (l a)) (node (node (l (l (r (l a)))) (l (l (r (l a))))) (r (r (l a))))) (l (l a))) ∧ b = (l (l a))

instance (a b : Tr) : Decidable (c2 a b) := by unfold c2; exact inferInstance

theorem c2_elim {a b : Tr} (h : c2 a b) : ∃ X0 X1 X2, a = (node (node X0 (node (node X1 X1) X2)) X0) ∧ b = X0 :=
  ⟨(l (l a)), (l (l (r (l a)))), (r (r (l a))), h.1, h.2⟩

theorem c2_intro (X0 X1 X2 : Tr) : c2 (node (node X0 (node (node X1 X1) X2)) X0) X0 := by
  simp [c2, l, r]

/-- rule 3:  (node X0 (node X1 (node (node X2 X2) (node (node X0 X0) (node (node X1 X1) X3))))) * (node X1 (node (node X2 X2) (node (node X0 X0) (node (node X1 X1) X3))))  ->  X2 -/
def c3 (a b : Tr) : Prop := a = (node (l a) (node (l (r a)) (node (node (l (l (r (r a)))) (l (l (r (r a))))) (node (node (l a) (l a)) (node (node (l (r a)) (l (r a))) (r (r (r (r (r a)))))))))) ∧ b = (node (l (r a)) (node (node (l (l (r (r a)))) (l (l (r (r a))))) (node (node (l a) (l a)) (node (node (l (r a)) (l (r a))) (r (r (r (r (r a)))))))))

instance (a b : Tr) : Decidable (c3 a b) := by unfold c3; exact inferInstance

theorem c3_elim {a b : Tr} (h : c3 a b) : ∃ X0 X1 X2 X3, a = (node X0 (node X1 (node (node X2 X2) (node (node X0 X0) (node (node X1 X1) X3))))) ∧ b = (node X1 (node (node X2 X2) (node (node X0 X0) (node (node X1 X1) X3)))) :=
  ⟨(l a), (l (r a)), (l (l (r (r a)))), (r (r (r (r (r a))))), h.1, h.2⟩

theorem c3_intro (X0 X1 X2 X3 : Tr) : c3 (node X0 (node X1 (node (node X2 X2) (node (node X0 X0) (node (node X1 X1) X3))))) (node X1 (node (node X2 X2) (node (node X0 X0) (node (node X1 X1) X3)))) := by
  simp [c3, l, r]

/-- rule 4:  (node X0 (node (node (node (node X1 X1) X2) (node (node X0 X0) X3)) (node (node X1 X1) X2))) * (node (node (node (node X1 X1) X2) (node (node X0 X0) X3)) (node (node X1 X1) X2))  ->  X1 -/
def c4 (a b : Tr) : Prop := a = (node (l a) (node (node (node (node (l (l (l (l (r a))))) (l (l (l (l (r a)))))) (r (l (l (r a))))) (node (node (l a) (l a)) (r (r (l (r a)))))) (node (node (l (l (l (l (r a))))) (l (l (l (l (r a)))))) (r (l (l (r a))))))) ∧ b = (node (node (node (node (l (l (l (l (r a))))) (l (l (l (l (r a)))))) (r (l (l (r a))))) (node (node (l a) (l a)) (r (r (l (r a)))))) (node (node (l (l (l (l (r a))))) (l (l (l (l (r a)))))) (r (l (l (r a))))))

instance (a b : Tr) : Decidable (c4 a b) := by unfold c4; exact inferInstance

theorem c4_elim {a b : Tr} (h : c4 a b) : ∃ X0 X1 X2 X3, a = (node X0 (node (node (node (node X1 X1) X2) (node (node X0 X0) X3)) (node (node X1 X1) X2))) ∧ b = (node (node (node (node X1 X1) X2) (node (node X0 X0) X3)) (node (node X1 X1) X2)) :=
  ⟨(l a), (l (l (l (l (r a))))), (r (l (l (r a)))), (r (r (l (r a)))), h.1, h.2⟩

theorem c4_intro (X0 X1 X2 X3 : Tr) : c4 (node X0 (node (node (node (node X1 X1) X2) (node (node X0 X0) X3)) (node (node X1 X1) X2))) (node (node (node (node X1 X1) X2) (node (node X0 X0) X3)) (node (node X1 X1) X2)) := by
  simp [c4, l, r]

/-- rule 5:  (node X0 (node X0 (node (node (node (node X0 X0) X1) (node (node X0 X0) X1)) (node (node X0 X0) X1)))) * (node X0 (node (node (node (node X0 X0) X1) (node (node X0 X0) X1)) (node (node X0 X0) X1)))  ->  (node (node X0 X0) X1) -/
def c5 (a b : Tr) : Prop := a = (node (l a) (node (l a) (node (node (node (node (l a) (l a)) (r (l (l (r (r a)))))) (node (node (l a) (l a)) (r (l (l (r (r a))))))) (node (node (l a) (l a)) (r (l (l (r (r a))))))))) ∧ b = (node (l a) (node (node (node (node (l a) (l a)) (r (l (l (r (r a)))))) (node (node (l a) (l a)) (r (l (l (r (r a))))))) (node (node (l a) (l a)) (r (l (l (r (r a))))))))

instance (a b : Tr) : Decidable (c5 a b) := by unfold c5; exact inferInstance

theorem c5_elim {a b : Tr} (h : c5 a b) : ∃ X0 X1, a = (node X0 (node X0 (node (node (node (node X0 X0) X1) (node (node X0 X0) X1)) (node (node X0 X0) X1)))) ∧ b = (node X0 (node (node (node (node X0 X0) X1) (node (node X0 X0) X1)) (node (node X0 X0) X1))) :=
  ⟨(l a), (r (l (l (r (r a))))), h.1, h.2⟩

theorem c5_intro (X0 X1 : Tr) : c5 (node X0 (node X0 (node (node (node (node X0 X0) X1) (node (node X0 X0) X1)) (node (node X0 X0) X1)))) (node X0 (node (node (node (node X0 X0) X1) (node (node X0 X0) X1)) (node (node X0 X0) X1))) := by
  simp [c5, l, r]

def op (a b : Tr) : Tr := if c1 a b then (l (l (r (l a)))) else if c2 a b then (l (l (r (l a)))) else if c3 a b then (l (l (r (r a)))) else if c4 a b then (l (l (l (l (r a))))) else if c5 a b then (node (node (l a) (l a)) (r (l (l (r (r a)))))) else node a b

theorem op_free {a b : Tr} (h1 : ¬ c1 a b) (h2 : ¬ c2 a b) (h3 : ¬ c3 a b) (h4 : ¬ c4 a b) (h5 : ¬ c5 a b) : op a b = node a b := by
  rw [op, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_right h5]

theorem op_c1 (X0 X1 X2 X3 : Tr)  : op (node (node X0 (node (node X1 X1) (node X2 X3))) X0) X0 = X1 := by
  rw [op, if_pos (c1_intro X0 X1 X2 X3)] <;> rfl

theorem op_c2 (X0 X1 X2 : Tr) (h1 : ¬ c1 (node (node X0 (node (node X1 X1) X2)) X0) X0) : op (node (node X0 (node (node X1 X1) X2)) X0) X0 = X1 := by
  rw [op, ite_eq_right h1, if_pos (c2_intro X0 X1 X2)] <;> rfl

theorem op_c3 (X0 X1 X2 X3 : Tr) (h1 : ¬ c1 (node X0 (node X1 (node (node X2 X2) (node (node X0 X0) (node (node X1 X1) X3))))) (node X1 (node (node X2 X2) (node (node X0 X0) (node (node X1 X1) X3))))) (h2 : ¬ c2 (node X0 (node X1 (node (node X2 X2) (node (node X0 X0) (node (node X1 X1) X3))))) (node X1 (node (node X2 X2) (node (node X0 X0) (node (node X1 X1) X3))))) : op (node X0 (node X1 (node (node X2 X2) (node (node X0 X0) (node (node X1 X1) X3))))) (node X1 (node (node X2 X2) (node (node X0 X0) (node (node X1 X1) X3)))) = X2 := by
  rw [op, ite_eq_right h1, ite_eq_right h2, if_pos (c3_intro X0 X1 X2 X3)] <;> rfl

theorem op_c4 (X0 X1 X2 X3 : Tr) (h1 : ¬ c1 (node X0 (node (node (node (node X1 X1) X2) (node (node X0 X0) X3)) (node (node X1 X1) X2))) (node (node (node (node X1 X1) X2) (node (node X0 X0) X3)) (node (node X1 X1) X2))) (h2 : ¬ c2 (node X0 (node (node (node (node X1 X1) X2) (node (node X0 X0) X3)) (node (node X1 X1) X2))) (node (node (node (node X1 X1) X2) (node (node X0 X0) X3)) (node (node X1 X1) X2))) (h3 : ¬ c3 (node X0 (node (node (node (node X1 X1) X2) (node (node X0 X0) X3)) (node (node X1 X1) X2))) (node (node (node (node X1 X1) X2) (node (node X0 X0) X3)) (node (node X1 X1) X2))) : op (node X0 (node (node (node (node X1 X1) X2) (node (node X0 X0) X3)) (node (node X1 X1) X2))) (node (node (node (node X1 X1) X2) (node (node X0 X0) X3)) (node (node X1 X1) X2)) = X1 := by
  rw [op, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, if_pos (c4_intro X0 X1 X2 X3)] <;> rfl

theorem op_c5 (X0 X1 : Tr) (h1 : ¬ c1 (node X0 (node X0 (node (node (node (node X0 X0) X1) (node (node X0 X0) X1)) (node (node X0 X0) X1)))) (node X0 (node (node (node (node X0 X0) X1) (node (node X0 X0) X1)) (node (node X0 X0) X1)))) (h2 : ¬ c2 (node X0 (node X0 (node (node (node (node X0 X0) X1) (node (node X0 X0) X1)) (node (node X0 X0) X1)))) (node X0 (node (node (node (node X0 X0) X1) (node (node X0 X0) X1)) (node (node X0 X0) X1)))) (h3 : ¬ c3 (node X0 (node X0 (node (node (node (node X0 X0) X1) (node (node X0 X0) X1)) (node (node X0 X0) X1)))) (node X0 (node (node (node (node X0 X0) X1) (node (node X0 X0) X1)) (node (node X0 X0) X1)))) (h4 : ¬ c4 (node X0 (node X0 (node (node (node (node X0 X0) X1) (node (node X0 X0) X1)) (node (node X0 X0) X1)))) (node X0 (node (node (node (node X0 X0) X1) (node (node X0 X0) X1)) (node (node X0 X0) X1)))) : op (node X0 (node X0 (node (node (node (node X0 X0) X1) (node (node X0 X0) X1)) (node (node X0 X0) X1)))) (node X0 (node (node (node (node X0 X0) X1) (node (node X0 X0) X1)) (node (node X0 X0) X1))) = (node (node X0 X0) X1) := by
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
  have e1 := (ea).symm
  subst e1
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref2 (v0 : Tr) : ¬ c2 v0 v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := (ea).symm
  subst e1
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref3 (v0 : Tr) : ¬ c3 v0 v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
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
  exact absurd (congrArg sz e7.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref4 (v0 : Tr) : ¬ c4 v0 v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.l _ _)))))

theorem ref5 (v0 : Tr) : ¬ c5 v0 v0 := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c5_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref6 (v0 v1 : Tr) : ¬ c1 (node v0 v0) v1 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref7 (v0 v1 : Tr) : ¬ c2 (node v0 v0) v1 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref8 (v0 v1 : Tr) : ¬ c3 (node v0 v0) v1 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref9 (v0 v1 : Tr) : ¬ c4 (node v0 v0) v1 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref10 (v0 v1 : Tr) : ¬ c5 (node v0 v0) v1 := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref11 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) (node v3 v4))) (node (node v1 v1) v2)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := (ea).symm
  subst e1
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))

theorem ref12 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) (node v3 v4))) (node (node v1 v1) v2)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := (ea).symm
  subst e1
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))

theorem ref13 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) (node v3 v4))) (node (node v1 v1) v2)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _)))))))

theorem ref14 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) (node v3 v4))) (node (node v1 v1) v2)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  have e7 := e4.2
  subst e7
  have e8 := Tr.node.inj e3.2
  have e9 := Tr.node.inj e8.1
  exact absurd (congrArg sz e9.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref15 (v0 v1 v2 v3 v4 : Tr) : ¬ c5 v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) (node v3 v4))) (node (node v1 v1) v2)) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c5_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref16 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) (node v3 v4))) (node (node v1 v1) v2))) (node (node (node (node v1 v1) v2) (node (node v0 v0) (node v3 v4))) (node (node v1 v1) v2)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref17 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) (node v3 v4))) (node (node v1 v1) v2))) (node (node (node (node v1 v1) v2) (node (node v0 v0) (node v3 v4))) (node (node v1 v1) v2)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref18 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) (node v3 v4))) (node (node v1 v1) v2))) (node (node (node (node v1 v1) v2) (node (node v0 v0) (node v3 v4))) (node (node v1 v1) v2)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := Tr.node.inj e5.1
  have e7 := e6.1
  subst e7
  exact absurd (congrArg sz e5.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.r _ _)))))))

theorem ref19 (v0 v1 v2 v3 : Tr) : ¬ c1 v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := (ea).symm
  subst e1
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))

theorem ref20 (v0 v1 v2 v3 : Tr) : ¬ c2 v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := (ea).symm
  subst e1
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))

theorem ref21 (v0 v1 v2 v3 : Tr) : ¬ c3 v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _)))))))

theorem ref22 (v0 v1 v2 v3 : Tr) : ¬ c4 v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  have e7 := e4.2
  subst e7
  have e8 := Tr.node.inj e3.2
  have e9 := Tr.node.inj e8.1
  exact absurd (congrArg sz e9.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref23 (v0 v1 v2 v3 : Tr) : ¬ c5 v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2)) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c5_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref24 (v0 v1 v2 v3 : Tr) : ¬ c1 (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref25 (v0 v1 v2 v3 : Tr) : ¬ c2 (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref26 (v0 v1 v2 v3 : Tr) : ¬ c3 (node v0 (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2))) (node (node (node (node v1 v1) v2) (node (node v0 v0) v3)) (node (node v1 v1) v2)) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := Tr.node.inj e5.1
  have e7 := e6.1
  subst e7
  exact absurd (congrArg sz e5.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.r _ _)))))))

theorem ref27 (v0 v1 v2 v3 : Tr) : ¬ c1 v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) (node (node (node v2 v2) (node v2 v2)) v3))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := (ea).symm
  subst e1
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))

theorem ref28 (v0 v1 v2 v3 : Tr) : ¬ c2 v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) (node (node (node v2 v2) (node v2 v2)) v3))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := (ea).symm
  subst e1
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))

theorem ref29 (v0 v1 v2 v3 : Tr) : ¬ c3 v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) (node (node (node v2 v2) (node v2 v2)) v3))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  have e7 := Tr.node.inj e4.2
  have e8 := Tr.node.inj e7.1
  exact absurd (congrArg sz e8.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref30 (v0 v1 v2 v3 : Tr) : ¬ c4 v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) (node (node (node v2 v2) (node v2 v2)) v3))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := (e2.1).symm
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  exact absurd (congrArg sz e4.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.r _ _))))))))

theorem ref31 (v0 v1 v2 v3 : Tr) : ¬ c5 v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) (node (node (node v2 v2) (node v2 v2)) v3))))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c5_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := Tr.node.inj e4.1
  have e6 := (e5.1).symm
  subst e6
  have e7 := Tr.node.inj e4.2
  have e8 := Tr.node.inj e7.1
  exact absurd (congrArg sz e8.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref32 (v0 v1 v2 v3 : Tr) : ¬ c1 (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) (node (node (node v2 v2) (node v2 v2)) v3)))))) (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) (node (node (node v2 v2) (node v2 v2)) v3))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref33 (v0 v1 v2 v3 : Tr) : ¬ c2 (node v0 (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) (node (node (node v2 v2) (node v2 v2)) v3)))))) (node v1 (node (node v2 v2) (node (node v0 v0) (node (node v1 v1) (node (node (node v2 v2) (node v2 v2)) v3))))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref34 (v0 v1 : Tr) : ¬ c1 v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := (ea).symm
  subst e1
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref35 (v0 v1 : Tr) : ¬ c2 v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := (ea).symm
  subst e1
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.l _ _)))))

theorem ref36 (v0 v1 : Tr) : ¬ c3 v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.l _ _))))

theorem ref37 (v0 v1 : Tr) : ¬ c4 v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := (e3.1).symm
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := Tr.node.inj e5.1
  have e7 := Tr.node.inj e6.2
  have e8 := Tr.node.inj e7.1
  exact absurd (congrArg sz e8.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref38 (v0 v1 : Tr) : ¬ c5 v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c5_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref39 (v0 v1 : Tr) : ¬ c1 (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref40 (v0 v1 : Tr) : ¬ c2 (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.l _ _))))

theorem ref41 (v0 v1 : Tr) : ¬ c4 (node v0 (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1)))) (node v0 (node (node (node (node v0 v0) v1) (node (node v0 v0) v1)) (node (node v0 v0) v1))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  exact absurd (congrArg sz e3.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.l _ _)))))

theorem ref42 (v0 v1 : Tr) : ¬ c1 (node (node (node v0 v0) (node v0 v0)) v1) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) v1)) (node (node (node v0 v0) (node v0 v0)) v1)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := (e4.1).symm
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := e6.1
  subst e7
  have e8 := e6.2
  subst e8
  have e9 := (e1.2).symm
  subst e9
  have e10 := Tr.node.inj eb
  have e11 := Tr.node.inj e10.1
  exact absurd (congrArg sz e11.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref43 (v0 v1 : Tr) : ¬ c2 (node (node (node v0 v0) (node v0 v0)) v1) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) v1)) (node (node (node v0 v0) (node v0 v0)) v1)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := Tr.node.inj e2.2
  have e5 := (e4.1).symm
  subst e5
  have e6 := e4.2
  subst e6
  have e7 := (e1.2).symm
  subst e7
  have e8 := Tr.node.inj eb
  have e9 := Tr.node.inj e8.1
  exact absurd (congrArg sz e9.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref44 (v0 v1 : Tr) : ¬ c3 (node (node (node v0 v0) (node v0 v0)) v1) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) v1)) (node (node (node v0 v0) (node v0 v0)) v1)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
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
  have e8 := e7.1
  subst e8
  have e9 := Tr.node.inj e6.2
  have e10 := Tr.node.inj e9.1
  have e11 := Tr.node.inj e10.1
  have e12 := Tr.node.inj e11.1
  exact absurd (congrArg sz e12.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref45 (v0 v1 : Tr) : ¬ c4 (node (node (node v0 v0) (node v0 v0)) v1) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) v1)) (node (node (node v0 v0) (node v0 v0)) v1)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := (e1.2).symm
  subst e3
  have e4 := Tr.node.inj eb
  have e5 := Tr.node.inj e4.1
  have e6 := (e5.1).symm
  subst e6
  have e7 := Tr.node.inj e5.2
  have e8 := Tr.node.inj e7.1
  exact absurd (congrArg sz e8.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref46 (v0 v1 : Tr) : ¬ c5 (node (node (node v0 v0) (node v0 v0)) v1) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) v1)) (node (node (node v0 v0) (node v0 v0)) v1)))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := (e1.2).symm
  subst e3
  have e4 := Tr.node.inj eb
  have e5 := Tr.node.inj e4.1
  exact absurd (congrArg sz e5.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref47 (v0 v1 : Tr) : ¬ c1 (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) v1)) (node (node (node v0 v0) (node v0 v0)) v1))))) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) v1)) (node (node (node v0 v0) (node v0 v0)) v1)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := (e2.2).symm
  subst e4
  have e5 := Tr.node.inj e1.2
  have e6 := Tr.node.inj e5.2
  exact absurd (congrArg sz e6.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref48 (v0 v1 : Tr) : ¬ c2 (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) v1)) (node (node (node v0 v0) (node v0 v0)) v1))))) (node (node v0 v0) (node (node v0 v0) (node (node (node (node (node v0 v0) (node v0 v0)) v1) (node (node (node v0 v0) (node v0 v0)) v1)) (node (node (node v0 v0) (node v0 v0)) v1)))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := Tr.node.inj e1.1
  have e3 := e2.1
  subst e3
  have e4 := (e2.2).symm
  subst e4
  have e5 := Tr.node.inj e1.2
  have e6 := Tr.node.inj e5.2
  exact absurd (congrArg sz e6.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref49 (v0 v1 v2 : Tr) : ¬ c1 (node v0 (node (node v1 v1) v2)) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := e1.2
  subst e3
  have e4 := Tr.node.inj eb
  have e5 := Tr.node.inj e4.1
  exact absurd (congrArg sz e5.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref50 (v0 v1 v2 : Tr) : ¬ c2 (node v0 (node (node v1 v1) v2)) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := e1.2
  subst e3
  have e4 := Tr.node.inj eb
  have e5 := Tr.node.inj e4.1
  exact absurd (congrArg sz e5.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref51 (v0 v1 v2 : Tr) : ¬ c3 (node v0 (node (node v1 v1) v2)) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  have e5 := (e3.2).symm
  subst e5
  exact absurd (congrArg sz eb) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref52 (v0 v1 v2 : Tr) : ¬ c4 (node v0 (node (node v1 v1) v2)) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  have e5 := (e4.1).symm
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := Tr.node.inj e6.1
  have e8 := (e7.1).symm
  subst e8
  have e9 := e6.2
  subst e9
  have e10 := (e3.2).symm
  subst e10
  exact absurd (congrArg sz eb) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref53 (v0 v1 v2 : Tr) : ¬ c5 (node v0 (node (node v1 v1) v2)) v0 := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  have e5 := (e3.2).symm
  subst e5
  have e6 := Tr.node.inj eb
  exact absurd (congrArg sz e6.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref54 (v0 v1 v2 : Tr) : ¬ c1 (node v0 v0) (node (node v1 v1) v2) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref55 (v0 v1 v2 : Tr) : ¬ c2 (node v0 v0) (node (node v1 v1) v2) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref56 (v0 v1 v2 : Tr) : ¬ c3 (node v0 v0) (node (node v1 v1) v2) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref57 (v0 v1 v2 : Tr) : ¬ c4 (node v0 v0) (node (node v1 v1) v2) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref58 (v0 v1 v2 : Tr) : ¬ c5 (node v0 v0) (node (node v1 v1) v2) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref59 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 v0 (node (node (node (node v1 v1) (node (node v2 v2) v3)) (node (node v0 v0) (node v4 v5))) (node (node v1 v1) (node (node v2 v2) v3))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := (ea).symm
  subst e1
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))

theorem ref60 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 v0 (node (node (node (node v1 v1) (node (node v2 v2) v3)) (node (node v0 v0) (node v4 v5))) (node (node v1 v1) (node (node v2 v2) v3))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := (ea).symm
  subst e1
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))

theorem ref61 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c3 v0 (node (node (node (node v1 v1) (node (node v2 v2) v3)) (node (node v0 v0) (node v4 v5))) (node (node v1 v1) (node (node v2 v2) v3))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _)))))))

theorem ref62 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c4 v0 (node (node (node (node v1 v1) (node (node v2 v2) v3)) (node (node v0 v0) (node v4 v5))) (node (node v1 v1) (node (node v2 v2) v3))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  have e7 := e4.2
  subst e7
  have e8 := Tr.node.inj e3.2
  have e9 := Tr.node.inj e8.1
  exact absurd (congrArg sz e9.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref63 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c5 v0 (node (node (node (node v1 v1) (node (node v2 v2) v3)) (node (node v0 v0) (node v4 v5))) (node (node v1 v1) (node (node v2 v2) v3))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c5_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref64 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 (node v0 (node (node (node (node v1 v1) (node (node v2 v2) v3)) (node (node v0 v0) (node v4 v5))) (node (node v1 v1) (node (node v2 v2) v3)))) (node (node (node (node v1 v1) (node (node v2 v2) v3)) (node (node v0 v0) (node v4 v5))) (node (node v1 v1) (node (node v2 v2) v3))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref65 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 (node v0 (node (node (node (node v1 v1) (node (node v2 v2) v3)) (node (node v0 v0) (node v4 v5))) (node (node v1 v1) (node (node v2 v2) v3)))) (node (node (node (node v1 v1) (node (node v2 v2) v3)) (node (node v0 v0) (node v4 v5))) (node (node v1 v1) (node (node v2 v2) v3))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref66 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c3 (node v0 (node (node (node (node v1 v1) (node (node v2 v2) v3)) (node (node v0 v0) (node v4 v5))) (node (node v1 v1) (node (node v2 v2) v3)))) (node (node (node (node v1 v1) (node (node v2 v2) v3)) (node (node v0 v0) (node v4 v5))) (node (node v1 v1) (node (node v2 v2) v3))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := Tr.node.inj e5.1
  have e7 := e6.1
  subst e7
  have e8 := Tr.node.inj e5.2
  have e9 := Tr.node.inj e8.1
  have e10 := (e9.1).symm
  subst e10
  exact absurd (congrArg sz e8.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.r _ _)))))))

theorem ref67 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 v0 (node (node (node (node v1 v1) (node (node v2 v2) v3)) (node (node v0 v0) v4)) (node (node v1 v1) (node (node v2 v2) v3))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := (ea).symm
  subst e1
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))

theorem ref68 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 v0 (node (node (node (node v1 v1) (node (node v2 v2) v3)) (node (node v0 v0) v4)) (node (node v1 v1) (node (node v2 v2) v3))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := (ea).symm
  subst e1
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))

theorem ref69 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 v0 (node (node (node (node v1 v1) (node (node v2 v2) v3)) (node (node v0 v0) v4)) (node (node v1 v1) (node (node v2 v2) v3))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _)))))))

theorem ref70 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 v0 (node (node (node (node v1 v1) (node (node v2 v2) v3)) (node (node v0 v0) v4)) (node (node v1 v1) (node (node v2 v2) v3))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  have e7 := e4.2
  subst e7
  have e8 := Tr.node.inj e3.2
  have e9 := Tr.node.inj e8.1
  exact absurd (congrArg sz e9.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref71 (v0 v1 v2 v3 v4 : Tr) : ¬ c5 v0 (node (node (node (node v1 v1) (node (node v2 v2) v3)) (node (node v0 v0) v4)) (node (node v1 v1) (node (node v2 v2) v3))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c5_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref72 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node v0 (node (node (node (node v1 v1) (node (node v2 v2) v3)) (node (node v0 v0) v4)) (node (node v1 v1) (node (node v2 v2) v3)))) (node (node (node (node v1 v1) (node (node v2 v2) v3)) (node (node v0 v0) v4)) (node (node v1 v1) (node (node v2 v2) v3))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref73 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node v0 (node (node (node (node v1 v1) (node (node v2 v2) v3)) (node (node v0 v0) v4)) (node (node v1 v1) (node (node v2 v2) v3)))) (node (node (node (node v1 v1) (node (node v2 v2) v3)) (node (node v0 v0) v4)) (node (node v1 v1) (node (node v2 v2) v3))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref74 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node v0 (node (node (node (node v1 v1) (node (node v2 v2) v3)) (node (node v0 v0) v4)) (node (node v1 v1) (node (node v2 v2) v3)))) (node (node (node (node v1 v1) (node (node v2 v2) v3)) (node (node v0 v0) v4)) (node (node v1 v1) (node (node v2 v2) v3))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := Tr.node.inj e5.1
  have e7 := e6.1
  subst e7
  have e8 := Tr.node.inj e5.2
  have e9 := Tr.node.inj e8.1
  have e10 := (e9.1).symm
  subst e10
  exact absurd (congrArg sz e8.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.r _ _)))))))

theorem ref75 (v0 v1 v2 v3 : Tr) : ¬ c1 (node v0 (node (node v1 v1) (node (node v2 v2) v3))) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := e1.2
  subst e3
  have e4 := Tr.node.inj eb
  have e5 := Tr.node.inj e4.1
  exact absurd (congrArg sz e5.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref76 (v0 v1 v2 v3 : Tr) : ¬ c2 (node v0 (node (node v1 v1) (node (node v2 v2) v3))) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := e1.2
  subst e3
  have e4 := Tr.node.inj eb
  have e5 := Tr.node.inj e4.1
  exact absurd (congrArg sz e5.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref77 (v0 v1 v2 v3 : Tr) : ¬ c3 (node v0 (node (node v1 v1) (node (node v2 v2) v3))) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := Tr.node.inj e5.1
  have e7 := e6.1
  subst e7
  have e8 := (e5.2).symm
  subst e8
  exact absurd (congrArg sz eb) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref78 (v0 v1 v2 v3 : Tr) : ¬ c4 (node v0 (node (node v1 v1) (node (node v2 v2) v3))) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  have e5 := (e4.1).symm
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := Tr.node.inj e6.1
  have e8 := (e7.1).symm
  subst e8
  have e9 := e6.2
  subst e9
  have e10 := Tr.node.inj e3.2
  have e11 := Tr.node.inj e10.1
  have e12 := (e11.1).symm
  subst e12
  have e13 := e10.2
  subst e13
  exact absurd (congrArg sz eb) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref79 (v0 v1 v2 v3 : Tr) : ¬ c5 (node v0 (node (node v1 v1) (node (node v2 v2) v3))) v0 := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := Tr.node.inj e5.1
  have e7 := (e6.1).symm
  subst e7
  have e8 := (e5.2).symm
  subst e8
  have e9 := Tr.node.inj eb
  exact absurd (congrArg sz e9.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref80 (v0 v1 v2 : Tr) : ¬ c1 (node v0 v0) (node v1 v2) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref81 (v0 v1 v2 : Tr) : ¬ c2 (node v0 v0) (node v1 v2) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref82 (v0 v1 v2 : Tr) : ¬ c3 (node v0 v0) (node v1 v2) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref83 (v0 v1 v2 : Tr) : ¬ c4 (node v0 v0) (node v1 v2) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref84 (v0 v1 v2 : Tr) : ¬ c5 (node v0 v0) (node v1 v2) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  exact absurd (congrArg sz e1.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref85 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 v0 (node (node (node (node v1 v1) (node v2 v3)) (node (node v0 v0) (node v4 v5))) (node (node v1 v1) (node v2 v3))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := (ea).symm
  subst e1
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))

theorem ref86 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 v0 (node (node (node (node v1 v1) (node v2 v3)) (node (node v0 v0) (node v4 v5))) (node (node v1 v1) (node v2 v3))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := (ea).symm
  subst e1
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))

theorem ref87 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c3 v0 (node (node (node (node v1 v1) (node v2 v3)) (node (node v0 v0) (node v4 v5))) (node (node v1 v1) (node v2 v3))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _)))))))

theorem ref88 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c4 v0 (node (node (node (node v1 v1) (node v2 v3)) (node (node v0 v0) (node v4 v5))) (node (node v1 v1) (node v2 v3))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  have e7 := e4.2
  subst e7
  have e8 := Tr.node.inj e3.2
  have e9 := Tr.node.inj e8.1
  exact absurd (congrArg sz e9.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref89 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c5 v0 (node (node (node (node v1 v1) (node v2 v3)) (node (node v0 v0) (node v4 v5))) (node (node v1 v1) (node v2 v3))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c5_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref90 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c1 (node v0 (node (node (node (node v1 v1) (node v2 v3)) (node (node v0 v0) (node v4 v5))) (node (node v1 v1) (node v2 v3)))) (node (node (node (node v1 v1) (node v2 v3)) (node (node v0 v0) (node v4 v5))) (node (node v1 v1) (node v2 v3))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref91 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c2 (node v0 (node (node (node (node v1 v1) (node v2 v3)) (node (node v0 v0) (node v4 v5))) (node (node v1 v1) (node v2 v3)))) (node (node (node (node v1 v1) (node v2 v3)) (node (node v0 v0) (node v4 v5))) (node (node v1 v1) (node v2 v3))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref92 (v0 v1 v2 v3 v4 v5 : Tr) : ¬ c3 (node v0 (node (node (node (node v1 v1) (node v2 v3)) (node (node v0 v0) (node v4 v5))) (node (node v1 v1) (node v2 v3)))) (node (node (node (node v1 v1) (node v2 v3)) (node (node v0 v0) (node v4 v5))) (node (node v1 v1) (node v2 v3))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := Tr.node.inj e5.1
  have e7 := e6.1
  subst e7
  have e8 := Tr.node.inj e5.2
  have e9 := (e8.1).symm
  subst e9
  exact absurd (congrArg sz e8.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.r _ _)))))))

theorem ref93 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 v0 (node (node (node (node v1 v1) (node v2 v3)) (node (node v0 v0) v4)) (node (node v1 v1) (node v2 v3))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := (ea).symm
  subst e1
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))

theorem ref94 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 v0 (node (node (node (node v1 v1) (node v2 v3)) (node (node v0 v0) v4)) (node (node v1 v1) (node v2 v3))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := (ea).symm
  subst e1
  exact absurd (congrArg sz eb).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))))

theorem ref95 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 v0 (node (node (node (node v1 v1) (node v2 v3)) (node (node v0 v0) v4)) (node (node v1 v1) (node v2 v3))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.tr (Psub.l _ _)))))))

theorem ref96 (v0 v1 v2 v3 v4 : Tr) : ¬ c4 v0 (node (node (node (node v1 v1) (node v2 v3)) (node (node v0 v0) v4)) (node (node v1 v1) (node v2 v3))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  have e3 := Tr.node.inj e2.1
  have e4 := Tr.node.inj e3.1
  have e5 := Tr.node.inj e4.1
  have e6 := e5.1
  subst e6
  have e7 := e4.2
  subst e7
  have e8 := Tr.node.inj e3.2
  have e9 := Tr.node.inj e8.1
  exact absurd (congrArg sz e9.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref97 (v0 v1 v2 v3 v4 : Tr) : ¬ c5 v0 (node (node (node (node v1 v1) (node v2 v3)) (node (node v0 v0) v4)) (node (node v1 v1) (node v2 v3))) := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c5_elim h
  have e1 := (ea).symm
  subst e1
  have e2 := Tr.node.inj eb
  exact absurd (congrArg sz e2.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref98 (v0 v1 v2 v3 v4 : Tr) : ¬ c1 (node v0 (node (node (node (node v1 v1) (node v2 v3)) (node (node v0 v0) v4)) (node (node v1 v1) (node v2 v3)))) (node (node (node (node v1 v1) (node v2 v3)) (node (node v0 v0) v4)) (node (node v1 v1) (node v2 v3))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref99 (v0 v1 v2 v3 v4 : Tr) : ¬ c2 (node v0 (node (node (node (node v1 v1) (node v2 v3)) (node (node v0 v0) v4)) (node (node v1 v1) (node v2 v3)))) (node (node (node (node v1 v1) (node v2 v3)) (node (node v0 v0) v4)) (node (node v1 v1) (node v2 v3))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  exact absurd (congrArg sz e1.2).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tr (Psub.tl (Psub.tl (Psub.l _ _)))))))

theorem ref100 (v0 v1 v2 v3 v4 : Tr) : ¬ c3 (node v0 (node (node (node (node v1 v1) (node v2 v3)) (node (node v0 v0) v4)) (node (node v1 v1) (node v2 v3)))) (node (node (node (node v1 v1) (node v2 v3)) (node (node v0 v0) v4)) (node (node v1 v1) (node v2 v3))) := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := Tr.node.inj e5.1
  have e7 := e6.1
  subst e7
  have e8 := Tr.node.inj e5.2
  have e9 := (e8.1).symm
  subst e9
  exact absurd (congrArg sz e8.2) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.tr (Psub.r _ _)))))))

theorem ref101 (v0 v1 v2 v3 : Tr) : ¬ c1 (node v0 (node (node v1 v1) (node v2 v3))) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c1_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := e1.2
  subst e3
  have e4 := Tr.node.inj eb
  have e5 := Tr.node.inj e4.1
  exact absurd (congrArg sz e5.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref102 (v0 v1 v2 v3 : Tr) : ¬ c2 (node v0 (node (node v1 v1) (node v2 v3))) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, ea, eb⟩ := c2_elim h
  have e1 := Tr.node.inj ea
  have e2 := (e1.1).symm
  subst e2
  have e3 := e1.2
  subst e3
  have e4 := Tr.node.inj eb
  have e5 := Tr.node.inj e4.1
  exact absurd (congrArg sz e5.1).symm (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem ref103 (v0 v1 v2 v3 : Tr) : ¬ c3 (node v0 (node (node v1 v1) (node v2 v3))) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c3_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := (e5.1).symm
  subst e6
  have e7 := (e5.2).symm
  subst e7
  exact absurd (congrArg sz eb) (Nat.ne_of_lt (Psub.sz_lt (Psub.tr (Psub.tr (Psub.tl (Psub.l _ _))))))

theorem ref104 (v0 v1 v2 v3 : Tr) : ¬ c4 (node v0 (node (node v1 v1) (node v2 v3))) v0 := by
  intro h
  obtain ⟨p1501, p1502, p1503, p1504, ea, eb⟩ := c4_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := Tr.node.inj e3.1
  have e5 := (e4.1).symm
  subst e5
  have e6 := Tr.node.inj e4.2
  have e7 := Tr.node.inj e6.1
  have e8 := (e7.1).symm
  subst e8
  have e9 := e6.2
  subst e9
  have e10 := Tr.node.inj e3.2
  have e11 := (e10.1).symm
  subst e11
  have e12 := e10.2
  subst e12
  exact absurd (congrArg sz eb) (Nat.ne_of_lt (Psub.sz_lt (Psub.tl (Psub.tl (Psub.tl (Psub.l _ _))))))

theorem ref105 (v0 v1 v2 v3 : Tr) : ¬ c5 (node v0 (node (node v1 v1) (node v2 v3))) v0 := by
  intro h
  obtain ⟨p1501, p1502, ea, eb⟩ := c5_elim h
  have e1 := Tr.node.inj ea
  have e2 := e1.1
  subst e2
  have e3 := Tr.node.inj e1.2
  have e4 := e3.1
  subst e4
  have e5 := Tr.node.inj e3.2
  have e6 := (e5.1).symm
  subst e6
  have e7 := (e5.2).symm
  subst e7
  have e8 := Tr.node.inj eb
  exact absurd (congrArg sz e8.1) (Nat.ne_of_lt (Psub.sz_lt (Psub.l _ _)))

theorem op_nf {v0 v1 : Tr} (hv0 : NF v0) (hv1 : NF v1) : NF (op v0 v1) := by
  by_cases hc1 : c1 v0 v1
  · obtain ⟨p1001, p1002, p1003, p1004, ea, eb⟩ := c1_elim hc1
    have e1 := (ea).symm
    subst e1
    have e2 := eb
    subst e2
    rw [op_c1 v1 p1002 p1003 p1004]
    exact (nf_l (nf_l (nf_r (nf_l hv0))))
  by_cases hc2 : c2 v0 v1
  · obtain ⟨p1005, p1006, p1007, ea, eb⟩ := c2_elim hc2
    have e3 := (ea).symm
    subst e3
    have e4 := eb
    subst e4
    rw [op_c2 v1 p1006 p1007 hc1]
    exact (nf_l (nf_l (nf_r (nf_l hv0))))
  by_cases hc3 : c3 v0 v1
  · obtain ⟨p1008, p1009, p1010, p1011, ea, eb⟩ := c3_elim hc3
    have e5 := (ea).symm
    subst e5
    have e6 := (eb).symm
    subst e6
    rw [op_c3 p1008 p1009 p1010 p1011 hc1 hc2]
    exact (nf_l (nf_l (nf_r (nf_r hv0))))
  by_cases hc4 : c4 v0 v1
  · obtain ⟨p1012, p1013, p1014, p1015, ea, eb⟩ := c4_elim hc4
    have e7 := (ea).symm
    subst e7
    have e8 := (eb).symm
    subst e8
    rw [op_c4 p1012 p1013 p1014 p1015 hc1 hc2 hc3]
    exact (nf_l (nf_l (nf_l (nf_l (nf_r hv0)))))
  by_cases hc5 : c5 v0 v1
  · obtain ⟨p1016, p1017, ea, eb⟩ := c5_elim hc5
    have e9 := (ea).symm
    subst e9
    have e10 := (eb).symm
    subst e10
    rw [op_c5 p1016 p1017 hc1 hc2 hc3 hc4]
    exact (nf_mk (nf_mk (nf_l hv0) (nf_l hv0) (nf_c1 (nf_l (nf_l (nf_l (nf_r (nf_r hv0)))))) (nf_c2 (nf_l (nf_l (nf_l (nf_r (nf_r hv0)))))) (nf_c3 (nf_l (nf_l (nf_l (nf_r (nf_r hv0)))))) (nf_c4 (nf_l (nf_l (nf_l (nf_r (nf_r hv0)))))) (nf_c5 (nf_l (nf_l (nf_l (nf_r (nf_r hv0))))))) (nf_r (nf_l (nf_l (nf_r (nf_r hv0))))) (nf_c1 (nf_l (nf_l (nf_r (nf_r hv0))))) (nf_c2 (nf_l (nf_l (nf_r (nf_r hv0))))) (nf_c3 (nf_l (nf_l (nf_r (nf_r hv0))))) (nf_c4 (nf_l (nf_l (nf_r (nf_r hv0))))) (nf_c5 (nf_l (nf_l (nf_r (nf_r hv0))))))
  rw [op_free hc1 hc2 hc3 hc4 hc5]
  exact nf_mk hv0 hv1 hc1 hc2 hc3 hc4 hc5

theorem law (v0 v1 v2 v3 : Tr) (hv0 : NF v0) (hv1 : NF v1) (hv2 : NF v2) (hv3 : NF v3) : v0 = (op (op (op v1 (op (op v0 v0) (op v2 v3))) v1) v1) := by
  have hn11 := ref1 v0
  have hn12 := ref2 v0
  have hn13 := ref3 v0
  have hn14 := ref4 v0
  have hn15 := ref5 v0
  rw [op_free hn11 hn12 hn13 hn14 hn15]
  by_cases hm16 : c1 v2 v3
  · obtain ⟨p1018, p1019, p1020, p1021, ea17, eb18⟩ := c1_elim hm16
    have e19 := (ea17).symm
    subst e19
    have e20 := eb18
    subst e20
    rw [op_c1 v3 p1019 p1020 p1021]
    have hn21 := ref6 v0 p1019
    have hn22 := ref7 v0 p1019
    have hn23 := ref8 v0 p1019
    have hn24 := ref9 v0 p1019
    have hn25 := ref10 v0 p1019
    rw [op_free hn21 hn22 hn23 hn24 hn25]
    by_cases hm26 : c1 v1 (node (node v0 v0) p1019)
    · obtain ⟨p1022, p1023, p1024, p1025, ea27, eb28⟩ := c1_elim hm26
      have e29 := (ea27).symm
      subst e29
      have e30 := eb28
      subst e30
      rw [op_c1 (node (node v0 v0) p1019) p1023 p1024 p1025]
      have hn31 := ref11 p1023 v0 p1019 p1024 p1025
      have hn32 := ref12 p1023 v0 p1019 p1024 p1025
      have hn33 := ref13 p1023 v0 p1019 p1024 p1025
      have hn34 := ref14 p1023 v0 p1019 p1024 p1025
      have hn35 := ref15 p1023 v0 p1019 p1024 p1025
      rw [op_free hn31 hn32 hn33 hn34 hn35]
      have hn36 := ref16 p1023 v0 p1019 p1024 p1025
      have hn37 := ref17 p1023 v0 p1019 p1024 p1025
      have hn38 := ref18 p1023 v0 p1019 p1024 p1025
      rw [op_c4 p1023 v0 p1019 (node p1024 p1025) hn36 hn37 hn38]
    by_cases hm39 : c2 v1 (node (node v0 v0) p1019)
    · obtain ⟨p1026, p1027, p1028, ea40, eb41⟩ := c2_elim hm39
      have e42 := (ea40).symm
      subst e42
      have e43 := eb41
      subst e43
      rw [op_c2 (node (node v0 v0) p1019) p1027 p1028 hm26]
      have hn44 := ref19 p1027 v0 p1019 p1028
      have hn45 := ref20 p1027 v0 p1019 p1028
      have hn46 := ref21 p1027 v0 p1019 p1028
      have hn47 := ref22 p1027 v0 p1019 p1028
      have hn48 := ref23 p1027 v0 p1019 p1028
      rw [op_free hn44 hn45 hn46 hn47 hn48]
      have hn49 := ref24 p1027 v0 p1019 p1028
      have hn50 := ref25 p1027 v0 p1019 p1028
      have hn51 := ref26 p1027 v0 p1019 p1028
      rw [op_c4 p1027 v0 p1019 p1028 hn49 hn50 hn51]
    by_cases hm52 : c3 v1 (node (node v0 v0) p1019)
    · obtain ⟨p1029, p1030, p1031, p1032, ea53, eb54⟩ := c3_elim hm52
      have e55 := (ea53).symm
      subst e55
      have e56 := Tr.node.inj eb54
      have e57 := e56.1
      subst e57
      have e58 := (e56.2).symm
      subst e58
      rw [op_c3 p1029 (node v0 v0) p1031 p1032 hm26 hm39]
      have hn59 := ref27 p1031 p1029 v0 p1032
      have hn60 := ref28 p1031 p1029 v0 p1032
      have hn61 := ref29 p1031 p1029 v0 p1032
      have hn62 := ref30 p1031 p1029 v0 p1032
      have hn63 := ref31 p1031 p1029 v0 p1032
      rw [op_free hn59 hn60 hn61 hn62 hn63]
      have hn64 := ref32 p1031 p1029 v0 p1032
      have hn65 := ref33 p1031 p1029 v0 p1032
      rw [op_c3 p1031 p1029 v0 (node (node (node v0 v0) (node v0 v0)) p1032) hn64 hn65]
    by_cases hm66 : c4 v1 (node (node v0 v0) p1019)
    · obtain ⟨p1033, p1034, p1035, p1036, ea67, eb68⟩ := c4_elim hm66
      have e69 := (ea67).symm
      subst e69
      have e70 := Tr.node.inj eb68
      have e71 := Tr.node.inj e70.1
      have e72 := (e71.1).symm
      subst e72
      have e73 := Tr.node.inj e71.2
      have e74 := Tr.node.inj e73.1
      have e75 := (e74.1).symm
      subst e75
      have e76 := e73.2
      subst e76
      have e77 := (e70.2).symm
      subst e77
      rw [op_c4 p1033 p1033 p1035 p1035 hm26 hm39 hm52]
      have hn78 := ref34 p1033 p1035
      have hn79 := ref35 p1033 p1035
      have hn80 := ref36 p1033 p1035
      have hn81 := ref37 p1033 p1035
      have hn82 := ref38 p1033 p1035
      rw [op_free hn78 hn79 hn80 hn81 hn82]
      have hn83 := ref39 p1033 p1035
      have hn84 := ref40 p1033 p1035
      by_cases hm85 : c3 (node p1033 (node p1033 (node (node (node (node p1033 p1033) p1035) (node (node p1033 p1033) p1035)) (node (node p1033 p1033) p1035)))) (node p1033 (node (node (node (node p1033 p1033) p1035) (node (node p1033 p1033) p1035)) (node (node p1033 p1033) p1035)))
      · obtain ⟨p1037, p1038, p1039, p1040, ea86, eb87⟩ := c3_elim hm85
        have e88 := Tr.node.inj ea86
        have e89 := e88.1
        subst e89
        have e90 := Tr.node.inj e88.2
        have e91 := e90.1
        subst e91
        have e92 := Tr.node.inj e90.2
        have e93 := Tr.node.inj e92.1
        have e94 := e93.1
        subst e94
        have e95 := Tr.node.inj e92.2
        have e96 := (e95.2).symm
        subst e96
        rw [op_c3 p1033 p1033 (node (node p1033 p1033) (node (node p1033 p1033) p1040)) p1040 hn83 hn84]
      have hn97 := ref41 p1033 p1035
      rw [op_c5 p1033 p1035 hn83 hn84 hm85 hn97]
    by_cases hm98 : c5 v1 (node (node v0 v0) p1019)
    · obtain ⟨p1041, p1042, ea99, eb100⟩ := c5_elim hm98
      have e101 := (ea99).symm
      subst e101
      have e102 := Tr.node.inj eb100
      have e103 := e102.1
      subst e103
      have e104 := (e102.2).symm
      subst e104
      rw [op_c5 (node v0 v0) p1042 hm26 hm39 hm52 hm66]
      have hn105 := ref42 v0 p1042
      have hn106 := ref43 v0 p1042
      have hn107 := ref44 v0 p1042
      have hn108 := ref45 v0 p1042
      have hn109 := ref46 v0 p1042
      rw [op_free hn105 hn106 hn107 hn108 hn109]
      have hn110 := ref47 v0 p1042
      have hn111 := ref48 v0 p1042
      rw [op_c3 (node (node (node v0 v0) (node v0 v0)) p1042) (node v0 v0) v0 p1042 hn110 hn111]
    rw [op_free hm26 hm39 hm52 hm66 hm98]
    have hn112 := ref49 v1 v0 p1019
    have hn113 := ref50 v1 v0 p1019
    have hn114 := ref51 v1 v0 p1019
    have hn115 := ref52 v1 v0 p1019
    have hn116 := ref53 v1 v0 p1019
    rw [op_free hn112 hn113 hn114 hn115 hn116]
    by_cases hm117 : c1 (node (node v1 (node (node v0 v0) p1019)) v1) v1
    · obtain ⟨p1043, p1044, p1045, p1046, ea118, eb119⟩ := c1_elim hm117
      have e120 := Tr.node.inj ea118
      have e121 := Tr.node.inj e120.1
      have e122 := e121.1
      subst e122
      have e123 := Tr.node.inj e121.2
      have e124 := Tr.node.inj e123.1
      have e125 := e124.1
      subst e125
      have e126 := (e123.2).symm
      subst e126
      rw [op_c1 v1 v0 p1045 p1046]
    rw [op_c2 v1 v0 p1019 hm117]
  by_cases hm127 : c2 v2 v3
  · obtain ⟨p1047, p1048, p1049, ea128, eb129⟩ := c2_elim hm127
    have e130 := (ea128).symm
    subst e130
    have e131 := eb129
    subst e131
    rw [op_c2 v3 p1048 p1049 hm16]
    have hn132 := ref6 v0 p1048
    have hn133 := ref7 v0 p1048
    have hn134 := ref8 v0 p1048
    have hn135 := ref9 v0 p1048
    have hn136 := ref10 v0 p1048
    rw [op_free hn132 hn133 hn134 hn135 hn136]
    by_cases hm137 : c1 v1 (node (node v0 v0) p1048)
    · obtain ⟨p1050, p1051, p1052, p1053, ea138, eb139⟩ := c1_elim hm137
      have e140 := (ea138).symm
      subst e140
      have e141 := eb139
      subst e141
      rw [op_c1 (node (node v0 v0) p1048) p1051 p1052 p1053]
      have hn142 := ref11 p1051 v0 p1048 p1052 p1053
      have hn143 := ref12 p1051 v0 p1048 p1052 p1053
      have hn144 := ref13 p1051 v0 p1048 p1052 p1053
      have hn145 := ref14 p1051 v0 p1048 p1052 p1053
      have hn146 := ref15 p1051 v0 p1048 p1052 p1053
      rw [op_free hn142 hn143 hn144 hn145 hn146]
      have hn147 := ref16 p1051 v0 p1048 p1052 p1053
      have hn148 := ref17 p1051 v0 p1048 p1052 p1053
      have hn149 := ref18 p1051 v0 p1048 p1052 p1053
      rw [op_c4 p1051 v0 p1048 (node p1052 p1053) hn147 hn148 hn149]
    by_cases hm150 : c2 v1 (node (node v0 v0) p1048)
    · obtain ⟨p1054, p1055, p1056, ea151, eb152⟩ := c2_elim hm150
      have e153 := (ea151).symm
      subst e153
      have e154 := eb152
      subst e154
      rw [op_c2 (node (node v0 v0) p1048) p1055 p1056 hm137]
      have hn155 := ref19 p1055 v0 p1048 p1056
      have hn156 := ref20 p1055 v0 p1048 p1056
      have hn157 := ref21 p1055 v0 p1048 p1056
      have hn158 := ref22 p1055 v0 p1048 p1056
      have hn159 := ref23 p1055 v0 p1048 p1056
      rw [op_free hn155 hn156 hn157 hn158 hn159]
      have hn160 := ref24 p1055 v0 p1048 p1056
      have hn161 := ref25 p1055 v0 p1048 p1056
      have hn162 := ref26 p1055 v0 p1048 p1056
      rw [op_c4 p1055 v0 p1048 p1056 hn160 hn161 hn162]
    by_cases hm163 : c3 v1 (node (node v0 v0) p1048)
    · obtain ⟨p1057, p1058, p1059, p1060, ea164, eb165⟩ := c3_elim hm163
      have e166 := (ea164).symm
      subst e166
      have e167 := Tr.node.inj eb165
      have e168 := e167.1
      subst e168
      have e169 := (e167.2).symm
      subst e169
      rw [op_c3 p1057 (node v0 v0) p1059 p1060 hm137 hm150]
      have hn170 := ref27 p1059 p1057 v0 p1060
      have hn171 := ref28 p1059 p1057 v0 p1060
      have hn172 := ref29 p1059 p1057 v0 p1060
      have hn173 := ref30 p1059 p1057 v0 p1060
      have hn174 := ref31 p1059 p1057 v0 p1060
      rw [op_free hn170 hn171 hn172 hn173 hn174]
      have hn175 := ref32 p1059 p1057 v0 p1060
      have hn176 := ref33 p1059 p1057 v0 p1060
      rw [op_c3 p1059 p1057 v0 (node (node (node v0 v0) (node v0 v0)) p1060) hn175 hn176]
    by_cases hm177 : c4 v1 (node (node v0 v0) p1048)
    · obtain ⟨p1061, p1062, p1063, p1064, ea178, eb179⟩ := c4_elim hm177
      have e180 := (ea178).symm
      subst e180
      have e181 := Tr.node.inj eb179
      have e182 := Tr.node.inj e181.1
      have e183 := (e182.1).symm
      subst e183
      have e184 := Tr.node.inj e182.2
      have e185 := Tr.node.inj e184.1
      have e186 := (e185.1).symm
      subst e186
      have e187 := e184.2
      subst e187
      have e188 := (e181.2).symm
      subst e188
      rw [op_c4 p1061 p1061 p1063 p1063 hm137 hm150 hm163]
      have hn189 := ref34 p1061 p1063
      have hn190 := ref35 p1061 p1063
      have hn191 := ref36 p1061 p1063
      have hn192 := ref37 p1061 p1063
      have hn193 := ref38 p1061 p1063
      rw [op_free hn189 hn190 hn191 hn192 hn193]
      have hn194 := ref39 p1061 p1063
      have hn195 := ref40 p1061 p1063
      by_cases hm196 : c3 (node p1061 (node p1061 (node (node (node (node p1061 p1061) p1063) (node (node p1061 p1061) p1063)) (node (node p1061 p1061) p1063)))) (node p1061 (node (node (node (node p1061 p1061) p1063) (node (node p1061 p1061) p1063)) (node (node p1061 p1061) p1063)))
      · obtain ⟨p1065, p1066, p1067, p1068, ea197, eb198⟩ := c3_elim hm196
        have e199 := Tr.node.inj ea197
        have e200 := e199.1
        subst e200
        have e201 := Tr.node.inj e199.2
        have e202 := e201.1
        subst e202
        have e203 := Tr.node.inj e201.2
        have e204 := Tr.node.inj e203.1
        have e205 := e204.1
        subst e205
        have e206 := Tr.node.inj e203.2
        have e207 := (e206.2).symm
        subst e207
        rw [op_c3 p1061 p1061 (node (node p1061 p1061) (node (node p1061 p1061) p1068)) p1068 hn194 hn195]
      have hn208 := ref41 p1061 p1063
      rw [op_c5 p1061 p1063 hn194 hn195 hm196 hn208]
    by_cases hm209 : c5 v1 (node (node v0 v0) p1048)
    · obtain ⟨p1069, p1070, ea210, eb211⟩ := c5_elim hm209
      have e212 := (ea210).symm
      subst e212
      have e213 := Tr.node.inj eb211
      have e214 := e213.1
      subst e214
      have e215 := (e213.2).symm
      subst e215
      rw [op_c5 (node v0 v0) p1070 hm137 hm150 hm163 hm177]
      have hn216 := ref42 v0 p1070
      have hn217 := ref43 v0 p1070
      have hn218 := ref44 v0 p1070
      have hn219 := ref45 v0 p1070
      have hn220 := ref46 v0 p1070
      rw [op_free hn216 hn217 hn218 hn219 hn220]
      have hn221 := ref47 v0 p1070
      have hn222 := ref48 v0 p1070
      rw [op_c3 (node (node (node v0 v0) (node v0 v0)) p1070) (node v0 v0) v0 p1070 hn221 hn222]
    rw [op_free hm137 hm150 hm163 hm177 hm209]
    have hn223 := ref49 v1 v0 p1048
    have hn224 := ref50 v1 v0 p1048
    have hn225 := ref51 v1 v0 p1048
    have hn226 := ref52 v1 v0 p1048
    have hn227 := ref53 v1 v0 p1048
    rw [op_free hn223 hn224 hn225 hn226 hn227]
    by_cases hm228 : c1 (node (node v1 (node (node v0 v0) p1048)) v1) v1
    · obtain ⟨p1071, p1072, p1073, p1074, ea229, eb230⟩ := c1_elim hm228
      have e231 := Tr.node.inj ea229
      have e232 := Tr.node.inj e231.1
      have e233 := e232.1
      subst e233
      have e234 := Tr.node.inj e232.2
      have e235 := Tr.node.inj e234.1
      have e236 := e235.1
      subst e236
      have e237 := (e234.2).symm
      subst e237
      rw [op_c1 v1 v0 p1073 p1074]
    rw [op_c2 v1 v0 p1048 hm228]
  by_cases hm238 : c3 v2 v3
  · obtain ⟨p1075, p1076, p1077, p1078, ea239, eb240⟩ := c3_elim hm238
    have e241 := (ea239).symm
    subst e241
    have e242 := (eb240).symm
    subst e242
    rw [op_c3 p1075 p1076 p1077 p1078 hm16 hm127]
    have hn243 := ref6 v0 p1077
    have hn244 := ref7 v0 p1077
    have hn245 := ref8 v0 p1077
    have hn246 := ref9 v0 p1077
    have hn247 := ref10 v0 p1077
    rw [op_free hn243 hn244 hn245 hn246 hn247]
    by_cases hm248 : c1 v1 (node (node v0 v0) p1077)
    · obtain ⟨p1079, p1080, p1081, p1082, ea249, eb250⟩ := c1_elim hm248
      have e251 := (ea249).symm
      subst e251
      have e252 := eb250
      subst e252
      rw [op_c1 (node (node v0 v0) p1077) p1080 p1081 p1082]
      have hn253 := ref11 p1080 v0 p1077 p1081 p1082
      have hn254 := ref12 p1080 v0 p1077 p1081 p1082
      have hn255 := ref13 p1080 v0 p1077 p1081 p1082
      have hn256 := ref14 p1080 v0 p1077 p1081 p1082
      have hn257 := ref15 p1080 v0 p1077 p1081 p1082
      rw [op_free hn253 hn254 hn255 hn256 hn257]
      have hn258 := ref16 p1080 v0 p1077 p1081 p1082
      have hn259 := ref17 p1080 v0 p1077 p1081 p1082
      have hn260 := ref18 p1080 v0 p1077 p1081 p1082
      rw [op_c4 p1080 v0 p1077 (node p1081 p1082) hn258 hn259 hn260]
    by_cases hm261 : c2 v1 (node (node v0 v0) p1077)
    · obtain ⟨p1083, p1084, p1085, ea262, eb263⟩ := c2_elim hm261
      have e264 := (ea262).symm
      subst e264
      have e265 := eb263
      subst e265
      rw [op_c2 (node (node v0 v0) p1077) p1084 p1085 hm248]
      have hn266 := ref19 p1084 v0 p1077 p1085
      have hn267 := ref20 p1084 v0 p1077 p1085
      have hn268 := ref21 p1084 v0 p1077 p1085
      have hn269 := ref22 p1084 v0 p1077 p1085
      have hn270 := ref23 p1084 v0 p1077 p1085
      rw [op_free hn266 hn267 hn268 hn269 hn270]
      have hn271 := ref24 p1084 v0 p1077 p1085
      have hn272 := ref25 p1084 v0 p1077 p1085
      have hn273 := ref26 p1084 v0 p1077 p1085
      rw [op_c4 p1084 v0 p1077 p1085 hn271 hn272 hn273]
    by_cases hm274 : c3 v1 (node (node v0 v0) p1077)
    · obtain ⟨p1086, p1087, p1088, p1089, ea275, eb276⟩ := c3_elim hm274
      have e277 := (ea275).symm
      subst e277
      have e278 := Tr.node.inj eb276
      have e279 := e278.1
      subst e279
      have e280 := (e278.2).symm
      subst e280
      rw [op_c3 p1086 (node v0 v0) p1088 p1089 hm248 hm261]
      have hn281 := ref27 p1088 p1086 v0 p1089
      have hn282 := ref28 p1088 p1086 v0 p1089
      have hn283 := ref29 p1088 p1086 v0 p1089
      have hn284 := ref30 p1088 p1086 v0 p1089
      have hn285 := ref31 p1088 p1086 v0 p1089
      rw [op_free hn281 hn282 hn283 hn284 hn285]
      have hn286 := ref32 p1088 p1086 v0 p1089
      have hn287 := ref33 p1088 p1086 v0 p1089
      rw [op_c3 p1088 p1086 v0 (node (node (node v0 v0) (node v0 v0)) p1089) hn286 hn287]
    by_cases hm288 : c4 v1 (node (node v0 v0) p1077)
    · obtain ⟨p1090, p1091, p1092, p1093, ea289, eb290⟩ := c4_elim hm288
      have e291 := (ea289).symm
      subst e291
      have e292 := Tr.node.inj eb290
      have e293 := Tr.node.inj e292.1
      have e294 := (e293.1).symm
      subst e294
      have e295 := Tr.node.inj e293.2
      have e296 := Tr.node.inj e295.1
      have e297 := (e296.1).symm
      subst e297
      have e298 := e295.2
      subst e298
      have e299 := (e292.2).symm
      subst e299
      rw [op_c4 p1090 p1090 p1092 p1092 hm248 hm261 hm274]
      have hn300 := ref34 p1090 p1092
      have hn301 := ref35 p1090 p1092
      have hn302 := ref36 p1090 p1092
      have hn303 := ref37 p1090 p1092
      have hn304 := ref38 p1090 p1092
      rw [op_free hn300 hn301 hn302 hn303 hn304]
      have hn305 := ref39 p1090 p1092
      have hn306 := ref40 p1090 p1092
      by_cases hm307 : c3 (node p1090 (node p1090 (node (node (node (node p1090 p1090) p1092) (node (node p1090 p1090) p1092)) (node (node p1090 p1090) p1092)))) (node p1090 (node (node (node (node p1090 p1090) p1092) (node (node p1090 p1090) p1092)) (node (node p1090 p1090) p1092)))
      · obtain ⟨p1094, p1095, p1096, p1097, ea308, eb309⟩ := c3_elim hm307
        have e310 := Tr.node.inj ea308
        have e311 := e310.1
        subst e311
        have e312 := Tr.node.inj e310.2
        have e313 := e312.1
        subst e313
        have e314 := Tr.node.inj e312.2
        have e315 := Tr.node.inj e314.1
        have e316 := e315.1
        subst e316
        have e317 := Tr.node.inj e314.2
        have e318 := (e317.2).symm
        subst e318
        rw [op_c3 p1090 p1090 (node (node p1090 p1090) (node (node p1090 p1090) p1097)) p1097 hn305 hn306]
      have hn319 := ref41 p1090 p1092
      rw [op_c5 p1090 p1092 hn305 hn306 hm307 hn319]
    by_cases hm320 : c5 v1 (node (node v0 v0) p1077)
    · obtain ⟨p1098, p1099, ea321, eb322⟩ := c5_elim hm320
      have e323 := (ea321).symm
      subst e323
      have e324 := Tr.node.inj eb322
      have e325 := e324.1
      subst e325
      have e326 := (e324.2).symm
      subst e326
      rw [op_c5 (node v0 v0) p1099 hm248 hm261 hm274 hm288]
      have hn327 := ref42 v0 p1099
      have hn328 := ref43 v0 p1099
      have hn329 := ref44 v0 p1099
      have hn330 := ref45 v0 p1099
      have hn331 := ref46 v0 p1099
      rw [op_free hn327 hn328 hn329 hn330 hn331]
      have hn332 := ref47 v0 p1099
      have hn333 := ref48 v0 p1099
      rw [op_c3 (node (node (node v0 v0) (node v0 v0)) p1099) (node v0 v0) v0 p1099 hn332 hn333]
    rw [op_free hm248 hm261 hm274 hm288 hm320]
    have hn334 := ref49 v1 v0 p1077
    have hn335 := ref50 v1 v0 p1077
    have hn336 := ref51 v1 v0 p1077
    have hn337 := ref52 v1 v0 p1077
    have hn338 := ref53 v1 v0 p1077
    rw [op_free hn334 hn335 hn336 hn337 hn338]
    by_cases hm339 : c1 (node (node v1 (node (node v0 v0) p1077)) v1) v1
    · obtain ⟨p1100, p1101, p1102, p1103, ea340, eb341⟩ := c1_elim hm339
      have e342 := Tr.node.inj ea340
      have e343 := Tr.node.inj e342.1
      have e344 := e343.1
      subst e344
      have e345 := Tr.node.inj e343.2
      have e346 := Tr.node.inj e345.1
      have e347 := e346.1
      subst e347
      have e348 := (e345.2).symm
      subst e348
      rw [op_c1 v1 v0 p1102 p1103]
    rw [op_c2 v1 v0 p1077 hm339]
  by_cases hm349 : c4 v2 v3
  · obtain ⟨p1104, p1105, p1106, p1107, ea350, eb351⟩ := c4_elim hm349
    have e352 := (ea350).symm
    subst e352
    have e353 := (eb351).symm
    subst e353
    rw [op_c4 p1104 p1105 p1106 p1107 hm16 hm127 hm238]
    have hn354 := ref6 v0 p1105
    have hn355 := ref7 v0 p1105
    have hn356 := ref8 v0 p1105
    have hn357 := ref9 v0 p1105
    have hn358 := ref10 v0 p1105
    rw [op_free hn354 hn355 hn356 hn357 hn358]
    by_cases hm359 : c1 v1 (node (node v0 v0) p1105)
    · obtain ⟨p1108, p1109, p1110, p1111, ea360, eb361⟩ := c1_elim hm359
      have e362 := (ea360).symm
      subst e362
      have e363 := eb361
      subst e363
      rw [op_c1 (node (node v0 v0) p1105) p1109 p1110 p1111]
      have hn364 := ref11 p1109 v0 p1105 p1110 p1111
      have hn365 := ref12 p1109 v0 p1105 p1110 p1111
      have hn366 := ref13 p1109 v0 p1105 p1110 p1111
      have hn367 := ref14 p1109 v0 p1105 p1110 p1111
      have hn368 := ref15 p1109 v0 p1105 p1110 p1111
      rw [op_free hn364 hn365 hn366 hn367 hn368]
      have hn369 := ref16 p1109 v0 p1105 p1110 p1111
      have hn370 := ref17 p1109 v0 p1105 p1110 p1111
      have hn371 := ref18 p1109 v0 p1105 p1110 p1111
      rw [op_c4 p1109 v0 p1105 (node p1110 p1111) hn369 hn370 hn371]
    by_cases hm372 : c2 v1 (node (node v0 v0) p1105)
    · obtain ⟨p1112, p1113, p1114, ea373, eb374⟩ := c2_elim hm372
      have e375 := (ea373).symm
      subst e375
      have e376 := eb374
      subst e376
      rw [op_c2 (node (node v0 v0) p1105) p1113 p1114 hm359]
      have hn377 := ref19 p1113 v0 p1105 p1114
      have hn378 := ref20 p1113 v0 p1105 p1114
      have hn379 := ref21 p1113 v0 p1105 p1114
      have hn380 := ref22 p1113 v0 p1105 p1114
      have hn381 := ref23 p1113 v0 p1105 p1114
      rw [op_free hn377 hn378 hn379 hn380 hn381]
      have hn382 := ref24 p1113 v0 p1105 p1114
      have hn383 := ref25 p1113 v0 p1105 p1114
      have hn384 := ref26 p1113 v0 p1105 p1114
      rw [op_c4 p1113 v0 p1105 p1114 hn382 hn383 hn384]
    by_cases hm385 : c3 v1 (node (node v0 v0) p1105)
    · obtain ⟨p1115, p1116, p1117, p1118, ea386, eb387⟩ := c3_elim hm385
      have e388 := (ea386).symm
      subst e388
      have e389 := Tr.node.inj eb387
      have e390 := e389.1
      subst e390
      have e391 := (e389.2).symm
      subst e391
      rw [op_c3 p1115 (node v0 v0) p1117 p1118 hm359 hm372]
      have hn392 := ref27 p1117 p1115 v0 p1118
      have hn393 := ref28 p1117 p1115 v0 p1118
      have hn394 := ref29 p1117 p1115 v0 p1118
      have hn395 := ref30 p1117 p1115 v0 p1118
      have hn396 := ref31 p1117 p1115 v0 p1118
      rw [op_free hn392 hn393 hn394 hn395 hn396]
      have hn397 := ref32 p1117 p1115 v0 p1118
      have hn398 := ref33 p1117 p1115 v0 p1118
      rw [op_c3 p1117 p1115 v0 (node (node (node v0 v0) (node v0 v0)) p1118) hn397 hn398]
    by_cases hm399 : c4 v1 (node (node v0 v0) p1105)
    · obtain ⟨p1119, p1120, p1121, p1122, ea400, eb401⟩ := c4_elim hm399
      have e402 := (ea400).symm
      subst e402
      have e403 := Tr.node.inj eb401
      have e404 := Tr.node.inj e403.1
      have e405 := (e404.1).symm
      subst e405
      have e406 := Tr.node.inj e404.2
      have e407 := Tr.node.inj e406.1
      have e408 := (e407.1).symm
      subst e408
      have e409 := e406.2
      subst e409
      have e410 := (e403.2).symm
      subst e410
      rw [op_c4 p1119 p1119 p1121 p1121 hm359 hm372 hm385]
      have hn411 := ref34 p1119 p1121
      have hn412 := ref35 p1119 p1121
      have hn413 := ref36 p1119 p1121
      have hn414 := ref37 p1119 p1121
      have hn415 := ref38 p1119 p1121
      rw [op_free hn411 hn412 hn413 hn414 hn415]
      have hn416 := ref39 p1119 p1121
      have hn417 := ref40 p1119 p1121
      by_cases hm418 : c3 (node p1119 (node p1119 (node (node (node (node p1119 p1119) p1121) (node (node p1119 p1119) p1121)) (node (node p1119 p1119) p1121)))) (node p1119 (node (node (node (node p1119 p1119) p1121) (node (node p1119 p1119) p1121)) (node (node p1119 p1119) p1121)))
      · obtain ⟨p1123, p1124, p1125, p1126, ea419, eb420⟩ := c3_elim hm418
        have e421 := Tr.node.inj ea419
        have e422 := e421.1
        subst e422
        have e423 := Tr.node.inj e421.2
        have e424 := e423.1
        subst e424
        have e425 := Tr.node.inj e423.2
        have e426 := Tr.node.inj e425.1
        have e427 := e426.1
        subst e427
        have e428 := Tr.node.inj e425.2
        have e429 := (e428.2).symm
        subst e429
        rw [op_c3 p1119 p1119 (node (node p1119 p1119) (node (node p1119 p1119) p1126)) p1126 hn416 hn417]
      have hn430 := ref41 p1119 p1121
      rw [op_c5 p1119 p1121 hn416 hn417 hm418 hn430]
    by_cases hm431 : c5 v1 (node (node v0 v0) p1105)
    · obtain ⟨p1127, p1128, ea432, eb433⟩ := c5_elim hm431
      have e434 := (ea432).symm
      subst e434
      have e435 := Tr.node.inj eb433
      have e436 := e435.1
      subst e436
      have e437 := (e435.2).symm
      subst e437
      rw [op_c5 (node v0 v0) p1128 hm359 hm372 hm385 hm399]
      have hn438 := ref42 v0 p1128
      have hn439 := ref43 v0 p1128
      have hn440 := ref44 v0 p1128
      have hn441 := ref45 v0 p1128
      have hn442 := ref46 v0 p1128
      rw [op_free hn438 hn439 hn440 hn441 hn442]
      have hn443 := ref47 v0 p1128
      have hn444 := ref48 v0 p1128
      rw [op_c3 (node (node (node v0 v0) (node v0 v0)) p1128) (node v0 v0) v0 p1128 hn443 hn444]
    rw [op_free hm359 hm372 hm385 hm399 hm431]
    have hn445 := ref49 v1 v0 p1105
    have hn446 := ref50 v1 v0 p1105
    have hn447 := ref51 v1 v0 p1105
    have hn448 := ref52 v1 v0 p1105
    have hn449 := ref53 v1 v0 p1105
    rw [op_free hn445 hn446 hn447 hn448 hn449]
    by_cases hm450 : c1 (node (node v1 (node (node v0 v0) p1105)) v1) v1
    · obtain ⟨p1129, p1130, p1131, p1132, ea451, eb452⟩ := c1_elim hm450
      have e453 := Tr.node.inj ea451
      have e454 := Tr.node.inj e453.1
      have e455 := e454.1
      subst e455
      have e456 := Tr.node.inj e454.2
      have e457 := Tr.node.inj e456.1
      have e458 := e457.1
      subst e458
      have e459 := (e456.2).symm
      subst e459
      rw [op_c1 v1 v0 p1131 p1132]
    rw [op_c2 v1 v0 p1105 hm450]
  by_cases hm460 : c5 v2 v3
  · obtain ⟨p1133, p1134, ea461, eb462⟩ := c5_elim hm460
    have e463 := (ea461).symm
    subst e463
    have e464 := (eb462).symm
    subst e464
    rw [op_c5 p1133 p1134 hm16 hm127 hm238 hm349]
    have hn465 := ref54 v0 p1133 p1134
    have hn466 := ref55 v0 p1133 p1134
    have hn467 := ref56 v0 p1133 p1134
    have hn468 := ref57 v0 p1133 p1134
    have hn469 := ref58 v0 p1133 p1134
    rw [op_free hn465 hn466 hn467 hn468 hn469]
    by_cases hm470 : c1 v1 (node (node v0 v0) (node (node p1133 p1133) p1134))
    · obtain ⟨p1135, p1136, p1137, p1138, ea471, eb472⟩ := c1_elim hm470
      have e473 := (ea471).symm
      subst e473
      have e474 := eb472
      subst e474
      rw [op_c1 (node (node v0 v0) (node (node p1133 p1133) p1134)) p1136 p1137 p1138]
      have hn475 := ref59 p1136 v0 p1133 p1134 p1137 p1138
      have hn476 := ref60 p1136 v0 p1133 p1134 p1137 p1138
      have hn477 := ref61 p1136 v0 p1133 p1134 p1137 p1138
      have hn478 := ref62 p1136 v0 p1133 p1134 p1137 p1138
      have hn479 := ref63 p1136 v0 p1133 p1134 p1137 p1138
      rw [op_free hn475 hn476 hn477 hn478 hn479]
      have hn480 := ref64 p1136 v0 p1133 p1134 p1137 p1138
      have hn481 := ref65 p1136 v0 p1133 p1134 p1137 p1138
      have hn482 := ref66 p1136 v0 p1133 p1134 p1137 p1138
      rw [op_c4 p1136 v0 (node (node p1133 p1133) p1134) (node p1137 p1138) hn480 hn481 hn482]
    by_cases hm483 : c2 v1 (node (node v0 v0) (node (node p1133 p1133) p1134))
    · obtain ⟨p1139, p1140, p1141, ea484, eb485⟩ := c2_elim hm483
      have e486 := (ea484).symm
      subst e486
      have e487 := eb485
      subst e487
      rw [op_c2 (node (node v0 v0) (node (node p1133 p1133) p1134)) p1140 p1141 hm470]
      have hn488 := ref67 p1140 v0 p1133 p1134 p1141
      have hn489 := ref68 p1140 v0 p1133 p1134 p1141
      have hn490 := ref69 p1140 v0 p1133 p1134 p1141
      have hn491 := ref70 p1140 v0 p1133 p1134 p1141
      have hn492 := ref71 p1140 v0 p1133 p1134 p1141
      rw [op_free hn488 hn489 hn490 hn491 hn492]
      have hn493 := ref72 p1140 v0 p1133 p1134 p1141
      have hn494 := ref73 p1140 v0 p1133 p1134 p1141
      have hn495 := ref74 p1140 v0 p1133 p1134 p1141
      rw [op_c4 p1140 v0 (node (node p1133 p1133) p1134) p1141 hn493 hn494 hn495]
    by_cases hm496 : c3 v1 (node (node v0 v0) (node (node p1133 p1133) p1134))
    · obtain ⟨p1142, p1143, p1144, p1145, ea497, eb498⟩ := c3_elim hm496
      have e499 := (ea497).symm
      subst e499
      have e500 := Tr.node.inj eb498
      have e501 := e500.1
      subst e501
      have e502 := Tr.node.inj e500.2
      have e503 := Tr.node.inj e502.1
      have e504 := e503.1
      subst e504
      have e505 := (e502.2).symm
      subst e505
      rw [op_c3 p1142 (node v0 v0) p1133 p1145 hm470 hm483]
      have hn506 := ref27 p1133 p1142 v0 p1145
      have hn507 := ref28 p1133 p1142 v0 p1145
      have hn508 := ref29 p1133 p1142 v0 p1145
      have hn509 := ref30 p1133 p1142 v0 p1145
      have hn510 := ref31 p1133 p1142 v0 p1145
      rw [op_free hn506 hn507 hn508 hn509 hn510]
      have hn511 := ref32 p1133 p1142 v0 p1145
      have hn512 := ref33 p1133 p1142 v0 p1145
      rw [op_c3 p1133 p1142 v0 (node (node (node v0 v0) (node v0 v0)) p1145) hn511 hn512]
    by_cases hm513 : c4 v1 (node (node v0 v0) (node (node p1133 p1133) p1134))
    · obtain ⟨p1146, p1147, p1148, p1149, ea514, eb515⟩ := c4_elim hm513
      have e516 := (ea514).symm
      subst e516
      have e517 := Tr.node.inj eb515
      have e518 := Tr.node.inj e517.1
      have e519 := (e518.1).symm
      subst e519
      have e520 := Tr.node.inj e518.2
      have e521 := Tr.node.inj e520.1
      have e522 := (e521.1).symm
      subst e522
      have e523 := e520.2
      subst e523
      have e524 := Tr.node.inj e517.2
      have e525 := Tr.node.inj e524.1
      have e526 := e525.1
      subst e526
      have e527 := e524.2
      subst e527
      rw [op_c4 p1133 p1133 p1134 p1134 hm470 hm483 hm496]
      rw [op_free (nf_c1 hv2) (nf_c2 hv2) (nf_c3 hv2) (nf_c4 hv2) (nf_c5 hv2)]
      rw [op_c5 p1133 p1134 hm16 hm127 hm238 hm349]
    by_cases hm528 : c5 v1 (node (node v0 v0) (node (node p1133 p1133) p1134))
    · obtain ⟨p1150, p1151, ea529, eb530⟩ := c5_elim hm528
      have e531 := (ea529).symm
      subst e531
      have e532 := Tr.node.inj eb530
      have e533 := e532.1
      subst e533
      have e534 := Tr.node.inj e532.2
      have e535 := Tr.node.inj e534.1
      have e536 := (e535.1).symm
      subst e536
      have e537 := (e534.2).symm
      subst e537
      rw [op_c5 (node v0 v0) p1151 hm470 hm483 hm496 hm513]
      have hn538 := ref42 v0 p1151
      have hn539 := ref43 v0 p1151
      have hn540 := ref44 v0 p1151
      have hn541 := ref45 v0 p1151
      have hn542 := ref46 v0 p1151
      rw [op_free hn538 hn539 hn540 hn541 hn542]
      have hn543 := ref47 v0 p1151
      have hn544 := ref48 v0 p1151
      rw [op_c3 (node (node (node v0 v0) (node v0 v0)) p1151) (node v0 v0) v0 p1151 hn543 hn544]
    rw [op_free hm470 hm483 hm496 hm513 hm528]
    have hn545 := ref75 v1 v0 p1133 p1134
    have hn546 := ref76 v1 v0 p1133 p1134
    have hn547 := ref77 v1 v0 p1133 p1134
    have hn548 := ref78 v1 v0 p1133 p1134
    have hn549 := ref79 v1 v0 p1133 p1134
    rw [op_free hn545 hn546 hn547 hn548 hn549]
    rw [op_c1 v1 v0 (node p1133 p1133) p1134]
  rw [op_free hm16 hm127 hm238 hm349 hm460]
  have hn550 := ref80 v0 v2 v3
  have hn551 := ref81 v0 v2 v3
  have hn552 := ref82 v0 v2 v3
  have hn553 := ref83 v0 v2 v3
  have hn554 := ref84 v0 v2 v3
  rw [op_free hn550 hn551 hn552 hn553 hn554]
  by_cases hm555 : c1 v1 (node (node v0 v0) (node v2 v3))
  · obtain ⟨p1152, p1153, p1154, p1155, ea556, eb557⟩ := c1_elim hm555
    have e558 := (ea556).symm
    subst e558
    have e559 := eb557
    subst e559
    rw [op_c1 (node (node v0 v0) (node v2 v3)) p1153 p1154 p1155]
    have hn560 := ref85 p1153 v0 v2 v3 p1154 p1155
    have hn561 := ref86 p1153 v0 v2 v3 p1154 p1155
    have hn562 := ref87 p1153 v0 v2 v3 p1154 p1155
    have hn563 := ref88 p1153 v0 v2 v3 p1154 p1155
    have hn564 := ref89 p1153 v0 v2 v3 p1154 p1155
    rw [op_free hn560 hn561 hn562 hn563 hn564]
    have hn565 := ref90 p1153 v0 v2 v3 p1154 p1155
    have hn566 := ref91 p1153 v0 v2 v3 p1154 p1155
    have hn567 := ref92 p1153 v0 v2 v3 p1154 p1155
    rw [op_c4 p1153 v0 (node v2 v3) (node p1154 p1155) hn565 hn566 hn567]
  by_cases hm568 : c2 v1 (node (node v0 v0) (node v2 v3))
  · obtain ⟨p1156, p1157, p1158, ea569, eb570⟩ := c2_elim hm568
    have e571 := (ea569).symm
    subst e571
    have e572 := eb570
    subst e572
    rw [op_c2 (node (node v0 v0) (node v2 v3)) p1157 p1158 hm555]
    have hn573 := ref93 p1157 v0 v2 v3 p1158
    have hn574 := ref94 p1157 v0 v2 v3 p1158
    have hn575 := ref95 p1157 v0 v2 v3 p1158
    have hn576 := ref96 p1157 v0 v2 v3 p1158
    have hn577 := ref97 p1157 v0 v2 v3 p1158
    rw [op_free hn573 hn574 hn575 hn576 hn577]
    have hn578 := ref98 p1157 v0 v2 v3 p1158
    have hn579 := ref99 p1157 v0 v2 v3 p1158
    have hn580 := ref100 p1157 v0 v2 v3 p1158
    rw [op_c4 p1157 v0 (node v2 v3) p1158 hn578 hn579 hn580]
  by_cases hm581 : c3 v1 (node (node v0 v0) (node v2 v3))
  · obtain ⟨p1159, p1160, p1161, p1162, ea582, eb583⟩ := c3_elim hm581
    have e584 := (ea582).symm
    subst e584
    have e585 := Tr.node.inj eb583
    have e586 := e585.1
    subst e586
    have e587 := Tr.node.inj e585.2
    have e588 := (e587.1).symm
    subst e588
    have e589 := (e587.2).symm
    subst e589
    rw [op_c3 p1159 (node v0 v0) p1161 p1162 hm555 hm568]
    have hn590 := ref27 p1161 p1159 v0 p1162
    have hn591 := ref28 p1161 p1159 v0 p1162
    have hn592 := ref29 p1161 p1159 v0 p1162
    have hn593 := ref30 p1161 p1159 v0 p1162
    have hn594 := ref31 p1161 p1159 v0 p1162
    rw [op_free hn590 hn591 hn592 hn593 hn594]
    have hn595 := ref32 p1161 p1159 v0 p1162
    have hn596 := ref33 p1161 p1159 v0 p1162
    rw [op_c3 p1161 p1159 v0 (node (node (node v0 v0) (node v0 v0)) p1162) hn595 hn596]
  by_cases hm597 : c4 v1 (node (node v0 v0) (node v2 v3))
  · obtain ⟨p1163, p1164, p1165, p1166, ea598, eb599⟩ := c4_elim hm597
    have e600 := (ea598).symm
    subst e600
    have e601 := Tr.node.inj eb599
    have e602 := Tr.node.inj e601.1
    have e603 := (e602.1).symm
    subst e603
    have e604 := Tr.node.inj e602.2
    have e605 := Tr.node.inj e604.1
    have e606 := (e605.1).symm
    subst e606
    have e607 := e604.2
    subst e607
    have e608 := Tr.node.inj e601.2
    have e609 := (e608.1).symm
    subst e609
    have e610 := e608.2
    subst e610
    rw [op_c4 p1163 p1163 v3 v3 hm555 hm568 hm581]
    have hn611 := ref34 p1163 v3
    have hn612 := ref35 p1163 v3
    have hn613 := ref36 p1163 v3
    have hn614 := ref37 p1163 v3
    have hn615 := ref38 p1163 v3
    rw [op_free hn611 hn612 hn613 hn614 hn615]
    have hn616 := ref39 p1163 v3
    have hn617 := ref40 p1163 v3
    by_cases hm618 : c3 (node p1163 (node p1163 (node (node (node (node p1163 p1163) v3) (node (node p1163 p1163) v3)) (node (node p1163 p1163) v3)))) (node p1163 (node (node (node (node p1163 p1163) v3) (node (node p1163 p1163) v3)) (node (node p1163 p1163) v3)))
    · obtain ⟨p1167, p1168, p1169, p1170, ea619, eb620⟩ := c3_elim hm618
      have e621 := Tr.node.inj ea619
      have e622 := e621.1
      subst e622
      have e623 := Tr.node.inj e621.2
      have e624 := e623.1
      subst e624
      have e625 := Tr.node.inj e623.2
      have e626 := Tr.node.inj e625.1
      have e627 := e626.1
      subst e627
      have e628 := Tr.node.inj e625.2
      have e629 := (e628.2).symm
      subst e629
      rw [op_c3 p1163 p1163 (node (node p1163 p1163) (node (node p1163 p1163) p1170)) p1170 hn616 hn617]
    have hn630 := ref41 p1163 v3
    rw [op_c5 p1163 v3 hn616 hn617 hm618 hn630]
  by_cases hm631 : c5 v1 (node (node v0 v0) (node v2 v3))
  · obtain ⟨p1171, p1172, ea632, eb633⟩ := c5_elim hm631
    have e634 := (ea632).symm
    subst e634
    have e635 := Tr.node.inj eb633
    have e636 := e635.1
    subst e636
    have e637 := Tr.node.inj e635.2
    have e638 := (e637.1).symm
    subst e638
    have e639 := (e637.2).symm
    subst e639
    rw [op_c5 (node v0 v0) p1172 hm555 hm568 hm581 hm597]
    have hn640 := ref42 v0 p1172
    have hn641 := ref43 v0 p1172
    have hn642 := ref44 v0 p1172
    have hn643 := ref45 v0 p1172
    have hn644 := ref46 v0 p1172
    rw [op_free hn640 hn641 hn642 hn643 hn644]
    have hn645 := ref47 v0 p1172
    have hn646 := ref48 v0 p1172
    rw [op_c3 (node (node (node v0 v0) (node v0 v0)) p1172) (node v0 v0) v0 p1172 hn645 hn646]
  rw [op_free hm555 hm568 hm581 hm597 hm631]
  have hn647 := ref101 v1 v0 v2 v3
  have hn648 := ref102 v1 v0 v2 v3
  have hn649 := ref103 v1 v0 v2 v3
  have hn650 := ref104 v1 v0 v2 v3
  have hn651 := ref105 v1 v0 v2 v3
  rw [op_free hn647 hn648 hn649 hn650 hn651]
  rw [op_c1 v1 v0 v2 v3]

abbrev M : Type := {t : Tr // NF t}
def mop (a b : M) : M := ⟨op a.1 b.1, op_nf a.2 b.2⟩
theorem law_M (v0 v1 v2 v3 : M) : v0 = (mop (mop (mop v1 (mop (mop v0 v0) (mop v2 v3))) v1) v1) :=
  Subtype.ext (law v0.1 v1.1 v2.1 v3.1 v0.2 v1.2 v2.2 v3.2)

/-- the model: an infinite magma (a copy of Nat inside) in which  x = ((y*((x*x)*(z*w)))*y)*y  holds -/
theorem model : ∃ (M : Type) (f : M → M → M) (e : Nat → M), (∀ i j : Nat, e i = e j → i = j) ∧
    ∀ (v0 v1 v2 v3 : M), v0 = (f (f (f v1 (f (f v0 v0) (f v2 v3))) v1) v1) :=
  ⟨M, mop, fun i => ⟨leaf i, trivial⟩, fun i j h => Tr.leaf.inj (congrArg Subtype.val h), law_M⟩

end MDLab.TM10.A3dcd66d810

#print axioms MDLab.TM10.A3dcd66d810.model
